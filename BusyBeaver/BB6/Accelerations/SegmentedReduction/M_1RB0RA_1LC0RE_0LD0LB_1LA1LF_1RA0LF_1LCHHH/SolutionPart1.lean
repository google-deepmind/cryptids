/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LCHHH.SolutionPart0

/-!
# Exact 2-Layer `(Φ, Ψ)` Lyapunov System & Universal Interior Termination (`SolutionPart1`)

Self-contained kernel-verified Lyapunov proof on `stepBase` (from `SolutionPart0`),
valid for ALL arbitrary non-canonical `NoTrailingZ ∧ RetDInv` `BaseState`s:

1. **Primary Global Potential `Phi`**:
   `Phi s = nP(ls) + nP(rs) - nO(ls) - nO(rs) - nZ(ls) - nZ(rs) + bonusB(mode, tag ls, tag rs)`
   (`bonusB ∈ {0..3}`): unconditionally monotone (`Phi s' ≥ Phi s`) on all 28 arms of `stepBase`,
   and implies `bitlen ≤ 3 * popcount + 3` at both extremities whenever `Phi s ≥ 0`.
2. **Interior Bitlen Monotonicity**:
   `bitlen s'.ls + bitlen s'.rs ≤ bitlen s.ls + bitlen s.rs` on every strictly interior step.
3. **Secondary Moment Potential `Psi`** (`bonusC ∈ {0..4}`):
   `Psi s = 2 * (mP ls rs + latentP s * (bitlen ls - 1)) - nO ls + 2 * nZ ls - nZ rs + bonusC`
   is non-decreasing on all `ΔPhi = 0 ∧ Δbitlen = 0` interior steps and **strictly increases**
   (`Psi s' ≥ Psi s + 1`) on every `ΔPhi = 0 ∧ Δbitlen = 0` interior direction reversal.
4. **Universal Interior Termination (`interior_reaches_extremity_or_halt`)**:
   2-layer `Nat.strongRecOn` on `(rank1, rank2)` wrapping direct structural `List.rec`
   same-direction sweeps (`fwd_pass` / `ret_pass`) over `List SideTok`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LCHHH

/-! ## 1. Side Metrics, Invariants & `SideTok` Conversion -/

inductive SideTag where
  | tN
  | tP
  | tO
  | tZ
  deriving DecidableEq

def tag : Side → SideTag
  | .nil => .tN
  | .tP _ _ => .tP
  | .tO _ _ => .tO
  | .tZ _ _ => .tZ

def nP : Side → ℕ
  | .nil => 0
  | .tP k r => k + 1 + nP r
  | .tO _ r => nP r
  | .tZ _ r => nP r

def nO : Side → ℕ
  | .nil => 0
  | .tP _ r => nO r
  | .tO k r => k + 1 + nO r
  | .tZ _ r => nO r

def nZ : Side → ℕ
  | .nil => 0
  | .tP _ r => nZ r
  | .tO _ r => nZ r
  | .tZ k r => k + 1 + nZ r

def bitlen (s : Side) : ℕ := 2 * nP s + nO s + nZ s

def NoTrailingZ : Side → Prop
  | .nil => True
  | .tZ _ .nil => False
  | .tZ _ rest => NoTrailingZ rest
  | .tO _ rest => NoTrailingZ rest
  | .tP _ rest => NoTrailingZ rest

def startsWithO : Side → Prop
  | .tO _ _ => True
  | _ => False

def RetDInv (s : BaseState) : Prop :=
  s.mode = .mRetD → startsWithO s.rs

def isFwd : Mode → Bool
  | .mFwdA => true
  | .mFwdB => true
  | _ => false

inductive SideTok where
  | kP (k : ℕ)
  | kO (k : ℕ)
  | kZ (k : ℕ)
  deriving DecidableEq

def toksToSide : List SideTok → Side
  | [] => .nil
  | .kP k :: rest => .tP k (toksToSide rest)
  | .kO k :: rest => .tO k (toksToSide rest)
  | .kZ k :: rest => .tZ k (toksToSide rest)

def sideToToks : Side → List SideTok
  | .nil => []
  | .tP k rest => .kP k :: sideToToks rest
  | .tO k rest => .kO k :: sideToToks rest
  | .tZ k rest => .kZ k :: sideToToks rest

theorem toksToSide_sideToToks (s : Side) : toksToSide (sideToToks s) = s := by
  induction s with
  | nil => rfl
  | tZ k rest ih => simp [sideToToks, toksToSide, ih]
  | tO k rest ih => simp [sideToToks, toksToSide, ih]
  | tP k rest ih => simp [sideToToks, toksToSide, ih]

/-! ## 2. Exact `NoTrailingZ`, `startsWithO`, `tag`, `nP`, `nO`, `nZ`, `bitlen` Lemmas -/

theorem bitlen_nil : bitlen .nil = 0 := rfl

theorem bitlen_tP (k : ℕ) (r : Side) : bitlen (.tP k r) = 2 * (k + 1) + bitlen r := by
  simp only [bitlen, nP, nO, nZ]; omega

theorem bitlen_tO (k : ℕ) (r : Side) : bitlen (.tO k r) = k + 1 + bitlen r := by
  simp only [bitlen, nP, nO, nZ]; omega

theorem bitlen_tZ (k : ℕ) (r : Side) : bitlen (.tZ k r) = k + 1 + bitlen r := by
  simp only [bitlen, nP, nO, nZ]; omega

theorem noTrailingZ_tZ_tail {k : ℕ} {r : Side} (h : NoTrailingZ (.tZ k r)) : NoTrailingZ r := by
  cases r with
  | nil => exact False.elim h
  | tZ _ _ => exact h
  | tO _ _ => exact h
  | tP _ _ => exact h

theorem noTrailingZ_peelZ {k : ℕ} {r : Side} (h : NoTrailingZ (.tZ k r)) :
    NoTrailingZ (peelZ k r) := by
  cases k with
  | zero => exact noTrailingZ_tZ_tail h
  | succ km =>
    cases r with
    | nil => exact False.elim h
    | tZ _ _ => exact h
    | tO _ _ => exact h
    | tP _ _ => exact h

theorem noTrailingZ_peelO {k : ℕ} {r : Side} (h : NoTrailingZ (.tO k r)) :
    NoTrailingZ (peelO k r) := by
  cases k <;> exact h

theorem noTrailingZ_peelP {k : ℕ} {r : Side} (h : NoTrailingZ (.tP k r)) :
    NoTrailingZ (peelP k r) := by
  cases k <;> exact h

theorem noTrailingZ_pushO (k : ℕ) {s : Side} (h : NoTrailingZ s) :
    NoTrailingZ (pushO k s) := by
  cases s <;> exact h

theorem noTrailingZ_pushP (d : ℕ) {s : Side} (h : NoTrailingZ s) :
    NoTrailingZ (pushP d s) := by
  cases s <;> exact h

theorem pushP_ne_nil (d : ℕ) (s : Side) : pushP d s ≠ .nil := by
  cases s <;> simp [pushP]

theorem noTrailingZ_pushZ (z : ℕ) {s : Side} (h : NoTrailingZ s) :
    NoTrailingZ (pushZ z s) := by
  cases s with
  | nil => trivial
  | tZ k r =>
    cases r with
    | nil => exact False.elim h
    | tZ _ _ => exact h
    | tO _ _ => exact h
    | tP _ _ => exact h
  | tP k r => exact h
  | tO k r =>
    have hp : NoTrailingZ (pushP 0 (peelO k r)) := noTrailingZ_pushP 0 (noTrailingZ_peelO h)
    cases z with
    | zero => exact hp
    | succ zm =>
      dsimp only [pushZ]
      have hne : pushP 0 (peelO k r) ≠ .nil := pushP_ne_nil 0 (peelO k r)
      cases hq : pushP 0 (peelO k r) with
      | nil => exact False.elim (hne hq)
      | tZ _ _ => rw [hq] at hp; exact hp
      | tO _ _ => rw [hq] at hp; exact hp
      | tP _ _ => rw [hq] at hp; exact hp

theorem startsWithO_pushO (k : ℕ) (s : Side) : startsWithO (pushO k s) := by
  cases s <;> trivial

theorem tag_pushO (k : ℕ) (s : Side) : tag (pushO k s) = .tO := by
  cases s <;> rfl

theorem tag_pushP (d : ℕ) (s : Side) : tag (pushP d s) = .tP := by
  cases s <;> rfl

theorem nP_peelZ (k : ℕ) (r : Side) : nP (peelZ k r) = nP r := by cases k <;> rfl
theorem nO_peelZ (k : ℕ) (r : Side) : nO (peelZ k r) = nO r := by cases k <;> rfl
theorem nZ_peelZ (k : ℕ) (r : Side) : nZ (peelZ k r) = k + nZ r := by
  cases k <;> simp [peelZ, nZ]

theorem nP_peelO (k : ℕ) (r : Side) : nP (peelO k r) = nP r := by cases k <;> rfl
theorem nO_peelO (k : ℕ) (r : Side) : nO (peelO k r) = k + nO r := by
  cases k <;> simp [peelO, nO]
theorem nZ_peelO (k : ℕ) (r : Side) : nZ (peelO k r) = nZ r := by cases k <;> rfl

theorem nP_peelP (k : ℕ) (r : Side) : nP (peelP k r) = k + nP r := by
  cases k <;> simp [peelP, nP]
theorem nO_peelP (k : ℕ) (r : Side) : nO (peelP k r) = nO r := by cases k <;> rfl
theorem nZ_peelP (k : ℕ) (r : Side) : nZ (peelP k r) = nZ r := by cases k <;> rfl

theorem bitlen_peelZ (k : ℕ) (r : Side) : bitlen (peelZ k r) = k + bitlen r := by
  simp only [bitlen, nP_peelZ, nO_peelZ, nZ_peelZ]; omega

theorem bitlen_peelO (k : ℕ) (r : Side) : bitlen (peelO k r) = k + bitlen r := by
  simp only [bitlen, nP_peelO, nO_peelO, nZ_peelO]; omega

theorem bitlen_peelP (k : ℕ) (r : Side) : bitlen (peelP k r) = 2 * k + bitlen r := by
  simp only [bitlen, nP_peelP, nO_peelP, nZ_peelP]; omega

theorem nP_pushO (k : ℕ) (s : Side) : nP (pushO k s) = nP s := by cases s <;> rfl
theorem nO_pushO (k : ℕ) (s : Side) : nO (pushO k s) = k + 1 + nO s := by
  cases s <;> (simp [pushO, nO]; try omega)
theorem nZ_pushO (k : ℕ) (s : Side) : nZ (pushO k s) = nZ s := by cases s <;> rfl
theorem bitlen_pushO (k : ℕ) (s : Side) : bitlen (pushO k s) = k + 1 + bitlen s := by
  simp only [bitlen, nP_pushO, nO_pushO, nZ_pushO]; omega

theorem nP_pushP (d : ℕ) (s : Side) : nP (pushP d s) = d + 1 + nP s := by
  cases s <;> (simp [pushP, nP]; try omega)
theorem nO_pushP (d : ℕ) (s : Side) : nO (pushP d s) = nO s := by cases s <;> rfl
theorem nZ_pushP (d : ℕ) (s : Side) : nZ (pushP d s) = nZ s := by cases s <;> rfl
theorem bitlen_pushP (d : ℕ) (s : Side) : bitlen (pushP d s) = 2 * (d + 1) + bitlen s := by
  simp only [bitlen, nP_pushP, nO_pushP, nZ_pushP]; omega

theorem nP_pushZ_tZ (z k : ℕ) (r : Side) : nP (pushZ z (.tZ k r)) = nP r := rfl
theorem nO_pushZ_tZ (z k : ℕ) (r : Side) : nO (pushZ z (.tZ k r)) = nO r := rfl
theorem nZ_pushZ_tZ (z k : ℕ) (r : Side) : nZ (pushZ z (.tZ k r)) = k + z + 2 + nZ r := by
  simp [pushZ, nZ]

theorem nP_pushZ_tP (z k : ℕ) (r : Side) : nP (pushZ z (.tP k r)) = k + 1 + nP r := rfl
theorem nO_pushZ_tP (z k : ℕ) (r : Side) : nO (pushZ z (.tP k r)) = nO r := rfl
theorem nZ_pushZ_tP (z k : ℕ) (r : Side) : nZ (pushZ z (.tP k r)) = z + 1 + nZ r := rfl

theorem nP_pushZ_tO (z k : ℕ) (r : Side) : nP (pushZ z (.tO k r)) = 1 + nP r := by
  cases z <;> simp [pushZ, nP, nP_pushP, nP_peelO]

theorem nO_pushZ_tO (z k : ℕ) (r : Side) : nO (pushZ z (.tO k r)) = k + nO r := by
  cases z <;> simp [pushZ, nO, nO_pushP, nO_peelO]

theorem nZ_pushZ_tO (z k : ℕ) (r : Side) : nZ (pushZ z (.tO k r)) = z + nZ r := by
  cases z <;> simp [pushZ, nZ, nZ_pushP, nZ_peelO]

theorem bitlen_pushZ_ne_nil (z : ℕ) {s : Side} (hs : s ≠ .nil) :
    bitlen (pushZ z s) = z + 1 + bitlen s := by
  cases s with
  | nil => contradiction
  | tZ k r => simp only [bitlen, nP_pushZ_tZ, nO_pushZ_tZ, nZ_pushZ_tZ, nP, nO, nZ]; omega
  | tP k r => simp only [bitlen, nP_pushZ_tP, nO_pushZ_tP, nZ_pushZ_tP, nP, nO, nZ]; omega
  | tO k r => simp only [bitlen, nP_pushZ_tO, nO_pushZ_tO, nZ_pushZ_tO, nP, nO, nZ]; omega

theorem tag_pushZ_zero_tO (k : ℕ) (r : Side) : tag (pushZ 0 (.tO k r)) = .tP :=
  tag_pushP 0 (peelO k r)

theorem tag_pushZ_succ_tO (zm k : ℕ) (r : Side) : tag (pushZ (zm + 1) (.tO k r)) = .tZ := rfl

/-! ## 3. Primary Potential `Phi` & Secondary Moment Potential `Psi` -/

def bonusB (m : Mode) (tl tr : SideTag) : ℤ :=
  match m, tl, tr with
  | .mFwdA, .tN, .tO => 2
  | .mFwdA, .tO, .tO => 3
  | .mFwdB, .tO, .tO => 3
  | .mFwdB, _,   .tN => 1
  | .mFwdB, .tN, .tO => 1
  | .mRetC, .tN, _   => 2
  | .mRetD, .tN, .tO => 3
  | .mRetD, .tO, .tO => 3
  | .mRetF, .tN, _   => 2
  | .mRetF, .tO, _   => 3
  | _,      _,   _   => 0

theorem bonusB_le_three (m : Mode) (tl tr : SideTag) : bonusB m tl tr ≤ 3 := by
  cases m <;> cases tl <;> cases tr <;> decide

theorem bonusB_nonneg (m : Mode) (tl tr : SideTag) : 0 ≤ bonusB m tl tr := by
  cases m <;> cases tl <;> cases tr <;> decide

def Phi (s : BaseState) : ℤ :=
  (nP s.ls + nP s.rs : ℤ) - (nO s.ls + nO s.rs : ℤ) - (nZ s.ls + nZ s.rs : ℤ)
    + bonusB s.mode (tag s.ls) (tag s.rs)

theorem Phi_le_bitlen_add_three (s : BaseState) :
    Phi s ≤ (bitlen s.ls + bitlen s.rs : ℤ) + 3 := by
  have hb := bonusB_le_three s.mode (tag s.ls) (tag s.rs)
  unfold Phi bitlen
  omega

def pMomL : Side → ℕ
  | .nil => 0
  | .tP k rest => (k + 1) * bitlen rest + k * (k + 1) + pMomL rest
  | .tO _ rest => pMomL rest
  | .tZ _ rest => pMomL rest

def pMomR : Side → ℕ
  | .nil => 0
  | .tP k rest => k * (k + 1) + 2 * (k + 1) * nP rest + pMomR rest
  | .tO k rest => (k + 1) * nP rest + pMomR rest
  | .tZ k rest => (k + 1) * nP rest + pMomR rest

def mP (ls rs : Side) : ℕ := pMomL ls + bitlen ls * nP rs + pMomR rs

def bonusC (m : Mode) (tl tr : SideTag) : ℤ :=
  match m, tl, tr with
  | .mFwdA, .tO, .tO => 2
  | .mFwdB, .tO, .tO => 1
  | .mFwdB, .tP, .tO => 2
  | .mFwdB, .tZ, .tO => 2
  | .mRetC, _,   _   => 2
  | .mRetD, .tO, _   => 3
  | .mRetD, _,   _   => 4
  | .mRetF, .tO, .tZ => 4
  | .mRetF, _,   _   => 2
  | _,      _,   _   => 0

theorem bonusC_le_four (m : Mode) (tl tr : SideTag) : bonusC m tl tr ≤ 4 := by
  cases m <;> cases tl <;> cases tr <;> decide

def latentP (s : BaseState) : ℤ :=
  if bonusB s.mode (tag s.ls) (tag s.rs) == 3 then 1 else 0

def Psi (s : BaseState) : ℤ :=
  2 * ((mP s.ls s.rs : ℤ) + latentP s * ((bitlen s.ls : ℤ) - 1))
    - (nO s.ls : ℤ) + 2 * (nZ s.ls : ℤ) - (nZ s.rs : ℤ)
    + bonusC s.mode (tag s.ls) (tag s.rs)

/-! ### Exact `pMomL` / `pMomR` Algebraic Identities & Upper Bounds -/

theorem pMomL_peelZ (k : ℕ) (r : Side) : pMomL (peelZ k r) = pMomL r := by cases k <;> rfl
theorem pMomL_peelO (k : ℕ) (r : Side) : pMomL (peelO k r) = pMomL r := by cases k <;> rfl

theorem pMomL_tP_eq (k : ℕ) (r : Side) :
    pMomL (.tP k r) = pMomL (peelP k r) + bitlen (peelP k r) := by
  cases k with
  | zero => simp [pMomL, peelP, bitlen]; ring
  | succ km => simp [pMomL, peelP, bitlen_tP]; ring

theorem pMomR_tZ_eq (k : ℕ) (r : Side) :
    pMomR (.tZ k r) = pMomR (peelZ k r) + nP r := by
  cases k with
  | zero => simp [pMomR, peelZ]; ring
  | succ km => simp [pMomR, peelZ]; ring

theorem pMomR_tO_eq (k : ℕ) (r : Side) :
    pMomR (.tO k r) = pMomR (peelO k r) + nP r := by
  cases k with
  | zero => simp [pMomR, peelO]; ring
  | succ km => simp [pMomR, peelO]; ring

theorem pMomR_tP_eq (k : ℕ) (r : Side) :
    pMomR (.tP k r) = pMomR (peelP k r) + 2 * nP (peelP k r) := by
  cases k with
  | zero => simp [pMomR, peelP]; ring
  | succ km => simp [pMomR, peelP, nP]; ring

theorem pMomL_pushO (k : ℕ) (s : Side) : pMomL (pushO k s) = pMomL s := by
  cases s <;> rfl

theorem pMomR_pushO (k : ℕ) (s : Side) :
    pMomR (pushO k s) = (k + 1) * nP s + pMomR s := by
  cases s with
  | nil => simp [pushO, pMomR, nP]
  | tO k2 r => simp [pushO, pMomR, nP]; ring
  | tP k2 r => simp [pushO, pMomR, nP]
  | tZ k2 r => simp [pushO, pMomR, nP]

theorem pMomL_pushP (d : ℕ) (s : Side) :
    pMomL (pushP d s) = (d + 1) * bitlen s + d * (d + 1) + pMomL s := by
  cases s with
  | nil => simp [pushP, pMomL, bitlen_nil]
  | tP d2 r => simp [pushP, pMomL, bitlen_tP]; ring
  | tO k2 r => simp [pushP, pMomL]
  | tZ k2 r => simp [pushP, pMomL]

theorem pMomR_pushP (d : ℕ) (s : Side) :
    pMomR (pushP d s) = d * (d + 1) + 2 * (d + 1) * nP s + pMomR s := by
  cases s with
  | nil => simp [pushP, pMomR, nP]
  | tP d2 r => simp [pushP, pMomR, nP]; ring
  | tO k2 r => simp [pushP, pMomR, nP]
  | tZ k2 r => simp [pushP, pMomR, nP]

theorem pMomL_pushZ_tZ (z k : ℕ) (r : Side) : pMomL (pushZ z (.tZ k r)) = pMomL r := rfl
theorem pMomL_pushZ_tP (z k : ℕ) (r : Side) : pMomL (pushZ z (.tP k r)) = pMomL (.tP k r) := rfl

theorem pMomL_pushZ_tO (z k : ℕ) (r : Side) :
    pMomL (pushZ z (.tO k r)) = bitlen (peelO k r) + pMomL r := by
  cases z with
  | zero => simp [pushZ, pMomL_pushP, pMomL_peelO]
  | succ zm => simp [pushZ, pMomL, pMomL_pushP, pMomL_peelO]

theorem pMomR_pushZ_tZ (z k : ℕ) (r : Side) :
    pMomR (pushZ z (.tZ k r)) = (z + 1) * nP r + pMomR (.tZ k r) := by
  simp [pushZ, pMomR]; ring

theorem pMomR_pushZ_tP (z k : ℕ) (r : Side) :
    pMomR (pushZ z (.tP k r)) = (z + 1) * nP (.tP k r) + pMomR (.tP k r) := rfl

theorem pMomR_pushZ_tO (z k : ℕ) (r : Side) :
    pMomR (pushZ z (.tO k r)) = z * (1 + nP r) + 2 * nP r + pMomR (peelO k r) := by
  cases z with
  | zero => simp [pushZ, pMomR_pushP, nP_peelO]
  | succ zm => simp [pushZ, pMomR, pMomR_pushP, nP_pushP, nP_peelO]; ring

theorem pMomL_le (s : Side) : pMomL s ≤ bitlen s * nP s := by
  induction s with
  | nil => simp [pMomL]
  | tO k r ih =>
    simp only [pMomL, bitlen_tO, nP]
    nlinarith
  | tZ k r ih =>
    simp only [pMomL, bitlen_tZ, nP]
    nlinarith
  | tP k r ih =>
    simp only [pMomL, bitlen_tP, nP]
    nlinarith

theorem pMomR_le (s : Side) : pMomR s ≤ bitlen s * nP s := by
  induction s with
  | nil => simp [pMomR]
  | tO k r ih =>
    simp only [pMomR, bitlen_tO, nP]
    nlinarith
  | tZ k r ih =>
    simp only [pMomR, bitlen_tZ, nP]
    nlinarith
  | tP k r ih =>
    simp only [pMomR, bitlen_tP, nP]
    nlinarith

theorem mP_le_sq (ls rs : Side) :
    mP ls rs ≤ (bitlen ls + bitlen rs) * (bitlen ls + bitlen rs) := by
  have h1 := pMomL_le ls
  have h2 := pMomR_le rs
  have hp1 : nP ls ≤ bitlen ls := by unfold bitlen; omega
  have hp2 : nP rs ≤ bitlen rs := by unfold bitlen; omega
  unfold mP
  nlinarith

theorem Psi_le_upper (s : BaseState) :
    let L : ℤ := (bitlen s.ls + bitlen s.rs : ℤ)
    Psi s ≤ 2 * L * L + 4 * L + 4 := by
  dsimp only
  have hm : (mP s.ls s.rs : ℤ) ≤
      ((bitlen s.ls + bitlen s.rs : ℤ) * (bitlen s.ls + bitlen s.rs : ℤ)) := by
    exact_mod_cast mP_le_sq s.ls s.rs
  have hC := bonusC_le_four s.mode (tag s.ls) (tag s.rs)
  have hlat : latentP s ≤ 1 := by
    unfold latentP
    split <;> omega
  have hlat0 : 0 ≤ latentP s := by
    unfold latentP
    split <;> omega
  have hzl : nZ s.ls ≤ bitlen s.ls := by unfold bitlen; omega
  have hbl0 : (0 : ℤ) ≤ (bitlen s.ls : ℤ) := by omega
  have hterm : latentP s * ((bitlen s.ls : ℤ) - 1) ≤ (bitlen s.ls : ℤ) := by
    nlinarith
  unfold Psi
  nlinarith

/-! ## 4. Theorem 1: 28-Arm Preservation of `NoTrailingZ`, `RetDInv`, and `Phi` Monotonicity -/

theorem stepBase_invariants {s s' : BaseState} {c : ℕ}
    (hstep : stepBase s = some (s', c))
    (hntzL : NoTrailingZ s.ls) (hntzR : NoTrailingZ s.rs) (hret : RetDInv s) :
    NoTrailingZ s'.ls ∧ NoTrailingZ s'.rs ∧ RetDInv s' := by
  rcases s with ⟨m, ls, rs⟩
  dsimp only [RetDInv] at hret
  match m, ls, rs with
  | .mFwdA, l, .nil =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_pushO 0 hntzL, trivial, fun h => by cases h⟩
  | .mFwdA, l, .tZ k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_pushO 0 hntzL, noTrailingZ_peelZ hntzR, fun h => by cases h⟩
  | .mFwdA, l, .tO k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨hntzL, noTrailingZ_pushZ 0 (noTrailingZ_peelO hntzR), fun h => by cases h⟩
  | .mFwdA, l, .tP k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    refine ⟨noTrailingZ_pushP k hntzL, hntzR, ?_⟩
    dsimp only [RetDInv]; split <;> intro h <;> cases h
  | .mFwdB, l, .nil =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_pushO 0 hntzL, trivial, fun _ => trivial⟩
  | .mFwdB, l, .tP k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    refine ⟨noTrailingZ_pushP k hntzL, hntzR, ?_⟩
    dsimp only [RetDInv]; split <;> intro h <;> cases h
  | .mFwdB, l, .tO k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_pushZ k hntzL, hntzR, fun h => by cases h⟩
  | .mFwdB, l, .tZ (km + 1) r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hr1 : NoTrailingZ (.tZ km r1) := by
      cases r1 with
      | nil => exact False.elim hntzR
      | tZ _ _ => exact hntzR
      | tO _ _ => exact hntzR
      | tP _ _ => exact hntzR
    exact ⟨noTrailingZ_pushO 0 hntzL, noTrailingZ_pushO 0 (noTrailingZ_peelZ hr1),
      fun _ => startsWithO_pushO 0 _⟩
  | .mFwdB, l, .tZ 0 .nil => exact False.elim hntzR
  | .mFwdB, l, .tZ 0 (.tZ k2 r2) =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_pushO 0 hntzL, noTrailingZ_pushO 0 (noTrailingZ_peelZ hntzR),
      fun _ => startsWithO_pushO 0 _⟩
  | .mFwdB, l, .tZ 0 (.tP k2 r2) =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_pushO 0 hntzL, noTrailingZ_pushO 1 (noTrailingZ_peelP hntzR),
      fun _ => startsWithO_pushO 1 _⟩
  | .mFwdB, l, .tZ 0 (.tO k2 r2) =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_pushP 0 hntzL, noTrailingZ_peelO hntzR, fun h => by cases h⟩
  | .mRetC, .nil, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨trivial, noTrailingZ_pushO 0 hntzR, fun _ => startsWithO_pushO 0 _⟩
  | .mRetC, .tZ k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_peelZ hntzL, noTrailingZ_pushO 0 hntzR, fun _ => startsWithO_pushO 0 _⟩
  | .mRetC, .tO k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_pushZ 0 (noTrailingZ_peelO hntzL), hntzR, fun h => by cases h⟩
  | .mRetC, .tP k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨hntzL, noTrailingZ_pushP k hntzR, fun h => by cases h⟩
  | .mRetF, .nil, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨trivial, noTrailingZ_pushO 0 hntzR, fun _ => startsWithO_pushO 0 _⟩
  | .mRetF, .tZ k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_peelZ hntzL, noTrailingZ_pushO 0 hntzR, fun _ => startsWithO_pushO 0 _⟩
  | .mRetF, .tP k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨hntzL, noTrailingZ_pushP k hntzR, fun h => by cases h⟩
  | .mRetF, .tO _ _, _ => simp [stepBase] at hstep
  | .mRetD, .nil, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨trivial, noTrailingZ_pushZ 0 hntzR, fun h => by cases h⟩
  | .mRetD, .tO k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_peelO hntzL, noTrailingZ_pushZ 0 hntzR, fun h => by cases h⟩
  | .mRetD, .tP k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_peelP hntzL, noTrailingZ_pushO 0 (noTrailingZ_pushZ 0 hntzR), fun h => by cases h⟩
  | .mRetD, .tZ (km + 2) l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hl1 : NoTrailingZ (.tZ km l1) := by
      cases l1 with
      | nil => exact False.elim hntzL
      | tZ _ _ => exact hntzL
      | tO _ _ => exact hntzL
      | tP _ _ => exact hntzL
    exact ⟨noTrailingZ_pushP 0 (noTrailingZ_peelZ hl1), noTrailingZ_pushZ 0 hntzR, fun h => by cases h⟩
  | .mRetD, .tZ 1 .nil, _ => exact False.elim hntzL
  | .mRetD, .tZ 1 (.tZ k2 l2), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_pushP 0 (noTrailingZ_peelZ hntzL), noTrailingZ_pushZ 0 hntzR, fun h => by cases h⟩
  | .mRetD, .tZ 1 (.tP k2 l2), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_pushP 0 (noTrailingZ_pushO 0 (noTrailingZ_peelP hntzL)),
      noTrailingZ_pushZ 0 hntzR, fun h => by cases h⟩
  | .mRetD, .tZ 1 (.tO k2 l2), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_pushZ 0 (noTrailingZ_peelO hntzL),
      noTrailingZ_pushO 0 (noTrailingZ_pushZ 0 hntzR), fun h => by cases h⟩
  | .mRetD, .tZ 0 .nil, _ => exact False.elim hntzL
  | .mRetD, .tZ 0 (.tO k2 l2), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_peelO hntzL, noTrailingZ_pushO 0 (noTrailingZ_pushZ 0 hntzR), fun h => by cases h⟩
  | .mRetD, .tZ 0 (.tP k2 l2), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_pushZ 0 (noTrailingZ_peelP hntzL),
      noTrailingZ_pushO 0 (noTrailingZ_pushZ 0 hntzR), fun h => by cases h⟩
  | .mRetD, .tZ 0 (.tZ (k2m + 1) l2), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hl2 : NoTrailingZ (.tZ k2m l2) := by
      cases l2 with
      | nil => exact False.elim hntzL
      | tZ _ _ => exact hntzL
      | tO _ _ => exact hntzL
      | tP _ _ => exact hntzL
    exact ⟨noTrailingZ_pushP 0 (noTrailingZ_peelZ hl2), noTrailingZ_pushZ 0 hntzR, fun h => by cases h⟩
  | .mRetD, .tZ 0 (.tZ 0 .nil), _ => exact False.elim hntzL
  | .mRetD, .tZ 0 (.tZ 0 (.tZ k3 l3)), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_pushP 0 (noTrailingZ_peelZ hntzL), noTrailingZ_pushZ 0 hntzR, fun h => by cases h⟩
  | .mRetD, .tZ 0 (.tZ 0 (.tP k3 l3)), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_pushP 0 (noTrailingZ_pushO 0 (noTrailingZ_peelP hntzL)),
      noTrailingZ_pushZ 0 hntzR, fun h => by cases h⟩
  | .mRetD, .tZ 0 (.tZ 0 (.tO k3 l3)), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    exact ⟨noTrailingZ_pushZ 0 (noTrailingZ_peelO hntzL),
      noTrailingZ_pushO 0 (noTrailingZ_pushZ 0 hntzR), fun h => by cases h⟩

/-! ## 5. Exact 28-Arm `Phi` Monotonicity & Interior `bitlen` Conservation -/

def dSide (s : Side) : ℤ := (nP s : ℤ) - (nO s : ℤ) - (nZ s : ℤ)

theorem Phi_eq (s : BaseState) :
    Phi s = dSide s.ls + dSide s.rs + bonusB s.mode (tag s.ls) (tag s.rs) := by
  unfold Phi dSide; omega

theorem dSide_nil : dSide .nil = 0 := rfl
theorem dSide_tP (k : ℕ) (r : Side) : dSide (.tP k r) = (k : ℤ) + 1 + dSide r := by
  simp only [dSide, nP, nO, nZ]; omega
theorem dSide_tO (k : ℕ) (r : Side) : dSide (.tO k r) = -((k : ℤ) + 1) + dSide r := by
  simp only [dSide, nP, nO, nZ]; omega
theorem dSide_tZ (k : ℕ) (r : Side) : dSide (.tZ k r) = -((k : ℤ) + 1) + dSide r := by
  simp only [dSide, nP, nO, nZ]; omega

theorem dSide_peelP (k : ℕ) (r : Side) : dSide (peelP k r) = (k : ℤ) + dSide r := by
  simp only [dSide, nP_peelP, nO_peelP, nZ_peelP]; omega
theorem dSide_peelO (k : ℕ) (r : Side) : dSide (peelO k r) = -(k : ℤ) + dSide r := by
  simp only [dSide, nP_peelO, nO_peelO, nZ_peelO]; omega
theorem dSide_peelZ (k : ℕ) (r : Side) : dSide (peelZ k r) = -(k : ℤ) + dSide r := by
  simp only [dSide, nP_peelZ, nO_peelZ, nZ_peelZ]; omega

theorem dSide_pushP (d : ℕ) (s : Side) : dSide (pushP d s) = (d : ℤ) + 1 + dSide s := by
  simp only [dSide, nP_pushP, nO_pushP, nZ_pushP]; omega
theorem dSide_pushO (k : ℕ) (s : Side) : dSide (pushO k s) = -((k : ℤ) + 1) + dSide s := by
  simp only [dSide, nP_pushO, nO_pushO, nZ_pushO]; omega

theorem dSide_pushZ_tZ (z k : ℕ) (r : Side) :
    dSide (pushZ z (.tZ k r)) = -((z : ℤ) + 1) + dSide (.tZ k r) := by
  simp only [dSide, nP_pushZ_tZ, nO_pushZ_tZ, nZ_pushZ_tZ, nP, nO, nZ]; omega

theorem dSide_pushZ_tP (z k : ℕ) (r : Side) :
    dSide (pushZ z (.tP k r)) = -((z : ℤ) + 1) + dSide (.tP k r) := by
  simp only [dSide, nP_pushZ_tP, nO_pushZ_tP, nZ_pushZ_tP, nP, nO, nZ]; omega

theorem dSide_pushZ_tO (z k : ℕ) (r : Side) :
    dSide (pushZ z (.tO k r)) = (2 - (z : ℤ)) + dSide (.tO k r) := by
  simp only [dSide, nP_pushZ_tO, nO_pushZ_tO, nZ_pushZ_tO, nP, nO, nZ]; omega

theorem dSide_pushZ_zero_ge (s : Side) : dSide (pushZ 0 s) ≥ dSide s - 1 := by
  cases s with
  | nil => simp [pushZ, dSide_nil]
  | tZ k r => rw [dSide_pushZ_tZ]; omega
  | tP k r => rw [dSide_pushZ_tP]; omega
  | tO k r => rw [dSide_pushZ_tO]; omega

theorem dSide_pushZ_zero_peelO_ge (k : ℕ) (r : Side) :
    dSide (pushZ 0 (peelO k r)) ≥ dSide (.tO k r) := by
  have h1 := dSide_pushZ_zero_ge (peelO k r)
  rw [dSide_peelO, dSide_tO] at *
  omega

theorem tag_nil : tag .nil = .tN := rfl
theorem tag_tP (k : ℕ) (r : Side) : tag (.tP k r) = .tP := rfl
theorem tag_tO (k : ℕ) (r : Side) : tag (.tO k r) = .tO := rfl
theorem tag_tZ (k : ℕ) (r : Side) : tag (.tZ k r) = .tZ := rfl

theorem bonusB_mFwdA_tO_eq_mRetF (tl tr : SideTag) :
    bonusB .mFwdA tl .tO = bonusB .mRetF tl tr := by
  cases tl <;> cases tr <;> rfl

theorem bonusB_mFwdA_tN (tl : SideTag) : bonusB .mFwdA tl .tN = 0 := by cases tl <;> rfl
theorem bonusB_mFwdA_tZ (tl : SideTag) : bonusB .mFwdA tl .tZ = 0 := by cases tl <;> rfl
theorem bonusB_mFwdA_tP (tl : SideTag) : bonusB .mFwdA tl .tP = 0 := by cases tl <;> rfl
theorem bonusB_mFwdB_tN (tl : SideTag) : bonusB .mFwdB tl .tN = 1 := by cases tl <;> rfl
theorem bonusB_mFwdB_tP (tl : SideTag) : bonusB .mFwdB tl .tP = 0 := by cases tl <;> rfl
theorem bonusB_mFwdB_tZ (tl : SideTag) : bonusB .mFwdB tl .tZ = 0 := by cases tl <;> rfl
theorem bonusB_mRetC_tN (tr : SideTag) : bonusB .mRetC .tN tr = 2 := by cases tr <;> rfl
theorem bonusB_mRetC_tZ (tr : SideTag) : bonusB .mRetC .tZ tr = 0 := by cases tr <;> rfl
theorem bonusB_mRetC_tP (tr : SideTag) : bonusB .mRetC .tP tr = 0 := by cases tr <;> rfl
theorem bonusB_mRetC_tO (tr : SideTag) : bonusB .mRetC .tO tr = 0 := by cases tr <;> rfl
theorem bonusB_mRetF_tN (tr : SideTag) : bonusB .mRetF .tN tr = 2 := by cases tr <;> rfl
theorem bonusB_mRetF_tZ (tr : SideTag) : bonusB .mRetF .tZ tr = 0 := by cases tr <;> rfl
theorem bonusB_mRetF_tP (tr : SideTag) : bonusB .mRetF .tP tr = 0 := by cases tr <;> rfl

theorem stepBase_Phi_mono {s s' : BaseState} {c : ℕ}
    (hstep : stepBase s = some (s', c))
    (hntzL : NoTrailingZ s.ls) (hntzR : NoTrailingZ s.rs) (hret : RetDInv s) :
    Phi s' ≥ Phi s := by
  rcases s with ⟨m, ls, rs⟩
  dsimp only [RetDInv] at hret
  match m, ls, rs with
  | .mFwdA, l, .nil =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [Phi_eq, dSide_pushO, dSide_nil, tag_pushO, tag_nil, bonusB_mFwdA_tN, bonusB_mFwdB_tN]
    omega
  | .mFwdA, l, .tZ k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hb := bonusB_nonneg .mFwdB (tag (pushO 0 l)) (tag (peelZ k r1))
    simp only [Phi_eq, dSide_pushO, dSide_peelZ, dSide_tZ, tag_tZ, bonusB_mFwdA_tZ]
    omega
  | .mFwdA, l, .tO k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hd := dSide_pushZ_zero_peelO_ge k r1
    have hb := bonusB_mFwdA_tO_eq_mRetF (tag l) (tag (pushZ 0 (peelO k r1)))
    simp only [Phi_eq, tag_tO]
    omega
  | .mFwdA, l, .tP k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hb := bonusB_nonneg (if k % 2 == 0 then .mFwdB else .mFwdA) (tag (pushP k l)) (tag r1)
    simp only [Phi_eq, dSide_pushP, dSide_tP, tag_tP, bonusB_mFwdA_tP]
    omega
  | .mFwdB, l, .nil =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [Phi_eq, dSide_pushO, dSide_tO, dSide_nil, tag_pushO, tag_nil, tag_tO,
      bonusB_mFwdB_tN]
    change _ + 3 ≥ _
    omega
  | .mFwdB, l, .tP k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hb := bonusB_nonneg (if k % 2 == 0 then .mFwdA else .mFwdB) (tag (pushP k l)) (tag r1)
    simp only [Phi_eq, dSide_pushP, dSide_tP, tag_tP, bonusB_mFwdB_tP]
    omega
  | .mFwdB, l, .tO k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hb := bonusB_nonneg .mFwdB (tag (pushZ k l)) (tag r1)
    cases l with
    | nil =>
      simp only [Phi_eq, dSide_nil, dSide_tO, tag_nil, tag_tO]
      have h0 : dSide (pushZ k .nil) = 0 := rfl
      have hb0 : bonusB .mFwdB .tN .tO = 1 := rfl
      omega
    | tP kp lp =>
      simp only [Phi_eq, dSide_pushZ_tP, dSide_tO, tag_tP, tag_tO]
      have hb0 : bonusB .mFwdB .tP .tO = 0 := rfl
      omega
    | tZ kz lz =>
      simp only [Phi_eq, dSide_pushZ_tZ, dSide_tO, tag_tZ, tag_tO]
      have hb0 : bonusB .mFwdB .tZ .tO = 0 := rfl
      omega
    | tO ko lo =>
      simp only [Phi_eq, dSide_pushZ_tO, dSide_tO, tag_tO]
      have hb0 : bonusB .mFwdB .tO .tO = 3 := rfl
      omega
  | .mFwdB, l, .tZ (km + 1) r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [Phi_eq, dSide_pushO, dSide_peelZ, dSide_tZ, tag_pushO, tag_tZ, bonusB_mFwdB_tZ]
    have hb1 : bonusB .mRetD .tO .tO = 3 := rfl
    omega
  | .mFwdB, l, .tZ 0 .nil => exact False.elim hntzR
  | .mFwdB, l, .tZ 0 (.tZ k2 r2) =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [Phi_eq, dSide_pushO, dSide_peelZ, dSide_tZ, tag_pushO, tag_tZ, bonusB_mFwdB_tZ]
    have hb1 : bonusB .mRetD .tO .tO = 3 := rfl
    omega
  | .mFwdB, l, .tZ 0 (.tP k2 r2) =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [Phi_eq, dSide_pushO, dSide_peelP, dSide_tZ, dSide_tP, tag_pushO, tag_tZ,
      bonusB_mFwdB_tZ]
    have hb1 : bonusB .mRetD .tO .tO = 3 := rfl
    omega
  | .mFwdB, l, .tZ 0 (.tO k2 r2) =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hb := bonusB_nonneg .mFwdA (tag (pushP 0 l)) (tag (peelO k2 r2))
    simp only [Phi_eq, dSide_pushP, dSide_peelO, dSide_tZ, dSide_tO, tag_tZ, bonusB_mFwdB_tZ]
    omega
  | .mRetC, .nil, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [Phi_eq, dSide_nil, dSide_pushO, tag_pushO, tag_nil, bonusB_mRetC_tN]
    have hb1 : bonusB .mRetD .tN .tO = 3 := rfl
    omega
  | .mRetC, .tZ k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hb := bonusB_nonneg .mRetD (tag (peelZ k l1)) (tag (pushO 0 r))
    simp only [Phi_eq, dSide_peelZ, dSide_pushO, dSide_tZ, tag_tZ, bonusB_mRetC_tZ]
    omega
  | .mRetC, .tO k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hd := dSide_pushZ_zero_peelO_ge k l1
    have hb := bonusB_nonneg .mFwdA (tag (pushZ 0 (peelO k l1))) (tag r)
    simp only [Phi_eq, tag_tO, bonusB_mRetC_tO]
    omega
  | .mRetC, .tP k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hb := bonusB_nonneg .mRetC (tag l1) (tag (pushP k r))
    simp only [Phi_eq, dSide_pushP, dSide_tP, tag_tP, bonusB_mRetC_tP]
    omega
  | .mRetF, .nil, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [Phi_eq, dSide_nil, dSide_pushO, tag_pushO, tag_nil, bonusB_mRetF_tN]
    have hb1 : bonusB .mRetD .tN .tO = 3 := rfl
    omega
  | .mRetF, .tZ k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hb := bonusB_nonneg .mRetD (tag (peelZ k l1)) (tag (pushO 0 r))
    simp only [Phi_eq, dSide_peelZ, dSide_pushO, dSide_tZ, tag_tZ, bonusB_mRetF_tZ]
    omega
  | .mRetF, .tP k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hb := bonusB_nonneg .mRetC (tag l1) (tag (pushP k r))
    simp only [Phi_eq, dSide_pushP, dSide_tP, tag_tP, bonusB_mRetF_tP]
    omega
  | .mRetF, .tO _ _, _ => simp [stepBase] at hstep
  | .mRetD, ls, rs =>
    have hO : startsWithO rs := hret rfl
    cases rs with
    | nil => exact False.elim hO
    | tP _ _ => exact False.elim hO
    | tZ _ _ => exact False.elim hO
    | tO kr rr =>
      match ls with
      | .nil =>
        simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
        have hb := bonusB_nonneg .mFwdA (tag (.tP 0 .nil)) (tag (pushZ 0 (.tO kr rr)))
        simp only [Phi_eq, dSide_tP, dSide_nil, dSide_pushZ_tO, tag_nil, tag_tO]
        have hb0 : bonusB .mRetD .tN .tO = 3 := rfl
        omega
      | .tO k l1 =>
        simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
        have hb := bonusB_nonneg .mRetC (tag (peelO k l1)) (tag (pushZ 0 (.tO kr rr)))
        simp only [Phi_eq, dSide_peelO, dSide_tO, dSide_pushZ_tO, tag_tO]
        have hb0 : bonusB .mRetD .tO .tO = 3 := rfl
        omega
      | .tP k l1 =>
        simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
        have hb := bonusB_nonneg .mRetF (tag (peelP k l1)) (tag (pushO 0 (pushZ 0 (.tO kr rr))))
        simp only [Phi_eq, dSide_peelP, dSide_tP, dSide_pushO, dSide_pushZ_tO, tag_tP, tag_tO]
        have hb0 : bonusB .mRetD .tP .tO = 0 := rfl
        omega
      | .tZ (km + 2) l1 =>
        simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
        have hb := bonusB_nonneg .mFwdA (tag (pushP 0 (peelZ km l1))) (tag (pushZ 0 (.tO kr rr)))
        simp only [Phi_eq, dSide_pushP, dSide_peelZ, dSide_tZ, dSide_pushZ_tO, tag_tZ, tag_tO]
        have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
        omega
      | .tZ 1 .nil => exact False.elim hntzL
      | .tZ 1 (.tZ k2 l2) =>
        simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
        have hb := bonusB_nonneg .mFwdA (tag (pushP 0 (peelZ k2 l2))) (tag (pushZ 0 (.tO kr rr)))
        simp only [Phi_eq, dSide_pushP, dSide_peelZ, dSide_tZ, dSide_pushZ_tO, tag_tZ, tag_tO]
        have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
        omega
      | .tZ 1 (.tP k2 l2) =>
        simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
        have hb := bonusB_nonneg .mFwdA (tag (pushP 0 (pushO 0 (peelP k2 l2))))
          (tag (pushZ 0 (.tO kr rr)))
        simp only [Phi_eq, dSide_pushP, dSide_pushO, dSide_peelP, dSide_tZ, dSide_tP,
          dSide_pushZ_tO, tag_tZ, tag_tO]
        have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
        omega
      | .tZ 1 (.tO k2 l2) =>
        simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
        have hd := dSide_pushZ_zero_peelO_ge k2 l2
        have hb := bonusB_nonneg .mFwdB (tag (pushZ 0 (peelO k2 l2)))
          (tag (pushO 0 (pushZ 0 (.tO kr rr))))
        simp only [Phi_eq, dSide_tZ, dSide_pushO, dSide_pushZ_tO, tag_tZ, tag_tO]
        have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
        omega
      | .tZ 0 .nil => exact False.elim hntzL
      | .tZ 0 (.tO k2 l2) =>
        simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
        have hb := bonusB_nonneg .mRetF (tag (peelO k2 l2))
          (tag (pushO 0 (pushZ 0 (.tO kr rr))))
        simp only [Phi_eq, dSide_peelO, dSide_tZ, dSide_tO, dSide_pushO, dSide_pushZ_tO,
          tag_tZ, tag_tO]
        have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
        omega
      | .tZ 0 (.tP k2 l2) =>
        simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
        have hd := dSide_pushZ_zero_ge (peelP k2 l2)
        have hb := bonusB_nonneg .mFwdB (tag (pushZ 0 (peelP k2 l2)))
          (tag (pushO 0 (pushZ 0 (.tO kr rr))))
        simp only [Phi_eq, dSide_peelP, dSide_tZ, dSide_tP, dSide_pushO, dSide_pushZ_tO,
          tag_tZ, tag_tO] at hd ⊢
        have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
        omega
      | .tZ 0 (.tZ (k2m + 1) l2) =>
        simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
        have hb := bonusB_nonneg .mFwdA (tag (pushP 0 (peelZ k2m l2))) (tag (pushZ 0 (.tO kr rr)))
        simp only [Phi_eq, dSide_pushP, dSide_peelZ, dSide_tZ, dSide_pushZ_tO, tag_tZ, tag_tO]
        have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
        omega
      | .tZ 0 (.tZ 0 .nil) => exact False.elim hntzL
      | .tZ 0 (.tZ 0 (.tZ k3 l3)) =>
        simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
        have hb := bonusB_nonneg .mFwdA (tag (pushP 0 (peelZ k3 l3))) (tag (pushZ 0 (.tO kr rr)))
        simp only [Phi_eq, dSide_pushP, dSide_peelZ, dSide_tZ, dSide_pushZ_tO, tag_tZ, tag_tO]
        have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
        omega
      | .tZ 0 (.tZ 0 (.tP k3 l3)) =>
        simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
        have hb := bonusB_nonneg .mFwdA (tag (pushP 0 (pushO 0 (peelP k3 l3))))
          (tag (pushZ 0 (.tO kr rr)))
        simp only [Phi_eq, dSide_pushP, dSide_pushO, dSide_peelP, dSide_tZ, dSide_tP,
          dSide_pushZ_tO, tag_tZ, tag_tO]
        have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
        omega
      | .tZ 0 (.tZ 0 (.tO k3 l3)) =>
        simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
        have hd := dSide_pushZ_zero_peelO_ge k3 l3
        have hb := bonusB_nonneg .mFwdB (tag (pushZ 0 (peelO k3 l3)))
          (tag (pushO 0 (pushZ 0 (.tO kr rr))))
        simp only [Phi_eq, dSide_tZ, dSide_pushO, dSide_pushZ_tO, tag_tZ, tag_tO]
        have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
        omega

theorem stepBase_bitlen_interior_eq {s s' : BaseState} {c : ℕ}
    (hstep : stepBase s = some (s', c))
    (hntzL : NoTrailingZ s.ls) (hntzR : NoTrailingZ s.rs) (hret : RetDInv s)
    (hl : s.ls ≠ .nil) (hr : s.rs ≠ .nil) (hl' : s'.ls ≠ .nil) (hr' : s'.rs ≠ .nil) :
    bitlen s'.ls + bitlen s'.rs = bitlen s.ls + bitlen s.rs := by
  rcases s with ⟨m, ls, rs⟩
  dsimp only [RetDInv] at hret
  match m, ls, rs with
  | .mFwdA, _, .nil => contradiction
  | .mFwdA, l, .tZ k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_pushO, bitlen_peelZ, bitlen_tZ]; omega
  | .mFwdA, l, .tO k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hpeel : peelO k r1 ≠ .nil := by
      intro h; rw [h] at hr'; simp [pushZ] at hr'
    simp only [bitlen_pushZ_ne_nil 0 hpeel, bitlen_peelO, bitlen_tO]; omega
  | .mFwdA, l, .tP k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_pushP, bitlen_tP]; omega
  | .mFwdB, _, .nil => contradiction
  | .mFwdB, l, .tP k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_pushP, bitlen_tP]; omega
  | .mFwdB, l, .tO k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_pushZ_ne_nil k hl, bitlen_tO]; omega
  | .mFwdB, l, .tZ (km + 1) r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_pushO, bitlen_peelZ, bitlen_tZ]; omega
  | .mFwdB, l, .tZ 0 .nil => exact False.elim hntzR
  | .mFwdB, l, .tZ 0 (.tZ k2 r2) =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_pushO, bitlen_peelZ, bitlen_tZ]; omega
  | .mFwdB, l, .tZ 0 (.tP k2 r2) =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_pushO, bitlen_peelP, bitlen_tZ, bitlen_tP]; omega
  | .mFwdB, l, .tZ 0 (.tO k2 r2) =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_pushP, bitlen_peelO, bitlen_tZ, bitlen_tO]; omega
  | .mRetC, .nil, _ => contradiction
  | .mRetC, .tZ k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_peelZ, bitlen_pushO, bitlen_tZ]; omega
  | .mRetC, .tO k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hpeel : peelO k l1 ≠ .nil := by
      intro h; rw [h] at hl'; simp [pushZ] at hl'
    simp only [bitlen_pushZ_ne_nil 0 hpeel, bitlen_peelO, bitlen_tO]; omega
  | .mRetC, .tP k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_pushP, bitlen_tP]; omega
  | .mRetF, .nil, _ => contradiction
  | .mRetF, .tZ k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_peelZ, bitlen_pushO, bitlen_tZ]; omega
  | .mRetF, .tP k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_pushP, bitlen_tP]; omega
  | .mRetF, .tO _ _, _ => simp [stepBase] at hstep
  | .mRetD, .nil, _ => contradiction
  | .mRetD, .tO k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_peelO, bitlen_pushZ_ne_nil 0 hr, bitlen_tO]; omega
  | .mRetD, .tP k l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_peelP, bitlen_pushO, bitlen_pushZ_ne_nil 0 hr, bitlen_tP]; omega
  | .mRetD, .tZ (km + 2) l1, r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_pushP, bitlen_peelZ, bitlen_pushZ_ne_nil 0 hr, bitlen_tZ]; omega
  | .mRetD, .tZ 1 .nil, _ => exact False.elim hntzL
  | .mRetD, .tZ 1 (.tZ k2 l2), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_pushP, bitlen_peelZ, bitlen_pushZ_ne_nil 0 hr, bitlen_tZ]; omega
  | .mRetD, .tZ 1 (.tP k2 l2), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_pushP, bitlen_pushO, bitlen_peelP, bitlen_pushZ_ne_nil 0 hr,
      bitlen_tZ, bitlen_tP]; omega
  | .mRetD, .tZ 1 (.tO k2 l2), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hpeel : peelO k2 l2 ≠ .nil := by
      intro h; rw [h] at hl'; simp [pushZ] at hl'
    simp only [bitlen_pushZ_ne_nil 0 hpeel, bitlen_peelO, bitlen_pushO,
      bitlen_pushZ_ne_nil 0 hr, bitlen_tZ, bitlen_tO]; omega
  | .mRetD, .tZ 0 .nil, _ => exact False.elim hntzL
  | .mRetD, .tZ 0 (.tO k2 l2), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_peelO, bitlen_pushO, bitlen_pushZ_ne_nil 0 hr, bitlen_tZ, bitlen_tO]; omega
  | .mRetD, .tZ 0 (.tP k2 l2), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hpeel : peelP k2 l2 ≠ .nil := by
      intro h; rw [h] at hl'; simp [pushZ] at hl'
    simp only [bitlen_pushZ_ne_nil 0 hpeel, bitlen_peelP, bitlen_pushO,
      bitlen_pushZ_ne_nil 0 hr, bitlen_tZ, bitlen_tP]; omega
  | .mRetD, .tZ 0 (.tZ (k2m + 1) l2), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_pushP, bitlen_peelZ, bitlen_pushZ_ne_nil 0 hr, bitlen_tZ]; omega
  | .mRetD, .tZ 0 (.tZ 0 .nil), _ => exact False.elim hntzL
  | .mRetD, .tZ 0 (.tZ 0 (.tZ k3 l3)), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_pushP, bitlen_peelZ, bitlen_pushZ_ne_nil 0 hr, bitlen_tZ]; omega
  | .mRetD, .tZ 0 (.tZ 0 (.tP k3 l3)), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [bitlen_pushP, bitlen_pushO, bitlen_peelP, bitlen_pushZ_ne_nil 0 hr,
      bitlen_tZ, bitlen_tP]; omega
  | .mRetD, .tZ 0 (.tZ 0 (.tO k3 l3)), r =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hpeel : peelO k3 l3 ≠ .nil := by
      intro h; rw [h] at hl'; simp [pushZ] at hl'
    simp only [bitlen_pushZ_ne_nil 0 hpeel, bitlen_peelO, bitlen_pushO,
      bitlen_pushZ_ne_nil 0 hr, bitlen_tZ, bitlen_tO]; omega

/-! ## 6. Exact `mP` Identities & `Psi` Interior Monotonicity / Strict Reversal -/

private theorem bitlen_pushZ_tP (z k : ℕ) (r : Side) :
    bitlen (pushZ z (.tP k r)) = z + 1 + bitlen (.tP k r) :=
  bitlen_pushZ_ne_nil z (by simp)

private theorem bitlen_pushZ_tZ (z k : ℕ) (r : Side) :
    bitlen (pushZ z (.tZ k r)) = z + 1 + bitlen (.tZ k r) :=
  bitlen_pushZ_ne_nil z (by simp)

private theorem bitlen_pushZ_tO (z k : ℕ) (r : Side) :
    bitlen (pushZ z (.tO k r)) = z + 1 + bitlen (.tO k r) :=
  bitlen_pushZ_ne_nil z (by simp)

private theorem mP_move_Z_R_to_O_L (l : Side) (k : ℕ) (r1 : Side) :
    mP (pushO 0 l) (peelZ k r1) = mP l (.tZ k r1) := by
  simp only [mP, pMomL_pushO, bitlen_pushO, nP_peelZ, nP, pMomR_tZ_eq]; ring

private theorem mP_move_P_R_to_L (l : Side) (k : ℕ) (r1 : Side) :
    mP (pushP k l) r1 = mP l (.tP k r1) := by
  simp only [mP, pMomL_pushP, bitlen_pushP, nP, pMomR]; ring

private theorem mP_move_O_R_to_Z_L_tP (kp : ℕ) (lp : Side) (k : ℕ) (r1 : Side) :
    mP (pushZ k (.tP kp lp)) r1 = mP (.tP kp lp) (.tO k r1) := by
  simp only [mP, pMomL_pushZ_tP, bitlen_pushZ_tP, nP, pMomR]; ring

private theorem mP_move_O_R_to_Z_L_tZ (kz : ℕ) (lz : Side) (k : ℕ) (r1 : Side) :
    mP (pushZ k (.tZ kz lz)) r1 = mP (.tZ kz lz) (.tO k r1) := by
  simp only [mP, pMomL_pushZ_tZ, pMomL, bitlen_pushZ_tZ, nP, pMomR]; ring

private theorem mP_move_O_R_to_Z_L_tO (ko : ℕ) (lo : Side) (k : ℕ) (r1 : Side) :
    mP (pushZ k (.tO ko lo)) r1 + 1 = mP (.tO ko lo) (.tO k r1) + bitlen (.tO ko lo) := by
  simp only [mP, pMomL_pushZ_tO, pMomL, bitlen_pushZ_tO,
    bitlen_peelO, bitlen_tO, nP, pMomR]; ring

private theorem mP_mFwdB_Z0_P (l : Side) (k2 : ℕ) (r2 : Side) :
    mP (pushO 0 l) (pushO 1 (peelP k2 r2)) + bitlen l + 1 = mP l (.tZ 0 (.tP k2 r2)) := by
  unfold mP
  rw [pMomL_pushO, bitlen_pushO, nP_pushO, pMomR_pushO, pMomR, pMomR_tP_eq]
  simp only [nP_peelP, nP]
  ring

private theorem mP_move_Z_L_to_O_R (k : ℕ) (l1 r : Side) :
    mP (peelZ k l1) (pushO 0 r) = mP (.tZ k l1) r := by
  simp only [mP, pMomL_peelZ, pMomL, bitlen_peelZ, bitlen_tZ, nP_pushO, pMomR_pushO]; ring

private theorem mP_move_P_L_to_R (k : ℕ) (l1 r : Side) :
    mP l1 (pushP k r) = mP (.tP k l1) r := by
  simp only [mP, pMomL, bitlen_tP, nP_pushP, pMomR_pushP]; ring

private theorem mP_mRetD_O (k : ℕ) (l1 : Side) (kr : ℕ) (rr : Side) :
    mP (peelO k l1) (pushZ 0 (.tO kr rr)) + 1 = mP (.tO k l1) (.tO kr rr) + bitlen (.tO k l1) := by
  simp only [mP, pMomL_peelO, pMomL, bitlen_peelO, bitlen_tO,
    nP_pushZ_tO, nP, pMomR_pushZ_tO, pMomR_tO_eq]; ring

private theorem mP_mRetD_P (k : ℕ) (l1 : Side) (kr : ℕ) (rr : Side) :
    mP (peelP k l1) (pushO 0 (pushZ 0 (.tO kr rr))) = mP (.tP k l1) (.tO kr rr) + 1 := by
  simp only [mP, pMomL_tP_eq, bitlen_peelP, bitlen_tP, nP_pushO, nP_pushZ_tO, nP,
    pMomR_pushO, pMomR_pushZ_tO, pMomR_tO_eq]; ring

private theorem mP_mRetD_Z0_P_pushZ (s : Side) (kr : ℕ) (rr : Side)
    (hs : s ≠ .nil) (hnotO : tag s ≠ .tO) :
    mP (pushZ 0 s) (pushO 0 (pushZ 0 (.tO kr rr))) =
      pMomL s + bitlen s + (bitlen s + 4) * nP rr + pMomR (peelO kr rr) + 2 := by
  cases s with
  | nil => contradiction
  | tO _ _ => exact False.elim (hnotO rfl)
  | tP kp lp =>
    simp only [mP, pMomL_pushZ_tP, bitlen_pushZ_tP,
      nP_pushO, nP_pushZ_tO, pMomR_pushO, pMomR_pushZ_tO]; ring
  | tZ kz lz =>
    simp only [mP, pMomL_pushZ_tZ, pMomL, bitlen_pushZ_tZ,
      nP_pushO, nP_pushZ_tO, pMomR_pushO, pMomR_pushZ_tO]; ring

private theorem mP_mRetD_Z0_P (k2 : ℕ) (l2 : Side) (kr : ℕ) (rr : Side)
    (hpeel : peelP k2 l2 ≠ .nil) (hnotO : tag (peelP k2 l2) ≠ .tO) :
    mP (pushZ 0 (peelP k2 l2)) (pushO 0 (pushZ 0 (.tO kr rr))) =
      mP (.tZ 0 (.tP k2 l2)) (.tO kr rr) + 2 := by
  rw [mP_mRetD_Z0_P_pushZ (peelP k2 l2) kr rr hpeel hnotO]
  conv_rhs => unfold mP; rw [pMomL, pMomL_tP_eq, bitlen_tZ, bitlen_tP, pMomR_tO_eq]
  simp only [bitlen_peelP, nP]
  ring

private theorem mP_mFwdA_O0_rev (l : Side) (r1 : Side) (hr1 : r1 ≠ .nil) (hnotO : tag r1 ≠ .tO) :
    mP l (pushZ 0 r1) = mP l (.tO 0 r1) := by
  cases r1 with
  | nil => contradiction
  | tO _ _ => exact False.elim (hnotO rfl)
  | tP kp rp => simp only [mP, nP_pushZ_tP, nP, pMomR_pushZ_tP, pMomR]
  | tZ kz rz => simp only [mP, nP_pushZ_tZ, nP, pMomR_pushZ_tZ, pMomR]

private theorem mP_mRetC_O0_rev (l1 r : Side) (hl1 : l1 ≠ .nil) (hnotO : tag l1 ≠ .tO) :
    mP (pushZ 0 l1) r = mP (.tO 0 l1) r := by
  cases l1 with
  | nil => contradiction
  | tO _ _ => exact False.elim (hnotO rfl)
  | tP kp lp => simp only [mP, pMomL_pushZ_tP, pMomL, bitlen_pushZ_tP, bitlen_tO]
  | tZ kz lz => simp only [mP, pMomL_pushZ_tZ, pMomL, bitlen_pushZ_tZ, bitlen_tO]

private theorem bonusC_mFwdB_tO_eq_zero_of_ne (tr : SideTag)
    (hN : tr ≠ .tN) (hO : tr ≠ .tO) : bonusC .mFwdB .tO tr = 0 := by
  cases tr <;> simp_all [bonusC]

private theorem bonusC_nonneg (m : Mode) (tl tr : SideTag) : 0 ≤ bonusC m tl tr := by
  cases m <;> cases tl <;> cases tr <;> decide

private theorem bonusB_mFwd_tP_eq_zero (m : Mode) (tr : SideTag)
    (hm : m = .mFwdA ∨ m = .mFwdB) (hN : tr ≠ .tN) :
    bonusB m .tP tr = 0 := by
  rcases hm with rfl | rfl <;> cases tr <;> simp_all [bonusB]

private theorem bonusB_mFwdB_tZ_ne_tN (tr : SideTag) (hN : tr ≠ .tN) :
    bonusB .mFwdB .tZ tr = 0 := by
  cases tr <;> simp_all [bonusB]

private theorem tag_ne_tN_of_ne_nil {s : Side} (hs : s ≠ .nil) : tag s ≠ .tN := by
  cases s with
  | nil => contradiction
  | _ => intro h; cases h

private theorem Psi_step_mFwdA {l rs : Side} {s' : BaseState} {c : ℕ}
    (hstep : stepBase ⟨.mFwdA, l, rs⟩ = some (s', c))
    (hl : l ≠ .nil) (hr : rs ≠ .nil) (hl' : s'.ls ≠ .nil) (hr' : s'.rs ≠ .nil)
    (hPhi : Phi s' = Phi ⟨.mFwdA, l, rs⟩) :
    Psi s' ≥ Psi ⟨.mFwdA, l, rs⟩ ∧
      (isFwd .mFwdA ≠ isFwd s'.mode → Psi s' ≥ Psi ⟨.mFwdA, l, rs⟩ + 1) := by
  match rs with
  | .nil => contradiction
  | .tZ k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    dsimp only at hr' hPhi ⊢
    have htrN : tag (peelZ k r1) ≠ .tN := tag_ne_tN_of_ne_nil hr'
    have hB0 : bonusB .mFwdB .tO (tag (peelZ k r1)) = 0 := by
      simp only [Phi_eq, dSide_pushO, dSide_peelZ, dSide_tZ, tag_pushO, tag_tZ,
        bonusB_mFwdA_tZ] at hPhi
      omega
    have htrO : tag (peelZ k r1) ≠ .tO := by
      intro h; rw [h] at hB0; exact absurd hB0 (by decide)
    have hlat1 : latentP ⟨.mFwdA, l, .tZ k r1⟩ = 0 := by
      simp only [latentP, tag_tZ, bonusB_mFwdA_tZ]; rfl
    have hlat2 : latentP ⟨.mFwdB, pushO 0 l, peelZ k r1⟩ = 0 := by
      simp only [latentP, tag_pushO, hB0]; rfl
    have hC1 : bonusC .mFwdA (tag l) .tZ = 0 := by cases tag l <;> rfl
    have hC2 : bonusC .mFwdB .tO (tag (peelZ k r1)) = 0 :=
      bonusC_mFwdB_tO_eq_zero_of_ne _ htrN htrO
    have hmP := mP_move_Z_R_to_O_L l k r1
    refine ⟨?_, fun h => absurd rfl h⟩
    simp only [Psi, hlat1, hlat2, tag_pushO, tag_tZ, hC1, hC2, hmP,
      nO_pushO, nZ_pushO, nZ_peelZ, nZ]
    omega
  | .tP k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    dsimp only at hr' hPhi ⊢
    have htrN : tag r1 ≠ .tN := tag_ne_tN_of_ne_nil hr'
    set m2 := if k % 2 == 0 then Mode.mFwdB else Mode.mFwdA
    have hm2 : m2 = .mFwdA ∨ m2 = .mFwdB := by dsimp only [m2]; split <;> simp
    have hB2 : bonusB m2 .tP (tag r1) = 0 := bonusB_mFwd_tP_eq_zero m2 (tag r1) hm2 htrN
    have hlat1 : latentP ⟨.mFwdA, l, .tP k r1⟩ = 0 := by
      simp only [latentP, tag_tP, bonusB_mFwdA_tP]; rfl
    have hlat2 : latentP ⟨m2, pushP k l, r1⟩ = 0 := by
      simp only [latentP, tag_pushP, hB2]; rfl
    have hC1 : bonusC .mFwdA (tag l) .tP = 0 := by cases tag l <;> rfl
    have hC2 : 0 ≤ bonusC m2 .tP (tag r1) := bonusC_nonneg _ _ _
    have hmP := mP_move_P_R_to_L l k r1
    have hfwd : isFwd m2 = true := by rcases hm2 with h | h <;> rw [h] <;> rfl
    refine ⟨?_, fun h => absurd hfwd.symm h⟩
    simp only [Psi, hlat1, hlat2, tag_pushP, tag_tP, hC1, hmP, nO_pushP, nZ_pushP, nZ]
    omega
  | .tO k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    dsimp only at hr' hPhi ⊢
    have hpeel : peelO k r1 ≠ .nil := by
      intro h; rw [h] at hr'; simp [pushZ] at hr'
    have hnotO : tag (peelO k r1) ≠ .tO := by
      intro hO
      have hb := bonusB_mFwdA_tO_eq_mRetF (tag l) (tag (pushZ 0 (peelO k r1)))
      cases hp : peelO k r1 with
      | nil => exact hpeel hp
      | tP _ _ => rw [hp] at hO; cases hO
      | tZ _ _ => rw [hp] at hO; cases hO
      | tO ko ro =>
        have hd : dSide (pushZ 0 (.tO ko ro)) = 2 + dSide (.tO ko ro) := by
          rw [dSide_pushZ_tO]; omega
        have hpeel_d : dSide (peelO k r1) = dSide (.tO k r1) + 1 := by
          rw [dSide_peelO, dSide_tO]; omega
        rw [hp] at hpeel_d hb
        simp only [Phi_eq, tag_tO] at hPhi
        rw [hp, hd] at hPhi
        omega
    have hk0 : k = 0 := by
      cases k with
      | zero => rfl
      | succ km => exact False.elim (hnotO rfl)
    subst hk0
    dsimp only [peelO] at hpeel hnotO ⊢
    have htag_r' : tag (pushZ 0 r1) = .tZ := by
      cases r1 with
      | nil => contradiction
      | tO _ _ => exact False.elim (hnotO rfl)
      | tP _ _ => rfl
      | tZ _ _ => rfl
    have hmP := mP_mFwdA_O0_rev l r1 hpeel hnotO
    have hnZ_r' : nZ (pushZ 0 r1) = 1 + nZ r1 := by
      cases r1 with
      | nil => contradiction
      | tO _ _ => exact False.elim (hnotO rfl)
      | tP _ _ => rfl
      | tZ _ _ => simp [nZ_pushZ_tZ, nZ]; omega
    have hlat_eq : latentP ⟨.mRetF, l, pushZ 0 r1⟩ = latentP ⟨.mFwdA, l, .tO 0 r1⟩ := by
      simp only [latentP, tag_tO]
      rw [← bonusB_mFwdA_tO_eq_mRetF]; rfl
    have hC_diff : bonusC .mRetF (tag l) .tZ = bonusC .mFwdA (tag l) .tO + 2 := by
      cases l with
      | nil => contradiction
      | tP _ _ => rfl
      | tO _ _ => rfl
      | tZ _ _ => rfl
    have hmain : Psi ⟨.mRetF, l, pushZ 0 r1⟩ ≥ Psi ⟨.mFwdA, l, .tO 0 r1⟩ + 1 := by
      simp only [Psi, hlat_eq, hmP, htag_r', tag_tO, hC_diff, hnZ_r', nZ]
      omega
    exact ⟨by omega, fun _ => hmain⟩

private theorem Psi_step_mFwdB {l rs : Side} {s' : BaseState} {c : ℕ}
    (hstep : stepBase ⟨.mFwdB, l, rs⟩ = some (s', c))
    (hntzR : NoTrailingZ rs)
    (hl : l ≠ .nil) (hr : rs ≠ .nil) (hl' : s'.ls ≠ .nil) (hr' : s'.rs ≠ .nil)
    (hPhi : Phi s' = Phi ⟨.mFwdB, l, rs⟩) :
    Psi s' ≥ Psi ⟨.mFwdB, l, rs⟩ ∧
      (isFwd .mFwdB ≠ isFwd s'.mode → Psi s' ≥ Psi ⟨.mFwdB, l, rs⟩ + 1) := by
  match rs with
  | .nil => contradiction
  | .tP k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    dsimp only at hr' hPhi ⊢
    have htrN : tag r1 ≠ .tN := tag_ne_tN_of_ne_nil hr'
    set m2 := if k % 2 == 0 then Mode.mFwdA else Mode.mFwdB
    have hm2 : m2 = .mFwdA ∨ m2 = .mFwdB := by dsimp only [m2]; split <;> simp
    have hB2 : bonusB m2 .tP (tag r1) = 0 := bonusB_mFwd_tP_eq_zero m2 (tag r1) hm2 htrN
    have hlat1 : latentP ⟨.mFwdB, l, .tP k r1⟩ = 0 := by
      simp only [latentP, tag_tP, bonusB_mFwdB_tP]; rfl
    have hlat2 : latentP ⟨m2, pushP k l, r1⟩ = 0 := by
      simp only [latentP, tag_pushP, hB2]; rfl
    have hC1 : bonusC .mFwdB (tag l) .tP = 0 := by cases tag l <;> rfl
    have hC2 : 0 ≤ bonusC m2 .tP (tag r1) := bonusC_nonneg _ _ _
    have hmP := mP_move_P_R_to_L l k r1
    have hfwd : isFwd m2 = true := by rcases hm2 with h | h <;> rw [h] <;> rfl
    refine ⟨?_, fun h => absurd hfwd.symm h⟩
    simp only [Psi, hlat1, hlat2, tag_pushP, tag_tP, hC1, hmP, nO_pushP, nZ_pushP, nZ]
    omega
  | .tO k r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    dsimp only at hr' hPhi ⊢
    have htrN : tag r1 ≠ .tN := tag_ne_tN_of_ne_nil hr'
    refine ⟨?_, fun h => absurd rfl h⟩
    cases l with
    | nil => contradiction
    | tP kp lp =>
      have hB2 : bonusB .mFwdB .tZ (tag r1) = 0 := bonusB_mFwdB_tZ_ne_tN (tag r1) htrN
      have hlat1 : latentP ⟨.mFwdB, .tP kp lp, .tO k r1⟩ = 0 := rfl
      have hlat2 : latentP ⟨.mFwdB, pushZ k (.tP kp lp), r1⟩ = 0 := by
        simp only [latentP, pushZ, tag_tZ, hB2]; rfl
      have hC1 : bonusC .mFwdB .tP .tO = 2 := rfl
      have hC2 : 0 ≤ bonusC .mFwdB .tZ (tag r1) := bonusC_nonneg _ _ _
      have hmP := mP_move_O_R_to_Z_L_tP kp lp k r1
      simp only [Psi, hlat1, hlat2, tag_tP, tag_tO, hC1, hmP,
        nO_pushZ_tP, nZ_pushZ_tP, nO, nZ]
      have htagZ : tag (pushZ k (.tP kp lp)) = .tZ := rfl
      rw [htagZ]
      omega
    | tZ kz lz =>
      have hB2 : bonusB .mFwdB .tZ (tag r1) = 0 := bonusB_mFwdB_tZ_ne_tN (tag r1) htrN
      have hlat1 : latentP ⟨.mFwdB, .tZ kz lz, .tO k r1⟩ = 0 := rfl
      have hlat2 : latentP ⟨.mFwdB, pushZ k (.tZ kz lz), r1⟩ = 0 := by
        simp only [latentP, pushZ, tag_tZ, hB2]; rfl
      have hC1 : bonusC .mFwdB .tZ .tO = 2 := rfl
      have hC2 : 0 ≤ bonusC .mFwdB .tZ (tag r1) := bonusC_nonneg _ _ _
      have hmP := mP_move_O_R_to_Z_L_tZ kz lz k r1
      simp only [Psi, hlat1, hlat2, tag_tZ, tag_tO, hC1, hmP,
        nO_pushZ_tZ, nZ_pushZ_tZ, nO, nZ]
      have htagZ : tag (pushZ k (.tZ kz lz)) = .tZ := rfl
      rw [htagZ]
      omega
    | tO ko lo =>
      have hB2 : bonusB .mFwdB (tag (pushZ k (.tO ko lo))) (tag r1) = 0 := by
        cases k with
        | zero => rw [tag_pushZ_zero_tO]; exact bonusB_mFwd_tP_eq_zero .mFwdB _ (Or.inr rfl) htrN
        | succ km => rw [tag_pushZ_succ_tO]; exact bonusB_mFwdB_tZ_ne_tN _ htrN
      have hlat1 : latentP ⟨.mFwdB, .tO ko lo, .tO k r1⟩ = 1 := rfl
      have hlat2 : latentP ⟨.mFwdB, pushZ k (.tO ko lo), r1⟩ = 0 := by
        simp only [latentP, hB2]; rfl
      have hC1 : bonusC .mFwdB .tO .tO = 1 := rfl
      have hC2 : 0 ≤ bonusC .mFwdB (tag (pushZ k (.tO ko lo))) (tag r1) := bonusC_nonneg _ _ _
      have hmP := mP_move_O_R_to_Z_L_tO ko lo k r1
      simp only [Psi, hlat1, hlat2, tag_tO, hC1, nO_pushZ_tO, nZ_pushZ_tO, nO, nZ]
      omega
  | .tZ (km + 1) r1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [Phi_eq, dSide_pushO, dSide_peelZ, dSide_tZ, tag_pushO, tag_tZ,
      bonusB_mFwdB_tZ] at hPhi
    have hb1 : bonusB .mRetD .tO .tO = 3 := rfl
    omega
  | .tZ 0 .nil => exact False.elim hntzR
  | .tZ 0 (.tZ k2 r2) =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    simp only [Phi_eq, dSide_pushO, dSide_peelZ, dSide_tZ, tag_pushO, tag_tZ,
      bonusB_mFwdB_tZ] at hPhi
    have hb1 : bonusB .mRetD .tO .tO = 3 := rfl
    omega
  | .tZ 0 (.tO k2 r2) =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hb := bonusB_nonneg .mFwdA (tag (pushP 0 l)) (tag (peelO k2 r2))
    simp only [Phi_eq, dSide_pushP, dSide_peelO, dSide_tZ, dSide_tO, tag_tZ,
      bonusB_mFwdB_tZ] at hPhi
    omega
  | .tZ 0 (.tP k2 r2) =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    have hlat1 : latentP ⟨.mFwdB, l, .tZ 0 (.tP k2 r2)⟩ = 0 := by
      simp only [latentP, tag_tZ, bonusB_mFwdB_tZ]; rfl
    have hlat2 : latentP ⟨.mRetD, pushO 0 l, pushO 1 (peelP k2 r2)⟩ = 1 := by
      simp only [latentP, tag_pushO]; rfl
    have hC1 : bonusC .mFwdB (tag l) .tZ = 0 := by cases tag l <;> rfl
    have hC2 : bonusC .mRetD .tO .tO = 3 := rfl
    have hmP := mP_mFwdB_Z0_P l k2 r2
    have hmain : Psi ⟨.mRetD, pushO 0 l, pushO 1 (peelP k2 r2)⟩ ≥
        Psi ⟨.mFwdB, l, .tZ 0 (.tP k2 r2)⟩ + 1 := by
      simp only [Psi, hlat1, hlat2, tag_pushO, tag_tZ, hC1, hC2,
        bitlen_pushO, nO_pushO, nZ_pushO, nZ_peelP, nZ]
      omega
    exact ⟨by omega, fun _ => hmain⟩

private theorem Psi_step_mRetC {ls r : Side} {s' : BaseState} {c : ℕ}
    (hstep : stepBase ⟨.mRetC, ls, r⟩ = some (s', c))
    (hl : ls ≠ .nil) (_hr : r ≠ .nil) (hl' : s'.ls ≠ .nil) (hr' : s'.rs ≠ .nil)
    (hPhi : Phi s' = Phi ⟨.mRetC, ls, r⟩) :
    Psi s' ≥ Psi ⟨.mRetC, ls, r⟩ ∧
      (isFwd .mRetC ≠ isFwd s'.mode → Psi s' ≥ Psi ⟨.mRetC, ls, r⟩ + 1) := by
  match ls with
  | .nil => contradiction
  | .tZ k l1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    dsimp only at hl' hPhi ⊢
    have hB2 : bonusB .mRetD (tag (peelZ k l1)) .tO = 0 := by
      simp only [Phi_eq, dSide_peelZ, dSide_pushO, dSide_tZ, tag_pushO, tag_tZ,
        bonusB_mRetC_tZ] at hPhi
      omega
    have hnotO : tag (peelZ k l1) ≠ .tO := by
      intro h; rw [h] at hB2; exact absurd hB2 (by decide)
    have hlat1 : latentP ⟨.mRetC, .tZ k l1, r⟩ = 0 := by
      simp only [latentP, tag_tZ, bonusB_mRetC_tZ]; rfl
    have hlat2 : latentP ⟨.mRetD, peelZ k l1, pushO 0 r⟩ = 0 := by
      simp only [latentP, tag_pushO, hB2]; rfl
    have hC1 : bonusC .mRetC .tZ (tag r) = 2 := rfl
    have hC2 : bonusC .mRetD (tag (peelZ k l1)) .tO = 4 := by
      cases h : tag (peelZ k l1) with
      | tO => exact False.elim (hnotO h)
      | _ => rfl
    have hmP := mP_move_Z_L_to_O_R k l1 r
    refine ⟨?_, fun h => absurd rfl h⟩
    simp only [Psi, hlat1, hlat2, tag_pushO, tag_tZ, hC1, hC2, hmP,
      nO_peelZ, nZ_peelZ, nZ_pushO, nO, nZ]
    omega
  | .tP k l1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    dsimp only at hl' hPhi ⊢
    have hl1N : tag l1 ≠ .tN := tag_ne_tN_of_ne_nil hl'
    have hB2 : bonusB .mRetC (tag l1) .tP = 0 := by
      cases h : tag l1 with
      | tN => exact False.elim (hl1N h)
      | _ => rfl
    have hlat1 : latentP ⟨.mRetC, .tP k l1, r⟩ = 0 := by
      simp only [latentP, tag_tP, bonusB_mRetC_tP]; rfl
    have hlat2 : latentP ⟨.mRetC, l1, pushP k r⟩ = 0 := by
      simp only [latentP, tag_pushP, hB2]; rfl
    have hC1 : bonusC .mRetC .tP (tag r) = 2 := rfl
    have hC2 : bonusC .mRetC (tag l1) .tP = 2 := rfl
    have hmP := mP_move_P_L_to_R k l1 r
    refine ⟨?_, fun h => absurd rfl h⟩
    simp only [Psi, hlat1, hlat2, tag_pushP, tag_tP, hC1, hC2, hmP,
      nO, nZ, nZ_pushP]
    omega
  | .tO k l1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    dsimp only at hl' hPhi ⊢
    have hpeel : peelO k l1 ≠ .nil := by
      intro h; rw [h] at hl'; simp [pushZ] at hl'
    have hnotO : tag (peelO k l1) ≠ .tO := by
      intro hO
      have hb := bonusB_nonneg .mFwdA (tag (pushZ 0 (peelO k l1))) (tag r)
      cases hp : peelO k l1 with
      | nil => exact hpeel hp
      | tP _ _ => rw [hp] at hO; cases hO
      | tZ _ _ => rw [hp] at hO; cases hO
      | tO ko lo =>
        have hd : dSide (pushZ 0 (.tO ko lo)) = 2 + dSide (.tO ko lo) := by
          rw [dSide_pushZ_tO]; omega
        have hpeel_d : dSide (peelO k l1) = dSide (.tO k l1) + 1 := by
          rw [dSide_peelO, dSide_tO]; omega
        rw [hp] at hpeel_d hb
        simp only [Phi_eq, tag_tO, bonusB_mRetC_tO] at hPhi
        rw [hp, hd] at hPhi
        omega
    have hk0 : k = 0 := by
      cases k with
      | zero => rfl
      | succ km => exact False.elim (hnotO rfl)
    subst hk0
    dsimp only [peelO] at hpeel hnotO ⊢
    have htag_l' : tag (pushZ 0 l1) = .tZ := by
      cases l1 with
      | nil => contradiction
      | tO _ _ => exact False.elim (hnotO rfl)
      | tP _ _ => rfl
      | tZ _ _ => rfl
    have hB2 : bonusB .mFwdA .tZ (tag r) = 0 := by cases tag r <;> rfl
    have hlat1 : latentP ⟨.mRetC, .tO 0 l1, r⟩ = 0 := by
      simp only [latentP, tag_tO, bonusB_mRetC_tO]; rfl
    have hlat2 : latentP ⟨.mFwdA, pushZ 0 l1, r⟩ = 0 := by
      simp only [latentP, htag_l', hB2]; rfl
    have hC1 : bonusC .mRetC .tO (tag r) = 2 := rfl
    have hC2 : bonusC .mFwdA .tZ (tag r) = 0 := by cases tag r <;> rfl
    have hmP := mP_mRetC_O0_rev l1 r hpeel hnotO
    have hnO_l' : nO (pushZ 0 l1) = nO l1 := by
      cases l1 with
      | nil => contradiction
      | tO _ _ => exact False.elim (hnotO rfl)
      | tP _ _ => rfl
      | tZ _ _ => rfl
    have hnZ_l' : nZ (pushZ 0 l1) = 1 + nZ l1 := by
      cases l1 with
      | nil => contradiction
      | tO _ _ => exact False.elim (hnotO rfl)
      | tP _ _ => rfl
      | tZ _ _ => simp [nZ_pushZ_tZ, nZ]; omega
    have hmain : Psi ⟨.mFwdA, pushZ 0 l1, r⟩ ≥ Psi ⟨.mRetC, .tO 0 l1, r⟩ + 1 := by
      simp only [Psi, hlat1, hlat2, htag_l', tag_tO, hC1, hC2, hmP, hnO_l', hnZ_l', nO, nZ]
      omega
    exact ⟨by omega, fun _ => hmain⟩

private theorem Psi_step_mRetF {ls r : Side} {s' : BaseState} {c : ℕ}
    (hstep : stepBase ⟨.mRetF, ls, r⟩ = some (s', c))
    (hl : ls ≠ .nil) (_hr : r ≠ .nil) (hl' : s'.ls ≠ .nil) (hr' : s'.rs ≠ .nil)
    (hPhi : Phi s' = Phi ⟨.mRetF, ls, r⟩) :
    Psi s' ≥ Psi ⟨.mRetF, ls, r⟩ ∧
      (isFwd .mRetF ≠ isFwd s'.mode → Psi s' ≥ Psi ⟨.mRetF, ls, r⟩ + 1) := by
  match ls with
  | .nil => contradiction
  | .tO _ _ => simp [stepBase] at hstep
  | .tZ k l1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    dsimp only at hl' hPhi ⊢
    have hB2 : bonusB .mRetD (tag (peelZ k l1)) .tO = 0 := by
      simp only [Phi_eq, dSide_peelZ, dSide_pushO, dSide_tZ, tag_pushO, tag_tZ,
        bonusB_mRetF_tZ] at hPhi
      omega
    have hnotO : tag (peelZ k l1) ≠ .tO := by
      intro h; rw [h] at hB2; exact absurd hB2 (by decide)
    have hlat1 : latentP ⟨.mRetF, .tZ k l1, r⟩ = 0 := by
      simp only [latentP, tag_tZ, bonusB_mRetF_tZ]; rfl
    have hlat2 : latentP ⟨.mRetD, peelZ k l1, pushO 0 r⟩ = 0 := by
      simp only [latentP, tag_pushO, hB2]; rfl
    have hC1 : bonusC .mRetF .tZ (tag r) = 2 := by cases tag r <;> rfl
    have hC2 : bonusC .mRetD (tag (peelZ k l1)) .tO = 4 := by
      cases h : tag (peelZ k l1) with
      | tO => exact False.elim (hnotO h)
      | _ => rfl
    have hmP := mP_move_Z_L_to_O_R k l1 r
    refine ⟨?_, fun h => absurd rfl h⟩
    simp only [Psi, hlat1, hlat2, tag_pushO, tag_tZ, hC1, hC2, hmP,
      nO_peelZ, nZ_peelZ, nZ_pushO, nO, nZ]
    omega
  | .tP k l1 =>
    simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
    dsimp only at hl' hPhi ⊢
    have hl1N : tag l1 ≠ .tN := tag_ne_tN_of_ne_nil hl'
    have hB2 : bonusB .mRetC (tag l1) .tP = 0 := by
      cases h : tag l1 with
      | tN => exact False.elim (hl1N h)
      | _ => rfl
    have hlat1 : latentP ⟨.mRetF, .tP k l1, r⟩ = 0 := by
      simp only [latentP, tag_tP, bonusB_mRetF_tP]; rfl
    have hlat2 : latentP ⟨.mRetC, l1, pushP k r⟩ = 0 := by
      simp only [latentP, tag_pushP, hB2]; rfl
    have hC1 : bonusC .mRetF .tP (tag r) = 2 := by cases tag r <;> rfl
    have hC2 : bonusC .mRetC (tag l1) .tP = 2 := rfl
    have hmP := mP_move_P_L_to_R k l1 r
    refine ⟨?_, fun h => absurd rfl h⟩
    simp only [Psi, hlat1, hlat2, tag_pushP, tag_tP, hC1, hC2, hmP, nO, nZ, nZ_pushP]
    omega

private theorem Psi_step_mRetD {ls rs : Side} {s' : BaseState} {c : ℕ}
    (hstep : stepBase ⟨.mRetD, ls, rs⟩ = some (s', c))
    (hntzL : NoTrailingZ ls) (hO : startsWithO rs)
    (hl : ls ≠ .nil) (hl' : s'.ls ≠ .nil) (hr' : s'.rs ≠ .nil)
    (hPhi : Phi s' = Phi ⟨.mRetD, ls, rs⟩) :
    Psi s' ≥ Psi ⟨.mRetD, ls, rs⟩ ∧
      (isFwd .mRetD ≠ isFwd s'.mode → Psi s' ≥ Psi ⟨.mRetD, ls, rs⟩ + 1) := by
  cases rs with
  | nil => exact False.elim hO
  | tP _ _ => exact False.elim hO
  | tZ _ _ => exact False.elim hO
  | tO kr rr =>
    match ls with
    | .nil => contradiction
    | .tO k l1 =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
      dsimp only at hl' hPhi ⊢
      have hl'N : tag (peelO k l1) ≠ .tN := tag_ne_tN_of_ne_nil hl'
      have hB2 : bonusB .mRetC (tag (peelO k l1)) (tag (pushZ 0 (.tO kr rr))) = 0 := by
        cases h : tag (peelO k l1) with
        | tN => exact False.elim (hl'N h)
        | _ => rfl
      have hlat1 : latentP ⟨.mRetD, .tO k l1, .tO kr rr⟩ = 1 := rfl
      have hlat2 : latentP ⟨.mRetC, peelO k l1, pushZ 0 (.tO kr rr)⟩ = 0 := by
        simp only [latentP, hB2]; rfl
      have hC1 : bonusC .mRetD .tO .tO = 3 := rfl
      have hC2 : bonusC .mRetC (tag (peelO k l1)) (tag (pushZ 0 (.tO kr rr))) = 2 := rfl
      have hmP := mP_mRetD_O k l1 kr rr
      refine ⟨?_, fun h => absurd rfl h⟩
      simp only [Psi, hlat1, hlat2, tag_tO, hC1, hC2,
        nO_peelO, nZ_peelO, nZ_pushZ_tO, nO, nZ]
      omega
    | .tP k l1 =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
      dsimp only at hl' hPhi ⊢
      have hB2 : bonusB .mRetF (tag (peelP k l1)) .tO = 0 := by
        simp only [Phi_eq, dSide_peelP, dSide_tP, dSide_pushO, dSide_pushZ_tO,
          tag_pushO, tag_tP, tag_tO] at hPhi
        have hb0 : bonusB .mRetD .tP .tO = 0 := rfl
        omega
      have hlat1 : latentP ⟨.mRetD, .tP k l1, .tO kr rr⟩ = 0 := rfl
      have hlat2 : latentP ⟨.mRetF, peelP k l1, pushO 0 (pushZ 0 (.tO kr rr))⟩ = 0 := by
        simp only [latentP, tag_pushO, hB2]; rfl
      have hC1 : bonusC .mRetD .tP .tO = 4 := rfl
      have hC2 : bonusC .mRetF (tag (peelP k l1)) .tO = 2 := by
        cases tag (peelP k l1) <;> rfl
      have hmP := mP_mRetD_P k l1 kr rr
      refine ⟨?_, fun h => absurd rfl h⟩
      simp only [Psi, hlat1, hlat2, tag_pushO, tag_tP, tag_tO, hC1, hC2, hmP,
        nO_peelP, nZ_peelP, nZ_pushO, nZ_pushZ_tO, nO, nZ]
      omega
    | .tZ (km + 2) l1 =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
      have hb := bonusB_nonneg .mFwdA (tag (pushP 0 (peelZ km l1))) (tag (pushZ 0 (.tO kr rr)))
      simp only [Phi_eq, dSide_pushP, dSide_peelZ, dSide_tZ, dSide_pushZ_tO, tag_tZ, tag_tO] at hPhi
      have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
      omega
    | .tZ 1 .nil => exact False.elim hntzL
    | .tZ 1 (.tZ k2 l2) =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
      have hb := bonusB_nonneg .mFwdA (tag (pushP 0 (peelZ k2 l2))) (tag (pushZ 0 (.tO kr rr)))
      simp only [Phi_eq, dSide_pushP, dSide_peelZ, dSide_tZ, dSide_pushZ_tO, tag_tZ, tag_tO] at hPhi
      have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
      omega
    | .tZ 1 (.tP k2 l2) =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
      have hb := bonusB_nonneg .mFwdA (tag (pushP 0 (pushO 0 (peelP k2 l2))))
        (tag (pushZ 0 (.tO kr rr)))
      simp only [Phi_eq, dSide_pushP, dSide_pushO, dSide_peelP, dSide_tZ, dSide_tP,
        dSide_pushZ_tO, tag_tZ, tag_tO] at hPhi
      have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
      omega
    | .tZ 1 (.tO k2 l2) =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
      have hd := dSide_pushZ_zero_peelO_ge k2 l2
      have hb := bonusB_nonneg .mFwdB (tag (pushZ 0 (peelO k2 l2)))
        (tag (pushO 0 (pushZ 0 (.tO kr rr))))
      simp only [Phi_eq, dSide_tZ, dSide_pushO, dSide_pushZ_tO, tag_tZ, tag_tO] at hPhi
      have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
      omega
    | .tZ 0 .nil => exact False.elim hntzL
    | .tZ 0 (.tO k2 l2) =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
      have hb := bonusB_nonneg .mRetF (tag (peelO k2 l2))
        (tag (pushO 0 (pushZ 0 (.tO kr rr))))
      simp only [Phi_eq, dSide_peelO, dSide_tZ, dSide_tO, dSide_pushO, dSide_pushZ_tO,
        tag_tZ, tag_tO] at hPhi
      have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
      omega
    | .tZ 0 (.tP k2 l2) =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
      dsimp only at hl' hPhi ⊢
      have hpeel : peelP k2 l2 ≠ .nil := by
        intro h; rw [h] at hl'; simp [pushZ] at hl'
      have hnotO : tag (peelP k2 l2) ≠ .tO := by
        intro hO
        have hb := bonusB_nonneg .mFwdB (tag (pushZ 0 (peelP k2 l2)))
          (tag (pushO 0 (pushZ 0 (.tO kr rr))))
        cases hp : peelP k2 l2 with
        | nil => exact hpeel hp
        | tP _ _ => rw [hp] at hO; cases hO
        | tZ _ _ => rw [hp] at hO; cases hO
        | tO ko lo =>
          have hd : dSide (pushZ 0 (.tO ko lo)) = 2 + dSide (.tO ko lo) := by
            rw [dSide_pushZ_tO]; omega
          have hpeel_d : dSide (peelP k2 l2) = dSide (.tP k2 l2) - 1 := by
            rw [dSide_peelP, dSide_tP]; omega
          rw [hp] at hpeel_d hb
          simp only [Phi_eq, dSide_tZ, dSide_pushO, dSide_pushZ_tO, tag_tZ, tag_tO] at hPhi
          rw [hp, hd] at hPhi
          have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
          omega
      have htag_l' : tag (pushZ 0 (peelP k2 l2)) = .tZ := by
        cases hp : peelP k2 l2 with
        | nil => exact False.elim (hpeel hp)
        | tO _ _ => rw [hp] at hnotO; exact False.elim (hnotO rfl)
        | tP _ _ => rfl
        | tZ _ _ => rfl
      have hlat1 : latentP ⟨.mRetD, .tZ 0 (.tP k2 l2), .tO kr rr⟩ = 0 := rfl
      have hlat2 : latentP ⟨.mFwdB, pushZ 0 (peelP k2 l2), pushO 0 (pushZ 0 (.tO kr rr))⟩ = 0 := by
        simp only [latentP, htag_l', tag_pushO]; rfl
      have hC1 : bonusC .mRetD .tZ .tO = 4 := rfl
      have hC2 : bonusC .mFwdB .tZ .tO = 2 := rfl
      have hmP := mP_mRetD_Z0_P k2 l2 kr rr hpeel hnotO
      have hnO_l' : nO (pushZ 0 (peelP k2 l2)) = nO l2 := by
        cases hp : peelP k2 l2 with
        | nil => exact False.elim (hpeel hp)
        | tO _ _ => rw [hp] at hnotO; exact False.elim (hnotO rfl)
        | tP kp lp =>
          have h := nO_peelP k2 l2; rw [hp, nO] at h; rw [nO_pushZ_tP]; exact h
        | tZ kz lz =>
          have h := nO_peelP k2 l2; rw [hp, nO] at h; rw [nO_pushZ_tZ]; exact h
      have hnZ_l' : nZ (pushZ 0 (peelP k2 l2)) = 1 + nZ l2 := by
        cases hp : peelP k2 l2 with
        | nil => exact False.elim (hpeel hp)
        | tO _ _ => rw [hp] at hnotO; exact False.elim (hnotO rfl)
        | tP kp lp =>
          have h := nZ_peelP k2 l2; rw [hp, nZ] at h; rw [nZ_pushZ_tP]; omega
        | tZ kz lz =>
          have h := nZ_peelP k2 l2; rw [hp, nZ] at h; rw [nZ_pushZ_tZ]; omega
      have hmain : Psi ⟨.mFwdB, pushZ 0 (peelP k2 l2), pushO 0 (pushZ 0 (.tO kr rr))⟩ ≥
          Psi ⟨.mRetD, .tZ 0 (.tP k2 l2), .tO kr rr⟩ + 1 := by
        simp only [Psi, hlat1, hlat2, htag_l', tag_pushO, tag_tZ, tag_tO, hC1, hC2, hmP,
          hnO_l', hnZ_l', nZ_pushO, nZ_pushZ_tO, nO, nZ]
        omega
      exact ⟨by omega, fun _ => hmain⟩
    | .tZ 0 (.tZ (k2m + 1) l2) =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
      have hb := bonusB_nonneg .mFwdA (tag (pushP 0 (peelZ k2m l2))) (tag (pushZ 0 (.tO kr rr)))
      simp only [Phi_eq, dSide_pushP, dSide_peelZ, dSide_tZ, dSide_pushZ_tO, tag_tZ, tag_tO] at hPhi
      have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
      omega
    | .tZ 0 (.tZ 0 .nil) => exact False.elim hntzL
    | .tZ 0 (.tZ 0 (.tZ k3 l3)) =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
      have hb := bonusB_nonneg .mFwdA (tag (pushP 0 (peelZ k3 l3))) (tag (pushZ 0 (.tO kr rr)))
      simp only [Phi_eq, dSide_pushP, dSide_peelZ, dSide_tZ, dSide_pushZ_tO, tag_tZ, tag_tO] at hPhi
      have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
      omega
    | .tZ 0 (.tZ 0 (.tP k3 l3)) =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
      have hb := bonusB_nonneg .mFwdA (tag (pushP 0 (pushO 0 (peelP k3 l3))))
        (tag (pushZ 0 (.tO kr rr)))
      simp only [Phi_eq, dSide_pushP, dSide_pushO, dSide_peelP, dSide_tZ, dSide_tP,
        dSide_pushZ_tO, tag_tZ, tag_tO] at hPhi
      have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
      omega
    | .tZ 0 (.tZ 0 (.tO k3 l3)) =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
      have hd := dSide_pushZ_zero_peelO_ge k3 l3
      have hb := bonusB_nonneg .mFwdB (tag (pushZ 0 (peelO k3 l3)))
        (tag (pushO 0 (pushZ 0 (.tO kr rr))))
      simp only [Phi_eq, dSide_tZ, dSide_pushO, dSide_pushZ_tO, tag_tZ, tag_tO] at hPhi
      have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
      omega

theorem stepBase_Psi_interior {s s' : BaseState} {c : ℕ}
    (hstep : stepBase s = some (s', c))
    (hntzL : NoTrailingZ s.ls) (hntzR : NoTrailingZ s.rs) (hret : RetDInv s)
    (hl : s.ls ≠ .nil) (hr : s.rs ≠ .nil) (hl' : s'.ls ≠ .nil) (hr' : s'.rs ≠ .nil)
    (hPhi : Phi s' = Phi s) :
    Psi s' ≥ Psi s ∧ (isFwd s.mode ≠ isFwd s'.mode → Psi s' ≥ Psi s + 1) := by
  rcases s with ⟨m, ls, rs⟩
  cases m with
  | mFwdA => exact Psi_step_mFwdA hstep hl hr hl' hr' hPhi
  | mFwdB => exact Psi_step_mFwdB hstep hntzR hl hr hl' hr' hPhi
  | mRetC => exact Psi_step_mRetC hstep hl hr hl' hr' hPhi
  | mRetF => exact Psi_step_mRetF hstep hl hr hl' hr' hPhi
  | mRetD => exact Psi_step_mRetD hstep hntzL (hret rfl) hl hl' hr' hPhi

/-! ## 7. Direct Structural `List.rec` Same-Direction Sweeps & 2-Layer Termination -/

def PassDone (s0 s' : BaseState) : Prop :=
  ReachesStar tm207 (encodeBase s0) (encodeBase s') ∧
  NoTrailingZ s'.ls ∧ NoTrailingZ s'.rs ∧ RetDInv s' ∧
  Phi s' ≥ Phi s0 ∧
  ((s'.ls = .nil ∨ s'.rs = .nil) ∨
   (step tm207 (encodeBase s')).isNone ∨
   (s'.ls ≠ .nil ∧ s'.rs ≠ .nil ∧
    bitlen s'.ls + bitlen s'.rs = bitlen s0.ls + bitlen s0.rs ∧
    (Phi s' > Phi s0 ∨ (Phi s' = Phi s0 ∧ Psi s' > Psi s0))))

private theorem passDone_refl_halt {s0 : BaseState}
    (hntzL : NoTrailingZ s0.ls) (hntzR : NoTrailingZ s0.rs) (hret : RetDInv s0)
    (hhalt : (step tm207 (encodeBase s0)).isNone) :
    PassDone s0 s0 :=
  ⟨ReachesIn.to_star (ReachesIn.zero tm207 _), hntzL, hntzR, hret, le_refl _,
    Or.inr (Or.inl hhalt)⟩

private theorem passDone_step_or_cont {s0 s1 : BaseState} {c : ℕ}
    (hstep : stepBase s0 = some (s1, c))
    (hntzL : NoTrailingZ s0.ls) (hntzR : NoTrailingZ s0.rs) (hret : RetDInv s0)
    (hl : s0.ls ≠ .nil) (hr : s0.rs ≠ .nil)
    (hcont : s1.ls ≠ .nil → s1.rs ≠ .nil →
      NoTrailingZ s1.ls → NoTrailingZ s1.rs → RetDInv s1 →
      Phi s1 = Phi s0 → isFwd s0.mode = isFwd s1.mode →
      ∃ s', PassDone s1 s') :
    ∃ s', PassDone s0 s' := by
  have h1 : ReachesStar tm207 (encodeBase s0) (encodeBase s1) :=
    ReachesIn.to_star (stepBase_sound s0 s1 c hstep).2
  have ⟨hntzL1, hntzR1, hret1⟩ := stepBase_invariants hstep hntzL hntzR hret
  have hPhi1 := stepBase_Phi_mono hstep hntzL hntzR hret
  by_cases hl1 : s1.ls = .nil
  · exact ⟨s1, h1, hntzL1, hntzR1, hret1, hPhi1, Or.inl (Or.inl hl1)⟩
  · by_cases hr1 : s1.rs = .nil
    · exact ⟨s1, h1, hntzL1, hntzR1, hret1, hPhi1, Or.inl (Or.inr hr1)⟩
    · have hbl1 := stepBase_bitlen_interior_eq hstep hntzL hntzR hret hl hr hl1 hr1
      by_cases hgt : Phi s1 > Phi s0
      · exact ⟨s1, h1, hntzL1, hntzR1, hret1, hPhi1,
          Or.inr (Or.inr ⟨hl1, hr1, hbl1, Or.inl hgt⟩)⟩
      · have hPhiEq : Phi s1 = Phi s0 := by omega
        have ⟨hPsiGe, hPsiRev⟩ :=
          stepBase_Psi_interior hstep hntzL hntzR hret hl hr hl1 hr1 hPhiEq
        by_cases hdir : isFwd s0.mode = isFwd s1.mode
        · rcases hcont hl1 hr1 hntzL1 hntzR1 hret1 hPhiEq hdir with ⟨s', hpd⟩
          rcases hpd with ⟨hreach, hL', hR', hret', hPhi', hcase⟩
          refine ⟨s', ReachesStar.trans h1 hreach, hL', hR', hret', by omega, ?_⟩
          rcases hcase with hext | hhalt | ⟨hl', hr', hbl', hprog⟩
          · exact Or.inl hext
          · exact Or.inr (Or.inl hhalt)
          · refine Or.inr (Or.inr ⟨hl', hr', by omega, ?_⟩)
            rcases hprog with hP | ⟨hPeq, hPsi⟩
            · exact Or.inl (by omega)
            · exact Or.inr ⟨by omega, by omega⟩
        · have hPsiGt : Psi s1 > Psi s0 := by have := hPsiRev hdir; omega
          exact ⟨s1, h1, hntzL1, hntzR1, hret1, hPhi1,
            Or.inr (Or.inr ⟨hl1, hr1, hbl1, Or.inr ⟨hPhiEq, hPsiGt⟩⟩)⟩

private theorem passDone_mFwdB_tZ {l : Side} {k : ℕ} {r1 : Side}
    (hntzL : NoTrailingZ l) (hntzR : NoTrailingZ (.tZ k r1))
    (hl : l ≠ .nil) :
    ∃ s', PassDone ⟨.mFwdB, l, .tZ k r1⟩ s' := by
  cases k with
  | succ km =>
    exact passDone_step_or_cont (s0 := ⟨.mFwdB, l, .tZ (km + 1) r1⟩) rfl
      hntzL hntzR (fun h => by cases h) hl (by simp) (fun _ _ _ _ _ _ h => by cases h)
  | zero =>
    cases r1 with
    | nil => exact False.elim hntzR
    | tZ k2 r2 =>
      exact passDone_step_or_cont (s0 := ⟨.mFwdB, l, .tZ 0 (.tZ k2 r2)⟩) rfl
        hntzL hntzR (fun h => by cases h) hl (by simp) (fun _ _ _ _ _ _ h => by cases h)
    | tP k2 r2 =>
      exact passDone_step_or_cont (s0 := ⟨.mFwdB, l, .tZ 0 (.tP k2 r2)⟩) rfl
        hntzL hntzR (fun h => by cases h) hl (by simp) (fun _ _ _ _ _ _ h => by cases h)
    | tO k2 r2 =>
      exact passDone_step_or_cont (s0 := ⟨.mFwdB, l, .tZ 0 (.tO k2 r2)⟩) rfl
        hntzL hntzR (fun h => by cases h) hl (by simp)
        (fun _ _ _ _ _ hPhi _ => by
          have hb := bonusB_nonneg .mFwdA (tag (pushP 0 l)) (tag (peelO k2 r2))
          simp only [Phi_eq, dSide_pushP, dSide_peelO, dSide_tZ, dSide_tO, tag_tZ,
            bonusB_mFwdB_tZ] at hPhi
          omega)

/-- Direct structural `List.rec` forward sweep (`mFwdA` / `mFwdB`) over `r : List SideTok`. -/
theorem fwd_pass (r : List SideTok) :
    ∀ (m : Mode) (ls : Side),
      isFwd m = true →
      ls ≠ .nil →
      NoTrailingZ ls → NoTrailingZ (toksToSide r) →
      ∃ s', ReachesStar tm207 (encodeBase ⟨m, ls, toksToSide r⟩) (encodeBase s') ∧
        PassDone ⟨m, ls, toksToSide r⟩ s' := by
  have wrap : ∀ {s0 : BaseState}, (∃ s', PassDone s0 s') →
      ∃ s', ReachesStar tm207 (encodeBase s0) (encodeBase s') ∧ PassDone s0 s' := by
    intro s0 ⟨s', h⟩; exact ⟨s', h.1, h⟩
  induction r with
  | nil =>
    intro m ls hm _ hntzL _
    have hret : RetDInv ⟨m, ls, .nil⟩ := by
      intro h; dsimp only at h; rw [h] at hm; cases hm
    exact wrap ⟨⟨m, ls, .nil⟩, ReachesIn.to_star (ReachesIn.zero tm207 _),
      hntzL, trivial, hret, le_refl _, Or.inl (Or.inr rfl)⟩
  | cons tok tail ih =>
    intro m ls hm hl hntzL hntzR
    have ih' : ∀ m' ls', isFwd m' = true → ls' ≠ .nil →
        NoTrailingZ ls' → NoTrailingZ (toksToSide tail) →
        ∃ s', PassDone ⟨m', ls', toksToSide tail⟩ s' :=
      fun m' ls' hm' hl' hL' hR' => let ⟨s', _, h⟩ := ih m' ls' hm' hl' hL' hR'; ⟨s', h⟩
    cases m with
    | mRetC => cases hm
    | mRetD => cases hm
    | mRetF => cases hm
    | mFwdA =>
      cases tok with
      | kP k =>
        exact wrap (passDone_step_or_cont (s0 := ⟨.mFwdA, ls, .tP k (toksToSide tail)⟩) rfl
          hntzL hntzR (fun h => by cases h) hl (by simp)
          (fun hl1 _ hL1 hR1 _ _ _ =>
            ih' _ _ (by split <;> rfl) hl1 hL1 hR1))
      | kO k =>
        exact wrap (passDone_step_or_cont (s0 := ⟨.mFwdA, ls, .tO k (toksToSide tail)⟩) rfl
          hntzL hntzR (fun h => by cases h) hl (by simp) (fun _ _ _ _ _ _ h => by cases h))
      | kZ k =>
        cases k with
        | zero =>
          exact wrap (passDone_step_or_cont (s0 := ⟨.mFwdA, ls, .tZ 0 (toksToSide tail)⟩) rfl
            hntzL hntzR (fun h => by cases h) hl (by simp)
            (fun hl1 _ hL1 hR1 _ _ _ => ih' .mFwdB _ rfl hl1 hL1 hR1))
        | succ km =>
          exact wrap (passDone_step_or_cont (s0 := ⟨.mFwdA, ls, .tZ (km + 1) (toksToSide tail)⟩) rfl
            hntzL hntzR (fun h => by cases h) hl (by simp)
            (fun hl1 _ hL1 hR1 _ _ _ => passDone_mFwdB_tZ hL1 hR1 hl1))
    | mFwdB =>
      cases tok with
      | kP k =>
        exact wrap (passDone_step_or_cont (s0 := ⟨.mFwdB, ls, .tP k (toksToSide tail)⟩) rfl
          hntzL hntzR (fun h => by cases h) hl (by simp)
          (fun hl1 _ hL1 hR1 _ _ _ =>
            ih' _ _ (by split <;> rfl) hl1 hL1 hR1))
      | kO k =>
        exact wrap (passDone_step_or_cont (s0 := ⟨.mFwdB, ls, .tO k (toksToSide tail)⟩) rfl
          hntzL hntzR (fun h => by cases h) hl (by simp)
          (fun hl1 _ hL1 hR1 _ _ _ => ih' .mFwdB _ rfl hl1 hL1 hR1))
      | kZ k =>
        exact wrap (passDone_mFwdB_tZ hntzL hntzR hl)

private theorem passDone_mRetD_tZ {k : ℕ} {l1 r : Side}
    (hntzL : NoTrailingZ (.tZ k l1)) (hntzR : NoTrailingZ r)
    (hO : startsWithO r) (hr : r ≠ .nil) :
    ∃ s', PassDone ⟨.mRetD, .tZ k l1, r⟩ s' := by
  cases r with
  | nil => exact False.elim hO
  | tP _ _ => exact False.elim hO
  | tZ _ _ => exact False.elim hO
  | tO kr rr =>
    match k, l1 with
    | km + 2, l1 =>
      exact passDone_step_or_cont (s0 := ⟨.mRetD, .tZ (km + 2) l1, .tO kr rr⟩) rfl
        hntzL hntzR (fun _ => trivial) (by simp) hr (fun _ _ _ _ _ _ h => by cases h)
    | 1, .nil => exact False.elim hntzL
    | 1, .tZ k2 l2 =>
      exact passDone_step_or_cont (s0 := ⟨.mRetD, .tZ 1 (.tZ k2 l2), .tO kr rr⟩) rfl
        hntzL hntzR (fun _ => trivial) (by simp) hr (fun _ _ _ _ _ _ h => by cases h)
    | 1, .tP k2 l2 =>
      exact passDone_step_or_cont (s0 := ⟨.mRetD, .tZ 1 (.tP k2 l2), .tO kr rr⟩) rfl
        hntzL hntzR (fun _ => trivial) (by simp) hr (fun _ _ _ _ _ _ h => by cases h)
    | 1, .tO k2 l2 =>
      exact passDone_step_or_cont (s0 := ⟨.mRetD, .tZ 1 (.tO k2 l2), .tO kr rr⟩) rfl
        hntzL hntzR (fun _ => trivial) (by simp) hr (fun _ _ _ _ _ _ h => by cases h)
    | 0, .nil => exact False.elim hntzL
    | 0, .tO k2 l2 =>
      exact passDone_step_or_cont (s0 := ⟨.mRetD, .tZ 0 (.tO k2 l2), .tO kr rr⟩) rfl
        hntzL hntzR (fun _ => trivial) (by simp) hr
        (fun _ _ _ _ _ hPhi _ => by
          have hb := bonusB_nonneg .mRetF (tag (peelO k2 l2))
            (tag (pushO 0 (pushZ 0 (.tO kr rr))))
          simp only [Phi_eq, dSide_peelO, dSide_tZ, dSide_tO, dSide_pushO, dSide_pushZ_tO,
            tag_tZ, tag_tO] at hPhi
          have hb0 : bonusB .mRetD .tZ .tO = 0 := rfl
          omega)
    | 0, .tP k2 l2 =>
      exact passDone_step_or_cont (s0 := ⟨.mRetD, .tZ 0 (.tP k2 l2), .tO kr rr⟩) rfl
        hntzL hntzR (fun _ => trivial) (by simp) hr (fun _ _ _ _ _ _ h => by cases h)
    | 0, .tZ (k2m + 1) l2 =>
      exact passDone_step_or_cont (s0 := ⟨.mRetD, .tZ 0 (.tZ (k2m + 1) l2), .tO kr rr⟩) rfl
        hntzL hntzR (fun _ => trivial) (by simp) hr (fun _ _ _ _ _ _ h => by cases h)
    | 0, .tZ 0 .nil => exact False.elim hntzL
    | 0, .tZ 0 (.tZ k3 l3) =>
      exact passDone_step_or_cont (s0 := ⟨.mRetD, .tZ 0 (.tZ 0 (.tZ k3 l3)), .tO kr rr⟩) rfl
        hntzL hntzR (fun _ => trivial) (by simp) hr (fun _ _ _ _ _ _ h => by cases h)
    | 0, .tZ 0 (.tP k3 l3) =>
      exact passDone_step_or_cont (s0 := ⟨.mRetD, .tZ 0 (.tZ 0 (.tP k3 l3)), .tO kr rr⟩) rfl
        hntzL hntzR (fun _ => trivial) (by simp) hr (fun _ _ _ _ _ _ h => by cases h)
    | 0, .tZ 0 (.tO k3 l3) =>
      exact passDone_step_or_cont (s0 := ⟨.mRetD, .tZ 0 (.tZ 0 (.tO k3 l3)), .tO kr rr⟩) rfl
        hntzL hntzR (fun _ => trivial) (by simp) hr (fun _ _ _ _ _ _ h => by cases h)

/-- Direct structural `List.rec` return sweep (`mRetC` / `mRetD` / `mRetF`) over `l : List SideTok`. -/
theorem ret_pass (l : List SideTok) :
    ∀ (m : Mode) (rs : Side),
      isFwd m = false →
      rs ≠ .nil →
      NoTrailingZ (toksToSide l) → NoTrailingZ rs → RetDInv ⟨m, toksToSide l, rs⟩ →
      ∃ s', PassDone ⟨m, toksToSide l, rs⟩ s' := by
  induction l with
  | nil =>
    intro m rs _ _ _ hntzR hret
    exact ⟨⟨m, .nil, rs⟩, ReachesIn.to_star (ReachesIn.zero tm207 _),
      trivial, hntzR, hret, le_refl _, Or.inl (Or.inl rfl)⟩
  | cons tok tail ih =>
    intro m rs hm hr hntzL hntzR hret
    cases m with
    | mFwdA => cases hm
    | mFwdB => cases hm
    | mRetC =>
      cases tok with
      | kP k =>
        exact passDone_step_or_cont (s0 := ⟨.mRetC, .tP k (toksToSide tail), rs⟩) rfl
          hntzL hntzR hret (by simp) hr
          (fun _ hr1 hL1 hR1 hret1 _ _ => ih .mRetC _ rfl hr1 hL1 hR1 hret1)
      | kO k =>
        exact passDone_step_or_cont (s0 := ⟨.mRetC, .tO k (toksToSide tail), rs⟩) rfl
          hntzL hntzR hret (by simp) hr (fun _ _ _ _ _ _ h => by cases h)
      | kZ k =>
        cases k with
        | zero =>
          exact passDone_step_or_cont (s0 := ⟨.mRetC, .tZ 0 (toksToSide tail), rs⟩) rfl
            hntzL hntzR hret (by simp) hr
            (fun _ hr1 hL1 hR1 hret1 _ _ => ih .mRetD _ rfl hr1 hL1 hR1 hret1)
        | succ km =>
          exact passDone_step_or_cont (s0 := ⟨.mRetC, .tZ (km + 1) (toksToSide tail), rs⟩) rfl
            hntzL hntzR hret (by simp) hr
            (fun _ hr1 hL1 hR1 hret1 _ _ => passDone_mRetD_tZ hL1 hR1 (hret1 rfl) hr1)
    | mRetF =>
      cases tok with
      | kP k =>
        exact passDone_step_or_cont (s0 := ⟨.mRetF, .tP k (toksToSide tail), rs⟩) rfl
          hntzL hntzR hret (by simp) hr
          (fun _ hr1 hL1 hR1 hret1 _ _ => ih .mRetC _ rfl hr1 hL1 hR1 hret1)
      | kO k =>
        exact ⟨⟨.mRetF, .tO k (toksToSide tail), rs⟩,
          passDone_refl_halt hntzL hntzR hret (stepBase_none _ rfl)⟩
      | kZ k =>
        cases k with
        | zero =>
          exact passDone_step_or_cont (s0 := ⟨.mRetF, .tZ 0 (toksToSide tail), rs⟩) rfl
            hntzL hntzR hret (by simp) hr
            (fun _ hr1 hL1 hR1 hret1 _ _ => ih .mRetD _ rfl hr1 hL1 hR1 hret1)
        | succ km =>
          exact passDone_step_or_cont (s0 := ⟨.mRetF, .tZ (km + 1) (toksToSide tail), rs⟩) rfl
            hntzL hntzR hret (by simp) hr
            (fun _ hr1 hL1 hR1 hret1 _ _ => passDone_mRetD_tZ hL1 hR1 (hret1 rfl) hr1)
    | mRetD =>
      cases tok with
      | kZ k => exact passDone_mRetD_tZ hntzL hntzR (hret rfl) hr
      | kO k =>
        cases k with
        | zero =>
          exact passDone_step_or_cont (s0 := ⟨.mRetD, .tO 0 (toksToSide tail), rs⟩) rfl
            hntzL hntzR hret (by simp) hr
            (fun _ hr1 hL1 hR1 hret1 _ _ => ih .mRetC _ rfl hr1 hL1 hR1 hret1)
        | succ km =>
          exact passDone_step_or_cont (s0 := ⟨.mRetD, .tO (km + 1) (toksToSide tail), rs⟩) rfl
            hntzL hntzR hret (by simp) hr
            (fun hl1 hr1 hL1 hR1 hret1 _ _ =>
              passDone_step_or_cont (s0 := ⟨.mRetC, .tO km (toksToSide tail), pushZ 0 rs⟩) rfl
                hL1 hR1 hret1 hl1 hr1 (fun _ _ _ _ _ _ h => by cases h))
      | kP k =>
        cases k with
        | zero =>
          exact passDone_step_or_cont (s0 := ⟨.mRetD, .tP 0 (toksToSide tail), rs⟩) rfl
            hntzL hntzR hret (by simp) hr
            (fun _ hr1 hL1 hR1 hret1 _ _ => ih .mRetF _ rfl hr1 hL1 hR1 hret1)
        | succ km =>
          exact passDone_step_or_cont (s0 := ⟨.mRetD, .tP (km + 1) (toksToSide tail), rs⟩) rfl
            hntzL hntzR hret (by simp) hr
            (fun hl1 hr1 hL1 hR1 hret1 _ _ =>
              passDone_step_or_cont
                (s0 := ⟨.mRetF, .tP km (toksToSide tail), pushO 0 (pushZ 0 rs)⟩) rfl
                hL1 hR1 hret1 hl1 hr1
                (fun _ hr2 hL2 hR2 hret2 _ _ => ih .mRetC _ rfl hr2 hL2 hR2 hret2))

def rank1 (s : BaseState) : ℕ :=
  ((bitlen s.ls + bitlen s.rs : ℤ) + 3 - Phi s).toNat

def rank2 (s : BaseState) : ℕ :=
  let L : ℤ := (bitlen s.ls + bitlen s.rs : ℤ)
  (2 * L * L + 4 * L + 4 - Psi s).toNat

/-- Universal interior termination: EVERY `NoTrailingZ ∧ RetDInv` state reaches in `≥ 0` steps
either an extremity (`ls = .nil ∨ rs = .nil`) with `Phi s' ≥ Phi s` or a halting configuration. -/
theorem interior_reaches_extremity_or_halt (s : BaseState)
    (hntzL : NoTrailingZ s.ls) (hntzR : NoTrailingZ s.rs) (hret : RetDInv s) :
    ∃ s' : BaseState,
      ReachesStar tm207 (encodeBase s) (encodeBase s') ∧
      NoTrailingZ s'.ls ∧ NoTrailingZ s'.rs ∧ RetDInv s' ∧
      Phi s' ≥ Phi s ∧
      ((s'.ls = .nil ∨ s'.rs = .nil) ∨ (step tm207 (encodeBase s')).isNone) := by
  have hmain : ∀ (r1 : ℕ), ∀ (r2 : ℕ), ∀ (s : BaseState),
      rank1 s = r1 → rank2 s = r2 →
      NoTrailingZ s.ls → NoTrailingZ s.rs → RetDInv s →
      ∃ s' : BaseState,
        ReachesStar tm207 (encodeBase s) (encodeBase s') ∧
        NoTrailingZ s'.ls ∧ NoTrailingZ s'.rs ∧ RetDInv s' ∧
        Phi s' ≥ Phi s ∧
        ((s'.ls = .nil ∨ s'.rs = .nil) ∨ (step tm207 (encodeBase s')).isNone) := by
    intro r1
    induction r1 using Nat.strongRecOn with
    | ind r1 ih1 =>
      intro r2
      induction r2 using Nat.strongRecOn with
      | ind r2 ih2 =>
        intro s hr1 hr2 hL hR hret
        by_cases hl : s.ls = .nil
        · exact ⟨s, ReachesIn.to_star (ReachesIn.zero tm207 _), hL, hR, hret, le_refl _,
            Or.inl (Or.inl hl)⟩
        · by_cases hr : s.rs = .nil
          · exact ⟨s, ReachesIn.to_star (ReachesIn.zero tm207 _), hL, hR, hret, le_refl _,
              Or.inl (Or.inr hr)⟩
          · have hpass : ∃ s1, PassDone s s1 := by
              rcases s with ⟨m, ls, rs⟩
              cases hdir : isFwd m with
              | true =>
                have ⟨s1, _, h⟩ := fwd_pass (sideToToks rs) m ls hdir hl hL (by rwa [toksToSide_sideToToks])
                exact ⟨s1, by simpa [toksToSide_sideToToks] using h⟩
              | false =>
                have h := ret_pass (sideToToks ls) m rs hdir hr
                  (by rwa [toksToSide_sideToToks]) hR (by simpa [toksToSide_sideToToks] using hret)
                simpa [toksToSide_sideToToks] using h
            rcases hpass with ⟨s1, hreach1, hL1, hR1, hret1, hPhi1, hcase⟩
            rcases hcase with hext | hhalt | ⟨_, _, hbl1, hprog⟩
            · exact ⟨s1, hreach1, hL1, hR1, hret1, hPhi1, Or.inl hext⟩
            · exact ⟨s1, hreach1, hL1, hR1, hret1, hPhi1, Or.inr hhalt⟩
            · rcases hprog with hPgt | ⟨hPeq, hPsigt⟩
              · have hlt1 : rank1 s1 < r1 := by
                  have hb := Phi_le_bitlen_add_three s
                  have hb1 := Phi_le_bitlen_add_three s1
                  rw [← hr1]; unfold rank1; omega
                rcases ih1 (rank1 s1) hlt1 (rank2 s1) s1 rfl rfl hL1 hR1 hret1 with
                  ⟨s', hreach2, hL', hR', hret', hPhi', hfin⟩
                exact ⟨s', ReachesStar.trans hreach1 hreach2, hL', hR', hret', by omega, hfin⟩
              · have heq1 : rank1 s1 = r1 := by
                  rw [← hr1]; unfold rank1; omega
                have hlt2 : rank2 s1 < r2 := by
                  have hb := Psi_le_upper s
                  have hb1 := Psi_le_upper s1
                  rw [← hr2]; unfold rank2; dsimp only at hb hb1 ⊢
                  have hLeq : (bitlen s1.ls + bitlen s1.rs : ℤ) =
                      (bitlen s.ls + bitlen s.rs : ℤ) := by exact_mod_cast hbl1
                  rw [hLeq] at hb1 ⊢
                  omega
                rcases ih2 (rank2 s1) hlt2 s1 heq1 rfl hL1 hR1 hret1 with
                  ⟨s', hreach2, hL', hR', hret', hPhi', hfin⟩
                exact ⟨s', ReachesStar.trans hreach1 hreach2, hL', hR', hret', by omega, hfin⟩
  exact hmain (rank1 s) (rank2 s) s rfl rfl hntzL hntzR hret

/-- Normalizing 0-or-1 step at an extremity so the mode lies in the 6-mode set
`{mFwdA, mFwdB, mRetD}` (at `ls = .nil`) or `{mFwdB, mRetC, mRetF}` (at `rs = .nil`). -/
def IsCanonExtremity (s : BaseState) : Prop :=
  (s.ls = .nil ∧ (s.mode = .mFwdA ∨ s.mode = .mFwdB ∨ s.mode = .mRetD)) ∨
  (s.rs = .nil ∧ (s.mode = .mFwdB ∨ s.mode = .mRetC ∨ s.mode = .mRetF))

private theorem normalize_extremity (s : BaseState)
    (hntzL : NoTrailingZ s.ls) (hntzR : NoTrailingZ s.rs) (hret : RetDInv s)
    (hnh : (stepBase s).isSome)
    (hext : s.ls = .nil ∨ s.rs = .nil) :
    ∃ s' : BaseState,
      ReachesStar tm207 (encodeBase s) (encodeBase s') ∧
      NoTrailingZ s'.ls ∧ NoTrailingZ s'.rs ∧ RetDInv s' ∧
      (stepBase s').isSome ∧ Phi s' ≥ Phi s ∧ IsCanonExtremity s' := by
  rcases hext with hl | hr
  · rcases s with ⟨m, ls, rs⟩; dsimp only at hl; subst hl
    cases m with
    | mFwdA => exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm207 _), hntzL, hntzR, hret,
        hnh, le_refl _, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    | mFwdB => exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm207 _), hntzL, hntzR, hret,
        hnh, le_refl _, Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩⟩
    | mRetD => exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm207 _), hntzL, hntzR, hret,
        hnh, le_refl _, Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩⟩
    | mRetC =>
      have h1 := stepBase_sound ⟨.mRetC, .nil, rs⟩ ⟨.mRetD, .nil, pushO 0 rs⟩ 1 rfl
      have ⟨hL1, hR1, hret1⟩ := stepBase_invariants (s := ⟨.mRetC, .nil, rs⟩) rfl hntzL hntzR hret
      have hPhi1 := stepBase_Phi_mono (s := ⟨.mRetC, .nil, rs⟩) rfl hntzL hntzR hret
      exact ⟨_, ReachesIn.to_star h1.2, hL1, hR1, hret1, rfl, hPhi1, Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩⟩
    | mRetF =>
      have h1 := stepBase_sound ⟨.mRetF, .nil, rs⟩ ⟨.mRetD, .nil, pushO 0 rs⟩ 1 rfl
      have ⟨hL1, hR1, hret1⟩ := stepBase_invariants (s := ⟨.mRetF, .nil, rs⟩) rfl hntzL hntzR hret
      have hPhi1 := stepBase_Phi_mono (s := ⟨.mRetF, .nil, rs⟩) rfl hntzL hntzR hret
      exact ⟨_, ReachesIn.to_star h1.2, hL1, hR1, hret1, rfl, hPhi1, Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩⟩
  · rcases s with ⟨m, ls, rs⟩; dsimp only at hr; subst hr
    cases m with
    | mFwdB => exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm207 _), hntzL, hntzR, hret,
        hnh, le_refl _, Or.inr ⟨rfl, Or.inl rfl⟩⟩
    | mRetC => exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm207 _), hntzL, hntzR, hret,
        hnh, le_refl _, Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩⟩
    | mRetF => exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm207 _), hntzL, hntzR, hret,
        hnh, le_refl _, Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩⟩
    | mRetD => exact False.elim (hret rfl)
    | mFwdA =>
      have h1 := stepBase_sound ⟨.mFwdA, ls, .nil⟩ ⟨.mFwdB, pushO 0 ls, .nil⟩ 1 rfl
      have ⟨hL1, hR1, hret1⟩ := stepBase_invariants (s := ⟨.mFwdA, ls, .nil⟩) rfl hntzL hntzR hret
      have hPhi1 := stepBase_Phi_mono (s := ⟨.mFwdA, ls, .nil⟩) rfl hntzL hntzR hret
      exact ⟨_, ReachesIn.to_star h1.2, hL1, hR1, hret1, rfl, hPhi1, Or.inr ⟨rfl, Or.inl rfl⟩⟩

/-- Positive-step (`⊢⁺`) closure of canonical extremities on `tm207`:
from ANY non-halting `NoTrailingZ ∧ RetDInv ∧ Phi ≥ 0` state, reaches in `≥ 1` steps either
another non-halting canonical extremity with `NoTrailingZ ∧ RetDInv ∧ Phi ≥ 0` or a halting configuration. -/
theorem step_to_canon_extremity_or_halt_207 (s : BaseState)
    (hntzL : NoTrailingZ s.ls) (hntzR : NoTrailingZ s.rs) (hret : RetDInv s)
    (hnh : (stepBase s).isSome) (hPhi : Phi s ≥ 0) :
    ∃ cfg' : Cfg (Fin 2) (Fin 6),
      ((encodeBase s) [tm207]⊢⁺ cfg') ∧
      ((∃ s' : BaseState,
          NoTrailingZ s'.ls ∧ NoTrailingZ s'.rs ∧ RetDInv s' ∧ (stepBase s').isSome ∧
          Phi s' ≥ 0 ∧ IsCanonExtremity s' ∧ cfg' = encodeBase s') ∨
       (step tm207 cfg').isNone) := by
  cases hstep : stepBase s with
  | none => rw [hstep] at hnh; cases hnh
  | some p =>
    rcases p with ⟨s1, c1⟩
    have hplus : (encodeBase s) [tm207]⊢⁺ encodeBase s1 := stepBase_reachesPlus hstep
    have ⟨hL1, hR1, hret1⟩ := stepBase_invariants hstep hntzL hntzR hret
    have hPhi1 := stepBase_Phi_mono hstep hntzL hntzR hret
    rcases interior_reaches_extremity_or_halt s1 hL1 hR1 hret1 with
      ⟨s2, hreach2, hL2, hR2, hret2, hPhi2, hfin⟩
    rcases hfin with hext2 | hhalt2
    · cases hstep2 : stepBase s2 with
      | none =>
        exact ⟨encodeBase s2, ReachesPlus.trans_star hplus hreach2, Or.inr (stepBase_none s2 hstep2)⟩
      | some _ =>
        have hnh2 : (stepBase s2).isSome := by rw [hstep2]; rfl
        rcases normalize_extremity s2 hL2 hR2 hret2 hnh2 hext2 with
          ⟨s3, hreach3, hL3, hR3, hret3, hnh3, hPhi3, hcan3⟩
        exact ⟨encodeBase s3, ReachesPlus.trans_star hplus (ReachesStar.trans hreach2 hreach3),
          Or.inl ⟨s3, hL3, hR3, hret3, hnh3, by omega, hcan3, rfl⟩⟩
    · exact ⟨encodeBase s2, ReachesPlus.trans_star hplus hreach2, Or.inr hhalt2⟩

end BusyBeaver.M_1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LCHHH
