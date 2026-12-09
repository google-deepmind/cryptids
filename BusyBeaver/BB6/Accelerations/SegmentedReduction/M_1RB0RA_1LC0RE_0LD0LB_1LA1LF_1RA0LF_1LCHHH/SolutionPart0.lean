/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter

/-!
# Shared Self-Contained `E1=172` Core (`SolutionPart0`)

Self-contained baseline module for `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---` (`1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---`,
anchor of the `E1=172` quartet; zero `BusyBeaverShared` imports, `public public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack`
only, `-DautoImplicit=false`, zero warnings, zero `sorry`).

Provides:
1. Canonical core transition table `tm207` (`1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---`) and target
   table `tm172` (`1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---`), the exact kernel-verified `TableIso`
   map `tableIso_207_to_172` (`sigma207To172 = [3, 0, 1, 4, 2, 5]`, mirror `true`), and
   `ReachesIn` / `ReachesPlus` / `step_isNone` transport lemmas (`reachesIn_conj_of_tableIso`,
   `reachesPlus_conj_of_tableIso`, `step_isNone_conj_of_tableIso`) via `BusyBeaver.Counter`.
2. Parameterized finite-window stepper (`stepWin`, `multiStepWin`, `checkWin`, `checkWin_sound`)
   for any `M : Machine (Fin 2) (Fin 6)`.
3. Unconditional 28-arm coalesced word-run core (`Mode`, `Side`, `BaseState`, `stepBase`,
   `encodeSide`, `encodeBase`) with full soundness (`stepBase_sound`, `stepBase_reachesPlus`,
   `stepBase_none`) for ALL `s : BaseState` (no `ValidState` preconditions needed).
4. Kernel-verified blank-tape entry proof `entry_172` reaching
   `Counter.conjCfg sigma207To172 true (encodeBase ⟨.mFwdB, .nil, .tP 2 .nil⟩)` in `6` steps.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LCHHH

/-! ## 1. Transition Tables & Verified `TableIso` Map -/

/-- `1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---` (`1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---`, canonical core). -/
def tm207 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 5, 1 => none

/-- `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---`. -/
def tm172 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 5, 1 => none

/-- State permutation `1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---` → `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---` (`DABECF`, paired with L/R mirror `f = true`). -/
def sigma207To172 : Fin 6 → Fin 6
  | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 2 | 5 => 5

theorem tableIso_207_to_172 :
    ∀ (q : Fin 6) (a : Fin 2),
      tm172 (sigma207To172 q) a = (tm207 q a).map (Counter.conjOut sigma207To172 true) := by
  intro q a
  match q, a with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

theorem reachesIn_conj_of_tableIso {M_tgt M_src : Machine (Fin 2) (Fin 6)}
    {σ : Fin 6 → Fin 6} {f : Bool}
    (h_iso : ∀ (q : Fin 6) (a : Fin 2), M_tgt (σ q) a = (M_src q a).map (Counter.conjOut σ f))
    {k : ℕ} {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : ReachesIn M_src k c₁ c₂) :
    ReachesIn M_tgt k (Counter.conjCfg σ f c₁) (Counter.conjCfg σ f c₂) := by
  unfold ReachesIn at *
  rw [Counter.multiStep_conj_of_tableIso h_iso c₁ k, h, Option.map_some]

theorem reachesPlus_conj_of_tableIso {M_tgt M_src : Machine (Fin 2) (Fin 6)}
    {σ : Fin 6 → Fin 6} {f : Bool}
    (h_iso : ∀ (q : Fin 6) (a : Fin 2), M_tgt (σ q) a = (M_src q a).map (Counter.conjOut σ f))
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : c₁ [M_src]⊢⁺ c₂) :
    (Counter.conjCfg σ f c₁) [M_tgt]⊢⁺ (Counter.conjCfg σ f c₂) := by
  rcases h with ⟨k, hk, hms⟩
  exact ⟨k, hk, reachesIn_conj_of_tableIso h_iso hms⟩

theorem step_isNone_conj_of_tableIso {M_tgt M_src : Machine (Fin 2) (Fin 6)}
    {σ : Fin 6 → Fin 6} {f : Bool}
    (h_iso : ∀ (q : Fin 6) (a : Fin 2), M_tgt (σ q) a = (M_src q a).map (Counter.conjOut σ f))
    (c : Cfg (Fin 2) (Fin 6)) :
    (step M_tgt (Counter.conjCfg σ f c)).isNone = (step M_src c).isNone := by
  rw [Counter.step_conj_of_tableIso h_iso c, Option.isNone_map]

/-! ## 2. Parameterized Finite-Window Stepper -/

theorem lb_append_assoc (xs ys : List (Fin 2)) (lb : ListBlank (Fin 2)) :
    (xs ++ ys) +> lb = xs +> (ys +> lb) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

def evalWin (l r : ListBlank (Fin 2)) (q : Fin 6) (dR : Bool) (ls rs : List (Fin 2)) :
    Cfg (Fin 2) (Fin 6) :=
  if dR then (ls +> l) {{q}}> (rs +> r) else (ls +> l) <{{q}} (rs +> r)

def pushWin (b : Bool) (w : Fin 2) (xs : List (Fin 2)) : List (Fin 2) :=
  if b && w == 0 && xs.isEmpty then [] else w :: xs

private theorem pushWin_sound {b : Bool} (w : Fin 2) (xs : List (Fin 2)) (s : ListBlank (Fin 2))
    (hb : b = true → s = default) :
    pushWin b w xs +> s = (w :: xs) +> s := by
  unfold pushWin
  cases b with
  | false => rfl
  | true =>
    rw [hb rfl]
    cases xs with
    | cons _ _ => simp [List.isEmpty]
    | nil =>
      match w with
      | ⟨0, _⟩ => exact (ListBlank.cons_zero_default (n := 2)).symm
      | ⟨1, _⟩ => rfl
      | ⟨_ + 2, hw⟩ => omega

def stepWin (M : Machine (Fin 2) (Fin 6)) (bL bR : Bool)
    (st : Fin 6 × Bool × List (Fin 2) × List (Fin 2)) :
    Option (Fin 6 × Bool × List (Fin 2) × List (Fin 2)) :=
  let (q, dR, ls, rs) := st
  let scan? : Option (Fin 2 × List (Fin 2) × List (Fin 2)) :=
    if dR then
      match rs with
      | a :: rs₀ => some (a, ls, rs₀)
      | [] => if bR then some (0, ls, []) else none
    else
      match ls with
      | a :: ls₀ => some (a, ls₀, rs)
      | [] => if bL then some (0, [], rs) else none
  match scan? with
  | none => none
  | some (x, ls₀, rs₀) =>
    match M q x with
    | some (some q', Stmt.write w Dir.right) =>
      some (q', true, pushWin bL w ls₀, rs₀)
    | some (some q', Stmt.write w Dir.left) =>
      some (q', false, ls₀, pushWin bR w rs₀)
    | _ => none

def multiStepWin (M : Machine (Fin 2) (Fin 6)) (bL bR : Bool) :
    ℕ → (Fin 6 × Bool × List (Fin 2) × List (Fin 2)) →
      Option (Fin 6 × Bool × List (Fin 2) × List (Fin 2))
  | 0, st => some st
  | n + 1, st => (stepWin M bL bR st).bind (multiStepWin M bL bR n)

def checkWin (M : Machine (Fin 2) (Fin 6)) (bL bR : Bool) (n : ℕ)
    (q : Fin 6) (dR : Bool) (ls rs : List (Fin 2))
    (q' : Fin 6) (dR' : Bool) (ls' rs' : List (Fin 2)) : Bool :=
  multiStepWin M bL bR n (q, dR, ls, rs) == some (q', dR', ls', rs')

theorem stepWin_sound {M : Machine (Fin 2) (Fin 6)} {bL bR : Bool} {l r : ListBlank (Fin 2)}
    (hL : bL = true → l = default) (hR : bR = true → r = default)
    {q q' : Fin 6} {dR dR' : Bool} {ls rs ls' rs' : List (Fin 2)}
    (hs : stepWin M bL bR (q, dR, ls, rs) = some (q', dR', ls', rs')) :
    step M (evalWin l r q dR ls rs) = some (evalWin l r q' dR' ls' rs') := by
  have h_exec : ∀ (bL' bR' : Bool)
      (hL' : bL' = true → l = default) (hR' : bR' = true → r = default)
      (x : Fin 2) (ls₀ rs₀ : List (Fin 2)),
      evalWin l r q dR ls rs = ⟨some q, ⟨x, ls₀ +> l, rs₀ +> r⟩⟩ →
      (match M q x with
       | some (some q₁, Stmt.write w Dir.right) => some (q₁, true, pushWin bL' w ls₀, rs₀)
       | some (some q₁, Stmt.write w Dir.left) => some (q₁, false, ls₀, pushWin bR' w rs₀)
       | _ => none) = some (q', dR', ls', rs') →
      step M (evalWin l r q dR ls rs) = some (evalWin l r q' dR' ls' rs') := by
    intro bL' bR' hL' hR' x ls₀ rs₀ hev hm
    rw [hev]
    rcases htm : M q x with _ | ⟨q_opt, stmt⟩
    · rw [htm] at hm; nomatch hm
    · rcases q_opt with _ | q₁
      · rw [htm] at hm; nomatch hm
      · rcases stmt with ⟨w, dir⟩
        cases dir with
        | right =>
          rw [htm] at hm
          injection hm with htuple
          injection htuple with hq hd
          injection hd with hdR hls
          injection hls with hls' hrs'
          subst hq hdR hls' hrs'
          simp [evalWin, pushWin_sound w ls₀ l hL', step, htm, Tape.write, Tape.move,
            ListBlank.append]
        | left =>
          rw [htm] at hm
          injection hm with htuple
          injection htuple with hq hd
          injection hd with hdR hls
          injection hls with hls' hrs'
          subst hq hdR hls' hrs'
          simp [evalWin, pushWin_sound w rs₀ r hR', step, htm, Tape.write, Tape.move,
            ListBlank.append]
  unfold stepWin at hs
  cases dR with
  | true =>
    cases rs with
    | cons a rs₀ =>
      dsimp only [ite_true] at hs
      exact h_exec bL bR hL hR a ls rs₀ (by simp [evalWin, ListBlank.append]) hs
    | nil =>
      cases hbR : bR with
      | false => simp [hbR] at hs
      | true =>
        simp only [ite_true, hbR] at hs
        have hr0 := hR hbR
        subst hr0
        have hd0 : (default : ListBlank (Fin 2)).head = 0 := rfl
        have ht0 : (default : ListBlank (Fin 2)).tail = default := rfl
        exact h_exec bL true hL (fun _ => rfl) 0 ls []
          (by simp [evalWin, ListBlank.append, hd0, ht0]) hs
  | false =>
    cases ls with
    | cons a ls₀ =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      exact h_exec bL bR hL hR a ls₀ rs (by simp [evalWin, ListBlank.append]) hs
    | nil =>
      cases hbL : bL with
      | false => simp [hbL] at hs
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbL] at hs
        have hl0 := hL hbL
        subst hl0
        have hd0 : (default : ListBlank (Fin 2)).head = 0 := rfl
        have ht0 : (default : ListBlank (Fin 2)).tail = default := rfl
        exact h_exec true bR (fun _ => rfl) hR 0 [] rs
          (by simp [evalWin, ListBlank.append, hd0, ht0]) hs

theorem checkWin_sound {M : Machine (Fin 2) (Fin 6)} {bL bR : Bool} {l r : ListBlank (Fin 2)}
    (hL : bL = true → l = default) (hR : bR = true → r = default) :
    ∀ (n : ℕ) (q : Fin 6) (dR : Bool) (ls rs : List (Fin 2))
      (q' : Fin 6) (dR' : Bool) (ls' rs' : List (Fin 2)),
      checkWin M bL bR n q dR ls rs q' dR' ls' rs' = true →
      ReachesIn M n (evalWin l r q dR ls rs) (evalWin l r q' dR' ls' rs')
  | 0, q, dR, ls, rs, q', dR', ls', rs', h => by
    unfold checkWin multiStepWin at h
    rcases eq_of_beq h with ⟨⟩
    exact ReachesIn.zero M _
  | n + 1, q, dR, ls, rs, q', dR', ls', rs', h => by
    unfold checkWin multiStepWin at h
    rcases hsw : stepWin M bL bR (q, dR, ls, rs) with _ | ⟨q₁, dR₁, ls₁, rs₁⟩
    · simp [hsw] at h
    · simp only [hsw, Option.bind_some] at h
      have h1 : step M (evalWin l r q dR ls rs) = some (evalWin l r q₁ dR₁ ls₁ rs₁) :=
        stepWin_sound hL hR hsw
      have h2 := checkWin_sound hL hR n q₁ dR₁ ls₁ rs₁ q' dR' ls' rs' h
      exact ReachesIn.step_left h1 h2

/-! ## 3. Unconditional 28-Arm `stepBase` Core on `1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---` -/

/-- Directed head modes on `tm207` (`mFwdA` = state `3` left, `mFwdB` = state `1` left,
`mRetC` = state `2` right, `mRetD` = state `4` right, `mRetF` = state `5` right). -/
inductive Mode where
  | mFwdA
  | mFwdB
  | mRetC
  | mRetD
  | mRetF
  deriving DecidableEq

/-- Flat coalesced word-run half-tape stack (ordered away from the head):
- `tZ k`: `0^(k+1)`
- `tO k`: `1^(k+1)`
- `tP k`: `(0, 1)^(k+1)` -/
inductive Side where
  | nil
  | tZ (k : ℕ) (rest : Side)
  | tO (k : ℕ) (rest : Side)
  | tP (k : ℕ) (rest : Side)
  deriving DecidableEq

/-- Underlying compressed configuration state (`ls` = right tape of `tm207`, `rs` = left tape). -/
structure BaseState where
  mode : Mode
  ls : Side
  rs : Side
  deriving DecidableEq

def peelZ (k : ℕ) (rest : Side) : Side :=
  match k with | 0 => rest | km + 1 => .tZ km rest

def peelO (k : ℕ) (rest : Side) : Side :=
  match k with | 0 => rest | km + 1 => .tO km rest

def peelP (k : ℕ) (rest : Side) : Side :=
  match k with | 0 => rest | km + 1 => .tP km rest

def pushO (k : ℕ) : Side → Side
  | .tO k2 rest => .tO (k2 + k + 1) rest
  | s => .tO k s

def pushP (d : ℕ) : Side → Side
  | .tP d2 rest => .tP (d2 + d + 1) rest
  | s => .tP d s

def pushZ (z : ℕ) : Side → Side
  | .nil => .nil
  | .tZ k rest => .tZ (k + z + 1) rest
  | .tO k rest =>
    let tail := pushP 0 (peelO k rest)
    match z with
    | 0 => tail
    | zm + 1 => .tZ zm tail
  | .tP k rest => .tZ z (.tP k rest)

/-- Single coalesced word-run transition; returns `none` iff halted at `(5, 1)`
(`mode = .mRetF` and `ls = .tO k l1`). -/
def stepBase (s : BaseState) : Option (BaseState × ℕ) :=
  match s.mode, s.ls, s.rs with
  | .mFwdA, l, .nil =>
    some (⟨.mFwdB, pushO 0 l, .nil⟩, 1)
  | .mFwdA, l, .tZ k r1 =>
    some (⟨.mFwdB, pushO 0 l, peelZ k r1⟩, 1)
  | .mFwdA, l, .tO k r1 =>
    some (⟨.mRetF, l, pushZ 0 (peelO k r1)⟩, 1)
  | .mFwdA, l, .tP k r1 =>
    some (⟨if k % 2 == 0 then .mFwdB else .mFwdA, pushP k l, r1⟩, 2 * (k + 1))
  | .mFwdB, l, .nil =>
    some (⟨.mRetD, pushO 0 l, .tO 0 .nil⟩, 2)
  | .mFwdB, l, .tP k r1 =>
    some (⟨if k % 2 == 0 then .mFwdA else .mFwdB, pushP k l, r1⟩, 2 * (k + 1))
  | .mFwdB, l, .tO k r1 =>
    some (⟨.mFwdB, pushZ k l, r1⟩, k + 1)
  | .mFwdB, l, .tZ (km + 1) r1 =>
    some (⟨.mRetD, pushO 0 l, pushO 0 (peelZ km r1)⟩, 2)
  | .mFwdB, l, .tZ 0 .nil =>
    some (⟨.mRetD, pushO 0 l, .tO 0 .nil⟩, 2)
  | .mFwdB, l, .tZ 0 (.tZ k2 r2) =>
    some (⟨.mRetD, pushO 0 l, pushO 0 (peelZ k2 r2)⟩, 2)
  | .mFwdB, l, .tZ 0 (.tP k2 r2) =>
    some (⟨.mRetD, pushO 0 l, pushO 1 (peelP k2 r2)⟩, 2)
  | .mFwdB, l, .tZ 0 (.tO k2 r2) =>
    some (⟨.mFwdA, pushP 0 l, peelO k2 r2⟩, 2)
  | .mRetC, .nil, r =>
    some (⟨.mRetD, .nil, pushO 0 r⟩, 1)
  | .mRetC, .tZ k l1, r =>
    some (⟨.mRetD, peelZ k l1, pushO 0 r⟩, 1)
  | .mRetC, .tO k l1, r =>
    some (⟨.mFwdA, pushZ 0 (peelO k l1), r⟩, 1)
  | .mRetC, .tP k l1, r =>
    some (⟨.mRetC, l1, pushP k r⟩, 2 * (k + 1))
  | .mRetF, .nil, r =>
    some (⟨.mRetD, .nil, pushO 0 r⟩, 1)
  | .mRetF, .tZ k l1, r =>
    some (⟨.mRetD, peelZ k l1, pushO 0 r⟩, 1)
  | .mRetF, .tP k l1, r =>
    some (⟨.mRetC, l1, pushP k r⟩, 2 * (k + 1))
  | .mRetF, .tO _ _, _ =>
    none
  | .mRetD, .nil, r =>
    some (⟨.mFwdA, .tP 0 .nil, pushZ 0 r⟩, 4)
  | .mRetD, .tO k l1, r =>
    some (⟨.mRetC, peelO k l1, pushZ 0 r⟩, 1)
  | .mRetD, .tP k l1, r =>
    some (⟨.mRetF, peelP k l1, pushO 0 (pushZ 0 r)⟩, 2)
  | .mRetD, .tZ (km + 2) l1, r =>
    some (⟨.mFwdA, pushP 0 (peelZ km l1), pushZ 0 r⟩, 4)
  | .mRetD, .tZ 1 .nil, r =>
    some (⟨.mFwdA, .tP 0 .nil, pushZ 0 r⟩, 4)
  | .mRetD, .tZ 1 (.tZ k2 l2), r =>
    some (⟨.mFwdA, pushP 0 (peelZ k2 l2), pushZ 0 r⟩, 4)
  | .mRetD, .tZ 1 (.tP k2 l2), r =>
    some (⟨.mFwdA, pushP 0 (pushO 0 (peelP k2 l2)), pushZ 0 r⟩, 4)
  | .mRetD, .tZ 1 (.tO k2 l2), r =>
    some (⟨.mFwdB, pushZ 0 (peelO k2 l2), pushO 0 (pushZ 0 r)⟩, 3)
  | .mRetD, .tZ 0 .nil, r =>
    some (⟨.mFwdA, .tP 0 .nil, pushZ 0 r⟩, 4)
  | .mRetD, .tZ 0 (.tO k2 l2), r =>
    some (⟨.mRetF, peelO k2 l2, pushO 0 (pushZ 0 r)⟩, 2)
  | .mRetD, .tZ 0 (.tP k2 l2), r =>
    some (⟨.mFwdB, pushZ 0 (peelP k2 l2), pushO 0 (pushZ 0 r)⟩, 3)
  | .mRetD, .tZ 0 (.tZ (k2m + 1) l2), r =>
    some (⟨.mFwdA, pushP 0 (peelZ k2m l2), pushZ 0 r⟩, 4)
  | .mRetD, .tZ 0 (.tZ 0 .nil), r =>
    some (⟨.mFwdA, .tP 0 .nil, pushZ 0 r⟩, 4)
  | .mRetD, .tZ 0 (.tZ 0 (.tZ k3 l3)), r =>
    some (⟨.mFwdA, pushP 0 (peelZ k3 l3), pushZ 0 r⟩, 4)
  | .mRetD, .tZ 0 (.tZ 0 (.tP k3 l3)), r =>
    some (⟨.mFwdA, pushP 0 (pushO 0 (peelP k3 l3)), pushZ 0 r⟩, 4)
  | .mRetD, .tZ 0 (.tZ 0 (.tO k3 l3)), r =>
    some (⟨.mFwdB, pushZ 0 (peelO k3 l3), pushO 0 (pushZ 0 r)⟩, 3)

def repBit (b : Fin 2) : ℕ → List (Fin 2)
  | 0 => []
  | n + 1 => b :: repBit b n

def repP : ℕ → List (Fin 2)
  | 0 => []
  | n + 1 => 0 :: 1 :: repP n

def encodeSide : Side → ListBlank (Fin 2)
  | .nil => default
  | .tZ k rest => ListBlank.append (repBit 0 (k + 1)) (encodeSide rest)
  | .tO k rest => ListBlank.append (repBit 1 (k + 1)) (encodeSide rest)
  | .tP k rest => ListBlank.append (repP (k + 1)) (encodeSide rest)

def mkCfgR (q : Fin 6) (l r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨r.head, r.tail, l⟩⟩

def mkCfgL (q : Fin 6) (l r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨l.head, r, l.tail⟩⟩

def encodeBase (s : BaseState) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mFwdA => mkCfgR 3 (encodeSide s.ls) (encodeSide s.rs)
  | .mFwdB => mkCfgR 1 (encodeSide s.ls) (encodeSide s.rs)
  | .mRetC => mkCfgL 2 (encodeSide s.ls) (encodeSide s.rs)
  | .mRetD => mkCfgL 4 (encodeSide s.ls) (encodeSide s.rs)
  | .mRetF => mkCfgL 5 (encodeSide s.ls) (encodeSide s.rs)

theorem repBit_add (b : Fin 2) (m n : ℕ) :
    repBit b (m + n) = repBit b m ++ repBit b n := by
  induction m with
  | zero => simp [repBit]
  | succ m ih => simp [Nat.succ_add, repBit, ih]

theorem repP_add (m n : ℕ) :
    repP (m + n) = repP m ++ repP n := by
  induction m with
  | zero => simp [repP]
  | succ m ih => simp [Nat.succ_add, repP, ih]

theorem append_repBit0_default (n : ℕ) :
    ListBlank.append (repBit 0 n) (default : ListBlank (Fin 2)) = default := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [repBit, ListBlank.append, ih]
    exact ListBlank.cons_zero_default (n := 2)

theorem encodeSide_tZ (k : ℕ) (rest : Side) :
    encodeSide (.tZ k rest) = ListBlank.cons 0 (encodeSide (peelZ k rest)) := by
  cases k <;> rfl

theorem encodeSide_tO (k : ℕ) (rest : Side) :
    encodeSide (.tO k rest) = ListBlank.cons 1 (encodeSide (peelO k rest)) := by
  cases k <;> rfl

theorem encodeSide_tP (k : ℕ) (rest : Side) :
    encodeSide (.tP k rest) =
      ListBlank.cons 0 (ListBlank.cons 1 (encodeSide (peelP k rest))) := by
  cases k <;> rfl

theorem encodeSide_pushO (k : ℕ) (s : Side) :
    encodeSide (pushO k s) = ListBlank.append (repBit 1 (k + 1)) (encodeSide s) := by
  cases s with
  | tO k2 rest =>
    simp only [pushO, encodeSide]
    rw [show k2 + k + 1 + 1 = (k + 1) + (k2 + 1) by omega, repBit_add, lb_append_assoc]
  | _ => rfl

theorem encodeSide_pushP (d : ℕ) (s : Side) :
    encodeSide (pushP d s) = ListBlank.append (repP (d + 1)) (encodeSide s) := by
  cases s with
  | tP d2 rest =>
    simp only [pushP, encodeSide]
    rw [show d2 + d + 1 + 1 = (d + 1) + (d2 + 1) by omega, repP_add, lb_append_assoc]
  | _ => rfl

theorem encodeSide_pushZ (z : ℕ) (s : Side) :
    encodeSide (pushZ z s) = ListBlank.append (repBit 0 (z + 1)) (encodeSide s) := by
  cases s with
  | nil =>
    simp [pushZ, encodeSide, append_repBit0_default]
  | tZ k rest =>
    simp only [pushZ, encodeSide]
    rw [show k + z + 1 + 1 = (z + 1) + (k + 1) by omega, repBit_add, lb_append_assoc]
  | tO k rest =>
    cases z with
    | zero =>
      simp only [pushZ, encodeSide_pushP, repP, repBit, ListBlank.append]
      rw [encodeSide_tO]
    | succ zm =>
      change ListBlank.append (repBit 0 (zm + 1)) (encodeSide (pushP 0 (peelO k rest))) =
        ListBlank.append (repBit 0 (zm + 2)) (encodeSide (.tO k rest))
      have hcomm : repBit 0 (zm + 2) = repBit 0 (zm + 1) ++ [0] := by
        rw [show zm + 2 = (zm + 1) + 1 by omega, repBit_add]; rfl
      rw [hcomm, lb_append_assoc, encodeSide_pushP, encodeSide_tO]
      rfl
  | tP k rest => rfl

private theorem win207 {bL bR : Bool} {l r : ListBlank (Fin 2)}
    (hL : bL = true → l = default) (hR : bR = true → r = default)
    {n : ℕ} {q q' : Fin 6} {dR dR' : Bool} {ls rs ls' rs' : List (Fin 2)}
    (hc : checkWin tm207 bL bR n q dR ls rs q' dR' ls' rs' = true) :
    ReachesIn tm207 n (evalWin l r q dR ls rs) (evalWin l r q' dR' ls' rs') :=
  checkWin_sound hL hR n q dR ls rs q' dR' ls' rs' hc

private theorem win207_ff {l r : ListBlank (Fin 2)}
    {n : ℕ} {q q' : Fin 6} {dR dR' : Bool} {ls rs ls' rs' : List (Fin 2)}
    (hc : checkWin tm207 false false n q dR ls rs q' dR' ls' rs' = true) :
    ReachesIn tm207 n (evalWin l r q dR ls rs) (evalWin l r q' dR' ls' rs') :=
  win207 (bL := false) (bR := false) (fun h => nomatch h) (fun h => nomatch h) hc

private theorem reach_fwdAB_repP :
    ∀ (n : ℕ) (l r : ListBlank (Fin 2)),
      ReachesIn tm207 (2 * (n + 1))
        (mkCfgR 3 l (ListBlank.append (repP (n + 1)) r))
        (mkCfgR (if n % 2 == 0 then 1 else 3) (ListBlank.append (repP (n + 1)) l) r) ∧
      ReachesIn tm207 (2 * (n + 1))
        (mkCfgR 1 l (ListBlank.append (repP (n + 1)) r))
        (mkCfgR (if n % 2 == 0 then 3 else 1) (ListBlank.append (repP (n + 1)) l) r)
  | 0, l, r => by
    constructor
    · exact win207_ff (l := r) (r := l) (n := 2) (q := 3) (dR := false)
        (ls := [0, 1]) (rs := []) (q' := 1) (dR' := false) (ls' := []) (rs' := [0, 1]) (by decide)
    · exact win207_ff (l := r) (r := l) (n := 2) (q := 1) (dR := false)
        (ls := [0, 1]) (rs := []) (q' := 3) (dR' := false) (ls' := []) (rs' := [0, 1]) (by decide)
  | n + 1, l, r => by
    have ih := reach_fwdAB_repP n (ListBlank.cons 0 (ListBlank.cons 1 l)) r
    have hmod : ((n + 1) % 2 == 0) = !(n % 2 == 0) := by
      cases h : n % 2 == 0 <;> simp at h ⊢ <;> omega
    have hl : ListBlank.append (repP (n + 1)) (ListBlank.cons 0 (ListBlank.cons 1 l)) =
        ListBlank.append (repP (n + 2)) l := by
      have : repP (n + 2) = repP (n + 1) ++ [0, 1] := by
        rw [show n + 2 = (n + 1) + 1 by omega, repP_add]; rfl
      rw [this, lb_append_assoc]; rfl
    have hr : ListBlank.append (repP (n + 2)) r =
        ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.append (repP (n + 1)) r)) := rfl
    have hmul : 2 * (n + 1 + 1) = 2 + 2 * (n + 1) := by omega
    constructor
    · have h1 : ReachesIn tm207 2
          (mkCfgR 3 l (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.append (repP (n + 1)) r))))
          (mkCfgR 1 (ListBlank.cons 0 (ListBlank.cons 1 l)) (ListBlank.append (repP (n + 1)) r)) :=
        win207_ff (l := ListBlank.append (repP (n + 1)) r) (r := l) (n := 2) (q := 3) (dR := false)
          (ls := [0, 1]) (rs := []) (q' := 1) (dR' := false) (ls' := []) (rs' := [0, 1]) (by decide)
      have h2 := ih.2
      rw [hl] at h2
      have hq : (if (n + 1) % 2 == 0 then (1 : Fin 6) else 3) =
          (if n % 2 == 0 then 3 else 1) := by
        rw [hmod]; cases (n % 2 == 0) <;> rfl
      rw [hr, hq, hmul]
      exact ReachesIn.trans h1 h2
    · have h1 : ReachesIn tm207 2
          (mkCfgR 1 l (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.append (repP (n + 1)) r))))
          (mkCfgR 3 (ListBlank.cons 0 (ListBlank.cons 1 l)) (ListBlank.append (repP (n + 1)) r)) :=
        win207_ff (l := ListBlank.append (repP (n + 1)) r) (r := l) (n := 2) (q := 1) (dR := false)
          (ls := [0, 1]) (rs := []) (q' := 3) (dR' := false) (ls' := []) (rs' := [0, 1]) (by decide)
      have h2 := ih.1
      rw [hl] at h2
      have hq : (if (n + 1) % 2 == 0 then (3 : Fin 6) else 1) =
          (if n % 2 == 0 then 1 else 3) := by
        rw [hmod]; cases (n % 2 == 0) <;> rfl
      rw [hr, hq, hmul]
      exact ReachesIn.trans h1 h2

private theorem reach_fwdB_repO :
    ∀ (n : ℕ) (l r : ListBlank (Fin 2)),
      ReachesIn tm207 (n + 1)
        (mkCfgR 1 l (ListBlank.append (repBit 1 (n + 1)) r))
        (mkCfgR 1 (ListBlank.append (repBit 0 (n + 1)) l) r)
  | 0, l, r =>
    win207_ff (l := r) (r := l) (n := 1) (q := 1) (dR := false)
      (ls := [1]) (rs := []) (q' := 1) (dR' := false) (ls' := []) (rs' := [0]) (by decide)
  | n + 1, l, r => by
    have h1 : ReachesIn tm207 1
        (mkCfgR 1 l (ListBlank.cons 1 (ListBlank.append (repBit 1 (n + 1)) r)))
        (mkCfgR 1 (ListBlank.cons 0 l) (ListBlank.append (repBit 1 (n + 1)) r)) :=
      win207_ff (l := ListBlank.append (repBit 1 (n + 1)) r) (r := l) (n := 1) (q := 1)
        (dR := false) (ls := [1]) (rs := []) (q' := 1) (dR' := false) (ls' := []) (rs' := [0])
        (by decide)
    have h2 := reach_fwdB_repO n (ListBlank.cons 0 l) r
    have hl : ListBlank.append (repBit 0 (n + 1)) (ListBlank.cons 0 l) =
        ListBlank.append (repBit 0 (n + 2)) l := by
      have : repBit 0 (n + 2) = repBit 0 (n + 1) ++ [0] := by
        rw [show n + 2 = (n + 1) + 1 by omega, repBit_add]; rfl
      rw [this, lb_append_assoc]; rfl
    rw [hl] at h2
    have htr := ReachesIn.trans h1 h2
    have hcast : ∀ {a b : ℕ} {c₁ c₂ : Cfg (Fin 2) (Fin 6)},
        a = b → ReachesIn tm207 a c₁ c₂ → ReachesIn tm207 b c₁ c₂ := by
      intro a b c₁ c₂ heq h; cases heq; exact h
    exact hcast (by omega) htr

private theorem reach_retC_repP :
    ∀ (n : ℕ) (l r : ListBlank (Fin 2)),
      ReachesIn tm207 (2 * (n + 1))
        (mkCfgL 2 (ListBlank.append (repP (n + 1)) l) r)
        (mkCfgL 2 l (ListBlank.append (repP (n + 1)) r))
  | 0, l, r =>
    win207_ff (l := r) (r := l) (n := 2) (q := 2) (dR := true)
      (ls := []) (rs := [0, 1]) (q' := 2) (dR' := true) (ls' := [0, 1]) (rs' := []) (by decide)
  | n + 1, l, r => by
    have h1 : ReachesIn tm207 2
        (mkCfgL 2 (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.append (repP (n + 1)) l))) r)
        (mkCfgL 2 (ListBlank.append (repP (n + 1)) l) (ListBlank.cons 0 (ListBlank.cons 1 r))) :=
      win207_ff (l := r) (r := ListBlank.append (repP (n + 1)) l) (n := 2) (q := 2) (dR := true)
        (ls := []) (rs := [0, 1]) (q' := 2) (dR' := true) (ls' := [0, 1]) (rs' := []) (by decide)
    have h2 := reach_retC_repP n l (ListBlank.cons 0 (ListBlank.cons 1 r))
    have hr : ListBlank.append (repP (n + 1)) (ListBlank.cons 0 (ListBlank.cons 1 r)) =
        ListBlank.append (repP (n + 2)) r := by
      have : repP (n + 2) = repP (n + 1) ++ [0, 1] := by
        rw [show n + 2 = (n + 1) + 1 by omega, repP_add]; rfl
      rw [this, lb_append_assoc]; rfl
    rw [hr] at h2
    rw [show 2 * (n + 1 + 1) = 2 + 2 * (n + 1) by omega]
    exact ReachesIn.trans h1 h2

private theorem reach_retF_repP :
    ∀ (n : ℕ) (l r : ListBlank (Fin 2)),
      ReachesIn tm207 (2 * (n + 1))
        (mkCfgL 5 (ListBlank.append (repP (n + 1)) l) r)
        (mkCfgL 2 l (ListBlank.append (repP (n + 1)) r))
  | 0, l, r =>
    win207_ff (l := r) (r := l) (n := 2) (q := 5) (dR := true)
      (ls := []) (rs := [0, 1]) (q' := 2) (dR' := true) (ls' := [0, 1]) (rs' := []) (by decide)
  | n + 1, l, r => by
    have h1 : ReachesIn tm207 2
        (mkCfgL 5 (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.append (repP (n + 1)) l))) r)
        (mkCfgL 2 (ListBlank.append (repP (n + 1)) l) (ListBlank.cons 0 (ListBlank.cons 1 r))) :=
      win207_ff (l := r) (r := ListBlank.append (repP (n + 1)) l) (n := 2) (q := 5) (dR := true)
        (ls := []) (rs := [0, 1]) (q' := 2) (dR' := true) (ls' := [0, 1]) (rs' := []) (by decide)
    have h2 := reach_retC_repP n l (ListBlank.cons 0 (ListBlank.cons 1 r))
    have hr : ListBlank.append (repP (n + 1)) (ListBlank.cons 0 (ListBlank.cons 1 r)) =
        ListBlank.append (repP (n + 2)) r := by
      have : repP (n + 2) = repP (n + 1) ++ [0, 1] := by
        rw [show n + 2 = (n + 1) + 1 by omega, repP_add]; rfl
      rw [this, lb_append_assoc]; rfl
    rw [hr] at h2
    rw [show 2 * (n + 1 + 1) = 2 + 2 * (n + 1) by omega]
    exact ReachesIn.trans h1 h2

/-- Full unconditional soundness of the 28-arm `stepBase` transition on `tm207`. -/
theorem stepBase_sound :
    ∀ (s s' : BaseState) (c : ℕ),
      stepBase s = some (s', c) →
      0 < c ∧ ReachesIn tm207 c (encodeBase s) (encodeBase s') := by
  rintro ⟨mode, l, r⟩ s' c h
  cases mode with
  | mFwdA =>
    cases r with
    | nil =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      simp only [encodeBase, encodeSide_pushO, encodeSide, repBit, ListBlank.append]
      exact win207 (bL := true) (bR := false) (l := default) (r := encodeSide l)
        (fun _ => rfl) (fun hc => nomatch hc) (n := 1) (q := 3) (dR := false)
        (ls := []) (rs := []) (q' := 1) (dR' := false) (ls' := []) (rs' := [1]) (by decide)
    | tZ k r1 =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      simp only [encodeBase, encodeSide_pushO, encodeSide_tZ, repBit, ListBlank.append]
      exact win207_ff (l := encodeSide (peelZ k r1)) (r := encodeSide l) (n := 1)
        (q := 3) (dR := false) (ls := [0]) (rs := [])
        (q' := 1) (dR' := false) (ls' := []) (rs' := [1]) (by decide)
    | tO k r1 =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      simp only [encodeBase, encodeSide_pushZ, encodeSide_tO, repBit, ListBlank.append]
      exact win207_ff (l := encodeSide (peelO k r1)) (r := encodeSide l) (n := 1)
        (q := 3) (dR := false) (ls := [1]) (rs := [])
        (q' := 5) (dR' := true) (ls' := [0]) (rs' := []) (by decide)
    | tP k r1 =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      have hp := (reach_fwdAB_repP k (encodeSide l) (encodeSide r1)).1
      cases hpar : k % 2 == 0 <;>
        simpa [hpar, encodeBase, encodeSide_pushP, encodeSide] using hp
  | mFwdB =>
    cases r with
    | nil =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      simp only [encodeBase, encodeSide_pushO, encodeSide, repBit, ListBlank.append]
      exact win207 (bL := true) (bR := false) (l := default) (r := encodeSide l)
        (fun _ => rfl) (fun hc => nomatch hc) (n := 2) (q := 1) (dR := false)
        (ls := []) (rs := []) (q' := 4) (dR' := true) (ls' := [1]) (rs' := [1]) (by decide)
    | tP k r1 =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      have hp := (reach_fwdAB_repP k (encodeSide l) (encodeSide r1)).2
      cases hpar : k % 2 == 0 <;>
        simpa [hpar, encodeBase, encodeSide_pushP, encodeSide] using hp
    | tO k r1 =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      simpa [encodeBase, encodeSide_pushZ, encodeSide] using
        reach_fwdB_repO k (encodeSide l) (encodeSide r1)
    | tZ k r1 =>
      cases k with
      | succ km =>
        simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by omega, ?_⟩
        simp only [encodeBase, encodeSide_pushO, encodeSide_tZ, peelZ, repBit, ListBlank.append]
        exact win207_ff (l := encodeSide (peelZ km r1)) (r := encodeSide l) (n := 2)
          (q := 1) (dR := false) (ls := [0, 0]) (rs := [])
          (q' := 4) (dR' := true) (ls' := [1]) (rs' := [1]) (by decide)
      | zero =>
        cases r1 with
        | nil =>
          simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by omega, ?_⟩
          simp only [encodeBase, encodeSide_pushO, encodeSide, repBit, ListBlank.append]
          exact win207 (bL := true) (bR := false) (l := default) (r := encodeSide l)
            (fun _ => rfl) (fun hc => nomatch hc) (n := 2) (q := 1) (dR := false)
            (ls := [0]) (rs := []) (q' := 4) (dR' := true) (ls' := [1]) (rs' := [1]) (by decide)
        | tZ k2 r2 =>
          simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by omega, ?_⟩
          simp only [encodeBase, encodeSide_pushO, encodeSide_tZ, peelZ, repBit, ListBlank.append]
          exact win207_ff (l := encodeSide (peelZ k2 r2)) (r := encodeSide l) (n := 2)
            (q := 1) (dR := false) (ls := [0, 0]) (rs := [])
            (q' := 4) (dR' := true) (ls' := [1]) (rs' := [1]) (by decide)
        | tP k2 r2 =>
          simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by omega, ?_⟩
          simp only [encodeBase, encodeSide_pushO, encodeSide_tZ, encodeSide_tP, peelZ,
            repBit, ListBlank.append]
          exact win207_ff (l := encodeSide (peelP k2 r2)) (r := encodeSide l) (n := 2)
            (q := 1) (dR := false) (ls := [0, 0, 1]) (rs := [])
            (q' := 4) (dR' := true) (ls' := [1, 1]) (rs' := [1]) (by decide)
        | tO k2 r2 =>
          simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by omega, ?_⟩
          simp only [encodeBase, encodeSide_pushP, encodeSide_tZ, encodeSide_tO, peelZ,
            repP, ListBlank.append]
          exact win207_ff (l := encodeSide (peelO k2 r2)) (r := encodeSide l) (n := 2)
            (q := 1) (dR := false) (ls := [0, 1]) (rs := [])
            (q' := 3) (dR' := false) (ls' := []) (rs' := [0, 1]) (by decide)
  | mRetC =>
    cases l with
    | nil =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      simp only [encodeBase, encodeSide_pushO, encodeSide, repBit, ListBlank.append]
      exact win207 (bL := false) (bR := true) (l := encodeSide r) (r := default)
        (fun hc => nomatch hc) (fun _ => rfl) (n := 1) (q := 2) (dR := true)
        (ls := []) (rs := []) (q' := 4) (dR' := true) (ls' := [1]) (rs' := []) (by decide)
    | tZ k l1 =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      simp only [encodeBase, encodeSide_pushO, encodeSide_tZ, repBit, ListBlank.append]
      exact win207_ff (l := encodeSide r) (r := encodeSide (peelZ k l1)) (n := 1)
        (q := 2) (dR := true) (ls := []) (rs := [0])
        (q' := 4) (dR' := true) (ls' := [1]) (rs' := []) (by decide)
    | tO k l1 =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      simp only [encodeBase, encodeSide_pushZ, encodeSide_tO, repBit, ListBlank.append]
      exact win207_ff (l := encodeSide r) (r := encodeSide (peelO k l1)) (n := 1)
        (q := 2) (dR := true) (ls := []) (rs := [1])
        (q' := 3) (dR' := false) (ls' := []) (rs' := [0]) (by decide)
    | tP k l1 =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      simpa [encodeBase, encodeSide_pushP, encodeSide] using
        reach_retC_repP k (encodeSide l1) (encodeSide r)
  | mRetF =>
    cases l with
    | nil =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      simp only [encodeBase, encodeSide_pushO, encodeSide, repBit, ListBlank.append]
      exact win207 (bL := false) (bR := true) (l := encodeSide r) (r := default)
        (fun hc => nomatch hc) (fun _ => rfl) (n := 1) (q := 5) (dR := true)
        (ls := []) (rs := []) (q' := 4) (dR' := true) (ls' := [1]) (rs' := []) (by decide)
    | tZ k l1 =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      simp only [encodeBase, encodeSide_pushO, encodeSide_tZ, repBit, ListBlank.append]
      exact win207_ff (l := encodeSide r) (r := encodeSide (peelZ k l1)) (n := 1)
        (q := 5) (dR := true) (ls := []) (rs := [0])
        (q' := 4) (dR' := true) (ls' := [1]) (rs' := []) (by decide)
    | tP k l1 =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      simpa [encodeBase, encodeSide_pushP, encodeSide] using
        reach_retF_repP k (encodeSide l1) (encodeSide r)
    | tO _ _ => simp [stepBase] at h
  | mRetD =>
    cases l with
    | nil =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      simp only [encodeBase, encodeSide_pushZ, encodeSide, repBit, repP, ListBlank.append]
      exact win207 (bL := false) (bR := true) (l := encodeSide r) (r := default)
        (fun hc => nomatch hc) (fun _ => rfl) (n := 4) (q := 4) (dR := true)
        (ls := []) (rs := []) (q' := 3) (dR' := false) (ls' := [0]) (rs' := [0, 1]) (by decide)
    | tO k l1 =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      simp only [encodeBase, encodeSide_pushZ, encodeSide_tO, repBit, ListBlank.append]
      exact win207_ff (l := encodeSide r) (r := encodeSide (peelO k l1)) (n := 1)
        (q := 4) (dR := true) (ls := []) (rs := [1])
        (q' := 2) (dR' := true) (ls' := [0]) (rs' := []) (by decide)
    | tP k l1 =>
      simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      simp only [encodeBase, encodeSide_pushO, encodeSide_pushZ, encodeSide_tP,
        repBit, ListBlank.append]
      exact win207_ff (l := encodeSide r) (r := encodeSide (peelP k l1)) (n := 2)
        (q := 4) (dR := true) (ls := []) (rs := [0, 1])
        (q' := 5) (dR' := true) (ls' := [1, 0]) (rs' := []) (by decide)
    | tZ k l1 =>
      cases k with
      | zero =>
        cases l1 with
        | nil =>
          simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by omega, ?_⟩
          simp only [encodeBase, encodeSide_pushZ, encodeSide, repBit, repP, ListBlank.append]
          exact win207 (bL := false) (bR := true) (l := encodeSide r) (r := default)
            (fun hc => nomatch hc) (fun _ => rfl) (n := 4) (q := 4) (dR := true)
            (ls := []) (rs := [0]) (q' := 3) (dR' := false) (ls' := [0]) (rs' := [0, 1]) (by decide)
        | tO k2 l2 =>
          simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by omega, ?_⟩
          simp only [encodeBase, encodeSide_pushO, encodeSide_pushZ, encodeSide_tZ, encodeSide_tO,
            peelZ, repBit, ListBlank.append]
          exact win207_ff (l := encodeSide r) (r := encodeSide (peelO k2 l2)) (n := 2)
            (q := 4) (dR := true) (ls := []) (rs := [0, 1])
            (q' := 5) (dR' := true) (ls' := [1, 0]) (rs' := []) (by decide)
        | tP k2 l2 =>
          simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by omega, ?_⟩
          simp only [encodeBase, encodeSide_pushO, encodeSide_pushZ, encodeSide_tZ, encodeSide_tP,
            peelZ, repBit, ListBlank.append]
          exact win207_ff (l := encodeSide r) (r := encodeSide (peelP k2 l2)) (n := 3)
            (q := 4) (dR := true) (ls := []) (rs := [0, 0, 1])
            (q' := 1) (dR' := false) (ls' := [1, 0]) (rs' := [0]) (by decide)
        | tZ k2 l2 =>
          cases k2 with
          | succ k2m =>
            simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨by omega, ?_⟩
            simp only [encodeBase, encodeSide_pushP, encodeSide_pushZ, encodeSide_tZ, peelZ,
              repBit, repP, ListBlank.append]
            exact win207_ff (l := encodeSide r) (r := encodeSide (peelZ k2m l2)) (n := 4)
              (q := 4) (dR := true) (ls := []) (rs := [0, 0, 0])
              (q' := 3) (dR' := false) (ls' := [0]) (rs' := [0, 1]) (by decide)
          | zero =>
            cases l2 with
            | nil =>
              simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨by omega, ?_⟩
              simp only [encodeBase, encodeSide_pushZ, encodeSide, repBit, repP, ListBlank.append]
              exact win207 (bL := false) (bR := true) (l := encodeSide r) (r := default)
                (fun hc => nomatch hc) (fun _ => rfl) (n := 4) (q := 4) (dR := true)
                (ls := []) (rs := [0, 0]) (q' := 3) (dR' := false)
                (ls' := [0]) (rs' := [0, 1]) (by decide)
            | tZ k3 l3 =>
              simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨by omega, ?_⟩
              simp only [encodeBase, encodeSide_pushP, encodeSide_pushZ, encodeSide_tZ, peelZ,
                repBit, repP, ListBlank.append]
              exact win207_ff (l := encodeSide r) (r := encodeSide (peelZ k3 l3)) (n := 4)
                (q := 4) (dR := true) (ls := []) (rs := [0, 0, 0])
                (q' := 3) (dR' := false) (ls' := [0]) (rs' := [0, 1]) (by decide)
            | tP k3 l3 =>
              simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨by omega, ?_⟩
              simp only [encodeBase, encodeSide_pushP, encodeSide_pushO, encodeSide_pushZ,
                encodeSide_tZ, encodeSide_tP, peelZ, repBit, repP, ListBlank.append]
              exact win207_ff (l := encodeSide r) (r := encodeSide (peelP k3 l3)) (n := 4)
                (q := 4) (dR := true) (ls := []) (rs := [0, 0, 0, 1])
                (q' := 3) (dR' := false) (ls' := [0]) (rs' := [0, 1, 1]) (by decide)
            | tO k3 l3 =>
              simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨by omega, ?_⟩
              simp only [encodeBase, encodeSide_pushO, encodeSide_pushZ, encodeSide_tZ,
                encodeSide_tO, peelZ, repBit, ListBlank.append]
              exact win207_ff (l := encodeSide r) (r := encodeSide (peelO k3 l3)) (n := 3)
                (q := 4) (dR := true) (ls := []) (rs := [0, 0, 1])
                (q' := 1) (dR' := false) (ls' := [1, 0]) (rs' := [0]) (by decide)
      | succ k1 =>
        cases k1 with
        | zero =>
          cases l1 with
          | nil =>
            simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨by omega, ?_⟩
            simp only [encodeBase, encodeSide_pushZ, encodeSide, repBit, repP, ListBlank.append]
            exact win207 (bL := false) (bR := true) (l := encodeSide r) (r := default)
              (fun hc => nomatch hc) (fun _ => rfl) (n := 4) (q := 4) (dR := true)
              (ls := []) (rs := [0, 0]) (q' := 3) (dR' := false)
              (ls' := [0]) (rs' := [0, 1]) (by decide)
          | tZ k2 l2 =>
            simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨by omega, ?_⟩
            simp only [encodeBase, encodeSide_pushP, encodeSide_pushZ, encodeSide_tZ, peelZ,
              repBit, repP, ListBlank.append]
            exact win207_ff (l := encodeSide r) (r := encodeSide (peelZ k2 l2)) (n := 4)
              (q := 4) (dR := true) (ls := []) (rs := [0, 0, 0])
              (q' := 3) (dR' := false) (ls' := [0]) (rs' := [0, 1]) (by decide)
          | tP k2 l2 =>
            simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨by omega, ?_⟩
            simp only [encodeBase, encodeSide_pushP, encodeSide_pushO, encodeSide_pushZ,
              encodeSide_tZ, encodeSide_tP, peelZ, repBit, repP, ListBlank.append]
            exact win207_ff (l := encodeSide r) (r := encodeSide (peelP k2 l2)) (n := 4)
              (q := 4) (dR := true) (ls := []) (rs := [0, 0, 0, 1])
              (q' := 3) (dR' := false) (ls' := [0]) (rs' := [0, 1, 1]) (by decide)
          | tO k2 l2 =>
            simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨by omega, ?_⟩
            simp only [encodeBase, encodeSide_pushO, encodeSide_pushZ, encodeSide_tZ,
              encodeSide_tO, peelZ, repBit, ListBlank.append]
            exact win207_ff (l := encodeSide r) (r := encodeSide (peelO k2 l2)) (n := 3)
              (q := 4) (dR := true) (ls := []) (rs := [0, 0, 1])
              (q' := 1) (dR' := false) (ls' := [1, 0]) (rs' := [0]) (by decide)
        | succ km =>
          simp only [stepBase, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by omega, ?_⟩
          simp only [encodeBase, encodeSide_pushP, encodeSide_pushZ, encodeSide_tZ, peelZ,
            repBit, repP, ListBlank.append]
          exact win207_ff (l := encodeSide r) (r := encodeSide (peelZ km l1)) (n := 4)
            (q := 4) (dR := true) (ls := []) (rs := [0, 0, 0])
            (q' := 3) (dR' := false) (ls' := [0]) (rs' := [0, 1]) (by decide)

theorem stepBase_reachesPlus {s s' : BaseState} {c : ℕ}
    (h : stepBase s = some (s', c)) :
    (encodeBase s) [tm207]⊢⁺ (encodeBase s') := by
  obtain ⟨hc, hreach⟩ := stepBase_sound s s' c h
  exact ReachesIn.to_plus hc hreach

theorem stepBase_none :
    ∀ (s : BaseState), stepBase s = none → (step tm207 (encodeBase s)).isNone := by
  rintro ⟨mode, l, r⟩ h
  cases mode with
  | mFwdA => cases r <;> simp [stepBase] at h
  | mFwdB =>
    cases r with
    | tZ k r1 =>
      cases k with
      | zero => cases r1 <;> simp [stepBase] at h
      | succ _ => simp [stepBase] at h
    | _ => simp [stepBase] at h
  | mRetC => cases l <;> simp [stepBase] at h
  | mRetF =>
    cases l with
    | tO k l1 =>
      simp only [encodeBase, encodeSide_tO, mkCfgL, ListBlank.head_cons, ListBlank.tail_cons]
      rfl
    | _ => simp [stepBase] at h
  | mRetD =>
    cases l with
    | tZ k l1 =>
      cases k with
      | zero =>
        cases l1 with
        | tZ k2 l2 =>
          cases k2 with
          | zero => cases l2 <;> simp [stepBase] at h
          | succ _ => simp [stepBase] at h
        | _ => simp [stepBase] at h
      | succ k1 =>
        cases k1 with
        | zero => cases l1 <;> simp [stepBase] at h
        | succ _ => simp [stepBase] at h
    | _ => simp [stepBase] at h

/-! ## 4. Kernel-Verified Blank-Tape Entry Proof for `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---` -/

private theorem init_eq_evalWin :
    (init ([] : List (Fin 2)) : Cfg (Fin 2) (Fin 6)) = evalWin default default 0 true [] [] := rfl

/-- `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---` enters `conj(⟨.mFwdB, .nil, .tP 2 .nil⟩)` in `6` steps. -/
theorem entry_172 :
    ReachesIn tm172 6 (init ([] : List (Fin 2)))
      (Counter.conjCfg sigma207To172 true (encodeBase ⟨.mFwdB, .nil, .tP 2 .nil⟩)) := by
  rw [init_eq_evalWin]
  exact checkWin_sound (M := tm172) (bL := true) (bR := true) (l := default) (r := default)
    (fun _ => rfl) (fun _ => rfl) 6 0 true [] [] 0 false [] [1, 0, 1, 0, 1] (by decide)

end BusyBeaver.M_1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LCHHH
