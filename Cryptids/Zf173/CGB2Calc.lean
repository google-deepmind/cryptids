/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.TuringMachine

/-!
# Constructive `C_NEQ + G_B2` Calculus & 3-Command Proof Enumerator (`Cryptids.Zf173.CGB2Calc`)

Pure `ℕ`-computable formalization of:
1. Cantor pairing `cPair`/`cUnpair` (`tri (x + y) + y`) with zero `Classical.choice`,
2. Exact 5-axiom Hilbert calculus `C_NEQ + G_B2` (`CGB2Proof`, `CGB2Inconsistent`) with **zero
   axioms (`[]`)**,
3. Exact 3-command proof enumerator (`cEnumStep`, `CEnumHalts`) and **constructive** bidirectional
   equivalence `cEnumHalts_iff_cGB2Inconsistent : CEnumHalts ↔ CGB2Inconsistent`
   (`permitted_axioms ⊆ ["propext", "Quot.sound"]`, no `Classical.choice` or `by_contra`).
-/

@[expose] public section

namespace ConjectureMachines.Zf173.CGB2Calc

open ZfcIndependentTm

/-! ## 1. Pure Computable Cantor Pairing (`tri (x + y) + y`) -/

def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + (n + 1)

theorem tri_zero : tri 0 = 0 := rfl

theorem tri_succ (n : ℕ) : tri (n + 1) = tri n + n + 1 := by
  simp only [tri]; omega

theorem le_tri (n : ℕ) : n ≤ tri n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [tri_succ]; omega

theorem tri_mono {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl 0
  | succ b ih =>
    by_cases hab : a ≤ b
    · have := ih hab; rw [tri_succ]; omega
    · have ha : a = b + 1 := by omega
      subst ha; exact Nat.le_refl _

/-- Cantor pairing matching `recordTree` (`cPair x y = tri (x + y) + y`). -/
def cPair (x y : ℕ) : ℕ := tri (x + y) + y

def cUnpairAux (k s : ℕ) : ℕ × ℕ :=
  if h : k ≤ s then (s - k, k)
  else cUnpairAux (k - (s + 1)) (s + 1)
termination_by k
decreasing_by omega

def cUnpair (n : ℕ) : ℕ × ℕ := cUnpairAux n 0
def cFst (n : ℕ) : ℕ := (cUnpair n).1
def cSnd (n : ℕ) : ℕ := (cUnpair n).2

private theorem cUnpairAux_step (k s : ℕ) :
    cUnpairAux (k + (s + 1)) s = cUnpairAux k (s + 1) := by
  rw [cUnpairAux, dite_eq_right (by omega)]
  have hsub : k + (s + 1) - (s + 1) = k := by omega
  rw [hsub]

private theorem cUnpairAux_tri_add (d s y : ℕ) (hy : y ≤ s + d) :
    cUnpairAux (tri (s + d) - tri s + y) s = (s + d - y, y) := by
  induction d generalizing s with
  | zero =>
    have h0 : tri (s + 0) - tri s + y = y := by simp
    rw [h0, cUnpairAux, dite_eq_left (by omega)]
    simp
  | succ d ih =>
    have h1 : s + (d + 1) = (s + 1) + d := by omega
    have h2 : tri (s + 1) = tri s + s + 1 := tri_succ s
    have h3 : tri (s + 1) ≤ tri ((s + 1) + d) := tri_mono (by omega)
    have htri : tri (s + (d + 1)) - tri s + y =
        (tri ((s + 1) + d) - tri (s + 1) + y) + (s + 1) := by
      rw [h1]; omega
    rw [htri, cUnpairAux_step, ih (s + 1) (by omega), h1]

@[simp]
theorem cUnpair_cPair (x y : ℕ) : cUnpair (cPair x y) = (x, y) := by
  unfold cUnpair cPair
  have h := cUnpairAux_tri_add (x + y) 0 y (by omega)
  simpa [tri_zero] using h

@[simp] theorem cFst_cPair (x y : ℕ) : cFst (cPair x y) = x := by simp [cFst]
@[simp] theorem cSnd_cPair (x y : ℕ) : cSnd (cPair x y) = y := by simp [cSnd]

private theorem cPair_cUnpairAux (k s : ℕ) :
    cPair (cUnpairAux k s).1 (cUnpairAux k s).2 = tri s + k := by
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    rw [cUnpairAux]
    by_cases hk : k ≤ s
    · rw [dite_eq_left hk]
      simp only [cPair]
      have hsum : s - k + k = s := by omega
      rw [hsum]
    · rw [dite_eq_right hk]
      have hlt : k - (s + 1) < k := by omega
      rw [ih (k - (s + 1)) hlt (s + 1), tri_succ]
      omega

@[simp]
theorem cPair_cUnpair (n : ℕ) : cPair (cUnpair n).1 (cUnpair n).2 = n := by
  have h := cPair_cUnpairAux n 0
  simpa [cUnpair, tri_zero] using h

@[simp]
theorem cPair_cFst_cSnd (n : ℕ) : cPair (cFst n) (cSnd n) = n :=
  cPair_cUnpair n

theorem left_le_cPair (x y : ℕ) : x ≤ cPair x y := by
  unfold cPair; have := le_tri (x + y); omega

theorem right_le_cPair (x y : ℕ) : y ≤ cPair x y := by
  unfold cPair; omega

theorem cPair_eq_zero_iff (x y : ℕ) : cPair x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hx := left_le_cPair x y
    have hy := right_le_cPair x y
    omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem cFst_le (n : ℕ) : cFst n ≤ n := by
  have h := left_le_cPair (cFst n) (cSnd n)
  rwa [cPair_cFst_cSnd] at h

theorem cSnd_le (n : ℕ) : cSnd n ≤ n := by
  have h := right_le_cPair (cFst n) (cSnd n)
  rwa [cPair_cFst_cSnd] at h

theorem cSnd_lt_of_pos {n : ℕ} (hn : 0 < n) : cSnd n < n := by
  have hre : cPair (cFst n) (cSnd n) = n := cPair_cFst_cSnd n
  unfold cPair at hre
  cases hs : cFst n + cSnd n with
  | zero =>
    have h0 : cSnd n = 0 := by omega
    rw [hs, h0, tri_zero] at hre
    omega
  | succ s =>
    rw [hs, tri_succ] at hre
    omega

/-! ## 2. Exact `C_NEQ + G_B2` Calculus (Zero Axioms `[]`) -/

def cI (a b : ℕ) : ℕ := 4 * cPair b a + 4
def cQ (x a : ℕ) : ℕ := 4 * cPair x a + 5
def cM (a b : ℕ) : ℕ := 4 * cPair b a + 6
def cE (a b : ℕ) : ℕ := 4 * cPair b a + 7
abbrev cF : ℕ := 2

def cAxA16 (a d h : ℕ) : ℕ :=
  cI (cQ h (cI (cI (cQ h a) cF) d)) (cI (cI (cQ h d) cF) a)

def cAxA5' (a d h : ℕ) : ℕ := cI (cQ d (cQ a h)) (cQ a (cQ d h))

def cAxA2 (d h : ℕ) : ℕ := cI (cQ h (cE d h)) cF

def cAxA7 (a d h u : ℕ) : ℕ := cI (cI (cI a u) d) (cI (cI d a) (cI h a))

def cVMQ (a d h : ℕ) : ℕ := cI (cM d h) (cQ a (cM d h))

def cA34Q (a d h : ℕ) : ℕ :=
  cI (cI (cQ a (cI (cM a h) (cM a d))) (cI (cQ a (cI (cM h a) (cM d a))) cF)) (cE d h)

def cHB (a h : ℕ) : ℕ :=
  cQ h (cI a (cI (cQ h (cI a (cM a h))) cF))

def cSubQ (a d h : ℕ) : ℕ := cQ a (cI (cM h a) (cM d a))

def cHS (a d h : ℕ) : ℕ :=
  cQ d (cI a (cI (cQ d (cI (cSubQ a d h) (cHB a h))) cF))

def cHP (a d h : ℕ) : ℕ := cQ h (cI (cHS a d h) (cM a h))

def cCoreQ (a d h : ℕ) : ℕ := cQ a (cI (cHB a h) (cI (cHP a d h) cF))

def cAxG (a d h : ℕ) : ℕ :=
  cI (cI (cVMQ a d h) (cI (cA34Q a d h) (cCoreQ a d h))) cF

/-- Hilbert derivability in `C_NEQ + G_B2` (exact axioms emitted by `recordMachine`). -/
inductive CGB2Proof : ℕ → Prop
  | ax0 : CGB2Proof 0
  | axA16 (a d h : ℕ) : CGB2Proof (cAxA16 a d h)
  | axA5' (a d h : ℕ) : CGB2Proof (cAxA5' a d h)
  | axA2 (d h : ℕ) : CGB2Proof (cAxA2 d h)
  | axA7 (a d h u : ℕ) (hu : u ≤ d) : CGB2Proof (cAxA7 a d h u)
  | axG (a d h : ℕ) (had : a ≠ d) (hah : a ≠ h) : CGB2Proof (cAxG a d h)
  | mp {a b : ℕ} : CGB2Proof (cI a b) → CGB2Proof a → CGB2Proof b
  | gen (d : ℕ) {a : ℕ} : CGB2Proof a → CGB2Proof (cQ d a)

/-- Refutability in `C_NEQ + G_B2`: derivability of halt code `1`. -/
def CGB2Inconsistent : Prop := CGB2Proof 1

/-- info: 'ConjectureMachines.Zf173.CGB2Calc.CGB2Inconsistent' does not depend on any axioms -/
#guard_msgs in
#print axioms CGB2Inconsistent

/-! ## 3. Exact 3-Command Proof Enumerator on `ℕ` -/

structure CMem : Type where
  t : ℕ
  w : ℕ
  d : ℕ
  h : ℕ
  deriving DecidableEq, Repr

structure CStore : Type where
  np : ℕ
  pl : ℕ
  mem : CMem
  deriving DecidableEq, Repr

inductive CCmd : Type
  | shift
  | mp (x : ℕ)
  | ax (a x y : ℕ)
  deriving DecidableEq, Repr

def cDecodeStep (code : ℕ) : CCmd × ℕ :=
  let tag := cFst code
  let rest := cSnd code
  if tag = 0 then (.shift, rest)
  else if tag = 1 then (.mp (cFst rest), cSnd rest)
  else (.ax (tag - 2) (cFst (cSnd rest)) (cFst rest), cSnd (cSnd rest))

def cStepCmd (cmd : CCmd) (m : CMem) : Option CMem :=
  match cmd with
  | .shift =>
    if m.t + m.h = 1 then none
    else some ⟨m.h, cSnd m.w, m.d, cFst m.w⟩
  | .mp x =>
    let d' := m.d + x
    if m.h = cI m.t d' then
      some ⟨d', cPair 0 m.w, d', 0⟩
    else
      some ⟨0, m.w, d', 0⟩
  | .ax a x y =>
    let u := m.d
    let d2 := u + x
    let h2 := m.h + y
    let w0 := cPair m.t m.w
    let w1 := cPair (cQ u m.h) w0
    let w2 := cPair (cAxA7 a d2 h2 u) w1
    let w3 := cPair (cAxA2 d2 h2) w2
    let w4 := cPair (cAxA5' a d2 h2) w3
    let w5 := cPair (cAxA16 a d2 h2) w4
    let t' := if a ≠ d2 ∧ a ≠ h2 then cAxG a d2 h2 else 0
    some ⟨t', w5, 0, 0⟩

def cStepPl (code : ℕ) (m : CMem) : Option (ℕ × CMem) :=
  let dec := cDecodeStep code
  match dec.1 with
  | .ax a x y =>
    match cStepCmd (.ax a x y) m with
    | none => none
    | some mem' =>
      if a = m.d + x then some (cSnd dec.2, ⟨0, mem'.w, cFst dec.2, 0⟩)
      else some (dec.2, mem')
  | cmd =>
    match cStepCmd cmd m with
    | none => none
    | some mem' => some (dec.2, mem')

def cEnumStep (st : CStore) : Option CStore :=
  let np' := if st.pl = 0 then st.np + 1 else st.np
  let code := if st.pl = 0 then st.np else st.pl - 1
  match cStepPl code st.mem with
  | none => none
  | some (pl', mem') => some ⟨np', pl', mem'⟩

def cInitStore : CStore := ⟨2, 0, ⟨0, 0, 0, 0⟩⟩

/-- Constructive halting predicate for the 3-command proof enumerator. -/
def CEnumHalts : Prop := ZfcIndependentTm.TM.Terminates cEnumStep cInitStore

/-! ## 4. Constructive Soundness (`CEnumHalts → CGB2Inconsistent`) -/

private inductive cStackValid : ℕ → Prop
  | zero : cStackValid 0
  | pair {x w : ℕ} : CGB2Proof x → cStackValid w → cStackValid (cPair x w)

private theorem cStackValid_unpair {w : ℕ} (hw : cStackValid w) :
    CGB2Proof (cFst w) ∧ cStackValid (cSnd w) := by
  cases hw with
  | zero =>
    have h0 : cPair 0 0 = 0 := rfl
    rw [← h0, cFst_cPair, cSnd_cPair]
    exact ⟨CGB2Proof.ax0, cStackValid.zero⟩
  | @pair x w' hx hw' =>
    rw [cFst_cPair, cSnd_cPair]
    exact ⟨hx, hw'⟩

private def cMemValid (m : CMem) : Prop :=
  CGB2Proof m.t ∧ CGB2Proof m.h ∧ cStackValid m.w

private theorem cStepCmd_preserves {cmd : CCmd} {m m' : CMem}
    (hm : cMemValid m) (hstep : cStepCmd cmd m = some m') : cMemValid m' := by
  rcases hm with ⟨ht, hh, hw⟩
  cases cmd with
  | shift =>
    simp only [cStepCmd] at hstep
    by_cases h1 : m.t + m.h = 1
    · rw [ite_eq_left h1] at hstep; cases hstep
    · rw [ite_eq_right h1] at hstep
      simp only [Option.some.injEq] at hstep; subst hstep
      rcases cStackValid_unpair hw with ⟨hf, hs⟩
      exact ⟨hh, hf, hs⟩
  | mp x =>
    simp only [cStepCmd] at hstep
    by_cases heq : m.h = cI m.t (m.d + x)
    · rw [ite_eq_left heq] at hstep
      simp only [Option.some.injEq] at hstep; subst hstep
      exact ⟨CGB2Proof.mp (heq ▸ hh) ht, CGB2Proof.ax0, cStackValid.pair CGB2Proof.ax0 hw⟩
    · rw [ite_eq_right heq] at hstep
      simp only [Option.some.injEq] at hstep; subst hstep
      exact ⟨CGB2Proof.ax0, CGB2Proof.ax0, hw⟩
  | ax a x y =>
    simp only [cStepCmd, Option.some.injEq] at hstep
    subst hstep
    dsimp only [cMemValid]
    have hw0 := cStackValid.pair ht hw
    have hw1 := cStackValid.pair (CGB2Proof.gen m.d hh) hw0
    have hw2 :=
      cStackValid.pair (CGB2Proof.axA7 a (m.d + x) (m.h + y) m.d (Nat.le_add_right m.d x)) hw1
    have hw3 := cStackValid.pair (CGB2Proof.axA2 (m.d + x) (m.h + y)) hw2
    have hw4 := cStackValid.pair (CGB2Proof.axA5' a (m.d + x) (m.h + y)) hw3
    have hw5 := cStackValid.pair (CGB2Proof.axA16 a (m.d + x) (m.h + y)) hw4
    refine ⟨?_, CGB2Proof.ax0, hw5⟩
    by_cases hne : a ≠ m.d + x ∧ a ≠ m.h + y
    · rw [ite_eq_left hne]; exact CGB2Proof.axG a (m.d + x) (m.h + y) hne.1 hne.2
    · rw [ite_eq_right hne]; exact CGB2Proof.ax0

private theorem cStepCmd_halt_inconsistent {cmd : CCmd} {m : CMem}
    (hm : cMemValid m) (hstep : cStepCmd cmd m = none) : CGB2Inconsistent := by
  rcases hm with ⟨ht, hh, _⟩
  cases cmd with
  | shift =>
    simp only [cStepCmd] at hstep
    by_cases heq : m.t + m.h = 1
    · have h1 : m.t = 1 ∨ m.h = 1 := by omega
      rcases h1 with h | h
      · change CGB2Proof 1; rwa [← h]
      · change CGB2Proof 1; rwa [← h]
    · rw [ite_eq_right heq] at hstep; cases hstep
  | mp x =>
    simp only [cStepCmd] at hstep
    by_cases heq : m.h = cI m.t (m.d + x)
    · rw [ite_eq_left heq] at hstep; cases hstep
    · rw [ite_eq_right heq] at hstep; cases hstep
  | ax a x y =>
    simp only [cStepCmd] at hstep
    cases hstep

private theorem cStepPl_preserves {code pl' : ℕ} {m m' : CMem}
    (hm : cMemValid m) (hstep : cStepPl code m = some (pl', m')) : cMemValid m' := by
  unfold cStepPl at hstep
  dsimp only at hstep
  cases hd : (cDecodeStep code).1 with
  | shift =>
    rw [hd] at hstep; dsimp only at hstep
    cases hc : cStepCmd .shift m with
    | none => rw [hc] at hstep; cases hstep
    | some mem' =>
      rw [hc] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨_, rfl⟩; exact cStepCmd_preserves hm hc
  | mp x =>
    rw [hd] at hstep; dsimp only at hstep
    cases hc : cStepCmd (.mp x) m with
    | none => rw [hc] at hstep; cases hstep
    | some mem' =>
      rw [hc] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨_, rfl⟩; exact cStepCmd_preserves hm hc
  | ax a x y =>
    rw [hd] at hstep; dsimp only at hstep
    cases hc : cStepCmd (.ax a x y) m with
    | none => rw [hc] at hstep; cases hstep
    | some mem' =>
      rw [hc] at hstep; dsimp only at hstep
      have hv := cStepCmd_preserves hm hc
      by_cases had : a = m.d + x
      · rw [ite_eq_left had] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨_, rfl⟩
        exact ⟨CGB2Proof.ax0, CGB2Proof.ax0, hv.2.2⟩
      · rw [ite_eq_right had] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨_, rfl⟩; exact hv

private theorem cStepPl_halt_inconsistent {code : ℕ} {m : CMem}
    (hm : cMemValid m) (hnone : cStepPl code m = none) : CGB2Inconsistent := by
  unfold cStepPl at hnone
  dsimp only at hnone
  cases hd : (cDecodeStep code).1 with
  | shift =>
    rw [hd] at hnone; dsimp only at hnone
    cases hc : cStepCmd .shift m with
    | none => exact cStepCmd_halt_inconsistent hm hc
    | some _ => rw [hc] at hnone; cases hnone
  | mp x =>
    rw [hd] at hnone; dsimp only at hnone
    cases hc : cStepCmd (.mp x) m with
    | none => exact cStepCmd_halt_inconsistent hm hc
    | some _ => rw [hc] at hnone; cases hnone
  | ax a x y =>
    rw [hd] at hnone; dsimp only at hnone
    cases hc : cStepCmd (.ax a x y) m with
    | none => exact cStepCmd_halt_inconsistent hm hc
    | some _ =>
      rw [hc] at hnone; dsimp only at hnone; by_cases had : a = m.d + x <;> simp [had] at hnone

theorem cGB2Inconsistent_of_cEnumHalts (h : CEnumHalts) : CGB2Inconsistent := by
  have haux : ∀ st : CStore, ZfcIndependentTm.TM.Terminates cEnumStep st →
      cMemValid st.mem → CGB2Inconsistent := by
    intro st hterm
    induction hterm with
    | @halt s hnone =>
      intro hvalid
      unfold cEnumStep at hnone
      dsimp only at hnone
      cases hc : cStepPl (if s.pl = 0 then s.np else s.pl - 1) s.mem with
      | none => exact cStepPl_halt_inconsistent hvalid hc
      | some res => rcases res with ⟨pl', mem'⟩; rw [hc] at hnone; cases hnone
    | @step s s' hstep _ ih =>
      intro hvalid
      unfold cEnumStep at hstep
      dsimp only at hstep
      cases hc : cStepPl (if s.pl = 0 then s.np else s.pl - 1) s.mem with
      | none => rw [hc] at hstep; cases hstep
      | some res =>
        rcases res with ⟨pl', mem'⟩
        rw [hc] at hstep
        simp only [Option.some.injEq] at hstep
        subst hstep
        exact ih (cStepPl_preserves hvalid hc)
  exact haux cInitStore h ⟨CGB2Proof.ax0, CGB2Proof.ax0, cStackValid.zero⟩

/-! ## 5. Constructive Completeness (`CGB2Inconsistent → CEnumHalts`) -/

def cWrapCmd : CCmd → ℕ → ℕ
  | .shift, tail => cPair 0 tail
  | .mp x, tail => cPair 1 (cPair x tail)
  | .ax a x y, tail => cPair (a + 2) (cPair y (cPair x tail))

def cConsCmd (cmd : CCmd) (tail : ℕ) : ℕ := cWrapCmd cmd tail + 1

def cEncodeWord : List CCmd → ℕ
  | [] => 0
  | c :: cs => cConsCmd c (cEncodeWord cs)

def cEncodeWordAt (d : ℕ) : List CCmd → ℕ
  | [] => 0
  | .shift :: cs => cConsCmd .shift (cEncodeWordAt d cs)
  | .mp x :: cs => cConsCmd (.mp x) (cEncodeWordAt (d + x) cs)
  | .ax a x y :: cs =>
    cConsCmd (.ax a x y) (if a = d + x then cPair 0 (cEncodeWordAt 0 cs) else cEncodeWordAt 0 cs)

private theorem cDecodeStep_wrapCmd (cmd : CCmd) (tail : ℕ) :
    cDecodeStep (cWrapCmd cmd tail) = (cmd, tail) := by
  cases cmd with
  | shift =>
    simp [cDecodeStep, cWrapCmd]
  | mp x =>
    simp [cDecodeStep, cWrapCmd]
  | ax a x y =>
    have h1 : a + 2 ≠ 1 := by omega
    have h2 : a + 2 - 2 = a := by omega
    simp [cDecodeStep, cWrapCmd, h1, h2]

def cRunCmds : List CCmd → CMem → Option CMem
  | [], m => some m
  | c :: cs, m =>
    match cStepCmd c m with
    | none => none
    | some m' => cRunCmds cs m'

private theorem cRunCmds_append (cs₁ cs₂ : List CCmd) (m : CMem) :
    cRunCmds (cs₁ ++ cs₂) m =
      match cRunCmds cs₁ m with
      | none => none
      | some m' => cRunCmds cs₂ m' := by
  induction cs₁ generalizing m with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, cRunCmds]
    cases cStepCmd c m with
    | none => rfl
    | some m' => exact ih m'

private def TailOk (cs : List CCmd) (m₀ m₁ : CMem) : Prop :=
  cRunCmds cs m₀ = none ∨ cRunCmds cs m₀ = some m₁

private theorem tailOk_nil (m : CMem) : TailOk [] m m := Or.inr rfl

private theorem tailOk_trans {cs₁ cs₂ : List CCmd} {m₀ m₁ m₂ : CMem}
    (h1 : TailOk cs₁ m₀ m₁) (h2 : TailOk cs₂ m₁ m₂) :
    TailOk (cs₁ ++ cs₂) m₀ m₂ := by
  rw [TailOk, cRunCmds_append]
  rcases h1 with h1 | h1
  · rw [h1]; exact Or.inl rfl
  · rw [h1]; exact h2

private theorem tailOk_cons_some {c : CCmd} {cs : List CCmd} {m₀ m₁ m₂ : CMem}
    (hs : cStepCmd c m₀ = some m₁) (ht : TailOk cs m₁ m₂) :
    TailOk (c :: cs) m₀ m₂ := by
  simpa [TailOk, cRunCmds, hs] using ht

private theorem tailOk_shift_step {cs : List CCmd} {t x w d h : ℕ} {m₂ : CMem}
    (ht : TailOk cs ⟨h, w, d, x⟩ m₂) :
    TailOk (.shift :: cs) ⟨t, cPair x w, d, h⟩ m₂ := by
  by_cases h1 : t + h = 1
  · left; simp [cRunCmds, cStepCmd, h1]
  · refine tailOk_cons_some ?_ ht
    simp [cStepCmd, h1]

private theorem tailOk_none_of_append {cs₁ cs₂ : List CCmd} {m₀ m₁ : CMem}
    (h1 : TailOk cs₁ m₀ m₁) (h2 : cRunCmds cs₂ m₁ = none) :
    cRunCmds (cs₁ ++ cs₂) m₀ = none := by
  rw [cRunCmds_append]
  rcases h1 with h1 | h1
  · rw [h1]
  · rw [h1]; exact h2

private theorem cQ_ne_cI (d h a b : ℕ) : cQ d h ≠ cI a b := by
  unfold cQ cI; omega

-- Proof-word compilation scheme (`cWordPA`, `cWordLA`, `cWordLRep`, and `J_i`-style
-- stack manipulation below) adapts the mathematical proof-word compilation method from
-- James Chang's `ZF192` (`zf192.tex`, Appendix A.4) to the 5-axiom `C_NEQ + G_B2` calculus.
private def cWordPA : List CCmd :=
  [.ax 0 0 0, .shift, .shift, .shift, .shift, .shift, .mp 0]

private theorem cWordPA_ok (t W d h : ℕ) :
    TailOk cWordPA ⟨t, W, d, h⟩ ⟨0, cPair t W, 0, 0⟩ := by
  unfold cWordPA
  refine tailOk_cons_some (m₁ := ⟨if 0 ≠ d + 0 ∧ 0 ≠ h + 0 then cAxG 0 (d + 0) (h + 0) else 0,
      cPair (cAxA16 0 (d + 0) (h + 0))
        (cPair (cAxA5' 0 (d + 0) (h + 0))
          (cPair (cAxA2 (d + 0) (h + 0))
            (cPair (cAxA7 0 (d + 0) (h + 0) d)
              (cPair (cQ d h) (cPair t W))))), 0, 0⟩) rfl ?_
  refine tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step
    (tailOk_shift_step ?_))))
  refine tailOk_cons_some (m₁ := ⟨0, cPair t W, 0, 0⟩) ?_ (tailOk_nil _)
  simp [cStepCmd, cQ_ne_cI]

private def cWordLA : List CCmd := cWordPA ++ [.shift, .shift]

private theorem cWordLA_ok (t x W d h : ℕ) :
    TailOk cWordLA ⟨t, cPair x W, d, h⟩ ⟨t, W, 0, x⟩ := by
  unfold cWordLA
  refine tailOk_trans (cWordPA_ok t (cPair x W) d h) ?_
  refine tailOk_shift_step (tailOk_shift_step (tailOk_nil _))

private def IsStackExt : ℕ → ℕ → ℕ → Prop
  | 0, W', W => W' = W
  | k + 1, W', W => ∃ x W₁, W' = cPair x W₁ ∧ IsStackExt k W₁ W

private theorem isStackExt_zero (W : ℕ) : IsStackExt 0 W W := rfl

private theorem isStackExt_cons {k W' W : ℕ} (x : ℕ) (h : IsStackExt k W' W) :
    IsStackExt (k + 1) (cPair x W') W := ⟨x, W', rfl, h⟩

private def cWordLRep : ℕ → List CCmd
  | 0 => []
  | k + 1 => cWordLA ++ cWordLRep k

private theorem cWordLRep_ok (k : ℕ) :
    ∀ W' W t d h : ℕ, IsStackExt k W' W →
      ∃ d' h' : ℕ, TailOk (cWordLRep k) ⟨t, W', d, h⟩ ⟨t, W, d', h'⟩ := by
  induction k with
  | zero =>
    intro W' W t d h heq
    subst heq
    exact ⟨d, h, tailOk_nil _⟩
  | succ k ih =>
    intro W' W t d h ⟨x, W₁, hW', hext⟩
    subst hW'
    rcases ih W₁ W t 0 x hext with ⟨d', h', hrun⟩
    exact ⟨d', h', tailOk_trans (cWordLA_ok t x W₁ d h) hrun⟩

private theorem cWordPop_ok (k W' x W t d h : ℕ) (hext : IsStackExt k W' (cPair x W)) :
    TailOk (cWordLRep k ++ cWordLA) ⟨t, W', d, h⟩ ⟨t, W, 0, x⟩ := by
  rcases cWordLRep_ok k W' (cPair x W) t d h hext with ⟨d', h', h1⟩
  exact tailOk_trans h1 (cWordLA_ok t x W d' h')

private theorem cWordAx_ok (a d₀ h₀ u₀ : ℕ) (hu : u₀ ≤ d₀) :
    ∃ cs : List CCmd, ∀ W : ℕ,
      let w0 := cPair 0 W
      let w1 := cPair (cQ u₀ 0) w0
      let w2 := cPair (cAxA7 a d₀ h₀ u₀) w1
      let w3 := cPair (cAxA2 d₀ h₀) w2
      let w4 := cPair (cAxA5' a d₀ h₀) w3
      let w5 := cPair (cAxA16 a d₀ h₀) w4
      let t' := if a ≠ d₀ ∧ a ≠ h₀ then cAxG a d₀ h₀ else 0
      TailOk cs ⟨0, W, 0, 0⟩ ⟨t', w5, 0, 0⟩ := by
  by_cases hu0 : u₀ = 0
  · subst hu0
    refine ⟨[.ax a d₀ h₀], fun W => ?_⟩
    exact tailOk_cons_some (by simp [cStepCmd]) (tailOk_nil _)
  · have hne : (0 : ℕ) ≠ cI 0 u₀ := by
      unfold cI; have := left_le_cPair u₀ 0; omega
    have hadd : u₀ + (d₀ - u₀) = d₀ := by omega
    refine ⟨[.mp u₀, .ax a (d₀ - u₀) h₀], fun W => ?_⟩
    refine tailOk_cons_some (m₁ := ⟨0, W, u₀, 0⟩) (by simp [cStepCmd, hne]) ?_
    exact tailOk_cons_some (by simp [cStepCmd, hadd]) (tailOk_nil _)

private theorem compile_cGB2Proof {φ : ℕ} (h : CGB2Proof φ) :
    ∃ (cs : List CCmd) (k : ℕ), ∀ W : ℕ, ∃ W' h' : ℕ,
      IsStackExt k W' W ∧ TailOk cs ⟨0, W, 0, 0⟩ ⟨φ, W', 0, h'⟩ := by
  induction h with
  | ax0 =>
    exact ⟨[], 0, fun W => ⟨W, 0, isStackExt_zero W, tailOk_nil _⟩⟩
  | axA2 d h =>
    rcases cWordAx_ok 0 d h 0 (Nat.zero_le d) with ⟨wax, hwax⟩
    refine ⟨wax ++ [.shift, .shift, .shift, .shift], 2, fun W => ?_⟩
    refine ⟨cPair (cQ 0 0) (cPair 0 W), cAxA7 0 d h 0,
      isStackExt_cons _ (isStackExt_cons _ (isStackExt_zero W)), ?_⟩
    exact tailOk_trans (hwax W)
      (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_nil _)))))
  | axA5' a d h =>
    rcases cWordAx_ok a d h 0 (Nat.zero_le d) with ⟨wax, hwax⟩
    refine ⟨wax ++ [.shift, .shift, .shift], 3, fun W => ?_⟩
    refine ⟨cPair (cAxA7 a d h 0) (cPair (cQ 0 0) (cPair 0 W)), cAxA2 d h,
      isStackExt_cons _ (isStackExt_cons _ (isStackExt_cons _ (isStackExt_zero W))), ?_⟩
    exact tailOk_trans (hwax W)
      (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_nil _))))
  | axA16 a d h =>
    rcases cWordAx_ok a d h 0 (Nat.zero_le d) with ⟨wax, hwax⟩
    refine ⟨wax ++ [.shift, .shift], 4, fun W => ?_⟩
    refine ⟨cPair (cAxA2 d h) (cPair (cAxA7 a d h 0) (cPair (cQ 0 0) (cPair 0 W))), cAxA5' a d h,
      isStackExt_cons _ (isStackExt_cons _ (isStackExt_cons _ (isStackExt_cons _
        (isStackExt_zero W)))), ?_⟩
    exact tailOk_trans (hwax W) (tailOk_shift_step (tailOk_shift_step (tailOk_nil _)))
  | axA7 a d h u hu =>
    rcases cWordAx_ok a d h u hu with ⟨wax, hwax⟩
    refine ⟨wax ++ [.shift, .shift, .shift, .shift, .shift], 1, fun W => ?_⟩
    refine ⟨cPair 0 W, cQ u 0, isStackExt_cons _ (isStackExt_zero W), ?_⟩
    exact tailOk_trans (hwax W)
      (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step
        (tailOk_shift_step (tailOk_nil _))))))
  | axG a d h had hah =>
    rcases cWordAx_ok a d h 0 (Nat.zero_le d) with ⟨wax, hwax⟩
    refine ⟨wax, 6, fun W => ?_⟩
    refine ⟨cPair (cAxA16 a d h) (cPair (cAxA5' a d h) (cPair (cAxA2 d h)
        (cPair (cAxA7 a d h 0) (cPair (cQ 0 0) (cPair 0 W))))), 0,
      isStackExt_cons _ (isStackExt_cons _ (isStackExt_cons _ (isStackExt_cons _
        (isStackExt_cons _ (isStackExt_cons _ (isStackExt_zero W)))))), ?_⟩
    have hw := hwax W
    dsimp only at hw
    rw [ite_eq_left ⟨had, hah⟩] at hw
    exact hw
  | @mp a b _ _ ih1 ih2 =>
    rcases ih1 with ⟨w₁, k₁, hw1⟩
    rcases ih2 with ⟨w₂, k₂, hw2⟩
    refine ⟨w₁ ++ cWordPA ++ w₂ ++ (cWordLRep k₂ ++ cWordLA) ++ [.mp b] ++ cWordPA ++ [.shift,
      .shift],
      k₁, fun W => ?_⟩
    rcases hw1 W with ⟨W₁, h₁, hext1, hrun1⟩
    rcases hw2 (cPair (cI a b) W₁) with ⟨W₂, h₂, hext2, hrun2⟩
    refine ⟨W₁, 0, hext1, ?_⟩
    have hA := tailOk_trans hrun1 (cWordPA_ok (cI a b) W₁ 0 h₁)
    have hB := tailOk_trans hA hrun2
    have hC := tailOk_trans hB (cWordPop_ok k₂ W₂ (cI a b) W₁ a 0 h₂ hext2)
    have hD : TailOk [.mp b] ⟨a, W₁, 0, cI a b⟩ ⟨b, cPair 0 W₁, b, 0⟩ :=
      tailOk_cons_some (by simp [cStepCmd]) (tailOk_nil _)
    have hE := tailOk_trans hC hD
    have hF := tailOk_trans hE (cWordPA_ok b (cPair 0 W₁) b 0)
    exact tailOk_trans hF (tailOk_shift_step (tailOk_shift_step (tailOk_nil _)))
  | @gen d a _ ih =>
    rcases ih with ⟨wa, ka, hwa⟩
    let wq : List CCmd := [.shift, .ax 0 0 0, .shift, .shift, .shift, .shift, .shift, .shift]
    let wpre : List CCmd := if d = 0 then wq else .mp d :: wq
    refine ⟨wa ++ cWordPA ++ wpre, ka, fun W => ?_⟩
    rcases hwa W with ⟨W₁, h₁, hext1, hrun1⟩
    refine ⟨W₁, 0, hext1, ?_⟩
    have hA := tailOk_trans hrun1 (cWordPA_ok a W₁ 0 h₁)
    have hq : TailOk wq ⟨0, cPair a W₁, d, 0⟩ ⟨cQ d a, W₁, 0, 0⟩ := by
      refine tailOk_shift_step ?_
      refine tailOk_cons_some (m₁ := ⟨if 0 ≠ d + 0 ∧ 0 ≠ a + 0 then cAxG 0 (d + 0) (a + 0) else 0,
        cPair (cAxA16 0 (d + 0) (a + 0))
          (cPair (cAxA5' 0 (d + 0) (a + 0))
            (cPair (cAxA2 (d + 0) (a + 0))
              (cPair (cAxA7 0 (d + 0) (a + 0) d)
                (cPair (cQ d a) (cPair 0 W₁))))), 0, 0⟩) rfl ?_
      exact tailOk_shift_step (tailOk_shift_step (tailOk_shift_step
        (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_nil _))))))
    have hpre : TailOk wpre ⟨0, cPair a W₁, 0, 0⟩ ⟨cQ d a, W₁, 0, 0⟩ := by
      by_cases hd0 : d = 0
      · subst hd0; simpa [wpre] using hq
      · have hne : (0 : ℕ) ≠ cI 0 d := by
          unfold cI; have := left_le_cPair d 0; omega
        simp only [wpre, ite_eq_right hd0]
        refine tailOk_cons_some (m₁ := ⟨0, cPair a W₁, d, 0⟩) (by simp [cStepCmd, hne]) hq
    exact tailOk_trans hA hpre

private theorem terminates_of_cRunCmds_none (cs : List CCmd) (np : ℕ) (m : CMem)
    (hnone : cRunCmds cs m = none) :
    ZfcIndependentTm.TM.Terminates cEnumStep ⟨np, cEncodeWordAt m.d cs, m⟩ := by
  induction cs generalizing m with
  | nil => simp [cRunCmds] at hnone
  | cons c cs ih =>
    cases c with
    | shift =>
      have hne0 : cEncodeWordAt m.d (.shift :: cs) ≠ 0 := by
        simp only [cEncodeWordAt, cConsCmd]; omega
      have hsub : cEncodeWordAt m.d (.shift :: cs) - 1 = cWrapCmd .shift (cEncodeWordAt m.d cs) :=
        by
        simp only [cEncodeWordAt, cConsCmd]; omega
      simp only [cRunCmds] at hnone
      cases hs : cStepCmd .shift m with
      | none =>
        refine ZfcIndependentTm.TM.Terminates.halt ?_
        unfold cEnumStep cStepPl
        simp only [hne0, ↓reduceIte, hsub, cDecodeStep_wrapCmd, hs]
      | some m' =>
        rw [hs] at hnone
        have hd_eq : m'.d = m.d := by
          dsimp only [cStepCmd] at hs; by_cases h1 : m.t + m.h = 1
          · rw [ite_eq_left h1] at hs; cases hs
          · rw [ite_eq_right h1] at hs; simp only [Option.some.injEq] at hs; subst hs; rfl
        have hrec : ZfcIndependentTm.TM.Terminates cEnumStep ⟨np, cEncodeWordAt m.d cs, m'⟩ := by
          rw [← hd_eq]; exact ih m' hnone
        refine ZfcIndependentTm.TM.Terminates.step ?_ hrec
        unfold cEnumStep cStepPl
        simp only [hne0, ↓reduceIte, hsub, cDecodeStep_wrapCmd, hs]
    | mp x =>
      have hne0 : cEncodeWordAt m.d (.mp x :: cs) ≠ 0 := by
        simp only [cEncodeWordAt, cConsCmd]; omega
      have hsub : cEncodeWordAt m.d (.mp x :: cs) - 1 = cWrapCmd (.mp
        x) (cEncodeWordAt (m.d + x) cs) := by
        simp only [cEncodeWordAt, cConsCmd]; omega
      simp only [cRunCmds] at hnone
      cases hs : cStepCmd (.mp x) m with
      | none =>
        refine ZfcIndependentTm.TM.Terminates.halt ?_
        unfold cEnumStep cStepPl
        simp only [hne0, ↓reduceIte, hsub, cDecodeStep_wrapCmd, hs]
      | some m' =>
        rw [hs] at hnone
        have hd_eq : m'.d = m.d + x := by
          dsimp only [cStepCmd] at hs; by_cases h1 : m.h = cI m.t (m.d + x)
          · rw [ite_eq_left h1] at hs; simp only [Option.some.injEq] at hs; subst hs; rfl
          · rw [ite_eq_right h1] at hs; simp only [Option.some.injEq] at hs; subst hs; rfl
        have hrec : ZfcIndependentTm.TM.Terminates cEnumStep ⟨np, cEncodeWordAt (m.d + x) cs, m'⟩ :=
          by
          rw [← hd_eq]; exact ih m' hnone
        refine ZfcIndependentTm.TM.Terminates.step ?_ hrec
        unfold cEnumStep cStepPl
        simp only [hne0, ↓reduceIte, hsub, cDecodeStep_wrapCmd, hs]
    | ax a x y =>
      let tail := if a = m.d + x then cPair 0 (cEncodeWordAt 0 cs) else cEncodeWordAt 0 cs
      have hne0 : cEncodeWordAt m.d (.ax a x y :: cs) ≠ 0 := by
        simp only [cEncodeWordAt, cConsCmd]; omega
      have hsub : cEncodeWordAt m.d (.ax a x y :: cs) - 1 = cWrapCmd (.ax a x y) tail := by
        simp only [cEncodeWordAt, cConsCmd, tail]; omega
      simp only [cRunCmds] at hnone
      cases hs : cStepCmd (.ax a x y) m with
      | none =>
        refine ZfcIndependentTm.TM.Terminates.halt ?_
        unfold cEnumStep cStepPl
        simp only [hne0, ↓reduceIte, hsub, cDecodeStep_wrapCmd, hs]
      | some m' =>
        rw [hs] at hnone
        have hm' : m'.d = 0 ∧ m'.h = 0 ∧ (a = m.d + x → m'.t = 0) := by
          dsimp only [cStepCmd] at hs; simp only [Option.some.injEq] at hs; subst hs
          refine ⟨rfl, rfl, fun had => ?_⟩
          simp [had]
        have hrec : ZfcIndependentTm.TM.Terminates cEnumStep ⟨np, cEncodeWordAt 0 cs, m'⟩ := by
          rw [← hm'.1]; exact ih m' hnone
        refine ZfcIndependentTm.TM.Terminates.step ?_ hrec
        unfold cEnumStep cStepPl
        simp only [hne0, ↓reduceIte, hsub, cDecodeStep_wrapCmd, hs]
        by_cases had : a = m.d + x
        · simp only [had, ↓reduceIte, tail, cFst_cPair, cSnd_cPair]
          cases m' with
          | mk mt mw md mh =>
            dsimp only at hm'
            rw [hm'.2.2 had, hm'.1, hm'.2.1]
        · simp only [had, ↓reduceIte, tail]

private theorem cDecodeStep_snd_le (code : ℕ) : (cDecodeStep code).2 ≤ code := by
  unfold cDecodeStep
  dsimp only
  by_cases h0 : cFst code = 0
  · rw [ite_eq_left h0]; exact cSnd_le code
  · rw [ite_eq_right h0]
    by_cases h1 : cFst code = 1
    · rw [ite_eq_left h1]; exact Nat.le_trans (cSnd_le (cSnd code)) (cSnd_le code)
    · rw [ite_eq_right h1]
      exact Nat.le_trans (cSnd_le (cSnd (cSnd code))) (Nat.le_trans (cSnd_le (cSnd code))
        (cSnd_le code))

private theorem cStepPl_snd_le {code pl' : ℕ} {m m' : CMem}
    (h : cStepPl code m = some (pl', m')) : pl' ≤ code := by
  unfold cStepPl at h
  dsimp only at h
  cases hd : (cDecodeStep code).1 with
  | shift =>
    rw [hd] at h; dsimp only at h
    cases hc : cStepCmd .shift m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact cDecodeStep_snd_le code
  | mp x =>
    rw [hd] at h; dsimp only at h
    cases hc : cStepCmd (.mp x) m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact cDecodeStep_snd_le code
  | ax a x y =>
    rw [hd] at h; dsimp only at h
    cases hc : cStepCmd (.ax a x y) m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; dsimp only at h
      by_cases had : a = m.d + x
      · rw [ite_eq_left had] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact Nat.le_trans (cSnd_le _) (cDecodeStep_snd_le code)
      · rw [ite_eq_right had] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩; exact cDecodeStep_snd_le code

private theorem cEnum_drain_pl (pl np : ℕ) (m : CMem) :
    ZfcIndependentTm.TM.Terminates cEnumStep ⟨np, pl, m⟩ ∨
    ∃ m' : CMem, (ZfcIndependentTm.TM.Terminates cEnumStep ⟨np, 0, m'⟩ →
      ZfcIndependentTm.TM.Terminates cEnumStep ⟨np, pl, m⟩) := by
  induction pl using Nat.strongRecOn generalizing m with
  | ind pl ih =>
    cases pl with
    | zero => exact Or.inr ⟨m, id⟩
    | succ pl' =>
      cases hst : cEnumStep ⟨np, pl' + 1, m⟩ with
      | none => exact Or.inl (ZfcIndependentTm.TM.Terminates.halt hst)
      | some st' =>
        have hst_eq : st'.np = np ∧ st'.pl ≤ pl' := by
          unfold cEnumStep at hst
          dsimp only at hst
          have hne0 : pl' + 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte, Nat.add_sub_cancel] at hst
          cases hc : cStepPl pl' m with
          | none => rw [hc] at hst; cases hst
          | some res =>
            rcases res with ⟨pl1, mem'⟩
            rw [hc] at hst
            simp only [Option.some.injEq] at hst
            subst hst
            exact ⟨rfl, cStepPl_snd_le hc⟩
        rcases st' with ⟨np1, pl1, m1⟩
        dsimp only at hst_eq
        rcases hst_eq with ⟨rfl, hle⟩
        rcases ih pl1 (by omega) m1 with ht | ⟨m', hrec⟩
        · exact Or.inl (ZfcIndependentTm.TM.Terminates.step hst ht)
        · exact Or.inr ⟨m', fun h => ZfcIndependentTm.TM.Terminates.step hst (hrec h)⟩

private theorem cEnum_reaches_or_halts (target : ℕ) (htgt : 2 ≤ target) :
    CEnumHalts ∨
    ∃ m₀ : CMem, (ZfcIndependentTm.TM.Terminates cEnumStep ⟨target, 0, m₀⟩ → CEnumHalts) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htgt
  induction d with
  | zero => exact Or.inr ⟨⟨0, 0, 0, 0⟩, id⟩
  | succ d ih =>
    rcases ih (by omega) with hhalt | ⟨m₀, hto⟩
    · exact Or.inl hhalt
    · cases hst : cEnumStep ⟨2 + d, 0, m₀⟩ with
      | none => exact Or.inl (hto (ZfcIndependentTm.TM.Terminates.halt hst))
      | some st' =>
        have hnp : st'.np = 2 + (d + 1) := by
          unfold cEnumStep at hst
          dsimp only at hst
          simp only [↓reduceIte] at hst
          cases hc : cStepPl (2 + d) m₀ with
          | none => rw [hc] at hst; cases hst
          | some res =>
            rcases res with ⟨pl1, mem'⟩
            rw [hc] at hst
            simp only [Option.some.injEq] at hst
            subst hst
            dsimp only
            omega
        rcases st' with ⟨np1, pl1, m1⟩
        dsimp only at hnp
        subst hnp
        rcases cEnum_drain_pl pl1 (2 + (d + 1)) m1 with ht | ⟨m', hrec⟩
        · exact Or.inl (hto (ZfcIndependentTm.TM.Terminates.step hst ht))
        · exact Or.inr ⟨m', fun h => hto (ZfcIndependentTm.TM.Terminates.step hst (hrec h))⟩

theorem cEnumHalts_of_cGB2Inconsistent (hinc : CGB2Inconsistent) : CEnumHalts := by
  rcases compile_cGB2Proof hinc with ⟨wproof, _, hrun_proof⟩
  let w_main : List CCmd := wproof ++ cWordPA ++ [.shift, .shift]
  let w_reset : List CCmd := [.shift, .shift, .shift, .shift, .shift, .mp 0] ++ w_main
  let N : ℕ := cWrapCmd (.ax 0 1 0) (cEncodeWordAt 0 w_reset)
  have hN_ge : 2 ≤ N := by
    have hwe : 1 ≤ cEncodeWordAt 0 w_reset := by simp [w_reset, cEncodeWordAt, cConsCmd]
    have hp1 : 1 ≤ cPair 1 (cEncodeWordAt 0 w_reset) := Nat.le_trans hwe (right_le_cPair 1 _)
    have hp2 : 1 ≤ cPair 0 (cPair 1 (cEncodeWordAt 0 w_reset)) :=
      Nat.le_trans hp1 (right_le_cPair 0 _)
    have htri : tri 3 ≤ tri (2 + cPair 0 (cPair 1 (cEncodeWordAt 0 w_reset))) := tri_mono (by omega)
    have h3 : tri 3 = 6 := rfl
    change 2 ≤ tri (2 + cPair 0 (cPair 1 (cEncodeWordAt 0 w_reset))) +
      cPair 0 (cPair 1 (cEncodeWordAt 0 w_reset))
    omega
  rcases cEnum_reaches_or_halts N hN_ge with hhalt | ⟨m₀, hto⟩
  · exact hhalt
  · apply hto
    let m_ax : CMem :=
      ⟨if 0 ≠ m₀.d + 1 ∧ 0 ≠ m₀.h + 0 then cAxG 0 (m₀.d + 1) (m₀.h + 0) else 0,
        cPair (cAxA16 0 (m₀.d + 1) (m₀.h + 0))
          (cPair (cAxA5' 0 (m₀.d + 1) (m₀.h + 0))
            (cPair (cAxA2 (m₀.d + 1) (m₀.h + 0))
              (cPair (cAxA7 0 (m₀.d + 1) (m₀.h + 0) m₀.d)
                (cPair (cQ m₀.d m₀.h) (cPair m₀.t m₀.w))))),
        0, 0⟩
    have hstep0 : cEnumStep ⟨N, 0, m₀⟩ = some ⟨N + 1, cEncodeWordAt 0 w_reset, m_ax⟩ := by
      have hne : (0 : ℕ) ≠ m₀.d + 1 := by omega
      unfold cEnumStep cStepPl
      simp only [↓reduceIte, N, cDecodeStep_wrapCmd, cStepCmd, hne]; rfl
    refine ZfcIndependentTm.TM.Terminates.step hstep0 ?_
    refine terminates_of_cRunCmds_none w_reset (N + 1) m_ax ?_
    rcases hrun_proof (cPair m₀.t m₀.w) with ⟨W', h', _, hpr⟩
    have hhalt_end : cRunCmds [.shift, .shift] ⟨0, cPair 1 W', 0, 0⟩ = none := by
      simp [cRunCmds, cStepCmd]
    have hmain_none : cRunCmds w_main ⟨0, cPair m₀.t m₀.w, 0, 0⟩ = none := by
      have h1 : TailOk (wproof ++ cWordPA) ⟨0, cPair m₀.t m₀.w, 0, 0⟩ ⟨0, cPair 1 W', 0, 0⟩ :=
        tailOk_trans hpr (cWordPA_ok 1 W' 0 h')
      exact tailOk_none_of_append h1 hhalt_end
    have hpre_ok : TailOk [.shift, .shift, .shift, .shift, .shift, .mp 0] m_ax
        ⟨0, cPair m₀.t m₀.w, 0, 0⟩ := by
      refine tailOk_shift_step (tailOk_shift_step (tailOk_shift_step
        (tailOk_shift_step (tailOk_shift_step ?_))))
      exact tailOk_cons_some (by simp [cStepCmd, cQ_ne_cI]) (tailOk_nil _)
    exact tailOk_none_of_append hpre_ok hmain_none

theorem cEnumHalts_iff_cGB2Inconsistent : CEnumHalts ↔ CGB2Inconsistent :=
  ⟨cGB2Inconsistent_of_cEnumHalts, cEnumHalts_of_cGB2Inconsistent⟩

/-- info: 'ConjectureMachines.Zf173.CGB2Calc.cEnumHalts_iff_cGB2Inconsistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cEnumHalts_iff_cGB2Inconsistent

end ConjectureMachines.Zf173.CGB2Calc
