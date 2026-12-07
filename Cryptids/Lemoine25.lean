/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Goldbach21
public import Cryptids.ErdosTernary14

/-!
# Lemoine25

The 25-state binary Turing machine `lemoine_25` halts on the blank tape if and only if
Lemoine's conjecture is false: there exists an odd integer `n ≥ 7` that cannot be written as
`p + 2 * q` with `p` and `q` prime.

## Architecture

1. **Kernel State Numbering (`raw25`)**: Swapping states `0 ↔ 7` in `lemoine25` restores the
   14-state single-zero-safe primality kernel (`states 0..13`) of `Goldbach19`, with the
   `0`-entries of states `4` and `9` changed and composite exit `(10, 0)` routed to `18`.
   Starting on the blank tape in kernel state `7` reaches `pairCfg 3 2` (`n = 7`) in 74 steps.
2. **4-State Composite Step + Rewind (`states 15..19`)**: From either composite `p` or composite
   `q`, steps `(p, q)` to `(p - 2, q + 1)` at `14`, preserving `p + 2 * q = n`. For `p = 1`, the
   kernel halts in 2 steps at `(2, 0)`.
3. **5-State Double-Prime Advance (`states 20..24`)**: From `(14, 0)` when both `p` and `q` are
   prime, rewrites the tape in states `20..24` and finishes through the kernel and `cmp_p_entry`
   to reach `pairCfg (p + 2 * q - 2) 2`, advancing `n` to `n + 2`.
-/

@[expose] public section

namespace ConjectureMachines.Lemoine25

open Turing (Dir)
open StateTransition
open ErdosTernary15 (B0 B0_cons_zero nSteps nSteps_zero nSteps_succ nSteps_reaches
  nSteps_bind_eq step_one reaches_imp_nSteps nSteps_eq_none_of_step_none)
open ErdosTernary14 (ones ones_succ' ones_add)
open Goldbach21 (NoFactorFrom IsPrime)

local notation "mkL" => ErdosTernary15.Tape.mkL

private theorem nSteps_eval_dom {M : Machine 25 2} {n : ℕ} {c c' : Cfg 25 2}
    (h : nSteps M n c = some c') :
    (eval (step M) c).Dom ↔ (eval (step M) c').Dom := by
  rw [reaches_eval' (nSteps_reaches h)]

private def zeros : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, X => X
  | k + 1, X => (zeros k X).cons 0

private theorem zeros_zero (X : ListBlank (Fin 2)) : zeros 0 X = X := rfl

private theorem zeros_succ (k : ℕ) (X : ListBlank (Fin 2)) :
    zeros (k + 1) X = (zeros k X).cons 0 := rfl

private theorem zeros_add (a b : ℕ) (X : ListBlank (Fin 2)) :
    zeros (a + b) X = zeros a (zeros b X) := by
  induction a with
  | zero => simp [zeros_zero]
  | succ a ih => rw [Nat.succ_add, zeros_succ, zeros_succ, ih]

private theorem zeros_succ_right (k : ℕ) (X : ListBlank (Fin 2)) :
    zeros (k + 1) X = zeros k (X.cons 0) := by
  rw [zeros_add]; rfl

private theorem ones_zero (X : ListBlank (Fin 2)) : ones 0 X = X := rfl

private theorem ones_succ (k : ℕ) (X : ListBlank (Fin 2)) :
    ones (k + 1) X = (ones k X).cons 1 := rfl

/-- 25-state Lemoine machine (`lemoine_25`). -/
abbrev lemoine25 : Machine 25 2 := Machines.lemoine25

/-- Internal copy of `lemoine25` with states `0` and `7` swapped so `0..13` matches `Goldbach19`. -/
def raw25 : Machine 25 2 := Machine.ofRows [
  [some (1, .left, 10), some (1, .left, 0)],
  [some (0, .right, 12), some (0, .left, 1)],
  [none, some (1, .right, 3)],
  [some (0, .right, 14), some (0, .left, 4)],
  [some (0, .right, 9), some (1, .left, 13)],
  [some (1, .right, 12), some (0, .left, 5)],
  [some (1, .right, 6), some (0, .right, 7)],
  [some (1, .right, 8), some (1, .right, 7)],
  [some (0, .left, 0), some (0, .left, 11)],
  [some (0, .right, 15), some (1, .right, 2)],
  [some (1, .right, 18), some (1, .right, 9)],
  [some (1, .left, 5), some (1, .left, 11)],
  [some (0, .right, 6), some (1, .left, 1)],
  [some (0, .left, 1), some (0, .left, 13)],
  [some (0, .left, 20), some (0, .right, 9)],
  [some (0, .left, 3), some (0, .right, 17)],
  [some (0, .right, 3), some (0, .left, 19)],
  [some (0, .right, 18), some (1, .right, 17)],
  [some (1, .left, 16), some (1, .left, 18)],
  [some (0, .right, 14), some (1, .left, 19)],
  [some (1, .left, 20), some (1, .left, 21)],
  [some (0, .right, 23), some (1, .right, 22)],
  [some (1, .left, 20), some (0, .right, 22)],
  [some (0, .right, 24), some (1, .right, 23)],
  [some (1, .left, 24), some (0, .left, 0)]
]

/-- Involution swapping states `0` and `7`. -/
def swap07 (q : Fin 25) : Fin 25 :=
  if q = 0 then 7 else if q = 7 then 0 else q

theorem transition_swap07 (q : Fin 25) (a : Fin 2) :
    lemoine25.transition (swap07 q) a =
      (raw25.transition q a).map fun t => (t.1, t.2.1, swap07 t.2.2) := by
  revert q a; decide

theorem step_swap07 (q : Fin 25) (T : Tape (Fin 2)) :
    step lemoine25 ⟨swap07 q, T⟩ =
      (step raw25 ⟨q, T⟩).map fun c => ⟨swap07 c.state, c.tape⟩ := by
  simp only [step, transition_swap07, Option.map_map]
  rcases raw25.transition q T.head with _ | ⟨a, d, q'⟩ <;> rfl

theorem respects_swap07 :
    Respects (step raw25) (step lemoine25)
      fun c₁ c₂ => c₂ = ⟨swap07 c₁.state, c₁.tape⟩ := by
  intro c₁ c₂ h
  subst h
  obtain ⟨q, T⟩ := c₁
  rcases e : step raw25 ⟨q, T⟩ with _ | c
  · simpa [step_swap07] using e
  · exact ⟨⟨swap07 c.state, c.tape⟩, rfl, Relation.TransGen.single (by simp [step_swap07, e])⟩

/-- Halting of `lemoine25` from state `0` equals halting of `raw25` from state `7`. -/
theorem halts_lemoine25_iff_raw25 :
    ConjectureMachines.Halts lemoine25 ↔ (eval (step raw25) ⟨7, default⟩).Dom := by
  have h0 : (⟨0, default⟩ : Cfg 25 2) = ⟨swap07 7, default⟩ := by simp [swap07]
  exact tr_eval_dom' respects_swap07 (a₁ := ⟨7, default⟩) (a₂ := ⟨0, default⟩) h0

/-! ### Tape & Reachability Helpers -/

private theorem mk'_cons (a : Fin 2) (L R : ListBlank (Fin 2)) :
    Tape.mk' L (R.cons a) = ⟨a, L, R⟩ := by
  simp only [Tape.mk', ListBlank.head_cons, ListBlank.tail_cons]

private theorem mkL_cons (L R : ListBlank (Fin 2)) (a : Fin 2) :
    mkL (L.cons a) R = ⟨a, L, R⟩ := by
  simp only [ErdosTernary15.Tape.mkL, ListBlank.head_cons, ListBlank.tail_cons]

private theorem mk'_B0 (L : ListBlank (Fin 2)) :
    Tape.mk' L B0 = ⟨0, L, B0⟩ := by
  rw [← B0_cons_zero, mk'_cons, B0_cons_zero]

private theorem mkL_B0 (R : ListBlank (Fin 2)) :
    mkL B0 R = ⟨0, B0, R⟩ := by
  rw [← B0_cons_zero, mkL_cons, B0_cons_zero]

private theorem stepR {q q' : Fin 25} {a b : Fin 2}
    (h : raw25.transition q a = some (b, .right, q'))
    (L R : ListBlank (Fin 2)) :
    step raw25 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

private theorem stepL {q q' : Fin 25} {a b : Fin 2}
    (h : raw25.transition q a = some (b, .left, q'))
    (L R : ListBlank (Fin 2)) :
    step raw25 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

private def Reach (c₁ c₂ : Cfg 25 2) : Prop :=
  ∃ s : ℕ, nSteps raw25 s c₁ = some c₂

private def ReachPos (c₁ c₂ : Cfg 25 2) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ nSteps raw25 s c₁ = some c₂

private theorem reach_refl (c : Cfg 25 2) : Reach c c := ⟨0, rfl⟩

private theorem reach_one {c₁ c₂ : Cfg 25 2} (h : step raw25 c₁ = some c₂) : Reach c₁ c₂ :=
  ⟨1, step_one h⟩

private theorem reachPos_one {c₁ c₂ : Cfg 25 2} (h : step raw25 c₁ = some c₂) : ReachPos c₁ c₂ :=
  ⟨1, le_rfl, step_one h⟩

private theorem reach_trans {c₁ c₂ c₃ : Cfg 25 2} (h₁ : Reach c₁ c₂) (h₂ : Reach c₂ c₃) :
    Reach c₁ c₃ := by
  obtain ⟨s₁, hs₁⟩ := h₁; obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_trans {c₁ c₂ c₃ : Cfg 25 2} (h₁ : ReachPos c₁ c₂) (h₂ : ReachPos c₂ c₃) :
    ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁; obtain ⟨s₂, _, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_trans_reach {c₁ c₂ c₃ : Cfg 25 2}
    (h₁ : ReachPos c₁ c₂) (h₂ : Reach c₂ c₃) : ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁; obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_to_reach {c₁ c₂ : Cfg 25 2} (h : ReachPos c₁ c₂) : Reach c₁ c₂ := by
  obtain ⟨s, _, hs⟩ := h; exact ⟨s, hs⟩

/-! ### Single-State Scanning Lemmas -/

private theorem scanL_q13_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨13, mkL (ones k L) R⟩ ⟨13, mkL L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepL (q := 13) (q' := 13) (a := 1) (b := 0) rfl _ _))
      (ih (R.cons 0))

private theorem scanL_q1_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨1, mkL (ones k L) R⟩ ⟨1, mkL L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepL (q := 1) (q' := 1) (a := 1) (b := 0) rfl _ _))
      (ih (R.cons 0))

private theorem scanL_q5_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨5, mkL (ones k L) R⟩ ⟨5, mkL L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepL (q := 5) (q' := 5) (a := 1) (b := 0) rfl _ _))
      (ih (R.cons 0))

private theorem scanL_q11_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨11, mkL (ones k L) R⟩ ⟨11, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL (q := 11) (q' := 11) (a := 1) (b := 1) rfl _ _))
      (ih (R.cons 1))

private theorem scanL_q0_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨0, mkL (ones k L) R⟩ ⟨0, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL (q := 0) (q' := 0) (a := 1) (b := 1) rfl _ _))
      (ih (R.cons 1))

private theorem scanR_q6_0 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨6, Tape.mk' L (zeros k R)⟩ ⟨6, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [zeros_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR (q := 6) (q' := 6) (a := 0) (b := 1) rfl _ _))
      (ih (L.cons 1))

private theorem scanR_q7_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨7, Tape.mk' L (ones k R)⟩ ⟨7, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR (q := 7) (q' := 7) (a := 1) (b := 1) rfl _ _))
      (ih (L.cons 1))

private theorem scanR_q17_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨17, Tape.mk' L (ones k R)⟩ ⟨17, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR (q := 17) (q' := 17) (a := 1) (b := 1) rfl _ _))
      (ih (L.cons 1))

private theorem scanL_q18_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨18, mkL (ones k L) R⟩ ⟨18, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL (q := 18) (q' := 18) (a := 1) (b := 1) rfl _ _))
      (ih (R.cons 1))

private theorem scanL_q19_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨19, mkL (ones k L) R⟩ ⟨19, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL (q := 19) (q' := 19) (a := 1) (b := 1) rfl _ _))
      (ih (R.cons 1))

private theorem scanL_q20_0 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨20, mkL (zeros k L) R⟩ ⟨20, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [zeros_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL (q := 20) (q' := 20) (a := 0) (b := 1) rfl _ _))
      (ih (R.cons 1))

private theorem scanR_q22_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨22, Tape.mk' L (ones k R)⟩ ⟨22, Tape.mk' (zeros k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepR (q := 22) (q' := 22) (a := 1) (b := 0) rfl _ _))
      (ih (L.cons 0))

private theorem scanR_q23_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨23, Tape.mk' L (ones k R)⟩ ⟨23, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR (q := 23) (q' := 23) (a := 1) (b := 1) rfl _ _))
      (ih (L.cons 1))

/-! ### 14-State Single-Zero-Safe Primality Kernel -/

private def entryCfg (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 25 2 :=
  ⟨14, ⟨1, L.cons 0, ones p (R.cons 0)⟩⟩

private def haltCfg (L R : ListBlank (Fin 2)) : Cfg 25 2 :=
  ⟨2, ⟨0, ((L.cons 0).cons 0).cons 1, R⟩⟩

private def stage3Cfg (a b r : ℕ) (L R : ListBlank (Fin 2)) : Cfg 25 2 :=
  ⟨3, Tape.mk' (ones b ((ones a (L.cons 0)).cons 0)) (ones r (R.cons 0))⟩

private def kernelCfg (u v m q : ℕ) (L R : ListBlank (Fin 2)) : Cfg 25 2 :=
  ⟨12, ⟨0, ones u (L.cons 0), zeros v (ones m ((ones q (R.cons 0)).cons 0))⟩⟩

private def primeExitCfg (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 25 2 :=
  ⟨14, Tape.mk' ((ones p ((L.cons 0).cons 0)).cons 0) R⟩

private def compExitCfg (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 25 2 :=
  ⟨18, ⟨0, L, ones (p + 1) (R.cons 0)⟩⟩

private theorem entry_p1_halts (L R : ListBlank (Fin 2)) :
    nSteps raw25 2 (entryCfg 1 L R) = some (haltCfg L R) ∧
      step raw25 (haltCfg L R) = none := by
  constructor
  · have h1 := stepR (q := 14) (q' := 9) (a := 1) (b := 0) rfl (L.cons 0) ((R.cons 0).cons 1)
    rw [mk'_cons] at h1
    have h2 := stepR (q := 9) (q' := 2) (a := 1) (b := 1) rfl ((L.cons 0).cons 0) (R.cons 0)
    rw [mk'_cons] at h2
    exact nSteps_bind_eq (step_one h1) (step_one h2)
  · rfl

private theorem entry_to_stage3 (p' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (entryCfg (p' + 2) L R) (stage3Cfg 0 2 p' L R) := by
  have h1 := stepR (q := 14) (q' := 9) (a := 1) (b := 0) rfl (L.cons 0)
    (((ones p' (R.cons 0)).cons 1).cons 1)
  rw [mk'_cons] at h1
  have h2 := stepR (q := 9) (q' := 2) (a := 1) (b := 1) rfl ((L.cons 0).cons 0)
    ((ones p' (R.cons 0)).cons 1)
  rw [mk'_cons] at h2
  have h3 := stepR (q := 2) (q' := 3) (a := 1) (b := 1) rfl (((L.cons 0).cons 0).cons 1)
    (ones p' (R.cons 0))
  exact reachPos_trans (reachPos_one h1) (reachPos_trans (reachPos_one h2) (reachPos_one h3))

private theorem stage3_prime_exit (p : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (stage3Cfg 0 p 0 L R) (primeExitCfg p L R) := by
  unfold stage3Cfg primeExitCfg
  rw [ones_zero, ones_zero, mk'_cons]
  exact reachPos_one (stepR (q := 3) (q' := 14) (a := 0) (b := 0) rfl _ _)

private theorem stage3_enter_kernel (a b r' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (stage3Cfg a (b + 2) (r' + 1) L R) (kernelCfg 0 (a + b + 1) 1 r' L R) := by
  let L0 := (ones a (L.cons 0)).cons 0
  let R0 := ones r' (R.cons 0)
  have h1 : step raw25 (stage3Cfg a (b + 2) (r' + 1) L R) =
      some ⟨4, ⟨1, ones (b + 1) L0, R0.cons 0⟩⟩ := by
    unfold stage3Cfg
    rw [ones_succ r', mk'_cons]
    have hs := stepL (q := 3) (q' := 4) (a := 1) (b := 0) rfl (ones (b + 2) L0) R0
    rw [ones_succ (b + 1), mkL_cons] at hs
    exact hs
  have h2 : step raw25 ⟨4, ⟨1, ones (b + 1) L0, R0.cons 0⟩⟩ =
      some ⟨13, mkL (ones (b + 1) L0) ((R0.cons 0).cons 1)⟩ :=
    stepL (q := 4) (q' := 13) (a := 1) (b := 1) rfl _ _
  have h3 := scanL_q13_1 (b + 1) L0 ((R0.cons 0).cons 1)
  have h4 : step raw25 ⟨13, mkL L0 (zeros (b + 1) ((R0.cons 0).cons 1))⟩ =
      some ⟨1, mkL (ones a (L.cons 0)) ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0)⟩ := by
    dsimp only [L0]
    rw [mkL_cons]
    exact stepL (q := 13) (q' := 1) (a := 0) (b := 0) rfl _ _
  have h5 := scanL_q1_1 a (L.cons 0) ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0)
  have hS : zeros a ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0) =
      (zeros (a + b + 1) ((R0.cons 0).cons 1)).cons 0 := by
    rw [← zeros_succ (b + 1), ← zeros_add, show a + (b + 2) = (a + b + 1) + 1 by omega, zeros_succ]
  have h6 : step raw25
        ⟨1, mkL (L.cons 0) (zeros a ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0))⟩ =
      some (kernelCfg 0 (a + b + 1) 1 r' L R) := by
    rw [mkL_cons, hS]
    have hs := stepR (q := 1) (q' := 12) (a := 0) (b := 0) rfl L
      ((zeros (a + b + 1) ((R0.cons 0).cons 1)).cons 0)
    rw [mk'_cons] at hs
    exact hs
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans (reach_one h2) (reach_trans h3
      (reach_trans (reach_one h4) (reach_trans h5 (reach_one h6)))))

private theorem kernel_sweep_q_succ (u v m q' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u v (m + 1) (q' + 1) L R)
      ⟨5, mkL (ones v ((ones u (L.cons 0)).cons 0))
        (ones (m + 2) ((ones q' (R.cons 0)).cons 0))⟩ := by
  let Lu := (ones u (L.cons 0)).cons 0
  let Rq := (ones q' (R.cons 0)).cons 0
  let Rq1 := ((ones q' (R.cons 0)).cons 1).cons 0
  have h1 : step raw25 (kernelCfg u v (m + 1) (q' + 1) L R) =
      some ⟨6, Tape.mk' Lu (zeros v ((ones m Rq1).cons 1))⟩ :=
    stepR (q := 12) (q' := 6) (a := 0) (b := 0) rfl _ _
  have h2 := scanR_q6_0 v Lu ((ones m Rq1).cons 1)
  have h3 : step raw25 ⟨6, Tape.mk' (ones v Lu) ((ones m Rq1).cons 1)⟩ =
      some ⟨7, Tape.mk' ((ones v Lu).cons 0) (ones m Rq1)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 6) (q' := 7) (a := 1) (b := 0) rfl _ _
  have h4 := scanR_q7_1 m ((ones v Lu).cons 0) Rq1
  have h5 : step raw25 ⟨7, Tape.mk' (ones m ((ones v Lu).cons 0)) Rq1⟩ =
      some ⟨8, ⟨1, (ones m ((ones v Lu).cons 0)).cons 1, ones q' (R.cons 0)⟩⟩ := by
    dsimp only [Rq1]
    rw [mk'_cons]
    have hs := stepR (q := 7) (q' := 8) (a := 0) (b := 1) rfl
      (ones m ((ones v Lu).cons 0)) ((ones q' (R.cons 0)).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h6 : step raw25
        ⟨8, ⟨1, (ones m ((ones v Lu).cons 0)).cons 1, ones q' (R.cons 0)⟩⟩ =
      some ⟨11, mkL (ones (m + 1) ((ones v Lu).cons 0)) Rq⟩ :=
    stepL (q := 8) (q' := 11) (a := 1) (b := 0) rfl _ _
  have h7 := scanL_q11_1 (m + 1) ((ones v Lu).cons 0) Rq
  have h8 : step raw25 ⟨11, mkL ((ones v Lu).cons 0) (ones (m + 1) Rq)⟩ =
      some ⟨5, mkL (ones v Lu) (ones (m + 2) Rq)⟩ := by
    rw [mkL_cons]
    exact stepL (q := 11) (q' := 5) (a := 0) (b := 1) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4
      (reach_trans (reach_one h5) (reach_trans (reach_one h6)
        (reach_trans h7 (reach_one h8)))))))

private theorem kernel_step_v_succ (u v' m q' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u (v' + 1) (m + 1) (q' + 1) L R)
      (kernelCfg (u + 1) v' (m + 2) q' L R) := by
  let Rtail := ones (m + 2) ((ones q' (R.cons 0)).cons 0)
  have h1 := kernel_sweep_q_succ u (v' + 1) m q' L R
  have h2 := scanL_q5_1 (v' + 1) ((ones u (L.cons 0)).cons 0) Rtail
  have h3 : step raw25 ⟨5, mkL ((ones u (L.cons 0)).cons 0) (zeros (v' + 1) Rtail)⟩ =
      some (kernelCfg (u + 1) v' (m + 2) q' L R) := by
    rw [mkL_cons]
    have hs := stepR (q := 5) (q' := 12) (a := 0) (b := 1) rfl
      (ones u (L.cons 0)) ((zeros v' Rtail).cons 0)
    rw [mk'_cons] at hs
    exact hs
  exact reachPos_trans_reach h1 (reach_trans h2 (reach_one h3))

private theorem kernel_step_v_zero (u m q' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u 0 (m + 1) (q' + 1) L R)
      (kernelCfg 0 u (m + 2) q' L R) := by
  let Rtail := (ones q' (R.cons 0)).cons 0
  have h1 := kernel_sweep_q_succ u 0 m q' L R
  have h2 : step raw25 ⟨5, mkL ((ones u (L.cons 0)).cons 0) (ones (m + 2) Rtail)⟩ =
      some ⟨12, ⟨1, ones (u + 1) (L.cons 0), ones (m + 1) Rtail⟩⟩ := by
    rw [mkL_cons]
    have hs := stepR (q := 5) (q' := 12) (a := 0) (b := 1) rfl
      (ones u (L.cons 0)) ((ones (m + 1) Rtail).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h3 : step raw25 ⟨12, ⟨1, ones (u + 1) (L.cons 0), ones (m + 1) Rtail⟩⟩ =
      some ⟨1, mkL (ones (u + 1) (L.cons 0)) (ones (m + 2) Rtail)⟩ :=
    stepL (q := 12) (q' := 1) (a := 1) (b := 1) rfl _ _
  have h4 := scanL_q1_1 (u + 1) (L.cons 0) (ones (m + 2) Rtail)
  have h5 : step raw25 ⟨1, mkL (L.cons 0) (zeros (u + 1) (ones (m + 2) Rtail))⟩ =
      some (kernelCfg 0 u (m + 2) q' L R) := by
    rw [mkL_cons]
    have hs := stepR (q := 1) (q' := 12) (a := 0) (b := 0) rfl L
      ((zeros u (ones (m + 2) Rtail)).cons 0)
    rw [mk'_cons] at hs
    exact hs
  exact reachPos_trans_reach h1 (reach_trans (reach_one h2) (reach_trans (reach_one h3)
    (reach_trans h4 (reach_one h5))))

private theorem kernel_sweep_q_zero (u v m : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u v (m + 1) 0 L R)
      ⟨10, mkL (ones v ((ones u (L.cons 0)).cons 0)) (ones (m + 2) (R.cons 0))⟩ := by
  let Lu := (ones u (L.cons 0)).cons 0
  let R00 := (R.cons 0).cons 0
  have h1 : step raw25 (kernelCfg u v (m + 1) 0 L R) =
      some ⟨6, Tape.mk' Lu (zeros v ((ones m R00).cons 1))⟩ :=
    stepR (q := 12) (q' := 6) (a := 0) (b := 0) rfl _ _
  have h2 := scanR_q6_0 v Lu ((ones m R00).cons 1)
  have h3 : step raw25 ⟨6, Tape.mk' (ones v Lu) ((ones m R00).cons 1)⟩ =
      some ⟨7, Tape.mk' ((ones v Lu).cons 0) (ones m R00)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 6) (q' := 7) (a := 1) (b := 0) rfl _ _
  have h4 := scanR_q7_1 m ((ones v Lu).cons 0) R00
  have h5 : step raw25 ⟨7, Tape.mk' (ones m ((ones v Lu).cons 0)) R00⟩ =
      some ⟨8, ⟨0, (ones m ((ones v Lu).cons 0)).cons 1, R⟩⟩ := by
    dsimp only [R00]
    rw [mk'_cons]
    have hs := stepR (q := 7) (q' := 8) (a := 0) (b := 1) rfl
      (ones m ((ones v Lu).cons 0)) (R.cons 0)
    rw [mk'_cons] at hs
    exact hs
  have h6 : step raw25 ⟨8, ⟨0, (ones m ((ones v Lu).cons 0)).cons 1, R⟩⟩ =
      some ⟨0, mkL (ones (m + 1) ((ones v Lu).cons 0)) (R.cons 0)⟩ :=
    stepL (q := 8) (q' := 0) (a := 0) (b := 0) rfl _ _
  have h7 := scanL_q0_1 (m + 1) ((ones v Lu).cons 0) (R.cons 0)
  have h8 : step raw25 ⟨0, mkL ((ones v Lu).cons 0) (ones (m + 1) (R.cons 0))⟩ =
      some ⟨10, mkL (ones v Lu) (ones (m + 2) (R.cons 0))⟩ := by
    rw [mkL_cons]
    exact stepL (q := 0) (q' := 10) (a := 0) (b := 1) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4
      (reach_trans (reach_one h5) (reach_trans (reach_one h6)
        (reach_trans h7 (reach_one h8)))))))

private theorem kernel_finish_dvd (u m : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u 0 (m + 1) 0 L R) (compExitCfg (u + m + 2) L R) := by
  have h1 := kernel_sweep_q_zero u 0 m L R
  rw [ones_zero, mkL_cons] at h1
  have h2 : step raw25 ⟨10, ⟨0, ones u (L.cons 0), ones (m + 2) (R.cons 0)⟩⟩ =
      some ⟨18, mkL (ones (u + 2) (L.cons 0)) (ones (m + 1) (R.cons 0))⟩ := by
    have hs := stepR (q := 10) (q' := 18) (a := 0) (b := 1) rfl (ones u (L.cons 0))
      (ones (m + 2) (R.cons 0))
    rw [ones_succ (m + 1), mk'_cons] at hs
    rw [ones_succ (u + 1), ones_succ u, mkL_cons]
    exact hs
  have h3 := scanL_q18_1 (u + 2) (L.cons 0) (ones (m + 1) (R.cons 0))
  have h3' : Reach ⟨18, mkL (ones (u + 2) (L.cons 0)) (ones (m + 1) (R.cons 0))⟩
      (compExitCfg (u + m + 2) L R) := by
    rw [mkL_cons, ← ones_add, show u + 2 + (m + 1) = (u + m + 2) + 1 by omega] at h3
    exact h3
  exact reachPos_trans_reach h1 (reach_trans (reach_one h2) h3')

private theorem kernel_finish_not_dvd (u v' m : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u (v' + 1) (m + 1) 0 L R) (stage3Cfg u (v' + 3) m L R) := by
  let Lu := (ones u (L.cons 0)).cons 0
  have h1 := kernel_sweep_q_zero u (v' + 1) m L R
  have h2 : step raw25 ⟨10, mkL (ones (v' + 1) Lu) (ones (m + 2) (R.cons 0))⟩ =
      some ⟨9, ⟨1, ones (v' + 1) Lu, (ones m (R.cons 0)).cons 1⟩⟩ := by
    rw [ones_succ v', mkL_cons]
    have hs := stepR (q := 10) (q' := 9) (a := 1) (b := 1) rfl
      (ones v' Lu) (((ones m (R.cons 0)).cons 1).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h3 : step raw25 ⟨9, ⟨1, ones (v' + 1) Lu, (ones m (R.cons 0)).cons 1⟩⟩ =
      some ⟨2, ⟨1, ones (v' + 2) Lu, ones m (R.cons 0)⟩⟩ := by
    have hs := stepR (q := 9) (q' := 2) (a := 1) (b := 1) rfl
      (ones (v' + 1) Lu) ((ones m (R.cons 0)).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h4 : step raw25 ⟨2, ⟨1, ones (v' + 2) Lu, ones m (R.cons 0)⟩⟩ =
      some (stage3Cfg u (v' + 3) m L R) :=
    stepR (q := 2) (q' := 3) (a := 1) (b := 1) rfl _ _
  exact reachPos_trans_reach h1
    (reach_trans (reach_one h2) (reach_trans (reach_one h3) (reach_one h4)))

private theorem not_dvd_of_rem {d k r : ℕ} (hr1 : 0 < r) (hr2 : r < d) :
    ¬ (d ∣ k * d + r) := by
  intro ⟨q, hq⟩
  rcases Nat.lt_or_ge k q with hlt | hge
  · have h1 : d * (k + 1) ≤ d * q := Nat.mul_le_mul_left d hlt
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d k] at h1
    omega
  · have h2 : d * q ≤ d * k := Nat.mul_le_mul_left d hge
    rw [Nat.mul_comm d k] at h2
    omega

private theorem kernel_loop (q : ℕ) :
    ∀ (u v m k d p : ℕ) (L R : ListBlank (Fin 2)),
      u + v + 1 = d →
      m + 1 = k * d + u + 1 →
      d + (m + 1) + q = p →
      (d ∣ p → ReachPos (kernelCfg u v (m + 1) q L R) (compExitCfg p L R)) ∧
      (¬ d ∣ p →
        ∃ a b : ℕ, a + b = d + 1 ∧ 2 ≤ b ∧ (d + 1 = p → a = 0) ∧
          ReachPos (kernelCfg u v (m + 1) q L R) (stage3Cfg a b (p - (d + 1)) L R)) := by
  induction q with
  | zero =>
    intro u v m k d p L R huv hmod hsum
    cases v with
    | zero =>
      have hp : p = u + m + 2 := by omega
      have hdvd : d ∣ p := by
        refine ⟨k + 2, ?_⟩
        rw [Nat.mul_add, Nat.mul_comm d k]
        omega
      constructor
      · intro _; rw [hp]; exact kernel_finish_dvd u m L R
      · intro hndvd; exact absurd hdvd hndvd
    | succ v' =>
      have hndvd : ¬ d ∣ p := by
        have hpEq : p = (k + 1) * d + (u + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hpEq]
        exact not_dvd_of_rem (by omega) (by omega)
      constructor
      · intro hdvd; exact absurd hdvd hndvd
      · intro _
        refine ⟨u, v' + 3, by omega, by omega, fun hdp => by omega, ?_⟩
        rw [show p - (d + 1) = m by omega]
        exact kernel_finish_not_dvd u v' m L R
  | succ q' ih =>
    intro u v m k d p L R huv hmod hsum
    cases v with
    | zero =>
      have hstep := kernel_step_v_zero u m q' L R
      have hrec := ih 0 u (m + 1) (k + 1) d p L R (by omega)
        (by rw [Nat.add_mul, Nat.one_mul]; omega) (by omega)
      constructor
      · intro hdvd; exact reachPos_trans hstep (hrec.1 hdvd)
      · intro hndvd
        obtain ⟨a, b, hab, hb, hzero, hreach⟩ := hrec.2 hndvd
        exact ⟨a, b, hab, hb, hzero, reachPos_trans hstep hreach⟩
    | succ v' =>
      have hstep := kernel_step_v_succ u v' m q' L R
      have hrec := ih (u + 1) v' (m + 1) k d p L R (by omega) (by omega) (by omega)
      constructor
      · intro hdvd; exact reachPos_trans hstep (hrec.1 hdvd)
      · intro hndvd
        obtain ⟨a, b, hab, hb, hzero, hreach⟩ := hrec.2 hndvd
        exact ⟨a, b, hab, hb, hzero, reachPos_trans hstep hreach⟩

private theorem stage3_loop (r : ℕ) :
    ∀ (a b d p : ℕ) (L R : ListBlank (Fin 2)),
      a + b = d →
      2 ≤ b →
      d + r = p →
      (r = 0 → a = 0) →
      (NoFactorFrom (d - 2) p → ReachPos (stage3Cfg a b r L R) (primeExitCfg p L R)) ∧
      (¬ NoFactorFrom (d - 2) p → ReachPos (stage3Cfg a b r L R) (compExitCfg p L R)) := by
  induction r with
  | zero =>
    intro a b d p L R hab hb hsum hzero
    have ha : a = 0 := hzero rfl
    have hbp : b = p := by omega
    constructor
    · intro _; rw [ha, hbp]; exact stage3_prime_exit p L R
    · intro hnf; exfalso; exact hnf (fun x hx1 hx2 _ => by omega)
  | succ r' ih =>
    intro a b d p L R hab hb hsum _
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    have henter := stage3_enter_kernel a b' r' L R
    have hker := kernel_loop r' 0 (a + b' + 1) 0 0 d p L R (by omega) (by omega) (by omega)
    constructor
    · intro hnf
      have hnd : ¬ d ∣ p := hnf d (by omega) (by omega)
      obtain ⟨a1, b1, hab1, hb1, hzero1, hnext⟩ := hker.2 hnd
      rw [show p - (d + 1) = r' by omega] at hnext
      have hrec := ih a1 b1 (d + 1) p L R hab1 hb1 (by omega) (fun hr0 => hzero1 (by omega))
      have hnf' : NoFactorFrom (d + 1 - 2) p := fun x hx1 hx2 => hnf x (by omega) hx2
      exact reachPos_trans henter (reachPos_trans hnext (hrec.1 hnf'))
    · intro hnf
      refine dite (d ∣ p) (fun hd => reachPos_trans henter (hker.1 hd)) (fun hd => by
        obtain ⟨a1, b1, hab1, hb1, hzero1, hnext⟩ := hker.2 hd
        rw [show p - (d + 1) = r' by omega] at hnext
        have hrec := ih a1 b1 (d + 1) p L R hab1 hb1 (by omega) (fun hr0 => hzero1 (by omega))
        have hnf' : ¬ NoFactorFrom (d + 1 - 2) p := by
          intro hall; apply hnf; intro x hx1 hx2
          rcases Nat.eq_or_lt_of_le (show d ≤ x by omega) with rfl | hgt
          · exact hd
          · exact hall x (by omega) hx2
        exact reachPos_trans henter (reachPos_trans hnext (hrec.2 hnf')))

private theorem kernel_prime {p : ℕ} (hp : IsPrime p) (L R : ListBlank (Fin 2)) :
    ReachPos (entryCfg p L R) (primeExitCfg p L R) := by
  obtain ⟨hp2, hnf⟩ := hp
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h1 := entry_to_stage3 p' L R
  have h2 := (stage3_loop p' 0 2 2 (p' + 2) L R rfl (by omega) (by omega) (fun _ => rfl)).1 hnf
  exact reachPos_trans h1 h2

private theorem kernel_composite {p : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ IsPrime p)
    (L R : ListBlank (Fin 2)) :
    ReachPos (entryCfg p L R) (compExitCfg p L R) := by
  have hnf : ¬ NoFactorFrom 0 p := fun h => hnp ⟨hp2, h⟩
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h1 := entry_to_stage3 p' L R
  have h2 := (stage3_loop p' 0 2 2 (p' + 2) L R rfl (by omega) (by omega) (fun _ => rfl)).2 hnf
  exact reachPos_trans h1 h2

/-! ### Outer Controller: Composite Step, Double-Prime Advance, and 74-Step Boot -/

private def pairCfg (p q : ℕ) : Cfg 25 2 :=
  entryCfg p B0 (ones (q + 1) B0)

private def stageCfg (w : ℕ) : Cfg 25 2 :=
  pairCfg (2 * w + 3) 2

private theorem boot_74 :
    nSteps raw25 74 ⟨7, default⟩ = some (stageCfg 0) := by
  have h : nSteps raw25 74 ⟨7, default⟩ =
      some ⟨14, ⟨1, B0, ListBlank.mk [1, 1, 1, 0, 1, 1, 1]⟩⟩ := rfl
  unfold stageCfg pairCfg entryCfg
  rw [B0_cons_zero]
  simpa [ones, B0, ListBlank.mk, ListBlank.append] using h

private theorem cmp_finish (a b : ℕ) :
    ReachPos ⟨18, ⟨0, ones (a + 2) B0, ones (b + 1) B0⟩⟩ (pairCfg a (b + 1)) := by
  have h1 : step raw25 ⟨18, ⟨0, ones (a + 2) B0, ones (b + 1) B0⟩⟩ =
      some ⟨16, ⟨1, ones (a + 1) B0, ones (b + 2) B0⟩⟩ := by
    have hs := stepL (q := 18) (q' := 16) (a := 0) (b := 1) rfl
      (ones (a + 2) B0) (ones (b + 1) B0)
    rw [ones_succ (a + 1), mkL_cons, ← ones_succ (b + 1)] at hs
    exact hs
  have h2 : step raw25 ⟨16, ⟨1, ones (a + 1) B0, ones (b + 2) B0⟩⟩ =
      some ⟨19, mkL (ones (a + 1) B0) ((ones (b + 2) B0).cons 0)⟩ :=
    stepL (q := 16) (q' := 19) (a := 1) (b := 0) rfl _ _
  have h3 := scanL_q19_1 (a + 1) B0 ((ones (b + 2) B0).cons 0)
  have h3' : Reach ⟨19, mkL (ones (a + 1) B0) ((ones (b + 2) B0).cons 0)⟩
      ⟨19, ⟨0, B0, ones (a + 1) ((ones (b + 2) B0).cons 0)⟩⟩ := by
    rw [mkL_B0] at h3
    exact h3
  have h4 : step raw25 ⟨19, ⟨0, B0, ones (a + 1) ((ones (b + 2) B0).cons 0)⟩⟩ =
      some (pairCfg a (b + 1)) := by
    rw [ones_succ a]
    have hs := stepR (q := 19) (q' := 14) (a := 0) (b := 0) rfl
      B0 ((ones a ((ones (b + 2) B0).cons 0)).cons 1)
    rw [mk'_cons] at hs
    unfold pairCfg entryCfg
    simpa [B0_cons_zero, ones_succ] using hs
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans (reach_one h2) (reach_trans h3' (reach_one h4)))

private theorem cmp_p_entry (a b : ℕ) :
    ReachPos ⟨18, ⟨0, B0, ones (a + 3) ((ones (b + 1) B0).cons 0)⟩⟩
      ⟨18, ⟨0, ones (a + 2) B0, ones (b + 1) B0⟩⟩ := by
  let R := (ones (b + 1) B0).cons 0
  have h1 : step raw25 ⟨18, ⟨0, B0, ones (a + 3) R⟩⟩ =
      some ⟨16, ⟨0, B0, ones (a + 4) R⟩⟩ := by
    have hs := stepL (q := 18) (q' := 16) (a := 0) (b := 1) rfl B0 (ones (a + 3) R)
    rw [mkL_B0, ← ones_succ (a + 3)] at hs
    exact hs
  have h2 : step raw25 ⟨16, ⟨0, B0, ones (a + 4) R⟩⟩ =
      some ⟨3, ⟨1, B0, ones (a + 3) R⟩⟩ := by
    have hs := stepR (q := 16) (q' := 3) (a := 0) (b := 0) rfl B0 (ones (a + 4) R)
    rw [ones_succ (a + 3), mk'_cons, B0_cons_zero] at hs
    exact hs
  have h3 : step raw25 ⟨3, ⟨1, B0, ones (a + 3) R⟩⟩ =
      some ⟨4, ⟨0, B0, (ones (a + 3) R).cons 0⟩⟩ := by
    have hs := stepL (q := 3) (q' := 4) (a := 1) (b := 0) rfl B0 (ones (a + 3) R)
    rw [mkL_B0] at hs
    exact hs
  have h4 : step raw25 ⟨4, ⟨0, B0, (ones (a + 3) R).cons 0⟩⟩ =
      some ⟨9, ⟨0, B0, ones (a + 3) R⟩⟩ := by
    have hs := stepR (q := 4) (q' := 9) (a := 0) (b := 0) rfl B0 ((ones (a + 3) R).cons 0)
    simpa [mk'_cons, B0_cons_zero] using hs
  have h5 : step raw25 ⟨9, ⟨0, B0, ones (a + 3) R⟩⟩ =
      some ⟨15, ⟨1, B0, ones (a + 2) R⟩⟩ := by
    have hs := stepR (q := 9) (q' := 15) (a := 0) (b := 0) rfl B0 (ones (a + 3) R)
    rw [ones_succ (a + 2), mk'_cons, B0_cons_zero] at hs
    exact hs
  have h6 : step raw25 ⟨15, ⟨1, B0, ones (a + 2) R⟩⟩ =
      some ⟨17, Tape.mk' B0 (ones (a + 2) R)⟩ := by
    simpa [B0_cons_zero] using stepR (q := 15) (q' := 17) (a := 1) (b := 0) rfl B0 (ones (a + 2) R)
  have h7 := scanR_q17_1 (a + 2) B0 R
  have h7' : Reach ⟨17, Tape.mk' B0 (ones (a + 2) R)⟩
      ⟨17, ⟨0, ones (a + 2) B0, ones (b + 1) B0⟩⟩ := by
    dsimp only [R] at h7
    simpa [mk'_cons] using h7
  have h8 : step raw25 ⟨17, ⟨0, ones (a + 2) B0, ones (b + 1) B0⟩⟩ =
      some ⟨18, ⟨1, (ones (a + 2) B0).cons 0, ones b B0⟩⟩ := by
    have hs := stepR (q := 17) (q' := 18) (a := 0) (b := 0) rfl
      (ones (a + 2) B0) (ones (b + 1) B0)
    rw [ones_succ b, mk'_cons] at hs
    exact hs
  have h9 : step raw25 ⟨18, ⟨1, (ones (a + 2) B0).cons 0, ones b B0⟩⟩ =
      some ⟨18, ⟨0, ones (a + 2) B0, ones (b + 1) B0⟩⟩ := by
    have hs := stepL (q := 18) (q' := 18) (a := 1) (b := 1) rfl
      ((ones (a + 2) B0).cons 0) (ones b B0)
    rw [mkL_cons, ← ones_succ b] at hs
    exact hs
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans (reach_one h2) (reach_trans (reach_one h3) (reach_trans (reach_one h4)
      (reach_trans (reach_one h5) (reach_trans (reach_one h6)
        (reach_trans h7' (reach_trans (reach_one h8) (reach_one h9))))))))

private theorem pair_one_halts (q : ℕ) :
    ∃ s c, nSteps raw25 s (pairCfg 1 q) = some c ∧ step raw25 c = none := by
  obtain ⟨hs, hh⟩ := entry_p1_halts B0 (ones (q + 1) B0)
  exact ⟨2, haltCfg B0 (ones (q + 1) B0), hs, hh⟩

private theorem pair_p_composite {p q : ℕ} (hp3 : 3 ≤ p) (hnp : ¬ IsPrime p) :
    ReachPos (pairCfg p q) (pairCfg (p - 2) (q + 1)) := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 3 := ⟨p - 3, by omega⟩
  have h1 := kernel_composite (by omega) hnp B0 (ones (q + 1) B0)
  have h1' : ReachPos (pairCfg (p' + 3) q)
      ⟨18, ⟨0, B0, ones ((p' + 1) + 3) ((ones (q + 1) B0).cons 0)⟩⟩ := by
    simpa [pairCfg, compExitCfg, show p' + 3 + 1 = (p' + 1) + 3 by omega] using h1
  have h2 := cmp_p_entry (p' + 1) q
  have h3 := cmp_finish (p' + 1) q
  have hEq : pairCfg (p' + 3 - 2) (q + 1) = pairCfg (p' + 1) (q + 1) := by
    rw [show p' + 3 - 2 = p' + 1 by omega]
  rw [hEq]
  exact reachPos_trans h1' (reachPos_trans h2 h3)

private theorem pair_p_prime_to_q {p q : ℕ} (hp : IsPrime p) :
    ReachPos (pairCfg p q) (entryCfg q (ones p B0) B0) := by
  have h1 := kernel_prime hp B0 (ones (q + 1) B0)
  have hEq : primeExitCfg p B0 (ones (q + 1) B0) = entryCfg q (ones p B0) B0 := by
    unfold primeExitCfg entryCfg
    rw [ones_succ, mk'_cons, B0_cons_zero, B0_cons_zero]
  rw [hEq] at h1
  exact h1

private theorem pair_p_prime_q_composite {p q : ℕ} (hp : IsPrime p)
    (hq2 : 2 ≤ q) (hnq : ¬ IsPrime q) (hp3 : 3 ≤ p) :
    ReachPos (pairCfg p q) (pairCfg (p - 2) (q + 1)) := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h1 := pair_p_prime_to_q (q := q) hp
  have h2 := kernel_composite hq2 hnq (ones (p' + 2) B0) B0
  have h2' : ReachPos (entryCfg q (ones (p' + 2) B0) B0)
      ⟨18, ⟨0, ones (p' + 2) B0, ones (q + 1) B0⟩⟩ := by
    simpa [compExitCfg, B0_cons_zero] using h2
  have h3 := cmp_finish p' q
  rw [show p' + 2 - 2 = p' by omega]
  exact reachPos_trans h1 (reachPos_trans h2' h3)

private theorem doubleLoop20 (k : ℕ) :
    ∀ (r : ℕ) (L : ListBlank (Fin 2)),
      Reach ⟨20, ⟨1, ones k L, ones r B0⟩⟩ ⟨20, ⟨1, L, ones (r + 2 * k) B0⟩⟩ := by
  induction k with
  | zero =>
    intro r L
    rw [ones_zero, Nat.mul_zero, Nat.add_zero]
    exact reach_refl _
  | succ k ih =>
    intro r L
    have h1 : step raw25 ⟨20, ⟨1, ones (k + 1) L, ones r B0⟩⟩ =
        some ⟨21, ⟨1, ones k L, ones (r + 1) B0⟩⟩ := by
      have hs := stepL (q := 20) (q' := 21) (a := 1) (b := 1) rfl
        (ones (k + 1) L) (ones r B0)
      rw [ones_succ k, mkL_cons, ← ones_succ r] at hs
      exact hs
    have h2 : step raw25 ⟨21, ⟨1, ones k L, ones (r + 1) B0⟩⟩ =
        some ⟨22, Tape.mk' ((ones k L).cons 1) (ones (r + 1) B0)⟩ :=
      stepR (q := 21) (q' := 22) (a := 1) (b := 1) rfl _ _
    have h3 := scanR_q22_1 (r + 1) ((ones k L).cons 1) B0
    have h4 : step raw25 ⟨22, Tape.mk' (zeros (r + 1) ((ones k L).cons 1)) B0⟩ =
        some ⟨20, mkL (zeros (r + 1) ((ones k L).cons 1)) (B0.cons 1)⟩ := by
      simpa [Tape.mk', B0] using
        stepL (q := 22) (q' := 20) (a := 0) (b := 1) rfl
          (zeros (r + 1) ((ones k L).cons 1)) B0
    have h5 := scanL_q20_0 (r + 1) ((ones k L).cons 1) (B0.cons 1)
    have h5' : Reach ⟨20, mkL (zeros (r + 1) ((ones k L).cons 1)) (B0.cons 1)⟩
        ⟨20, ⟨1, ones k L, ones (r + 2) B0⟩⟩ := by
      rw [mkL_cons, ← ones_succ' (r + 1), ones_succ (r + 1)] at h5
      exact h5
    have hrec := ih (r + 2) L
    rw [show r + 2 + 2 * k = r + 2 * (k + 1) by omega] at hrec
    exact reach_trans (reach_one h1) (reach_trans (reach_one h2)
      (reach_trans h3 (reach_trans (reach_one h4) (reach_trans h5' hrec))))

private theorem pair_both_prime {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) :
    ReachPos (pairCfg p q) (pairCfg (p + 2 * q - 2) 2) := by
  have hp2 : 2 ≤ p := hp.1
  have hq2 : 2 ≤ q := hq.1
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
  let L0 := ((ones (p' + 2) B0).cons 0).cons 0
  have h1 := pair_p_prime_to_q (q := q' + 2) hp
  have h2 := kernel_prime hq (ones (p' + 2) B0) B0
  have h3 : step raw25 (primeExitCfg (q' + 2) (ones (p' + 2) B0) B0) =
      some ⟨20, ⟨0, ones (q' + 2) L0, B0⟩⟩ := by
    unfold primeExitCfg
    dsimp only [L0]
    rw [mk'_B0]
    have hs := stepL (q := 14) (q' := 20) (a := 0) (b := 0) rfl
      ((ones (q' + 2) (((ones (p' + 2) B0).cons 0).cons 0)).cons 0) B0
    rw [mkL_cons, B0_cons_zero] at hs
    exact hs
  have h4 : step raw25 ⟨20, ⟨0, ones (q' + 2) L0, B0⟩⟩ =
      some ⟨20, ⟨1, ones (q' + 1) L0, ones 1 B0⟩⟩ := by
    have hs := stepL (q := 20) (q' := 20) (a := 0) (b := 1) rfl
      (ones (q' + 2) L0) B0
    rw [ones_succ (q' + 1), mkL_cons] at hs
    exact hs
  have h5 := doubleLoop20 (q' + 1) 1 L0
  have h6 : step raw25 ⟨20, ⟨1, L0, ones (1 + 2 * (q' + 1)) B0⟩⟩ =
      some ⟨21, ⟨0, (ones (p' + 2) B0).cons 0, ones (2 * q' + 4) B0⟩⟩ := by
    dsimp only [L0]
    have hs := stepL (q := 20) (q' := 21) (a := 1) (b := 1) rfl
      (((ones (p' + 2) B0).cons 0).cons 0) (ones (1 + 2 * (q' + 1)) B0)
    rw [mkL_cons, ← ones_succ (1 + 2 * (q' + 1)),
      show 1 + 2 * (q' + 1) + 1 = 2 * q' + 4 by omega] at hs
    exact hs
  have h7 : step raw25 ⟨21, ⟨0, (ones (p' + 2) B0).cons 0, ones (2 * q' + 4) B0⟩⟩ =
      some ⟨23, Tape.mk' L0 (ones (2 * q' + 4) B0)⟩ := by
    simpa [L0] using
      stepR (q := 21) (q' := 23) (a := 0) (b := 0) rfl
        ((ones (p' + 2) B0).cons 0) (ones (2 * q' + 4) B0)
  have h8 := scanR_q23_1 (2 * q' + 4) L0 B0
  let R2 := (ones 2 B0).cons 0
  have h9 : ReachPos ⟨23, ⟨0, ones (2 * q' + 4) L0, B0⟩⟩
      ⟨0, mkL (ones (2 * q' + 3) L0) R2⟩ := by
    let L2 := ones (2 * q' + 2) L0
    have s1 : step raw25 ⟨23, ⟨0, ones (2 * q' + 4) L0, B0⟩⟩ =
        some ⟨24, ⟨0, ((L2.cons 1).cons 1).cons 0, B0⟩⟩ := by
      have hs := stepR (q := 23) (q' := 24) (a := 0) (b := 0) rfl
        (ones (2 * q' + 4) L0) B0
      simpa [Tape.mk', B0, L2, ones_succ] using hs
    have s2 : step raw25 ⟨24, ⟨0, ((L2.cons 1).cons 1).cons 0, B0⟩⟩ =
        some ⟨24, ⟨0, (L2.cons 1).cons 1, B0.cons 1⟩⟩ := by
      have hs := stepL (q := 24) (q' := 24) (a := 0) (b := 1) rfl
        (((L2.cons 1).cons 1).cons 0) B0
      simpa [mkL_cons] using hs
    have s3 : step raw25 ⟨24, ⟨0, (L2.cons 1).cons 1, B0.cons 1⟩⟩ =
        some ⟨24, ⟨1, L2.cons 1, (B0.cons 1).cons 1⟩⟩ := by
      have hs := stepL (q := 24) (q' := 24) (a := 0) (b := 1) rfl
        ((L2.cons 1).cons 1) (B0.cons 1)
      simpa [mkL_cons] using hs
    have s4 : step raw25 ⟨24, ⟨1, L2.cons 1, (B0.cons 1).cons 1⟩⟩ =
        some ⟨0, mkL (ones (2 * q' + 3) L0) R2⟩ := by
      have hs := stepL (q := 24) (q' := 0) (a := 1) (b := 0) rfl
        (L2.cons 1) ((B0.cons 1).cons 1)
      simpa [L2, R2, ones_succ, ones_zero] using hs
    exact reachPos_trans_reach (reachPos_one s1)
      (reach_trans (reach_one s2) (reach_trans (reach_one s3) (reach_one s4)))
  have h10 := scanL_q0_1 (2 * q' + 3) L0 R2
  have h11 : step raw25 ⟨0, mkL L0 (ones (2 * q' + 3) R2)⟩ =
      some ⟨10, ⟨0, ones (p' + 2) B0, ones (2 * q' + 4) R2⟩⟩ := by
    dsimp only [L0]
    rw [mkL_cons]
    have hs := stepL (q := 0) (q' := 10) (a := 0) (b := 1) rfl
      ((ones (p' + 2) B0).cons 0) (ones (2 * q' + 3) R2)
    rw [mkL_cons, ← ones_succ (2 * q' + 3)] at hs
    exact hs
  have h12 : step raw25 ⟨10, ⟨0, ones (p' + 2) B0, ones (2 * q' + 4) R2⟩⟩ =
      some ⟨18, mkL (ones (p' + 4) B0) (ones (2 * q' + 3) R2)⟩ := by
    have hs := stepR (q := 10) (q' := 18) (a := 0) (b := 1) rfl
      (ones (p' + 2) B0) (ones (2 * q' + 4) R2)
    rw [ones_succ (2 * q' + 3), mk'_cons, ← ones_succ (p' + 2)] at hs
    rw [ones_succ (p' + 3), mkL_cons]
    exact hs
  have h13 := scanL_q18_1 (p' + 4) B0 (ones (2 * q' + 3) R2)
  have h13' : Reach ⟨18, mkL (ones (p' + 4) B0) (ones (2 * q' + 3) R2)⟩
      ⟨18, ⟨0, B0, ones ((p' + 2 * q' + 4) + 3) R2⟩⟩ := by
    rw [mkL_B0, ← ones_add, show p' + 4 + (2 * q' + 3) = (p' + 2 * q' + 4) + 3 by omega] at h13
    exact h13
  have h14 := cmp_p_entry (p' + 2 * q' + 4) 1
  have h15 := cmp_finish (p' + 2 * q' + 4) 1
  have hEnd : pairCfg ((p' + 2) + 2 * (q' + 2) - 2) 2 =
      pairCfg (p' + 2 * q' + 4) (1 + 1) := by
    congr 1; omega
  rw [hEnd]
  have hMerge : ReachPos (primeExitCfg (q' + 2) (ones (p' + 2) B0) B0)
      ⟨18, ⟨0, B0, ones ((p' + 2 * q' + 4) + 3) R2⟩⟩ :=
    reachPos_trans_reach
      (reachPos_trans_reach (reachPos_one h3)
        (reach_trans (reach_one h4) (reach_trans h5 (reach_trans (reach_one h6)
          (reach_trans (reach_one h7) (reach_trans h8 (reachPos_to_reach h9)))))))
      (reach_trans h10 (reach_trans (reach_one h11) (reach_trans (reach_one h12) h13')))
  exact reachPos_trans h1 (reachPos_trans h2 (reachPos_trans hMerge (reachPos_trans h14 h15)))

/-! ### Conjecture Equivalence -/

/-- Decidable Lemoine pair predicate: `IsPrime p` and `IsPrime q` with `p + 2 * q = n`. -/
def HasLemoinePair (n : ℕ) : Prop :=
  ∃ p q : ℕ, IsPrime p ∧ IsPrime q ∧ n = p + 2 * q

def decLemoineAux (n : ℕ) :
    ∀ q : ℕ, Decidable (∃ y ≤ q, 2 * y ≤ n ∧ IsPrime (n - 2 * y) ∧ IsPrime y)
  | 0 => isFalse (fun ⟨y, hy, _, _, hq⟩ => absurd (Nat.le_trans hq.1 hy) (by decide))
  | q + 1 =>
    if hq : 2 * (q + 1) ≤ n ∧ IsPrime (n - 2 * (q + 1)) ∧ IsPrime (q + 1) then
      isTrue ⟨q + 1, Nat.le_refl _, hq.1, hq.2.1, hq.2.2⟩
    else
      match decLemoineAux n q with
      | isTrue h =>
        isTrue (let ⟨y, hy, hyn, hp, hqr⟩ := h; ⟨y, Nat.le_succ_of_le hy, hyn, hp, hqr⟩)
      | isFalse hn => isFalse (fun ⟨y, hy, hyn, hp, hqr⟩ => by
          rcases Nat.eq_or_lt_of_le hy with rfl | hlt
          · exact hq ⟨hyn, hp, hqr⟩
          · exact hn ⟨y, Nat.le_of_lt_succ hlt, hyn, hp, hqr⟩)

instance instDecidableHasLemoinePair (n : ℕ) : Decidable (HasLemoinePair n) :=
  match decLemoineAux n n with
  | isTrue h =>
    isTrue (let ⟨y, _, hyn, hp, hq⟩ := h; ⟨n - 2 * y, y, hp, hq, (Nat.sub_add_cancel hyn).symm⟩)
  | isFalse hn => isFalse (fun ⟨p, q, hp, hq, heq⟩ =>
      have hqn : 2 * q ≤ n := by rw [heq]; exact Nat.le_add_left _ _
      have hqle : q ≤ n := by
        calc q ≤ 2 * q := by rw [Nat.two_mul]; exact Nat.le_add_left q q
          _ ≤ n := hqn
      have hsub : n - 2 * q = p := by rw [heq, Nat.add_sub_cancel]
      hn ⟨q, hqle, hqn, by rwa [hsub], hq⟩)

private theorem search_advance (w : ℕ) :
    ∀ (k q p : ℕ), 2 ≤ q → p = 2 * k + 1 → p + 2 * q = 2 * w + 7 →
      (∀ p0 q0, q0 < q → IsPrime p0 → IsPrime q0 → p0 + 2 * q0 ≠ 2 * w + 7) →
      (HasLemoinePair (2 * w + 7) → ReachPos (pairCfg p q) (stageCfg (w + 1))) ∧
      (¬ HasLemoinePair (2 * w + 7) →
        ∃ s c, nSteps raw25 s (pairCfg p q) = some c ∧ step raw25 c = none) := by
  intro k
  induction k with
  | zero =>
    intro q p hq hp hsum hinv
    have hp1 : p = 1 := by omega
    rw [hp1]
    constructor
    · intro ⟨p0, q0, hp0, hq0, heq⟩
      exfalso
      have hp0_2 : 2 ≤ p0 := hp0.1
      have hne2 : p0 ≠ 2 := by intro h2; omega
      have hlt : q0 < q := by omega
      exact hinv p0 q0 hlt hp0 hq0 (by omega)
    · intro _
      exact pair_one_halts q
  | succ k' ih =>
    intro q p hq hp hsum hinv
    have hp3 : 3 ≤ p := by omega
    exact if hpr : IsPrime p then
      if hqr : IsPrime q then
        have hpair : HasLemoinePair (2 * w + 7) := ⟨p, q, hpr, hqr, by omega⟩
        ⟨fun _ => by
          have hdp := pair_both_prime hpr hqr
          have hEq : pairCfg (p + 2 * q - 2) 2 = stageCfg (w + 1) := by
            unfold stageCfg; congr 1; omega
          rwa [hEq] at hdp,
         fun hno => absurd hpair hno⟩
      else
        have hstep := pair_p_prime_q_composite hpr hq hqr hp3
        have hinv' : ∀ p0 q0, q0 < q + 1 → IsPrime p0 → IsPrime q0 → p0 + 2 * q0 ≠ 2 * w + 7 := by
          intro p0 q0 hlt hp0 hq0 heq
          rcases Nat.eq_or_lt_of_le (show q0 ≤ q by omega) with rfl | hlt'
          · exact hqr hq0
          · exact hinv p0 q0 hlt' hp0 hq0 heq
        have hrec := ih (q + 1) (p - 2) (by omega) (by omega) (by omega) hinv'
        ⟨fun hok => reachPos_trans hstep (hrec.1 hok),
         fun hno =>
           let ⟨s₂, c, hs₂, hnone⟩ := hrec.2 hno
           let ⟨s₁, _, hs₁⟩ := hstep
           ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hnone⟩⟩
    else
      have hstep := pair_p_composite hp3 hpr (q := q)
      have hinv' : ∀ p0 q0, q0 < q + 1 → IsPrime p0 → IsPrime q0 → p0 + 2 * q0 ≠ 2 * w + 7 := by
        intro p0 q0 hlt hp0 hq0 heq
        rcases Nat.eq_or_lt_of_le (show q0 ≤ q by omega) with rfl | hlt'
        · exact hpr (by rwa [show p0 = p by omega] at hp0)
        · exact hinv p0 q0 hlt' hp0 hq0 heq
      have hrec := ih (q + 1) (p - 2) (by omega) (by omega) (by omega) hinv'
      ⟨fun hok => reachPos_trans hstep (hrec.1 hok),
       fun hno =>
         let ⟨s₂, c, hs₂, hnone⟩ := hrec.2 hno
         let ⟨s₁, _, hs₁⟩ := hstep
         ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hnone⟩⟩

private theorem stage_advance (w : ℕ) (h : HasLemoinePair (2 * w + 7)) :
    ReachPos (stageCfg w) (stageCfg (w + 1)) := by
  unfold stageCfg
  exact (search_advance w (w + 1) 2 (2 * w + 3) (by omega) (by omega) (by omega)
    (fun p0 q0 hq0 _ hq0p => by have := hq0p.1; omega)).1 h

private theorem stage_halt (w : ℕ) (h : ¬ HasLemoinePair (2 * w + 7)) :
    ∃ s c, nSteps raw25 s (stageCfg w) = some c ∧ step raw25 c = none := by
  unfold stageCfg
  exact (search_advance w (w + 1) 2 (2 * w + 3) (by omega) (by omega) (by omega)
    (fun p0 q0 hq0 _ hq0p => by have := hq0p.1; omega)).2 h

private theorem counterexample_or_all_stages (N : ℕ) :
    (∃ w : ℕ, ¬ HasLemoinePair (2 * w + 7)) ∨ ∀ w < N, HasLemoinePair (2 * w + 7) := by
  induction N with
  | zero => exact Or.inr fun w hw => absurd hw (Nat.not_lt_zero w)
  | succ N ih =>
    rcases ih with hce | hall
    · exact Or.inl hce
    · exact if hN : HasLemoinePair (2 * N + 7) then
        Or.inr fun w hw => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hw' | rfl
          · exact hall w hw'
          · exact hN
      else
        Or.inl ⟨N, hN⟩

private theorem stage_iter_bounded (N : ℕ) (hall : ∀ w < N, HasLemoinePair (2 * w + 7)) :
    ∃ s, N ≤ s ∧ nSteps raw25 s (stageCfg 0) = some (stageCfg N) := by
  induction N with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ N ih =>
    obtain ⟨s₁, hNs, hs₁⟩ := ih (fun w hw => hall w (Nat.lt_succ_of_lt hw))
    obtain ⟨s₂, hs₂p, hs₂⟩ := stage_advance N (hall N (Nat.lt_succ_self N))
    exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem stage_reach_or_halt (w : ℕ) :
    (∃ s, nSteps raw25 s (stageCfg 0) = some (stageCfg w)) ∨
    (∃ s c, nSteps raw25 s (stageCfg 0) = some c ∧ step raw25 c = none) := by
  induction w with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ w ih =>
    rcases ih with ⟨s₁, hs₁⟩ | hhalt
    · exact if hw : HasLemoinePair (2 * w + 7) then
        let ⟨s₂, _, hs₂⟩ := stage_advance w hw
        Or.inl ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩
      else
        let ⟨s₂, c, hs₂, hnone⟩ := stage_halt w hw
        Or.inr ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hnone⟩
    · exact Or.inr hhalt

/-- Constructive equivalence: `lemoine_25` halts on the blank tape if and only if some odd
integer `n = 2 * w + 7` has no representation `p + 2 * q` with `IsPrime p` and `IsPrime q`. -/
theorem halts_lemoine25_iff :
    ConjectureMachines.Halts lemoine25 ↔ ∃ w : ℕ, ¬ HasLemoinePair (2 * w + 7) := by
  rw [halts_lemoine25_iff_raw25, nSteps_eval_dom boot_74]
  constructor
  · intro hdom
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨b, hb⟩ := hdom
    rw [mem_eval'] at hb
    obtain ⟨hreach, hnone⟩ := hb
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    rcases counterexample_or_all_stages (k + 1) with hce | hall
    · exact hce
    · obtain ⟨s, hks, hs⟩ := stage_iter_bounded (k + 1) hall
      have h_eq_none := nSteps_eq_none_of_step_none s hk hnone (by omega)
      rw [h_eq_none] at hs
      cases hs
  · rintro ⟨w, hw⟩
    have h_halt : ∃ s c, nSteps raw25 s (stageCfg 0) = some c ∧ step raw25 c = none := by
      rcases stage_reach_or_halt w with ⟨s₁, hs₁⟩ | hhalt
      · obtain ⟨s₂, c, hs₂, hnone⟩ := stage_halt w hw
        exact ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hnone⟩
      · exact hhalt
    obtain ⟨s, c, hs, hnone⟩ := h_halt
    rw [Part.dom_iff_mem]
    exact ⟨c, mem_eval'.mpr ⟨nSteps_reaches hs, hnone⟩⟩

end ConjectureMachines.Lemoine25

