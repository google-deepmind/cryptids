/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Goldbach21
public import Cryptids.ErdosTernary14
public import Cryptids.Propositions

/-!
# CatalanMersenne18 (`catalan_mersenne_18`)

The 18-state, 2-symbol blank-tape Turing machine `catalan_mersenne_18` halts on the all-blank
tape if and only if some term of the Catalan–Mersenne sequence `c 0 = 2`,
`c (n + 1) = 2 ^ (c n) - 1` is composite (`∃ n, ¬ IsPrime (catalanMersenne n)`). The proof in
this module is completely constructive (`["propext", "Quot.sound"]`, zero `Classical.choice`);
`Cryptids/Semantics/CatalanMersenne18.lean` bridges `IsPrime` to Mathlib's `Nat.Prime` and derives
`Halts catalanMersenne18 ↔ ¬ CatalanMersenneConjecture`.

## Architecture Overview

1. **3-Step Blank-Tape Self-Boot**: Started in state `0` (`B`) on the blank tape, the machine
   writes `11` and enters state `14` on the leftmost `1` (`entryCfg 2 B0 B0 = stageCfg 0`) in
   exactly `3` steps.
2. **13-State Single-Zero-Safe Primality Kernel (`states 5..17`)**: Compresses the 14-state
   primality kernel of `goldbach_19` by one state by keeping the internal zero unfilled on
   `5(0) → 0L14` and folding the two-step advance into `7(0) → 1R7, 7(1) → 1R8`. For any `p ≥ 2`
   flanked by zeros, `entryCfg p L R` reaches `primeExitCfg p L R` when `IsPrime p`, and halts at
   the unique undefined transition `(14, 0)` when `¬ IsPrime p`.
3. **5-State `p ↦ 2^p - 1` Outer Engine (`states 0..4`)**: From `primeExitCfg p B0 B0`, state `8`
   reading `0` enters `dCfg p 0`, and `states 0..4` (`B, C, D, G, A`) iterate `y ↦ 2 * y + 1` for
   `p` rounds (`1^k 0 1^y ↦ 1^(k - 1) 0 1^(2 * y + 1)`), shifting the separator left by one cell
   on every round without bridge states, before `2(0) → 0R14` enters `entryCfg (2 ^ p - 1) B0 B0`.
-/

@[expose] public section

namespace ConjectureMachines.CatalanMersenne18

open Turing (Dir)
open StateTransition
open ErdosTernary15 (B0 B0_cons_zero nSteps nSteps_succ nSteps_reaches
  nSteps_bind_eq step_one reaches_imp_nSteps nSteps_eq_none_of_step_none)
open ErdosTernary14 (ones ones_succ' ones_add)
open Goldbach21 (NoFactorFrom IsPrime)

local notation "mkL" => ErdosTernary15.Tape.mkL

/-- The 18-state Catalan–Mersenne machine (`catalan_mersenne_18`), loaded from
`artifacts/catalan_mersenne_18/machine.txt` in `Machines.lean`. -/
abbrev catalanMersenne18 : Machine 18 2 := Machines.catalanMersenne18

/-! ### Tape Helpers & Positive-Step Reachability -/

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

private theorem mk'_cons (L R : ListBlank (Fin 2)) (a : Fin 2) :
    Tape.mk' L (R.cons a) = ⟨a, L, R⟩ := by
  simp only [Tape.mk', ListBlank.head_cons, ListBlank.tail_cons]

private theorem mkL_cons (L R : ListBlank (Fin 2)) (a : Fin 2) :
    mkL (L.cons a) R = ⟨a, L, R⟩ := by
  simp only [ErdosTernary15.Tape.mkL, ListBlank.head_cons, ListBlank.tail_cons]

private theorem mk'_B0 (L : ListBlank (Fin 2)) : Tape.mk' L B0 = ⟨0, L, B0⟩ := rfl

private theorem mkL_B0 (R : ListBlank (Fin 2)) : mkL B0 R = ⟨0, B0, R⟩ := rfl

private theorem stepR {q q' : Fin 18} {a b : Fin 2}
    (h : catalanMersenne18.transition q a = some (b, .right, q'))
    (L R : ListBlank (Fin 2)) :
    step catalanMersenne18 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

private theorem stepL {q q' : Fin 18} {a b : Fin 2}
    (h : catalanMersenne18.transition q a = some (b, .left, q'))
    (L R : ListBlank (Fin 2)) :
    step catalanMersenne18 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

private def Reach (c₁ c₂ : Cfg 18 2) : Prop :=
  ∃ s : ℕ, nSteps catalanMersenne18 s c₁ = some c₂

private def ReachPos (c₁ c₂ : Cfg 18 2) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ nSteps catalanMersenne18 s c₁ = some c₂

private theorem reach_refl (c : Cfg 18 2) : Reach c c := ⟨0, rfl⟩

private theorem reach_one {c₁ c₂ : Cfg 18 2} (h : step catalanMersenne18 c₁ = some c₂) :
    Reach c₁ c₂ :=
  ⟨1, step_one h⟩

private theorem reachPos_one {c₁ c₂ : Cfg 18 2} (h : step catalanMersenne18 c₁ = some c₂) :
    ReachPos c₁ c₂ :=
  ⟨1, le_rfl, step_one h⟩

private theorem reach_trans {c₁ c₂ c₃ : Cfg 18 2} (h₁ : Reach c₁ c₂) (h₂ : Reach c₂ c₃) :
    Reach c₁ c₃ := by
  obtain ⟨s₁, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_trans {c₁ c₂ c₃ : Cfg 18 2}
    (h₁ : ReachPos c₁ c₂) (h₂ : ReachPos c₂ c₃) : ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁
  obtain ⟨s₂, _, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_trans_reach {c₁ c₂ c₃ : Cfg 18 2}
    (h₁ : ReachPos c₁ c₂) (h₂ : Reach c₂ c₃) : ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

/-! ### Single-State Scanning Lemmas -/

private theorem scanL_q0_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨0, mkL (ones k L) R⟩ ⟨0, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL (q := 0) (q' := 0) (a := 1) (b := 1) rfl _ _))
      (ih (R.cons 1))

private theorem scanR_q3_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨3, Tape.mk' L (ones k R)⟩ ⟨3, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR (q := 3) (q' := 3) (a := 1) (b := 1) rfl _ _))
      (ih (L.cons 1))

private theorem scanR_q4_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨4, Tape.mk' L (ones k R)⟩ ⟨4, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR (q := 4) (q' := 4) (a := 1) (b := 1) rfl _ _))
      (ih (L.cons 1))

private theorem scanL_q5_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨5, mkL (ones k L) R⟩ ⟨5, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL (q := 5) (q' := 5) (a := 1) (b := 1) rfl _ _))
      (ih (R.cons 1))

private theorem scanL_q6_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨6, mkL (ones k L) R⟩ ⟨6, mkL L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepL (q := 6) (q' := 6) (a := 1) (b := 0) rfl _ _))
      (ih (R.cons 0))

private theorem scanL_q10_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨10, mkL (ones k L) R⟩ ⟨10, mkL L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepL (q := 10) (q' := 10) (a := 1) (b := 0) rfl _ _))
      (ih (R.cons 0))

private theorem scanR_q11_0 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨11, Tape.mk' L (zeros k R)⟩ ⟨11, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [zeros_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR (q := 11) (q' := 11) (a := 0) (b := 1) rfl _ _))
      (ih (L.cons 1))

private theorem scanR_q12_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨12, Tape.mk' L (ones k R)⟩ ⟨12, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR (q := 12) (q' := 12) (a := 1) (b := 1) rfl _ _))
      (ih (L.cons 1))

private theorem scanL_q15_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨15, mkL (ones k L) R⟩ ⟨15, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL (q := 15) (q' := 15) (a := 1) (b := 1) rfl _ _))
      (ih (R.cons 1))

private theorem scanL_q17_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨17, mkL (ones k L) R⟩ ⟨17, mkL L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepL (q := 17) (q' := 17) (a := 1) (b := 0) rfl _ _))
      (ih (R.cons 0))

/-! ### 13-State Single-Zero-Safe Primality Kernel (`states 5..17`) -/

private def entryCfg (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 18 2 :=
  ⟨14, Tape.mk' ((L.cons 0).cons 0) (ones p (R.cons 0))⟩

private def stage8Cfg (a b r : ℕ) (L R : ListBlank (Fin 2)) : Cfg 18 2 :=
  ⟨8, Tape.mk' (ones b ((ones a (L.cons 0)).cons 0)) (ones r (R.cons 0))⟩

private def kernelCfg (u v m q : ℕ) (L R : ListBlank (Fin 2)) : Cfg 18 2 :=
  ⟨16, ⟨0, ones u (L.cons 0), zeros v (ones m ((ones q (R.cons 0)).cons 0))⟩⟩

private def primeExitCfg (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 18 2 :=
  ⟨8, ⟨0, ones p ((L.cons 0).cons 0), R⟩⟩

private def compHaltCfg (u m : ℕ) (L R : ListBlank (Fin 2)) : Cfg 18 2 :=
  ⟨14, ⟨0, ones u (L.cons 0), (ones (m + 1) (R.cons 0)).cons 0⟩⟩

private theorem entry_to_stage8 (p' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (entryCfg (p' + 2) L R) (stage8Cfg 0 2 p' L R) := by
  unfold entryCfg stage8Cfg
  rw [ones_succ (p' + 1), ones_succ p', mk'_cons]
  have h1 := stepR (q := 14) (q' := 7) (a := 1) (b := 1) rfl
    ((L.cons 0).cons 0) ((ones p' (R.cons 0)).cons 1)
  rw [mk'_cons] at h1
  have h2 := stepR (q := 7) (q' := 8) (a := 1) (b := 1) rfl
    (((L.cons 0).cons 0).cons 1) (ones p' (R.cons 0))
  exact reachPos_trans (reachPos_one h1) (reachPos_one h2)

private theorem stage8_enter_kernel (a b r' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (stage8Cfg a (b + 2) (r' + 1) L R) (kernelCfg 0 (a + b + 1) 1 r' L R) := by
  let L0 := (ones a (L.cons 0)).cons 0
  let R0 := ones r' (R.cons 0)
  have h1 : step catalanMersenne18 (stage8Cfg a (b + 2) (r' + 1) L R) =
      some ⟨9, ⟨1, ones (b + 1) L0, R0.cons 0⟩⟩ := by
    unfold stage8Cfg
    rw [ones_succ r', mk'_cons]
    have hs := stepL (q := 8) (q' := 9) (a := 1) (b := 0) rfl (ones (b + 2) L0) R0
    rw [ones_succ (b + 1), mkL_cons] at hs
    exact hs
  have h2 : step catalanMersenne18 ⟨9, ⟨1, ones (b + 1) L0, R0.cons 0⟩⟩ =
      some ⟨17, mkL (ones (b + 1) L0) ((R0.cons 0).cons 1)⟩ :=
    stepL (q := 9) (q' := 17) (a := 1) (b := 1) rfl _ _
  have h3 := scanL_q17_1 (b + 1) L0 ((R0.cons 0).cons 1)
  have h4 : step catalanMersenne18 ⟨17, mkL L0 (zeros (b + 1) ((R0.cons 0).cons 1))⟩ =
      some ⟨6, mkL (ones a (L.cons 0)) ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0)⟩ := by
    dsimp only [L0]
    rw [mkL_cons]
    exact stepL (q := 17) (q' := 6) (a := 0) (b := 0) rfl _ _
  have h5 := scanL_q6_1 a (L.cons 0) ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0)
  have hS : zeros a ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0) =
      (zeros (a + b + 1) ((R0.cons 0).cons 1)).cons 0 := by
    rw [← zeros_succ (b + 1), ← zeros_add,
      show a + (b + 2) = (a + b + 1) + 1 by omega, zeros_succ]
  have h6 : step catalanMersenne18
        ⟨6, mkL (L.cons 0) (zeros a ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0))⟩ =
      some (kernelCfg 0 (a + b + 1) 1 r' L R) := by
    rw [mkL_cons, hS]
    have hs := stepR (q := 6) (q' := 16) (a := 0) (b := 0) rfl L
      ((zeros (a + b + 1) ((R0.cons 0).cons 1)).cons 0)
    rw [mk'_cons] at hs
    exact hs
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans (reach_one h2) (reach_trans h3
      (reach_trans (reach_one h4) (reach_trans h5 (reach_one h6)))))

private theorem kernel_sweep_q_succ (u v m q' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u v (m + 1) (q' + 1) L R)
      ⟨10, mkL (ones v ((ones u (L.cons 0)).cons 0))
        (ones (m + 2) ((ones q' (R.cons 0)).cons 0))⟩ := by
  let Lu := (ones u (L.cons 0)).cons 0
  let Rq := (ones q' (R.cons 0)).cons 0
  let Rq1 := ((ones q' (R.cons 0)).cons 1).cons 0
  have h1 : step catalanMersenne18 (kernelCfg u v (m + 1) (q' + 1) L R) =
      some ⟨11, Tape.mk' Lu (zeros v ((ones m Rq1).cons 1))⟩ :=
    stepR (q := 16) (q' := 11) (a := 0) (b := 0) rfl _ _
  have h2 := scanR_q11_0 v Lu ((ones m Rq1).cons 1)
  have h3 : step catalanMersenne18 ⟨11, Tape.mk' (ones v Lu) ((ones m Rq1).cons 1)⟩ =
      some ⟨12, Tape.mk' ((ones v Lu).cons 0) (ones m Rq1)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 11) (q' := 12) (a := 1) (b := 0) rfl _ _
  have h4 := scanR_q12_1 m ((ones v Lu).cons 0) Rq1
  have h5 : step catalanMersenne18 ⟨12, Tape.mk' (ones m ((ones v Lu).cons 0)) Rq1⟩ =
      some ⟨13, ⟨1, (ones m ((ones v Lu).cons 0)).cons 1, ones q' (R.cons 0)⟩⟩ := by
    dsimp only [Rq1]
    rw [mk'_cons]
    have hs := stepR (q := 12) (q' := 13) (a := 0) (b := 1) rfl
      (ones m ((ones v Lu).cons 0)) ((ones q' (R.cons 0)).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h6 : step catalanMersenne18
        ⟨13, ⟨1, (ones m ((ones v Lu).cons 0)).cons 1, ones q' (R.cons 0)⟩⟩ =
      some ⟨15, mkL (ones (m + 1) ((ones v Lu).cons 0)) Rq⟩ :=
    stepL (q := 13) (q' := 15) (a := 1) (b := 0) rfl _ _
  have h7 := scanL_q15_1 (m + 1) ((ones v Lu).cons 0) Rq
  have h8 : step catalanMersenne18 ⟨15, mkL ((ones v Lu).cons 0) (ones (m + 1) Rq)⟩ =
      some ⟨10, mkL (ones v Lu) (ones (m + 2) Rq)⟩ := by
    rw [mkL_cons]
    exact stepL (q := 15) (q' := 10) (a := 0) (b := 1) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4
      (reach_trans (reach_one h5) (reach_trans (reach_one h6)
        (reach_trans h7 (reach_one h8)))))))

private theorem kernel_step_v_succ (u v' m q' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u (v' + 1) (m + 1) (q' + 1) L R)
      (kernelCfg (u + 1) v' (m + 2) q' L R) := by
  let Rtail := ones (m + 2) ((ones q' (R.cons 0)).cons 0)
  have h1 := kernel_sweep_q_succ u (v' + 1) m q' L R
  have h2 := scanL_q10_1 (v' + 1) ((ones u (L.cons 0)).cons 0) Rtail
  have h3 : step catalanMersenne18 ⟨10, mkL ((ones u (L.cons 0)).cons 0) (zeros (v' + 1) Rtail)⟩ =
      some (kernelCfg (u + 1) v' (m + 2) q' L R) := by
    rw [mkL_cons]
    have hs := stepR (q := 10) (q' := 16) (a := 0) (b := 1) rfl
      (ones u (L.cons 0)) ((zeros v' Rtail).cons 0)
    rw [mk'_cons] at hs
    exact hs
  exact reachPos_trans_reach h1 (reach_trans h2 (reach_one h3))

private theorem kernel_step_v_zero (u m q' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u 0 (m + 1) (q' + 1) L R)
      (kernelCfg 0 u (m + 2) q' L R) := by
  let Rtail := (ones q' (R.cons 0)).cons 0
  have h1 := kernel_sweep_q_succ u 0 m q' L R
  have h2 : step catalanMersenne18 ⟨10, mkL ((ones u (L.cons 0)).cons 0) (ones (m + 2) Rtail)⟩ =
      some ⟨16, ⟨1, ones (u + 1) (L.cons 0), ones (m + 1) Rtail⟩⟩ := by
    rw [mkL_cons]
    have hs := stepR (q := 10) (q' := 16) (a := 0) (b := 1) rfl
      (ones u (L.cons 0)) ((ones (m + 1) Rtail).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h3 : step catalanMersenne18 ⟨16, ⟨1, ones (u + 1) (L.cons 0), ones (m + 1) Rtail⟩⟩ =
      some ⟨6, mkL (ones (u + 1) (L.cons 0)) (ones (m + 2) Rtail)⟩ :=
    stepL (q := 16) (q' := 6) (a := 1) (b := 1) rfl _ _
  have h4 := scanL_q6_1 (u + 1) (L.cons 0) (ones (m + 2) Rtail)
  have h5 : step catalanMersenne18 ⟨6, mkL (L.cons 0) (zeros (u + 1) (ones (m + 2) Rtail))⟩ =
      some (kernelCfg 0 u (m + 2) q' L R) := by
    rw [mkL_cons]
    have hs := stepR (q := 6) (q' := 16) (a := 0) (b := 0) rfl
      L ((zeros u (ones (m + 2) Rtail)).cons 0)
    rw [mk'_cons] at hs
    exact hs
  exact reachPos_trans_reach h1
    (reach_trans (reach_one h2) (reach_trans (reach_one h3) (reach_trans h4 (reach_one h5))))

private theorem kernel_sweep_q_zero (u v m : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u v (m + 1) 0 L R)
      ⟨14, mkL (ones v ((ones u (L.cons 0)).cons 0)) ((ones (m + 1) (R.cons 0)).cons 0)⟩ := by
  let Lu := (ones u (L.cons 0)).cons 0
  let R00 := (R.cons 0).cons 0
  have h1 : step catalanMersenne18 (kernelCfg u v (m + 1) 0 L R) =
      some ⟨11, Tape.mk' Lu (zeros v ((ones m R00).cons 1))⟩ :=
    stepR (q := 16) (q' := 11) (a := 0) (b := 0) rfl _ _
  have h2 := scanR_q11_0 v Lu ((ones m R00).cons 1)
  have h3 : step catalanMersenne18 ⟨11, Tape.mk' (ones v Lu) ((ones m R00).cons 1)⟩ =
      some ⟨12, Tape.mk' ((ones v Lu).cons 0) (ones m R00)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 11) (q' := 12) (a := 1) (b := 0) rfl _ _
  have h4 := scanR_q12_1 m ((ones v Lu).cons 0) R00
  have h5 : step catalanMersenne18 ⟨12, Tape.mk' (ones m ((ones v Lu).cons 0)) R00⟩ =
      some ⟨13, ⟨0, (ones m ((ones v Lu).cons 0)).cons 1, R⟩⟩ := by
    dsimp only [R00]
    rw [mk'_cons]
    have hs := stepR (q := 12) (q' := 13) (a := 0) (b := 1) rfl
      (ones m ((ones v Lu).cons 0)) (R.cons 0)
    rw [mk'_cons] at hs
    exact hs
  have h6 : step catalanMersenne18 ⟨13, ⟨0, (ones m ((ones v Lu).cons 0)).cons 1, R⟩⟩ =
      some ⟨5, mkL (ones (m + 1) ((ones v Lu).cons 0)) (R.cons 0)⟩ :=
    stepL (q := 13) (q' := 5) (a := 0) (b := 0) rfl _ _
  have h7 := scanL_q5_1 (m + 1) ((ones v Lu).cons 0) (R.cons 0)
  have h8 : step catalanMersenne18 ⟨5, mkL ((ones v Lu).cons 0) (ones (m + 1) (R.cons 0))⟩ =
      some ⟨14, mkL (ones v Lu) ((ones (m + 1) (R.cons 0)).cons 0)⟩ := by
    rw [mkL_cons]
    exact stepL (q := 5) (q' := 14) (a := 0) (b := 0) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4
      (reach_trans (reach_one h5) (reach_trans (reach_one h6)
        (reach_trans h7 (reach_one h8)))))))

private theorem kernel_finish_dvd (u m : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u 0 (m + 1) 0 L R) (compHaltCfg u m L R) ∧
      step catalanMersenne18 (compHaltCfg u m L R) = none := by
  have h := kernel_sweep_q_zero u 0 m L R
  rw [ones_zero, mkL_cons] at h
  exact ⟨h, rfl⟩

private theorem kernel_finish_not_dvd (u v' m : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u (v' + 1) (m + 1) 0 L R) (stage8Cfg u (v' + 3) m L R) := by
  let Lu := (ones u (L.cons 0)).cons 0
  have h1 := kernel_sweep_q_zero u (v' + 1) m L R
  have h2 : step catalanMersenne18
        ⟨14, mkL (ones (v' + 1) Lu) ((ones (m + 1) (R.cons 0)).cons 0)⟩ =
      some ⟨7, ⟨0, ones (v' + 1) Lu, ones (m + 1) (R.cons 0)⟩⟩ := by
    rw [ones_succ v', mkL_cons]
    have hs := stepR (q := 14) (q' := 7) (a := 1) (b := 1) rfl
      (ones v' Lu) ((ones (m + 1) (R.cons 0)).cons 0)
    rw [mk'_cons] at hs
    exact hs
  have h3 : step catalanMersenne18 ⟨7, ⟨0, ones (v' + 1) Lu, ones (m + 1) (R.cons 0)⟩⟩ =
      some ⟨7, ⟨1, ones (v' + 2) Lu, ones m (R.cons 0)⟩⟩ := by
    have hs := stepR (q := 7) (q' := 7) (a := 0) (b := 1) rfl
      (ones (v' + 1) Lu) ((ones m (R.cons 0)).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h4 : step catalanMersenne18 ⟨7, ⟨1, ones (v' + 2) Lu, ones m (R.cons 0)⟩⟩ =
      some (stage8Cfg u (v' + 3) m L R) :=
    stepR (q := 7) (q' := 8) (a := 1) (b := 1) rfl _ _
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
      (d ∣ p → ∃ c, ReachPos (kernelCfg u v (m + 1) q L R) c ∧ step catalanMersenne18 c = none) ∧
      (¬ d ∣ p →
        ∃ a b : ℕ, a + b = d + 1 ∧ 2 ≤ b ∧ (d + 1 = p → a = 0) ∧
          ReachPos (kernelCfg u v (m + 1) q L R) (stage8Cfg a b (p - (d + 1)) L R)) := by
  induction q with
  | zero =>
    intro u v m k d p L R huv hmod hsum
    cases v with
    | zero =>
      have hdvd : d ∣ p := by
        refine ⟨k + 2, ?_⟩
        rw [Nat.mul_add, Nat.mul_comm d k]
        omega
      constructor
      · intro _
        exact ⟨compHaltCfg u m L R, kernel_finish_dvd u m L R⟩
      · intro hndvd
        exact absurd hdvd hndvd
    | succ v' =>
      have hndvd : ¬ d ∣ p := by
        have hpEq : p = (k + 1) * d + (u + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [hpEq]
        exact not_dvd_of_rem (by omega) (by omega)
      constructor
      · intro hdvd
        exact absurd hdvd hndvd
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
      · intro hdvd
        obtain ⟨c, hc, hnone⟩ := hrec.1 hdvd
        exact ⟨c, reachPos_trans hstep hc, hnone⟩
      · intro hndvd
        obtain ⟨a, b, hab, hb, hzero, hreach⟩ := hrec.2 hndvd
        exact ⟨a, b, hab, hb, hzero, reachPos_trans hstep hreach⟩
    | succ v' =>
      have hstep := kernel_step_v_succ u v' m q' L R
      have hrec := ih (u + 1) v' (m + 1) k d p L R (by omega) (by omega) (by omega)
      constructor
      · intro hdvd
        obtain ⟨c, hc, hnone⟩ := hrec.1 hdvd
        exact ⟨c, reachPos_trans hstep hc, hnone⟩
      · intro hndvd
        obtain ⟨a, b, hab, hb, hzero, hreach⟩ := hrec.2 hndvd
        exact ⟨a, b, hab, hb, hzero, reachPos_trans hstep hreach⟩

private theorem stage8_loop (r : ℕ) :
    ∀ (a b d p : ℕ) (L R : ListBlank (Fin 2)),
      a + b = d →
      2 ≤ b →
      d + r = p →
      (r = 0 → a = 0) →
      (NoFactorFrom (d - 2) p → Reach (stage8Cfg a b r L R) (primeExitCfg p L R)) ∧
      (¬ NoFactorFrom (d - 2) p →
        ∃ c, ReachPos (stage8Cfg a b r L R) c ∧ step catalanMersenne18 c = none) := by
  induction r with
  | zero =>
    intro a b d p L R hab hb hsum hzero
    have ha : a = 0 := hzero rfl
    have hbp : b = p := by omega
    constructor
    · intro _
      unfold stage8Cfg primeExitCfg
      rw [ha, hbp, ones_zero, ones_zero, mk'_cons]
      exact reach_refl _
    · intro hnf
      exfalso
      exact hnf (fun x hx1 hx2 _ => by omega)
  | succ r' ih =>
    intro a b d p L R hab hb hsum _
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    have henter := stage8_enter_kernel a b' r' L R
    have hker := kernel_loop r' 0 (a + b' + 1) 0 0 d p L R (by omega) (by omega) (by omega)
    constructor
    · intro hnf
      have hnd : ¬ d ∣ p := hnf d (by omega) (by omega)
      obtain ⟨a1, b1, hab1, hb1, hzero1, hnext⟩ := hker.2 hnd
      rw [show p - (d + 1) = r' by omega] at hnext
      have hrec := ih a1 b1 (d + 1) p L R hab1 hb1 (by omega) (fun hr0 => hzero1 (by omega))
      have hnf' : NoFactorFrom (d + 1 - 2) p := fun x hx1 hx2 => hnf x (by omega) hx2
      obtain ⟨s₁, _, hs₁⟩ := reachPos_trans henter hnext
      obtain ⟨s₂, hs₂⟩ := hrec.1 hnf'
      exact ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩
    · intro hnf
      by_cases hd : d ∣ p
      · obtain ⟨c, hc, hnone⟩ := hker.1 hd
        exact ⟨c, reachPos_trans henter hc, hnone⟩
      · obtain ⟨a1, b1, hab1, hb1, hzero1, hnext⟩ := hker.2 hd
        rw [show p - (d + 1) = r' by omega] at hnext
        have hrec := ih a1 b1 (d + 1) p L R hab1 hb1 (by omega) (fun hr0 => hzero1 (by omega))
        have hnf' : ¬ NoFactorFrom (d + 1 - 2) p := by
          intro hall
          apply hnf
          intro x hx1 hx2
          rcases Nat.eq_or_lt_of_le (show d ≤ x by omega) with rfl | hgt
          · exact hd
          · exact hall x (by omega) hx2
        obtain ⟨c, hc, hnone⟩ := hrec.2 hnf'
        exact ⟨c, reachPos_trans henter (reachPos_trans hnext hc), hnone⟩

private theorem kernel_prime {p : ℕ} (hp : IsPrime p) (L R : ListBlank (Fin 2)) :
    ReachPos (entryCfg p L R) (primeExitCfg p L R) := by
  obtain ⟨hp2, hnf⟩ := hp
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h1 := entry_to_stage8 p' L R
  have h2 := (stage8_loop p' 0 2 2 (p' + 2) L R rfl (by omega) (by omega) (fun _ => rfl)).1 hnf
  exact reachPos_trans_reach h1 h2

private theorem kernel_composite {p : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ IsPrime p)
    (L R : ListBlank (Fin 2)) :
    ∃ c, ReachPos (entryCfg p L R) c ∧ step catalanMersenne18 c = none := by
  have hnf : ¬ NoFactorFrom 0 p := fun h => hnp ⟨hp2, h⟩
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h1 := entry_to_stage8 p' L R
  obtain ⟨c, hc, hnone⟩ :=
    (stage8_loop p' 0 2 2 (p' + 2) L R rfl (by omega) (by omega) (fun _ => rfl)).2 hnf
  exact ⟨c, reachPos_trans h1 hc, hnone⟩

/-! ### 5-State `p ↦ 2^p - 1` Outer Engine (`states 0..4`) & 3-Step Self-Boot -/

private def stageCfg (n : ℕ) : Cfg 18 2 :=
  entryCfg (catalanMersenne n) B0 B0

private def dCfg (k y : ℕ) : Cfg 18 2 :=
  ⟨2, mkL (ones k B0) (ones y B0)⟩

private theorem boot_3 :
    nSteps catalanMersenne18 3 init = some (stageCfg 0) := by
  unfold stageCfg entryCfg catalanMersenne
  rw [B0_cons_zero, B0_cons_zero, ones_succ 1, ones_succ 0, ones_zero, mk'_cons]
  rfl

private theorem double_loop (a b : ℕ) (L : ListBlank (Fin 2)) :
    Reach ⟨1, mkL (ones a (L.cons 0)) (ones b B0)⟩
      ⟨1, mkL (L.cons 0) (ones (2 * a + b) B0)⟩ := by
  induction a generalizing b with
  | zero =>
    simpa [ones_zero] using reach_refl ⟨1, mkL (L.cons 0) (ones b B0)⟩
  | succ a ih =>
    rw [ones_succ, mkL_cons]
    have h1 : step catalanMersenne18 ⟨1, ⟨1, ones a (L.cons 0), ones b B0⟩⟩ =
        some ⟨4, Tape.mk' ((ones a (L.cons 0)).cons 0) (ones b B0)⟩ :=
      stepR (q := 1) (q' := 4) (a := 1) (b := 0) rfl _ _
    have h2 := scanR_q4_1 b ((ones a (L.cons 0)).cons 0) B0
    have h3 : step catalanMersenne18 ⟨4, Tape.mk' (ones b ((ones a (L.cons 0)).cons 0)) B0⟩ =
        some ⟨0, mkL (ones b ((ones a (L.cons 0)).cons 0)) (B0.cons 1)⟩ := by
      rw [mk'_B0]
      exact stepL (q := 4) (q' := 0) (a := 0) (b := 1) rfl _ _
    have h4 := scanL_q0_1 b ((ones a (L.cons 0)).cons 0) (B0.cons 1)
    have h5 : step catalanMersenne18
          ⟨0, mkL ((ones a (L.cons 0)).cons 0) (ones b (B0.cons 1))⟩ =
        some ⟨1, mkL (ones a (L.cons 0)) (ones (b + 2) B0)⟩ := by
      rw [mkL_cons]
      have hs := stepL (q := 0) (q' := 1) (a := 0) (b := 1) rfl
        (ones a (L.cons 0)) (ones b (B0.cons 1))
      have hones : (ones b (B0.cons 1)).cons 1 = ones (b + 2) B0 := by
        rw [← ones_succ' b B0, ← ones_succ (b + 1) B0]
      rw [hones] at hs
      exact hs
    have h6 := ih (b + 2)
    rw [show 2 * a + (b + 2) = 2 * (a + 1) + b by omega] at h6
    exact reach_trans (reach_one h1)
      (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4 (reach_trans (reach_one h5) h6))))

private theorem pow_step (k y : ℕ) :
    ReachPos (dCfg (k + 1) y) (dCfg k (2 * y + 1)) := by
  unfold dCfg
  rw [ones_succ k, mkL_cons]
  have h1 : step catalanMersenne18 ⟨2, ⟨1, ones k B0, ones y B0⟩⟩ =
      some ⟨3, Tape.mk' ((ones k B0).cons 0) (ones y B0)⟩ :=
    stepR (q := 2) (q' := 3) (a := 1) (b := 0) rfl _ _
  have h2 := scanR_q3_1 y ((ones k B0).cons 0) B0
  have h3 : step catalanMersenne18 ⟨3, Tape.mk' (ones y ((ones k B0).cons 0)) B0⟩ =
      some ⟨1, mkL (ones y ((ones k B0).cons 0)) B0⟩ := by
    rw [mk'_B0]
    have hs := stepL (q := 3) (q' := 1) (a := 0) (b := 0) rfl (ones y ((ones k B0).cons 0)) B0
    rw [B0_cons_zero] at hs
    exact hs
  have h4 := double_loop y 0 (ones k B0)
  rw [ones_zero, Nat.add_zero] at h4
  have h5 : step catalanMersenne18 ⟨1, mkL ((ones k B0).cons 0) (ones (2 * y) B0)⟩ =
      some ⟨2, mkL (ones k B0) (ones (2 * y + 1) B0)⟩ := by
    rw [mkL_cons]
    exact stepL (q := 1) (q' := 2) (a := 0) (b := 1) rfl (ones k B0) (ones (2 * y) B0)
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4 (reach_one h5))))

private theorem pow_loop (k y : ℕ) :
    Reach (dCfg k y) (dCfg 0 (2 ^ k * (y + 1) - 1)) := by
  induction k generalizing y with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul, Nat.add_sub_cancel]
    exact reach_refl _
  | succ k ih =>
    have h1 := pow_step k y
    have h2 := ih (2 * y + 1)
    have hEq : 2 ^ k * (2 * y + 1 + 1) - 1 = 2 ^ (k + 1) * (y + 1) - 1 := by
      rw [Nat.pow_succ]
      have : 2 * y + 1 + 1 = 2 * (y + 1) := by omega
      rw [this, ← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 2]
    rw [hEq] at h2
    obtain ⟨s₁, _, hs₁⟩ := h1
    obtain ⟨s₂, hs₂⟩ := h2
    exact ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩

private theorem primeExit_to_next (p : ℕ) :
    ReachPos (primeExitCfg p B0 B0) (entryCfg (2 ^ p - 1) B0 B0) := by
  have h1 : step catalanMersenne18 (primeExitCfg p B0 B0) = some (dCfg p 0) := by
    unfold primeExitCfg dCfg
    rw [B0_cons_zero, B0_cons_zero, ones_zero]
    have hs := stepL (q := 8) (q' := 2) (a := 0) (b := 0) rfl (ones p B0) B0
    rw [B0_cons_zero] at hs
    exact hs
  have h2 := pow_loop p 0
  rw [Nat.zero_add, Nat.mul_one] at h2
  have h3 : step catalanMersenne18 (dCfg 0 (2 ^ p - 1)) =
      some (entryCfg (2 ^ p - 1) B0 B0) := by
    unfold dCfg entryCfg
    rw [ones_zero, mkL_B0, B0_cons_zero, B0_cons_zero]
    have hs := stepR (q := 2) (q' := 14) (a := 0) (b := 0) rfl B0 (ones (2 ^ p - 1) B0)
    rw [B0_cons_zero] at hs
    exact hs
  exact reachPos_trans_reach (reachPos_one h1) (reach_trans h2 (reach_one h3))

/-! ### Constructive Halting Equivalence -/

/-- Every Catalan–Mersenne number satisfies `2 ≤ catalanMersenne n`. -/
theorem two_le_catalanMersenne (n : ℕ) : 2 ≤ catalanMersenne n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    unfold catalanMersenne
    have h4 : 2 ^ 2 ≤ 2 ^ catalanMersenne n := Nat.pow_le_pow_right (by omega) ih
    omega

private theorem stage_advance (n : ℕ) (hp : IsPrime (catalanMersenne n)) :
    ReachPos (stageCfg n) (stageCfg (n + 1)) := by
  unfold stageCfg
  exact reachPos_trans (kernel_prime hp B0 B0) (primeExit_to_next (catalanMersenne n))

private theorem stage_halt (n : ℕ) (hnp : ¬ IsPrime (catalanMersenne n)) :
    ∃ s c, nSteps catalanMersenne18 s (stageCfg n) = some c ∧ step catalanMersenne18 c = none := by
  obtain ⟨c, ⟨s, _, hs⟩, hnone⟩ := kernel_composite (two_le_catalanMersenne n) hnp B0 B0
  exact ⟨s, c, hs, hnone⟩

private def noFactorFrom_dec (p d : ℕ) :
    Decidable (∀ x, d ≤ x → x < p → ¬ x ∣ p) :=
  if hlt : d < p then
    if hd : d ∣ p then
      isFalse fun h => h d le_rfl hlt hd
    else
      match noFactorFrom_dec p (d + 1) with
      | isTrue hrest =>
        isTrue fun x hx1 hx2 => by
          rcases Nat.eq_or_lt_of_le hx1 with rfl | hgt
          · exact hd
          · exact hrest x hgt hx2
      | isFalse hrest =>
        isFalse fun hall => hrest fun x hx1 hx2 => hall x (by omega) hx2
  else
    isTrue fun x hx1 hx2 => by omega
termination_by p - d

private def isPrime_dec (p : ℕ) : Decidable (IsPrime p) := by
  unfold IsPrime NoFactorFrom
  by_cases hp2 : 2 ≤ p
  · cases noFactorFrom_dec p 2 with
    | isTrue h => exact isTrue ⟨hp2, fun x hx1 hx2 => h x (by omega) hx2⟩
    | isFalse h => exact isFalse fun ⟨_, hall⟩ => h fun x hx1 hx2 => hall x (by omega) hx2
  · exact isFalse fun ⟨h, _⟩ => hp2 h

private theorem counterexample_or_all_stages (N : ℕ) :
    (∃ n : ℕ, ¬ IsPrime (catalanMersenne n)) ∨ (∀ n < N, IsPrime (catalanMersenne n)) := by
  induction N with
  | zero => exact Or.inr fun n hn => absurd hn (Nat.not_lt_zero n)
  | succ N ih =>
    rcases ih with hce | hall
    · exact Or.inl hce
    · cases isPrime_dec (catalanMersenne N) with
      | isTrue hN =>
        exact Or.inr fun n hn => by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
          · exact hall n hlt
          · exact hN
      | isFalse hN => exact Or.inl ⟨N, hN⟩

private theorem stage_iter_bounded (N : ℕ) (hall : ∀ n < N, IsPrime (catalanMersenne n)) :
    ∃ s, N ≤ s ∧ nSteps catalanMersenne18 s (stageCfg 0) = some (stageCfg N) := by
  induction N with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ N ih =>
    obtain ⟨s₁, _, hs₁⟩ := ih (fun n hn => hall n (Nat.lt_succ_of_lt hn))
    obtain ⟨s₂, _, hs₂⟩ := stage_advance N (hall N (Nat.lt_succ_self N))
    exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem stage_reach_or_halt (n : ℕ) :
    (∃ s, nSteps catalanMersenne18 s (stageCfg 0) = some (stageCfg n)) ∨
    (∃ s c, nSteps catalanMersenne18 s (stageCfg 0) = some c ∧
      step catalanMersenne18 c = none) := by
  induction n with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ n ih =>
    rcases ih with ⟨s₁, hs₁⟩ | hhalt
    · cases isPrime_dec (catalanMersenne n) with
      | isTrue hn =>
        obtain ⟨s₂, _, hs₂⟩ := stage_advance n hn
        exact Or.inl ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩
      | isFalse hn =>
        obtain ⟨s₂, c, hs₂, hnone⟩ := stage_halt n hn
        exact Or.inr ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hnone⟩
    · exact Or.inr hhalt

/-- The 18-state machine `catalan_mersenne_18` halts on the blank tape if and only if some term of
the Catalan–Mersenne sequence is composite (constructive, zero `Classical.choice`). -/
theorem halts_catalanMersenne18_iff :
    ConjectureMachines.Halts catalanMersenne18 ↔ ∃ n : ℕ, ¬ IsPrime (catalanMersenne n) := by
  unfold ConjectureMachines.Halts
  rw [reaches_eval' (nSteps_reaches boot_3)]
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
      rw [nSteps_eq_none_of_step_none s hk hnone (by omega)] at hs
      cases hs
  · rintro ⟨n, hn⟩
    have h_halt :
        ∃ s c, nSteps catalanMersenne18 s (stageCfg 0) = some c ∧
          step catalanMersenne18 c = none := by
      rcases stage_reach_or_halt n with ⟨s₁, hs₁⟩ | hhalt
      · obtain ⟨s₂, c, hs₂, hnone⟩ := stage_halt n hn
        exact ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hnone⟩
      · exact hhalt
    obtain ⟨s, c, hs, hnone⟩ := h_halt
    rw [Part.dom_iff_mem]
    exact ⟨c, mem_eval'.mpr ⟨nSteps_reaches hs, hnone⟩⟩

end ConjectureMachines.CatalanMersenne18
