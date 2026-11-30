/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Goldbach21
public import Cryptids.ErdosTernary14

/-!
# Goldbach19 (`goldbach_19`)

The 19-state, 2-symbol blank-tape Turing machine `goldbach_19` (`goldbach_19_k14_boot`)
compresses `goldbach_21` (`21 → 19` states, `-2` states / `-9.52%`; `25 → 21 → 19` overall,
`-6` states / `-24.00%`) while constructively preserving blank-tape halting equivalence
(`candidate_equivalent`, proved without `Classical.choice`).

## Provenance and Attribution

* **19-state blank-tape machine (`goldbach_19_k14_boot`) and Lean 4 formalization (2026)**:
  Discovered and formalized by `Teruhashisama` with assistance from **Gemini-neon**, building on
  the 25-state baseline `goldbach_25` (Yijun Leng, 2024) and Google DeepMind's 21-state machine
  `goldbach_21` (Maxence Faldor and Moritz Firsching, 2026).

## Architecture Overview (`21 → 19` states)

1. **50-Step Blank-Tape Bootstrap**: Started in state `0` on the all-blank tape, `goldbach19`
   constructs `1110111` (`stageCfg 0 = pairCfg 2 2`, representing `n = 4`) in exactly `50` steps.
2. **14-State Single-Zero-Safe Primality Kernel (`states 0..13`)**: Given any block `1^(p+1)`
   flanked by at least one `0` on each side (`L 0 [14:1] 1^p 0 R`), trial division by
   `d = 2, ..., p - 1` uses a split divisor counter `1^a 0 1^b` (`a + b = d`) and an inner
   modulo-subtraction loop (`states 0, 1, 5, 6, 7, 8, 11, 12`) without touching cells outside the
   guard zeros. For `p = 1` it halts in `2` steps at `(2, 0)`; for prime `p` it exits to
   `L 0 0 1^p 0 [14:] R`; for composite `p` it restores `1^(p+1)` and exits to
   `L 0 1^(p+1) [15:0] R`.
3. **5-State Unified Outer Controller (`states 14..18`)**: Unifies left-composite recovery,
   right-composite recovery, and double-prime merging around a single **3-step lossless
   net-left-shift loop** (`16(1) → 0L10 → 10(1) → 1R9 → 9(0) → 1L16`), a **6-step separator hop**,
   and an **8-step automatic left-boundary bounce**.
-/

@[expose] public section

namespace ConjectureMachines.Goldbach19

open Turing (Dir)
open StateTransition
open ErdosTernary15 (B0 B0_cons_zero nSteps nSteps_succ nSteps_reaches
  nSteps_bind_eq step_one reaches_imp_nSteps nSteps_eq_none_of_step_none)
open ErdosTernary14 (ones ones_succ' ones_add)
open Goldbach21 (NoFactorFrom IsPrime HasGoldbachPair counterexample_or_all_stages)

local notation "mkL" => ErdosTernary15.Tape.mkL

/-- 21-state Goldbach reference machine (`goldbach_21`). -/
abbrev reference : BundledMachine 2 := Machines.goldbach21.bundle

/-- 19-state Goldbach candidate machine (`goldbach_19`). -/
abbrev candidate : BundledMachine 2 := Machines.goldbach19.bundle

/-- The candidate as a `Machine 19 2`. -/
abbrev goldbach19 : Machine 19 2 := Machines.goldbach19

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

private theorem stepR {q q' : Fin 19} {a b : Fin 2}
    (h : goldbach19.transition q a = some (b, .right, q'))
    (L R : ListBlank (Fin 2)) :
    step goldbach19 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

private theorem stepL {q q' : Fin 19} {a b : Fin 2}
    (h : goldbach19.transition q a = some (b, .left, q'))
    (L R : ListBlank (Fin 2)) :
    step goldbach19 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

private def Reach (c₁ c₂ : Cfg 19 2) : Prop :=
  ∃ s : ℕ, nSteps goldbach19 s c₁ = some c₂

private def ReachPos (c₁ c₂ : Cfg 19 2) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ nSteps goldbach19 s c₁ = some c₂

private theorem reach_refl (c : Cfg 19 2) : Reach c c := ⟨0, rfl⟩

private theorem reach_one {c₁ c₂ : Cfg 19 2} (h : step goldbach19 c₁ = some c₂) :
    Reach c₁ c₂ :=
  ⟨1, step_one h⟩

private theorem reachPos_one {c₁ c₂ : Cfg 19 2} (h : step goldbach19 c₁ = some c₂) :
    ReachPos c₁ c₂ :=
  ⟨1, le_rfl, step_one h⟩

private theorem reach_trans {c₁ c₂ c₃ : Cfg 19 2} (h₁ : Reach c₁ c₂) (h₂ : Reach c₂ c₃) :
    Reach c₁ c₃ := by
  obtain ⟨s₁, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_trans {c₁ c₂ c₃ : Cfg 19 2} (h₁ : ReachPos c₁ c₂) (h₂ : ReachPos c₂ c₃) :
    ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁
  obtain ⟨s₂, _, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_trans_reach {c₁ c₂ c₃ : Cfg 19 2}
    (h₁ : ReachPos c₁ c₂) (h₂ : Reach c₂ c₃) : ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_to_reach {c₁ c₂ : Cfg 19 2} (h : ReachPos c₁ c₂) : Reach c₁ c₂ := by
  obtain ⟨s, _, hs⟩ := h
  exact ⟨s, hs⟩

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

private theorem scanR_q15_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨15, Tape.mk' L (ones k R)⟩ ⟨15, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR (q := 15) (q' := 15) (a := 1) (b := 1) rfl _ _))
      (ih (L.cons 1))

/-! ### 14-State Single-Zero-Safe Primality Kernel -/

private def entryCfg (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 19 2 :=
  ⟨14, ⟨1, L.cons 0, ones p (R.cons 0)⟩⟩

private def haltCfg (L R : ListBlank (Fin 2)) : Cfg 19 2 :=
  ⟨2, ⟨0, ((L.cons 0).cons 0).cons 1, R⟩⟩

private def stage3Cfg (a b r : ℕ) (L R : ListBlank (Fin 2)) : Cfg 19 2 :=
  ⟨3, Tape.mk' (ones b ((ones a (L.cons 0)).cons 0)) (ones r (R.cons 0))⟩

private def kernelCfg (u v m q : ℕ) (L R : ListBlank (Fin 2)) : Cfg 19 2 :=
  ⟨12, ⟨0, ones u (L.cons 0), zeros v (ones m ((ones q (R.cons 0)).cons 0))⟩⟩

private def primeExitCfg (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 19 2 :=
  ⟨14, Tape.mk' ((ones p ((L.cons 0).cons 0)).cons 0) R⟩

private def compExitCfg (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 19 2 :=
  ⟨15, ⟨0, ones (p + 1) (L.cons 0), R⟩⟩

private theorem entry_p1_halts (L R : ListBlank (Fin 2)) :
    nSteps goldbach19 2 (entryCfg 1 L R) = some (haltCfg L R) ∧
      step goldbach19 (haltCfg L R) = none := by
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
  have h1 : step goldbach19 (stage3Cfg a (b + 2) (r' + 1) L R) =
      some ⟨4, ⟨1, ones (b + 1) L0, R0.cons 0⟩⟩ := by
    unfold stage3Cfg
    rw [ones_succ r', mk'_cons]
    have hs := stepL (q := 3) (q' := 4) (a := 1) (b := 0) rfl (ones (b + 2) L0) R0
    rw [ones_succ (b + 1), mkL_cons] at hs
    exact hs
  have h2 : step goldbach19 ⟨4, ⟨1, ones (b + 1) L0, R0.cons 0⟩⟩ =
      some ⟨13, mkL (ones (b + 1) L0) ((R0.cons 0).cons 1)⟩ :=
    stepL (q := 4) (q' := 13) (a := 1) (b := 1) rfl _ _
  have h3 := scanL_q13_1 (b + 1) L0 ((R0.cons 0).cons 1)
  have h4 : step goldbach19 ⟨13, mkL L0 (zeros (b + 1) ((R0.cons 0).cons 1))⟩ =
      some ⟨1, mkL (ones a (L.cons 0)) ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0)⟩ := by
    dsimp only [L0]
    rw [mkL_cons]
    exact stepL (q := 13) (q' := 1) (a := 0) (b := 0) rfl _ _
  have h5 := scanL_q1_1 a (L.cons 0) ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0)
  have hS : zeros a ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0) =
      (zeros (a + b + 1) ((R0.cons 0).cons 1)).cons 0 := by
    rw [← zeros_succ (b + 1), ← zeros_add, show a + (b + 2) = (a + b + 1) + 1 by omega, zeros_succ]
  have h6 : step goldbach19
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
  have h1 : step goldbach19 (kernelCfg u v (m + 1) (q' + 1) L R) =
      some ⟨6, Tape.mk' Lu (zeros v ((ones m Rq1).cons 1))⟩ :=
    stepR (q := 12) (q' := 6) (a := 0) (b := 0) rfl _ _
  have h2 := scanR_q6_0 v Lu ((ones m Rq1).cons 1)
  have h3 : step goldbach19 ⟨6, Tape.mk' (ones v Lu) ((ones m Rq1).cons 1)⟩ =
      some ⟨7, Tape.mk' ((ones v Lu).cons 0) (ones m Rq1)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 6) (q' := 7) (a := 1) (b := 0) rfl _ _
  have h4 := scanR_q7_1 m ((ones v Lu).cons 0) Rq1
  have h5 : step goldbach19 ⟨7, Tape.mk' (ones m ((ones v Lu).cons 0)) Rq1⟩ =
      some ⟨8, ⟨1, (ones m ((ones v Lu).cons 0)).cons 1, ones q' (R.cons 0)⟩⟩ := by
    dsimp only [Rq1]
    rw [mk'_cons]
    have hs := stepR (q := 7) (q' := 8) (a := 0) (b := 1) rfl
      (ones m ((ones v Lu).cons 0)) ((ones q' (R.cons 0)).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h6 : step goldbach19
        ⟨8, ⟨1, (ones m ((ones v Lu).cons 0)).cons 1, ones q' (R.cons 0)⟩⟩ =
      some ⟨11, mkL (ones (m + 1) ((ones v Lu).cons 0)) Rq⟩ :=
    stepL (q := 8) (q' := 11) (a := 1) (b := 0) rfl _ _
  have h7 := scanL_q11_1 (m + 1) ((ones v Lu).cons 0) Rq
  have h8 : step goldbach19 ⟨11, mkL ((ones v Lu).cons 0) (ones (m + 1) Rq)⟩ =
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
  have h3 : step goldbach19 ⟨5, mkL ((ones u (L.cons 0)).cons 0) (zeros (v' + 1) Rtail)⟩ =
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
  have h2 : step goldbach19 ⟨5, mkL ((ones u (L.cons 0)).cons 0) (ones (m + 2) Rtail)⟩ =
      some ⟨12, ⟨1, ones (u + 1) (L.cons 0), ones (m + 1) Rtail⟩⟩ := by
    rw [mkL_cons]
    have hs := stepR (q := 5) (q' := 12) (a := 0) (b := 1) rfl
      (ones u (L.cons 0)) ((ones (m + 1) Rtail).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h3 : step goldbach19 ⟨12, ⟨1, ones (u + 1) (L.cons 0), ones (m + 1) Rtail⟩⟩ =
      some ⟨1, mkL (ones (u + 1) (L.cons 0)) (ones (m + 2) Rtail)⟩ :=
    stepL (q := 12) (q' := 1) (a := 1) (b := 1) rfl _ _
  have h4 := scanL_q1_1 (u + 1) (L.cons 0) (ones (m + 2) Rtail)
  have h5 : step goldbach19 ⟨1, mkL (L.cons 0) (zeros (u + 1) (ones (m + 2) Rtail))⟩ =
      some (kernelCfg 0 u (m + 2) q' L R) := by
    rw [mkL_cons]
    have hs := stepR (q := 1) (q' := 12) (a := 0) (b := 0) rfl
      L ((zeros u (ones (m + 2) Rtail)).cons 0)
    rw [mk'_cons] at hs
    exact hs
  exact reachPos_trans_reach h1
    (reach_trans (reach_one h2) (reach_trans (reach_one h3) (reach_trans h4 (reach_one h5))))

private theorem kernel_sweep_q_zero (u v m : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u v (m + 1) 0 L R)
      ⟨10, mkL (ones v ((ones u (L.cons 0)).cons 0)) (ones (m + 2) (R.cons 0))⟩ := by
  let Lu := (ones u (L.cons 0)).cons 0
  let R00 := (R.cons 0).cons 0
  have h1 : step goldbach19 (kernelCfg u v (m + 1) 0 L R) =
      some ⟨6, Tape.mk' Lu (zeros v ((ones m R00).cons 1))⟩ :=
    stepR (q := 12) (q' := 6) (a := 0) (b := 0) rfl _ _
  have h2 := scanR_q6_0 v Lu ((ones m R00).cons 1)
  have h3 : step goldbach19 ⟨6, Tape.mk' (ones v Lu) ((ones m R00).cons 1)⟩ =
      some ⟨7, Tape.mk' ((ones v Lu).cons 0) (ones m R00)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 6) (q' := 7) (a := 1) (b := 0) rfl _ _
  have h4 := scanR_q7_1 m ((ones v Lu).cons 0) R00
  have h5 : step goldbach19 ⟨7, Tape.mk' (ones m ((ones v Lu).cons 0)) R00⟩ =
      some ⟨8, ⟨0, (ones m ((ones v Lu).cons 0)).cons 1, R⟩⟩ := by
    dsimp only [R00]
    rw [mk'_cons]
    have hs := stepR (q := 7) (q' := 8) (a := 0) (b := 1) rfl
      (ones m ((ones v Lu).cons 0)) (R.cons 0)
    rw [mk'_cons] at hs
    exact hs
  have h6 : step goldbach19 ⟨8, ⟨0, (ones m ((ones v Lu).cons 0)).cons 1, R⟩⟩ =
      some ⟨0, mkL (ones (m + 1) ((ones v Lu).cons 0)) (R.cons 0)⟩ :=
    stepL (q := 8) (q' := 0) (a := 0) (b := 0) rfl _ _
  have h7 := scanL_q0_1 (m + 1) ((ones v Lu).cons 0) (R.cons 0)
  have h8 : step goldbach19 ⟨0, mkL ((ones v Lu).cons 0) (ones (m + 1) (R.cons 0))⟩ =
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
  have h2 : step goldbach19 ⟨10, mkL ((ones u (L.cons 0)).cons 0) (ones (m + 2) (R.cons 0))⟩ =
      some ⟨15, Tape.mk' (ones (u + 1) (L.cons 0)) (ones (m + 2) (R.cons 0))⟩ := by
    rw [mkL_cons]
    exact stepR (q := 10) (q' := 15) (a := 0) (b := 1) rfl _ _
  have h3 := scanR_q15_1 (m + 2) (ones (u + 1) (L.cons 0)) (R.cons 0)
  have hEq : (⟨15, Tape.mk' (ones (m + 2) (ones (u + 1) (L.cons 0))) (R.cons 0)⟩ : Cfg 19 2) =
      compExitCfg (u + m + 2) L R := by
    unfold compExitCfg
    rw [mk'_cons, ← ones_add, show m + 2 + (u + 1) = u + m + 2 + 1 by omega]
  rw [hEq] at h3
  exact reachPos_trans_reach h1 (reach_trans (reach_one h2) h3)

private theorem kernel_finish_not_dvd (u v' m : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u (v' + 1) (m + 1) 0 L R) (stage3Cfg u (v' + 3) m L R) := by
  let Lu := (ones u (L.cons 0)).cons 0
  have h1 := kernel_sweep_q_zero u (v' + 1) m L R
  have h2 : step goldbach19 ⟨10, mkL (ones (v' + 1) Lu) (ones (m + 2) (R.cons 0))⟩ =
      some ⟨9, ⟨1, ones (v' + 1) Lu, (ones m (R.cons 0)).cons 1⟩⟩ := by
    rw [ones_succ v', mkL_cons]
    have hs := stepR (q := 10) (q' := 9) (a := 1) (b := 1) rfl
      (ones v' Lu) (((ones m (R.cons 0)).cons 1).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h3 : step goldbach19 ⟨9, ⟨1, ones (v' + 1) Lu, (ones m (R.cons 0)).cons 1⟩⟩ =
      some ⟨2, ⟨1, ones (v' + 2) Lu, ones m (R.cons 0)⟩⟩ := by
    have hs := stepR (q := 9) (q' := 2) (a := 1) (b := 1) rfl
      (ones (v' + 1) Lu) ((ones m (R.cons 0)).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h4 : step goldbach19 ⟨2, ⟨1, ones (v' + 2) Lu, ones m (R.cons 0)⟩⟩ =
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
      · intro _
        rw [hp]
        exact kernel_finish_dvd u m L R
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
        exact reachPos_trans hstep (hrec.1 hdvd)
      · intro hndvd
        obtain ⟨a, b, hab, hb, hzero, hreach⟩ := hrec.2 hndvd
        exact ⟨a, b, hab, hb, hzero, reachPos_trans hstep hreach⟩
    | succ v' =>
      have hstep := kernel_step_v_succ u v' m q' L R
      have hrec := ih (u + 1) v' (m + 1) k d p L R (by omega) (by omega) (by omega)
      constructor
      · intro hdvd
        exact reachPos_trans hstep (hrec.1 hdvd)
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
    · intro _
      rw [ha, hbp]
      exact stage3_prime_exit p L R
    · intro hnf
      exfalso
      exact hnf (fun x hx1 hx2 _ => by omega)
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
      by_cases hd : d ∣ p
      · exact reachPos_trans henter (hker.1 hd)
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
        exact reachPos_trans henter (reachPos_trans hnext (hrec.2 hnf'))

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

/-! ### 5-State Unified Outer Controller & 50-Step Blank-Tape Bootstrap -/

private def pairCfg (p q : ℕ) : Cfg 19 2 :=
  entryCfg p B0 (ones (q + 1) B0)

private def stageCfg (w : ℕ) : Cfg 19 2 :=
  pairCfg (2 * w + 2) 2

private theorem boot_50 :
    nSteps goldbach19 50 init = some (stageCfg 0) := by
  have h : nSteps goldbach19 50 init =
      some ⟨14, ⟨1, B0, ListBlank.mk [1, 1, 0, 1, 1, 1]⟩⟩ := rfl
  unfold stageCfg pairCfg entryCfg
  rw [B0_cons_zero]
  simpa [ones, B0, ListBlank.mk, ListBlank.append] using h

private theorem left_scan_16 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨16, ⟨1, ones k L, R⟩⟩ ⟨16, ⟨1, L, ones k R⟩⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, ones_succ']
    have h1 := stepL (q := 16) (q' := 10) (a := 1) (b := 0) rfl ((ones k L).cons 1) R
    rw [mkL_cons] at h1
    have h2 := stepR (q := 10) (q' := 9) (a := 1) (b := 1) rfl (ones k L) (R.cons 0)
    rw [mk'_cons] at h2
    have h3 := stepL (q := 9) (q' := 16) (a := 0) (b := 1) rfl ((ones k L).cons 1) R
    rw [mkL_cons] at h3
    exact reach_trans (reach_one h1)
      (reach_trans (reach_one h2) (reach_trans (reach_one h3) (ih (R.cons 1))))

private theorem left_bounce_16 (R' : ListBlank (Fin 2)) :
    ReachPos ⟨16, ⟨1, B0, R'.cons 1⟩⟩ ⟨14, ⟨1, B0, R'.cons 1⟩⟩ := by
  have h1 := stepL (q := 16) (q' := 10) (a := 1) (b := 0) rfl B0 (R'.cons 1)
  have h1' : step goldbach19 ⟨16, ⟨1, B0, R'.cons 1⟩⟩ =
      some ⟨10, ⟨0, B0, (R'.cons 1).cons 0⟩⟩ := by simpa [ErdosTernary15.Tape.mkL, B0] using h1
  have h2 := stepR (q := 10) (q' := 15) (a := 0) (b := 1) rfl B0 ((R'.cons 1).cons 0)
  rw [mk'_cons] at h2
  have h3 := stepR (q := 15) (q' := 17) (a := 0) (b := 0) rfl (B0.cons 1) (R'.cons 1)
  rw [mk'_cons] at h3
  have h4 := stepL (q := 17) (q' := 4) (a := 1) (b := 1) rfl ((B0.cons 1).cons 0) R'
  rw [mkL_cons] at h4
  have h5 := stepL (q := 4) (q' := 18) (a := 0) (b := 1) rfl (B0.cons 1) (R'.cons 1)
  rw [mkL_cons] at h5
  have h6 := stepL (q := 18) (q' := 16) (a := 1) (b := 0) rfl B0 ((R'.cons 1).cons 1)
  have h6' : step goldbach19 ⟨18, ⟨1, B0, (R'.cons 1).cons 1⟩⟩ =
      some ⟨16, ⟨0, B0, ((R'.cons 1).cons 1).cons 0⟩⟩ := by
    simpa [ErdosTernary15.Tape.mkL, B0] using h6
  have h7 := stepR (q := 16) (q' := 3) (a := 0) (b := 0) rfl B0 (((R'.cons 1).cons 1).cons 0)
  rw [mk'_cons, B0_cons_zero] at h7
  have h8 := stepR (q := 3) (q' := 14) (a := 0) (b := 0) rfl B0 ((R'.cons 1).cons 1)
  rw [mk'_cons, B0_cons_zero] at h8
  exact reachPos_trans_reach (reachPos_one h1')
    (reach_trans (reach_one h2) (reach_trans (reach_one h3) (reach_trans (reach_one h4)
      (reach_trans (reach_one h5) (reach_trans (reach_one h6')
        (reach_trans (reach_one h7) (reach_one h8)))))))

private theorem zero_hop_16 (L R' : ListBlank (Fin 2)) :
    ReachPos ⟨16, ⟨1, (L.cons 1).cons 0, R'.cons 1⟩⟩
      ⟨16, ⟨1, L, ((R'.cons 1).cons 1).cons 0⟩⟩ := by
  have h1 := stepL (q := 16) (q' := 10) (a := 1) (b := 0) rfl ((L.cons 1).cons 0) (R'.cons 1)
  rw [mkL_cons] at h1
  have h2 := stepR (q := 10) (q' := 15) (a := 0) (b := 1) rfl (L.cons 1) ((R'.cons 1).cons 0)
  rw [mk'_cons] at h2
  have h3 := stepR (q := 15) (q' := 17) (a := 0) (b := 0) rfl ((L.cons 1).cons 1) (R'.cons 1)
  rw [mk'_cons] at h3
  have h4 := stepL (q := 17) (q' := 4) (a := 1) (b := 1) rfl (((L.cons 1).cons 1).cons 0) R'
  rw [mkL_cons] at h4
  have h5 := stepL (q := 4) (q' := 18) (a := 0) (b := 1) rfl ((L.cons 1).cons 1) (R'.cons 1)
  rw [mkL_cons] at h5
  have h6 := stepL (q := 18) (q' := 16) (a := 1) (b := 0) rfl (L.cons 1) ((R'.cons 1).cons 1)
  rw [mkL_cons] at h6
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans (reach_one h2) (reach_trans (reach_one h3) (reach_trans (reach_one h4)
      (reach_trans (reach_one h5) (reach_one h6)))))

private theorem shift_15_one (L R' : ListBlank (Fin 2)) :
    ReachPos ⟨15, ⟨0, (L.cons 1).cons 1, R'.cons 1⟩⟩
      ⟨16, ⟨1, L, ((R'.cons 1).cons 1).cons 0⟩⟩ := by
  have h1 := stepR (q := 15) (q' := 17) (a := 0) (b := 0) rfl ((L.cons 1).cons 1) (R'.cons 1)
  rw [mk'_cons] at h1
  have h2 := stepL (q := 17) (q' := 4) (a := 1) (b := 1) rfl (((L.cons 1).cons 1).cons 0) R'
  rw [mkL_cons] at h2
  have h3 := stepL (q := 4) (q' := 18) (a := 0) (b := 1) rfl ((L.cons 1).cons 1) (R'.cons 1)
  rw [mkL_cons] at h3
  have h4 := stepL (q := 18) (q' := 16) (a := 1) (b := 0) rfl (L.cons 1) ((R'.cons 1).cons 1)
  rw [mkL_cons] at h4
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans (reach_one h2) (reach_trans (reach_one h3) (reach_one h4)))

private theorem turn_15_zero (L : ListBlank (Fin 2)) :
    ReachPos ⟨15, ⟨0, L.cons 1, B0⟩⟩ ⟨16, ⟨1, L, B0.cons 1⟩⟩ := by
  have h1 := stepR (q := 15) (q' := 17) (a := 0) (b := 0) rfl (L.cons 1) B0
  have h1' : step goldbach19 ⟨15, ⟨0, L.cons 1, B0⟩⟩ =
      some ⟨17, ⟨0, (L.cons 1).cons 0, B0⟩⟩ := by simpa [Tape.mk', B0] using h1
  have h2 := stepL (q := 17) (q' := 9) (a := 0) (b := 0) rfl ((L.cons 1).cons 0) B0
  rw [mkL_cons, B0_cons_zero] at h2
  have h3 := stepL (q := 9) (q' := 16) (a := 0) (b := 1) rfl (L.cons 1) B0
  rw [mkL_cons] at h3
  exact reachPos_trans_reach (reachPos_one h1') (reach_trans (reach_one h2) (reach_one h3))

private theorem merge_turn_14 (L : ListBlank (Fin 2)) :
    ReachPos ⟨14, ⟨0, (L.cons 1).cons 0, B0⟩⟩
      ⟨0, ⟨1, L, ((B0.cons 1).cons 1).cons 0⟩⟩ := by
  have h1 := stepR (q := 14) (q' := 4) (a := 0) (b := 0) rfl ((L.cons 1).cons 0) B0
  have h1' : step goldbach19 ⟨14, ⟨0, (L.cons 1).cons 0, B0⟩⟩ =
      some ⟨4, ⟨0, ((L.cons 1).cons 0).cons 0, B0⟩⟩ := by simpa [Tape.mk', B0] using h1
  have h2 := stepL (q := 4) (q' := 18) (a := 0) (b := 1) rfl (((L.cons 1).cons 0).cons 0) B0
  rw [mkL_cons] at h2
  have h3 := stepL (q := 18) (q' := 8) (a := 0) (b := 1) rfl ((L.cons 1).cons 0) (B0.cons 1)
  rw [mkL_cons] at h3
  have h4 := stepL (q := 8) (q' := 0) (a := 0) (b := 0) rfl (L.cons 1) ((B0.cons 1).cons 1)
  rw [mkL_cons] at h4
  exact reachPos_trans_reach (reachPos_one h1')
    (reach_trans (reach_one h2) (reach_trans (reach_one h3) (reach_one h4)))

/-! ### The Four Macro-Transitions on `pairCfg p q` -/

private theorem pair_one_halts (q : ℕ) :
    ∃ s c, nSteps goldbach19 s (pairCfg 1 q) = some c ∧ step goldbach19 c = none := by
  obtain ⟨hs, hh⟩ := entry_p1_halts B0 (ones (q + 1) B0)
  exact ⟨2, haltCfg B0 (ones (q + 1) B0), hs, hh⟩

private theorem pair_p_composite {p q : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ IsPrime p) :
    ReachPos (pairCfg p q) (pairCfg (p - 1) (q + 1)) := by
  have h1 := kernel_composite hp2 hnp B0 (ones (q + 1) B0)
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h2 := shift_15_one (ones (p' + 1) (B0.cons 0)) (ones q B0)
  have h3 := left_scan_16 (p' + 1) (B0.cons 0) ((((ones q B0).cons 1).cons 1).cons 0)
  have h4 := left_bounce_16 (ones p' ((ones (q + 2) B0).cons 0))
  have h3' : Reach ⟨16, ⟨1, ones (p' + 1) (B0.cons 0), (((ones q B0).cons 1).cons 1).cons 0⟩⟩
      ⟨16, ⟨1, B0, (ones p' ((ones (q + 2) B0).cons 0)).cons 1⟩⟩ := by
    simpa [B0_cons_zero, ones_succ] using h3
  have hEnd : (⟨14, ⟨1, B0, (ones p' ((ones (q + 2) B0).cons 0)).cons 1⟩⟩ : Cfg 19 2) =
      pairCfg (p' + 2 - 1) (q + 1) := by
    unfold pairCfg entryCfg
    rw [B0_cons_zero]
    simp only [show p' + 2 - 1 = p' + 1 by omega, ones_succ]
  rw [hEnd] at h4
  exact reachPos_trans h1 (reachPos_trans_reach h2 (reach_trans h3' (reachPos_to_reach h4)))

private theorem pair_p_prime_to_q {p q : ℕ} (hp : IsPrime p) :
    ReachPos (pairCfg p q) (entryCfg q (ones p B0) B0) := by
  have h1 := kernel_prime hp B0 (ones (q + 1) B0)
  have hEq : primeExitCfg p B0 (ones (q + 1) B0) = entryCfg q (ones p B0) B0 := by
    unfold primeExitCfg entryCfg
    rw [ones_succ, mk'_cons, B0_cons_zero, B0_cons_zero]
  rw [hEq] at h1
  exact h1

private theorem pair_p_prime_q_composite {p q : ℕ} (hp : IsPrime p)
    (hq2 : 2 ≤ q) (hnq : ¬ IsPrime q) :
    ReachPos (pairCfg p q) (pairCfg (p - 1) (q + 1)) := by
  have hp2 : 2 ≤ p := hp.1
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
  have h1 := pair_p_prime_to_q (q := q' + 2) hp
  have h2 := kernel_composite hq2 hnq (ones (p' + 2) B0) B0
  have h3 := turn_15_zero (ones (q' + 2) ((ones (p' + 2) B0).cons 0))
  have h4 := left_scan_16 (q' + 2) ((ones (p' + 2) B0).cons 0) (B0.cons 1)
  have h5 := zero_hop_16 (ones (p' + 1) B0) (ones (q' + 1) (B0.cons 1))
  have h6 := left_scan_16 (p' + 1) B0 ((((ones (q' + 1) (B0.cons 1)).cons 1).cons 1).cons 0)
  have h7 := left_bounce_16 (ones p' ((ones (q' + 4) B0).cons 0))
  have hRtail : ((ones (q' + 1) (B0.cons 1)).cons 1).cons 1 = ones (q' + 4) B0 := by
    rw [← ones_succ']
    rfl
  have h6' : Reach
      ⟨16, ⟨1, ones (p' + 1) B0, ((((ones (q' + 1) (B0.cons 1)).cons 1).cons 1).cons 0)⟩⟩
      ⟨16, ⟨1, B0, (ones p' ((ones (q' + 4) B0).cons 0)).cons 1⟩⟩ := by
    rw [hRtail]
    rw [hRtail] at h6
    simpa [ones_succ] using h6
  have hEnd : (⟨14, ⟨1, B0, (ones p' ((ones (q' + 4) B0).cons 0)).cons 1⟩⟩ : Cfg 19 2) =
      pairCfg (p' + 2 - 1) (q' + 2 + 1) := by
    unfold pairCfg entryCfg
    rw [B0_cons_zero]
    simp only [show p' + 2 - 1 = p' + 1 by omega, show q' + 2 + 1 + 1 = q' + 4 by omega, ones_succ]
  rw [hEnd] at h7
  exact reachPos_trans h1 (reachPos_trans h2 (reachPos_trans_reach h3
    (reach_trans h4 (reach_trans (reachPos_to_reach h5) (reach_trans h6' (reachPos_to_reach h7))))))

private theorem pair_both_prime {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) :
    ReachPos (pairCfg p q) (pairCfg (p + q) 2) := by
  have hp2 : 2 ≤ p := hp.1
  have hq2 : 2 ≤ q := hq.1
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
  have h1 := pair_p_prime_to_q (q := q' + 2) hp
  have h2 := kernel_prime hq (ones (p' + 2) B0) B0
  have h3 := merge_turn_14 (ones (q' + 1) (((ones (p' + 2) B0).cons 0).cons 0))
  have h3' : ReachPos (primeExitCfg (q' + 2) (ones (p' + 2) B0) B0)
      ⟨0, ⟨1, ones (q' + 1) (((ones (p' + 2) B0).cons 0).cons 0),
        ((B0.cons 1).cons 1).cons 0⟩⟩ := by
    unfold primeExitCfg
    simpa [Tape.mk', B0, ones_succ] using h3
  have h4 := scanL_q0_1 (q' + 2) (((ones (p' + 2) B0).cons 0).cons 0) (((B0.cons 1).cons 1).cons 0)
  rw [ones_succ (q' + 1), mkL_cons] at h4
  have h5 : step goldbach19
        ⟨0, mkL (((ones (p' + 2) B0).cons 0).cons 0)
          (ones (q' + 2) (((B0.cons 1).cons 1).cons 0))⟩ =
      some ⟨10, ⟨0, ones (p' + 2) B0,
        (ones (q' + 2) (((B0.cons 1).cons 1).cons 0)).cons 1⟩⟩ := by
    rw [mkL_cons]
    have hs := stepL (q := 0) (q' := 10) (a := 0) (b := 1) rfl
      ((ones (p' + 2) B0).cons 0) (ones (q' + 2) (((B0.cons 1).cons 1).cons 0))
    rw [mkL_cons] at hs
    exact hs
  have h6 : step goldbach19
        ⟨10, ⟨0, ones (p' + 2) B0,
          (ones (q' + 2) (((B0.cons 1).cons 1).cons 0)).cons 1⟩⟩ =
      some ⟨15, Tape.mk' (ones (p' + 3) B0)
        (ones (q' + 3) (((B0.cons 1).cons 1).cons 0))⟩ :=
    stepR (q := 10) (q' := 15) (a := 0) (b := 1) rfl _ _
  have h7 := scanR_q15_1 (q' + 3) (ones (p' + 3) B0) (((B0.cons 1).cons 1).cons 0)
  have h7Eq : (⟨15, Tape.mk' (ones (q' + 3) (ones (p' + 3) B0))
        (((B0.cons 1).cons 1).cons 0)⟩ : Cfg 19 2) =
      ⟨15, ⟨0, ((ones (p' + q' + 4) B0).cons 1).cons 1, (B0.cons 1).cons 1⟩⟩ := by
    rw [mk'_cons, ← ones_add, show q' + 3 + (p' + 3) = (p' + q' + 4) + 2 by omega]
    rfl
  rw [h7Eq] at h7
  have h8 := shift_15_one (ones (p' + q' + 4) B0) (B0.cons 1)
  have h9 := left_scan_16 (p' + q' + 4) B0 ((((B0.cons 1).cons 1).cons 1).cons 0)
  have h10 := left_bounce_16 (ones (p' + q' + 3) ((ones 3 B0).cons 0))
  have h9' : Reach
      ⟨16, ⟨1, ones (p' + q' + 4) B0, ((((B0.cons 1).cons 1).cons 1).cons 0)⟩⟩
      ⟨16, ⟨1, B0, (ones (p' + q' + 3) ((ones 3 B0).cons 0)).cons 1⟩⟩ := by
    simpa [ones_succ, ones_zero] using h9
  have hEnd : (⟨14, ⟨1, B0, (ones (p' + q' + 3) ((ones 3 B0).cons 0)).cons 1⟩⟩ : Cfg 19 2) =
      pairCfg ((p' + 2) + (q' + 2)) 2 := by
    unfold pairCfg entryCfg
    rw [B0_cons_zero]
    simp only [show (p' + 2) + (q' + 2) = (p' + q' + 3) + 1 by omega, ones_succ]
  rw [hEnd] at h10
  exact reachPos_trans h1 (reachPos_trans h2 (reachPos_trans_reach h3'
    (reach_trans h4 (reach_trans (reach_one h5) (reach_trans (reach_one h6)
      (reach_trans h7 (reach_trans (reachPos_to_reach h8)
        (reach_trans h9' (reachPos_to_reach h10)))))))))

/-! ### Stage Search & Constructive Halting Equivalence -/

private theorem search_advance (w q p0 : ℕ) (hq : 2 ≤ q) (hsum : q + (p0 + 1) = 2 * w + 4)
    {p' : ℕ} (hp' : p' ≤ p0)
    (hp1 : IsPrime (p' + 1)) (hq1 : IsPrime (2 * w + 4 - (p' + 1))) :
    ReachPos (pairCfg (p0 + 1) q) (stageCfg (w + 1)) := by
  induction p0 generalizing q with
  | zero =>
    have hp0 : p' = 0 := by omega
    subst hp0
    exact absurd hp1.1 (by omega)
  | succ p1 ih =>
    by_cases hcurr : IsPrime (p1 + 2) ∧ IsPrime q
    · have hbp := pair_both_prime hcurr.1 hcurr.2
      have hEq : pairCfg (p1 + 2 + q) 2 = stageCfg (w + 1) := by
        unfold stageCfg; congr 1; omega
      rwa [hEq] at hbp
    · have hstep : ReachPos (pairCfg (p1 + 2) q) (pairCfg (p1 + 1) (q + 1)) := by
        by_cases hpP : IsPrime (p1 + 2)
        · have hnq : ¬ IsPrime q := fun hqP => hcurr ⟨hpP, hqP⟩
          simpa [show p1 + 2 - 1 = p1 + 1 by omega] using pair_p_prime_q_composite hpP hq hnq
        · simpa [show p1 + 2 - 1 = p1 + 1 by omega] using pair_p_composite (q := q) (by omega) hpP
      have hp'_le : p' ≤ p1 := by
        rcases Nat.eq_or_lt_of_le hp' with rfl | hlt
        · exfalso
          apply hcurr
          have hq_eq : q = 2 * w + 4 - (p1 + 2) := by omega
          rw [hq_eq]
          exact ⟨hp1, hq1⟩
        · omega
      exact reachPos_trans hstep (ih (q + 1) (by omega) (by omega) hp'_le)

private theorem search_halt (w q p0 : ℕ) (hq : 2 ≤ q) (hsum : q + (p0 + 1) = 2 * w + 4)
    (hno : ∀ p' ≤ p0, ¬ (IsPrime (p' + 1) ∧ IsPrime (2 * w + 4 - (p' + 1)))) :
    ∃ s c, nSteps goldbach19 s (pairCfg (p0 + 1) q) = some c ∧ step goldbach19 c = none := by
  induction p0 generalizing q with
  | zero =>
    exact pair_one_halts q
  | succ p1 ih =>
    have hcurr : ¬ (IsPrime (p1 + 2) ∧ IsPrime q) := by
      intro ⟨hpP, hqP⟩
      have hq_eq : q = 2 * w + 4 - (p1 + 2) := by omega
      rw [hq_eq] at hqP
      exact hno (p1 + 1) (by omega) ⟨hpP, hqP⟩
    have hstep : ReachPos (pairCfg (p1 + 2) q) (pairCfg (p1 + 1) (q + 1)) := by
      by_cases hpP : IsPrime (p1 + 2)
      · have hnq : ¬ IsPrime q := fun hqP => hcurr ⟨hpP, hqP⟩
        simpa [show p1 + 2 - 1 = p1 + 1 by omega] using pair_p_prime_q_composite hpP hq hnq
      · simpa [show p1 + 2 - 1 = p1 + 1 by omega] using pair_p_composite (q := q) (by omega) hpP
    obtain ⟨s₁, _, hs₁⟩ := hstep
    obtain ⟨s₂, c, hs₂, hnone⟩ := ih (q + 1) (by omega) (by omega) (fun p' hp' => hno p' (by omega))
    exact ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hnone⟩

private theorem stage_advance (w : ℕ) (h : HasGoldbachPair (2 * w + 4)) :
    ReachPos (stageCfg w) (stageCfg (w + 1)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  have ha2 : 2 ≤ a := ha.1
  have hb2 : 2 ≤ b := hb.1
  have hp' : b - 1 ≤ 2 * w + 1 := by omega
  have hb_eq : b - 1 + 1 = b := by omega
  have ha_eq : 2 * w + 4 - (b - 1 + 1) = a := by omega
  refine search_advance w 2 (2 * w + 1) (by omega) (by omega) hp' ?_ ?_
  · rwa [hb_eq]
  · rwa [ha_eq]

private theorem stage_halt (w : ℕ) (h : ¬ HasGoldbachPair (2 * w + 4)) :
    ∃ s c, nSteps goldbach19 s (stageCfg w) = some c ∧ step goldbach19 c = none := by
  refine search_halt w 2 (2 * w + 1) (by omega) (by omega) ?_
  intro p' _ ⟨hp1, hq1⟩
  exact h ⟨2 * w + 4 - (p' + 1), p' + 1, hq1, hp1, by omega⟩

private theorem stage_iter_bounded (N : ℕ) (hall : ∀ w < N, HasGoldbachPair (2 * w + 4)) :
    ∃ s, N ≤ s ∧ nSteps goldbach19 s (stageCfg 0) = some (stageCfg N) := by
  induction N with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ N ih =>
    obtain ⟨s₁, _, hs₁⟩ := ih (fun w hw => hall w (Nat.lt_succ_of_lt hw))
    obtain ⟨s₂, _, hs₂⟩ := stage_advance N (hall N (Nat.lt_succ_self N))
    exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem stage_reach_or_halt (w : ℕ) :
    (∃ s, nSteps goldbach19 s (stageCfg 0) = some (stageCfg w)) ∨
    (∃ s c, nSteps goldbach19 s (stageCfg 0) = some c ∧ step goldbach19 c = none) := by
  induction w with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ w ih =>
    rcases ih with ⟨s₁, hs₁⟩ | hhalt
    · by_cases hw : HasGoldbachPair (2 * w + 4)
      · obtain ⟨s₂, _, hs₂⟩ := stage_advance w hw
        exact Or.inl ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩
      · obtain ⟨s₂, c, hs₂, hnone⟩ := stage_halt w hw
        exact Or.inr ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hnone⟩
    · exact Or.inr hhalt

/-- The 19-state machine `goldbach19` (`goldbach_19`) halts on the blank tape if and only if
there exists an even integer `2 * w + 4` with no Goldbach prime pair
(constructive, zero `Classical.choice`). -/
theorem halts_goldbach19_iff_exists_counterexample :
    ConjectureMachines.Halts goldbach19 ↔ ∃ w : ℕ, ¬ HasGoldbachPair (2 * w + 4) := by
  unfold ConjectureMachines.Halts
  rw [reaches_eval' (nSteps_reaches boot_50)]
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
  · rintro ⟨w, hw⟩
    have h_halt :
        ∃ s c, nSteps goldbach19 s (stageCfg 0) = some c ∧ step goldbach19 c = none := by
      rcases stage_reach_or_halt w with ⟨s₁, hs₁⟩ | hhalt
      · obtain ⟨s₂, c, hs₂, hnone⟩ := stage_halt w hw
        exact ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hnone⟩
      · exact hhalt
    obtain ⟨s, c, hs, hnone⟩ := h_halt
    rw [Part.dom_iff_mem]
    exact ⟨c, mem_eval'.mpr ⟨nSteps_reaches hs, hnone⟩⟩

/-- The 19-state candidate machine halts on the blank tape if and only if the 21-state reference
machine does (constructive, zero `Classical.choice`). -/
theorem candidate_equivalent : Halts candidate ↔ Halts reference :=
  halts_goldbach19_iff_exists_counterexample.trans
    (Goldbach21.halts_reference_iff_exists_counterexample.symm.trans
      Goldbach21.candidate_equivalent.symm)

/-- The candidate has 2 fewer states than the 21-state reference (`19 < 21`). -/
theorem candidate_fewer_states : candidate.states < reference.states := by
  decide +kernel

end ConjectureMachines.Goldbach19
