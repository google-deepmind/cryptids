/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.CatalanMersenne18

/-!
# CatalanMersenne16 (`catalan_mersenne_16`)

The 16-state, 2-symbol blank-tape Turing machine `catalan_mersenne_16` reduces
`catalan_mersenne_18` by 2 states (`18 → 16`, `-11.11%`) and halts on the all-blank tape if and
only if some term of the Catalan–Mersenne sequence `c 0 = 2`, `c (n + 1) = 2 ^ (c n) - 1` is
composite (`∃ n, ¬ IsPrime (catalanMersenne n)`).

All proofs in this module are constructive (`["propext", "Quot.sound"]`, zero `Classical.choice`),
and `candidate_fewer_states` uses zero axioms (`[]`).

## Architecture Overview (`18 → 16` states)

1. **2-Step Blank-Tape Self-Boot**: Started in state `0` on the blank tape, the machine writes
   `11` and enters `entryCfg 2 = stageCfg 0` (`state 2` reading `0` right of `11`) at step `2`.
2. **11-State Composite-Halting Downward Primality Core (`states 5..15`)**: Eliminates `qD` and
   `qE` from `Core12` by keeping the marker `0` unfilled on `12(0) → 0L 13`, advancing directly to
   the counter eraser via `13(1) → 1L 14` when a divisor does not divide, and branching via
   `13(0) → 0L 15` to halt at `(15, 1) = none` on a proper divisor or exit at `(15, 0)` when only
   `1` divides. Stage entry `2(0) → 0L 5` enters `qM` on the rightmost `1` of `1^p`.
3. **5-State Mirrored `p ↦ 2^p - 1` Outer Engine (`states 0..4`)**: From `primeExitCfg (p - 1)`,
   three steps `15(0) → 3(0) → 1(0)` initialize `dCfg 1 (p - 1)`, and `states 0..4` iterate
   `y ↦ 2 * y + 1` for `p - 1` rounds to reach `dCfg (2 ^ p - 1) 0 = entryCfg (2 ^ p - 1)`.
-/

@[expose] public section

namespace ConjectureMachines.CatalanMersenne16

open Turing (Dir)
open StateTransition
open ErdosTernary15 (B0 B0_cons_zero nSteps nSteps_succ nSteps_reaches
  nSteps_bind_eq step_one reaches_imp_nSteps nSteps_eq_none_of_step_none)
open ErdosTernary14 (ones ones_succ')
open Goldbach21 (NoFactorFrom IsPrime)

local notation "mkL" => ErdosTernary15.Tape.mkL

/-- The 16-state Catalan–Mersenne candidate machine (`catalan_mersenne_16`), loaded from
`artifacts/catalan_mersenne_16/machine.txt` in `Machines.lean`. -/
abbrev catalanMersenne16 : Machine 16 2 := Machines.catalanMersenne16

/-- 18-state Catalan–Mersenne reference machine (`catalan_mersenne_18`). -/
abbrev reference : BundledMachine 2 := Machines.catalanMersenne18.bundle

/-- 16-state Catalan–Mersenne candidate machine (`catalan_mersenne_16`). -/
abbrev candidate : BundledMachine 2 := Machines.catalanMersenne16.bundle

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

private theorem stepR {q q' : Fin 16} {a b : Fin 2}
    (h : catalanMersenne16.transition q a = some (b, .right, q'))
    (L R : ListBlank (Fin 2)) :
    step catalanMersenne16 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

private theorem stepL {q q' : Fin 16} {a b : Fin 2}
    (h : catalanMersenne16.transition q a = some (b, .left, q'))
    (L R : ListBlank (Fin 2)) :
    step catalanMersenne16 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

private def Reach (c₁ c₂ : Cfg 16 2) : Prop :=
  ∃ s : ℕ, nSteps catalanMersenne16 s c₁ = some c₂

private def ReachPos (c₁ c₂ : Cfg 16 2) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ nSteps catalanMersenne16 s c₁ = some c₂

private theorem reach_refl (c : Cfg 16 2) : Reach c c := ⟨0, rfl⟩

private theorem reach_one {c₁ c₂ : Cfg 16 2} (h : step catalanMersenne16 c₁ = some c₂) :
    Reach c₁ c₂ :=
  ⟨1, step_one h⟩

private theorem reachPos_one {c₁ c₂ : Cfg 16 2} (h : step catalanMersenne16 c₁ = some c₂) :
    ReachPos c₁ c₂ :=
  ⟨1, le_rfl, step_one h⟩

private theorem reach_trans {c₁ c₂ c₃ : Cfg 16 2} (h₁ : Reach c₁ c₂) (h₂ : Reach c₂ c₃) :
    Reach c₁ c₃ := by
  obtain ⟨s₁, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_trans {c₁ c₂ c₃ : Cfg 16 2}
    (h₁ : ReachPos c₁ c₂) (h₂ : ReachPos c₂ c₃) : ReachPos c₁ c₃ := by
  obtain ⟨s₁, _, hs₁⟩ := h₁
  obtain ⟨s₂, _, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_trans_reach {c₁ c₂ c₃ : Cfg 16 2}
    (h₁ : ReachPos c₁ c₂) (h₂ : Reach c₂ c₃) : ReachPos c₁ c₃ := by
  obtain ⟨s₁, _, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem reach_trans_reachPos {c₁ c₂ c₃ : Cfg 16 2}
    (h₁ : Reach c₁ c₂) (h₂ : ReachPos c₂ c₃) : ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁⟩ := h₁
  obtain ⟨s₂, _, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

/-! ### Single-State Scanning Lemmas -/

private theorem scanR_q0_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨0, Tape.mk' L (ones k R)⟩ ⟨0, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR (q := 0) (q' := 0) (a := 1) (b := 1) rfl _ _))
      (ih (L.cons 1))

private theorem scanL_q3_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨3, mkL (ones k L) R⟩ ⟨3, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL (q := 3) (q' := 3) (a := 1) (b := 1) rfl _ _))
      (ih (R.cons 1))

private theorem scanL_q4_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨4, mkL (ones k L) R⟩ ⟨4, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL (q := 4) (q' := 4) (a := 1) (b := 1) rfl _ _))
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

private theorem scanL_q9_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨9, mkL (ones k L) R⟩ ⟨9, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL (q := 9) (q' := 9) (a := 1) (b := 1) rfl _ _))
      (ih (R.cons 1))

private theorem scanL_q10_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨10, mkL (ones k L) R⟩ ⟨10, mkL L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepL (q := 10) (q' := 10) (a := 1) (b := 0) rfl _ _))
      (ih (R.cons 0))

private theorem scanL_q11_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨11, mkL (ones k L) R⟩ ⟨11, mkL L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepL (q := 11) (q' := 11) (a := 1) (b := 0) rfl _ _))
      (ih (R.cons 0))

private theorem scanL_q12_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨12, mkL (ones k L) R⟩ ⟨12, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL (q := 12) (q' := 12) (a := 1) (b := 1) rfl _ _))
      (ih (R.cons 1))

private theorem scanL_q14_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨14, mkL (ones k L) R⟩ ⟨14, mkL L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepL (q := 14) (q' := 14) (a := 1) (b := 0) rfl _ _))
      (ih (R.cons 0))

/-! ### 11-State Downward Primality Core (`states 5..15`) -/

private def entryCfg (p : ℕ) : Cfg 16 2 :=
  ⟨2, ⟨0, ones p B0, B0⟩⟩

private def ctr (a b : ℕ) : ListBlank (Fin 2) :=
  ones b ((ones a B0).cons 0)

private def passL (a b s : ℕ) : ListBlank (Fin 2) :=
  ones s ((ctr a b).cons 0)

private def passCfg (a b s t : ℕ) : Cfg 16 2 :=
  ⟨8, Tape.mk' (passL a b s) (ones t B0)⟩

private def primeExitCfg (m : ℕ) : Cfg 16 2 :=
  ⟨15, ⟨0, B0, ((ones m B0).cons 0).cons 0⟩⟩

private def compHaltCfg (a' s : ℕ) : Cfg 16 2 :=
  ⟨15, ⟨1, ones a' B0, ((ones s B0).cons 0).cons 0⟩⟩

private theorem entry_to_pass (b : ℕ) :
    ReachPos (entryCfg (b + 2)) (passCfg 0 b 1 0) := by
  unfold entryCfg
  have h1 : step catalanMersenne16 ⟨2, ⟨0, ones (b + 2) B0, B0⟩⟩ =
      some ⟨5, ⟨1, ones (b + 1) B0, B0⟩⟩ := by
    have hs := stepL (q := 2) (q' := 5) (a := 0) (b := 0) rfl (ones (b + 2) B0) B0
    rw [B0_cons_zero, ones_succ (b + 1), mkL_cons] at hs
    exact hs
  have h2 : step catalanMersenne16 ⟨5, ⟨1, ones (b + 1) B0, B0⟩⟩ =
      some ⟨11, mkL (ones (b + 1) B0) (B0.cons 1)⟩ :=
    stepL (q := 5) (q' := 11) (a := 1) (b := 1) rfl _ _
  have h3 := scanL_q11_1 (b + 1) B0 (B0.cons 1)
  have h4 : step catalanMersenne16 ⟨11, mkL B0 (zeros (b + 1) (B0.cons 1))⟩ =
      some ⟨5, ⟨0, B0, zeros b (B0.cons 1)⟩⟩ := by
    rw [mkL_B0, zeros_succ]
    have hs := stepR (q := 11) (q' := 5) (a := 0) (b := 0) rfl B0 ((zeros b (B0.cons 1)).cons 0)
    rw [B0_cons_zero, mk'_cons] at hs
    exact hs
  have h5 : step catalanMersenne16 ⟨5, ⟨0, B0, zeros b (B0.cons 1)⟩⟩ =
      some ⟨6, Tape.mk' B0 (zeros b (B0.cons 1))⟩ := by
    have hs := stepR (q := 5) (q' := 6) (a := 0) (b := 0) rfl B0 (zeros b (B0.cons 1))
    rw [B0_cons_zero] at hs
    exact hs
  have h6 := scanR_q6_0 b B0 (B0.cons 1)
  have h7 : step catalanMersenne16 ⟨6, Tape.mk' (ones b B0) (B0.cons 1)⟩ =
      some ⟨7, ⟨0, (ones b B0).cons 0, B0⟩⟩ := by
    rw [mk'_cons]
    have hs := stepR (q := 6) (q' := 7) (a := 1) (b := 0) rfl (ones b B0) B0
    rw [mk'_B0] at hs
    exact hs
  have h8 : step catalanMersenne16 ⟨7, ⟨0, (ones b B0).cons 0, B0⟩⟩ =
      some (passCfg 0 b 1 0) := by
    have hs := stepR (q := 7) (q' := 8) (a := 0) (b := 1) rfl ((ones b B0).cons 0) B0
    unfold passCfg passL ctr
    rw [ones_zero, B0_cons_zero, ones_succ 0, ones_zero]
    exact hs
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans (reach_one h2) (reach_trans h3 (reach_trans (reach_one h4)
      (reach_trans (reach_one h5) (reach_trans h6
        (reach_trans (reach_one h7) (reach_one h8)))))))

private theorem pass_step (a b s t : ℕ) :
    ReachPos (passCfg a (b + 1) s (t + 1)) (passCfg (a + 1) b (s + 1) t) := by
  let Rt := (ones t B0).cons 0
  have h1 : step catalanMersenne16 (passCfg a (b + 1) s (t + 1)) =
      some ⟨9, mkL (ones s ((ctr a (b + 1)).cons 0)) Rt⟩ := by
    unfold passCfg passL
    rw [ones_succ t, mk'_cons]
    exact stepL (q := 8) (q' := 9) (a := 1) (b := 0) rfl _ _
  have h2 := scanL_q9_1 s ((ctr a (b + 1)).cons 0) Rt
  have h3 : step catalanMersenne16 ⟨9, mkL ((ctr a (b + 1)).cons 0) (ones s Rt)⟩ =
      some ⟨10, mkL (ones (b + 1) ((ones a B0).cons 0)) ((ones s Rt).cons 1)⟩ := by
    rw [mkL_cons]
    exact stepL (q := 9) (q' := 10) (a := 0) (b := 1) rfl _ _
  have h4 := scanL_q10_1 (b + 1) ((ones a B0).cons 0) ((ones s Rt).cons 1)
  have h5 : step catalanMersenne16
        ⟨10, mkL ((ones a B0).cons 0) (zeros (b + 1) ((ones s Rt).cons 1))⟩ =
      some ⟨5, ⟨0, ones (a + 1) B0, zeros b ((ones s Rt).cons 1)⟩⟩ := by
    rw [mkL_cons, zeros_succ]
    have hs := stepR (q := 10) (q' := 5) (a := 0) (b := 1) rfl
      (ones a B0) ((zeros b ((ones s Rt).cons 1)).cons 0)
    rw [mk'_cons, ← ones_succ a] at hs
    exact hs
  have h6 : step catalanMersenne16 ⟨5, ⟨0, ones (a + 1) B0, zeros b ((ones s Rt).cons 1)⟩⟩ =
      some ⟨6, Tape.mk' ((ones (a + 1) B0).cons 0) (zeros b ((ones s Rt).cons 1))⟩ :=
    stepR (q := 5) (q' := 6) (a := 0) (b := 0) rfl _ _
  have h7 := scanR_q6_0 b ((ones (a + 1) B0).cons 0) ((ones s Rt).cons 1)
  have h8 : step catalanMersenne16
        ⟨6, Tape.mk' (ones b ((ones (a + 1) B0).cons 0)) ((ones s Rt).cons 1)⟩ =
      some ⟨7, Tape.mk' ((ctr (a + 1) b).cons 0) (ones s Rt)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 6) (q' := 7) (a := 1) (b := 0) rfl _ _
  have h9 := scanR_q7_1 s ((ctr (a + 1) b).cons 0) Rt
  have h10 : step catalanMersenne16 ⟨7, Tape.mk' (ones s ((ctr (a + 1) b).cons 0)) Rt⟩ =
      some (passCfg (a + 1) b (s + 1) t) := by
    dsimp only [Rt]
    rw [mk'_cons]
    exact stepR (q := 7) (q' := 8) (a := 0) (b := 1) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4 (reach_trans (reach_one h5)
      (reach_trans (reach_one h6) (reach_trans h7 (reach_trans (reach_one h8)
        (reach_trans h9 (reach_one h10)))))))))

private theorem pass_wrap (a s t : ℕ) :
    ReachPos (passCfg a 0 s (t + 1)) (passCfg 0 a (s + 1) t) := by
  let Rt := (ones t B0).cons 0
  have h1 : step catalanMersenne16 (passCfg a 0 s (t + 1)) =
      some ⟨9, mkL (ones s ((ctr a 0).cons 0)) Rt⟩ := by
    unfold passCfg passL
    rw [ones_succ t, mk'_cons]
    exact stepL (q := 8) (q' := 9) (a := 1) (b := 0) rfl _ _
  have h2 := scanL_q9_1 s ((ctr a 0).cons 0) Rt
  have h3 : step catalanMersenne16 ⟨9, mkL ((ctr a 0).cons 0) (ones s Rt)⟩ =
      some ⟨10, ⟨0, ones a B0, (ones s Rt).cons 1⟩⟩ := by
    rw [mkL_cons]
    have hs := stepL (q := 9) (q' := 10) (a := 0) (b := 1) rfl (ctr a 0) (ones s Rt)
    unfold ctr at hs
    rw [ones_zero, mkL_cons] at hs
    exact hs
  have h4 : step catalanMersenne16 ⟨10, ⟨0, ones a B0, (ones s Rt).cons 1⟩⟩ =
      some ⟨5, ⟨1, ones (a + 1) B0, ones s Rt⟩⟩ := by
    have hs := stepR (q := 10) (q' := 5) (a := 0) (b := 1) rfl (ones a B0) ((ones s Rt).cons 1)
    rw [mk'_cons, ← ones_succ a] at hs
    exact hs
  have h5 : step catalanMersenne16 ⟨5, ⟨1, ones (a + 1) B0, ones s Rt⟩⟩ =
      some ⟨11, mkL (ones (a + 1) B0) ((ones s Rt).cons 1)⟩ :=
    stepL (q := 5) (q' := 11) (a := 1) (b := 1) rfl _ _
  have h6 := scanL_q11_1 (a + 1) B0 ((ones s Rt).cons 1)
  have h7 : step catalanMersenne16 ⟨11, mkL B0 (zeros (a + 1) ((ones s Rt).cons 1))⟩ =
      some ⟨5, ⟨0, B0, zeros a ((ones s Rt).cons 1)⟩⟩ := by
    rw [mkL_B0, zeros_succ]
    have hs := stepR (q := 11) (q' := 5) (a := 0) (b := 0) rfl
      B0 ((zeros a ((ones s Rt).cons 1)).cons 0)
    rw [B0_cons_zero, mk'_cons] at hs
    exact hs
  have h8 : step catalanMersenne16 ⟨5, ⟨0, B0, zeros a ((ones s Rt).cons 1)⟩⟩ =
      some ⟨6, Tape.mk' ((ones 0 B0).cons 0) (zeros a ((ones s Rt).cons 1))⟩ := by
    rw [ones_zero]
    exact stepR (q := 5) (q' := 6) (a := 0) (b := 0) rfl _ _
  have h9 := scanR_q6_0 a ((ones 0 B0).cons 0) ((ones s Rt).cons 1)
  have h10 : step catalanMersenne16
        ⟨6, Tape.mk' (ones a ((ones 0 B0).cons 0)) ((ones s Rt).cons 1)⟩ =
      some ⟨7, Tape.mk' ((ctr 0 a).cons 0) (ones s Rt)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 6) (q' := 7) (a := 1) (b := 0) rfl _ _
  have h11 := scanR_q7_1 s ((ctr 0 a).cons 0) Rt
  have h12 : step catalanMersenne16 ⟨7, Tape.mk' (ones s ((ctr 0 a).cons 0)) Rt⟩ =
      some (passCfg 0 a (s + 1) t) := by
    dsimp only [Rt]
    rw [mk'_cons]
    exact stepR (q := 7) (q' := 8) (a := 0) (b := 1) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans (reach_one h4)
      (reach_trans (reach_one h5) (reach_trans h6 (reach_trans (reach_one h7)
        (reach_trans (reach_one h8) (reach_trans h9 (reach_trans (reach_one h10)
          (reach_trans h11 (reach_one h12)))))))))))

private theorem succ_mod_lt {k e : ℕ} (h : k % e + 1 < e) : (k + 1) % e = k % e + 1 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < e by omega), Nat.mod_eq_of_lt h]

private theorem succ_mod_eq {k e : ℕ} (h : k % e + 1 = e) : (k + 1) % e = 0 := by
  rcases Nat.lt_or_ge 1 e with h1 | h1
  · rw [Nat.add_mod, Nat.mod_eq_of_lt h1, h, Nat.mod_self]
  · have he : e = 1 := by omega
    subst he
    exact Nat.mod_one _

private theorem passes (e s k : ℕ) : ∀ t,
    Reach (passCfg 0 e s (t + k))
      (passCfg (k % (e + 1)) (e - k % (e + 1)) (s + k) t) := by
  induction k with
  | zero =>
    intro t
    simp only [Nat.add_zero, Nat.zero_mod, Nat.sub_zero]
    exact reach_refl _
  | succ k ih =>
    intro t
    have ht : t + (k + 1) = t + 1 + k := by omega
    rw [ht]
    refine reach_trans (ih (t + 1)) ?_
    have hlt : k % (e + 1) < e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    rcases Nat.lt_or_ge (k % (e + 1)) e with h | h
    · have hb : e - k % (e + 1) = (e - k % (e + 1) - 1) + 1 := by omega
      have hm : (k + 1) % (e + 1) = k % (e + 1) + 1 := succ_mod_lt (by omega)
      have e1 : e - (k % (e + 1) + 1) = e - k % (e + 1) - 1 := by omega
      rw [hm, e1, hb]
      obtain ⟨st, _, hst⟩ := pass_step (k % (e + 1)) (e - k % (e + 1) - 1) (s + k) t
      exact ⟨st, hst⟩
    · have he : k % (e + 1) = e := by omega
      have hm : (k + 1) % (e + 1) = 0 := succ_mod_eq (by omega)
      rw [hm, he, Nat.sub_self, Nat.sub_zero]
      obtain ⟨st, _, hst⟩ := pass_wrap e (s + k) t
      exact ⟨st, hst⟩

private theorem end_div (a s : ℕ) :
    ReachPos (passCfg a 0 s 0)
      ⟨15, mkL (ones a B0) (((ones s B0).cons 0).cons 0)⟩ := by
  have h1 : step catalanMersenne16 (passCfg a 0 s 0) =
      some ⟨12, mkL (ones s ((ctr a 0).cons 0)) B0⟩ := by
    unfold passCfg passL
    rw [ones_zero, mk'_B0]
    have hs := stepL (q := 8) (q' := 12) (a := 0) (b := 0) rfl (ones s ((ctr a 0).cons 0)) B0
    rw [B0_cons_zero] at hs
    exact hs
  have h2 := scanL_q12_1 s ((ctr a 0).cons 0) B0
  have h3 : step catalanMersenne16 ⟨12, mkL ((ctr a 0).cons 0) (ones s B0)⟩ =
      some ⟨13, ⟨0, ones a B0, (ones s B0).cons 0⟩⟩ := by
    rw [mkL_cons]
    have hs := stepL (q := 12) (q' := 13) (a := 0) (b := 0) rfl (ctr a 0) (ones s B0)
    unfold ctr at hs
    rw [ones_zero, mkL_cons] at hs
    exact hs
  have h4 : step catalanMersenne16 ⟨13, ⟨0, ones a B0, (ones s B0).cons 0⟩⟩ =
      some ⟨15, mkL (ones a B0) (((ones s B0).cons 0).cons 0)⟩ :=
    stepL (q := 13) (q' := 15) (a := 0) (b := 0) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_one h4)))

private theorem end_prime (s : ℕ) :
    ReachPos (passCfg 0 0 s 0) (primeExitCfg s) := by
  have h := end_div 0 s
  rw [ones_zero, mkL_B0] at h
  exact h

private theorem end_comp (a' s : ℕ) :
    ReachPos (passCfg (a' + 1) 0 s 0) (compHaltCfg a' s) ∧
      step catalanMersenne16 (compHaltCfg a' s) = none := by
  have h := end_div (a' + 1) s
  rw [ones_succ, mkL_cons] at h
  exact ⟨h, rfl⟩

private theorem end_next_pass (a b' s : ℕ) :
    ReachPos (passCfg a (b' + 1) s 0) (passCfg 0 (a + b') 1 s) := by
  let Rs := ((ones s B0).cons 0).cons 1
  have h1 : step catalanMersenne16 (passCfg a (b' + 1) s 0) =
      some ⟨12, mkL (ones s ((ctr a (b' + 1)).cons 0)) B0⟩ := by
    unfold passCfg passL
    rw [ones_zero, mk'_B0]
    have hs := stepL (q := 8) (q' := 12) (a := 0) (b := 0) rfl
      (ones s ((ctr a (b' + 1)).cons 0)) B0
    rw [B0_cons_zero] at hs
    exact hs
  have h2 := scanL_q12_1 s ((ctr a (b' + 1)).cons 0) B0
  have h3 : step catalanMersenne16 ⟨12, mkL ((ctr a (b' + 1)).cons 0) (ones s B0)⟩ =
      some ⟨13, ⟨1, ones b' ((ones a B0).cons 0), (ones s B0).cons 0⟩⟩ := by
    rw [mkL_cons]
    have hs := stepL (q := 12) (q' := 13) (a := 0) (b := 0) rfl (ctr a (b' + 1)) (ones s B0)
    unfold ctr at hs
    rw [ones_succ b', mkL_cons] at hs
    exact hs
  have h4 : step catalanMersenne16 ⟨13, ⟨1, ones b' ((ones a B0).cons 0), (ones s B0).cons 0⟩⟩ =
      some ⟨14, mkL (ones b' ((ones a B0).cons 0)) Rs⟩ :=
    stepL (q := 13) (q' := 14) (a := 1) (b := 1) rfl _ _
  have h5 := scanL_q14_1 b' ((ones a B0).cons 0) Rs
  have h6 : step catalanMersenne16 ⟨14, mkL ((ones a B0).cons 0) (zeros b' Rs)⟩ =
      some ⟨11, mkL (ones a B0) ((zeros b' Rs).cons 0)⟩ := by
    rw [mkL_cons]
    exact stepL (q := 14) (q' := 11) (a := 0) (b := 0) rfl _ _
  have h7 := scanL_q11_1 a B0 ((zeros b' Rs).cons 0)
  have hZ : zeros a ((zeros b' Rs).cons 0) = (zeros (a + b') Rs).cons 0 := by
    rw [← zeros_succ b', ← zeros_add, show a + (b' + 1) = (a + b') + 1 by omega, zeros_succ]
  have h8 : step catalanMersenne16 ⟨11, mkL B0 (zeros a ((zeros b' Rs).cons 0))⟩ =
      some ⟨5, ⟨0, B0, zeros (a + b') Rs⟩⟩ := by
    rw [mkL_B0, hZ]
    have hs := stepR (q := 11) (q' := 5) (a := 0) (b := 0) rfl B0 ((zeros (a + b') Rs).cons 0)
    rw [B0_cons_zero, mk'_cons] at hs
    exact hs
  have h9 : step catalanMersenne16 ⟨5, ⟨0, B0, zeros (a + b') Rs⟩⟩ =
      some ⟨6, Tape.mk' ((ones 0 B0).cons 0) (zeros (a + b') Rs)⟩ := by
    rw [ones_zero]
    exact stepR (q := 5) (q' := 6) (a := 0) (b := 0) rfl _ _
  have h10 := scanR_q6_0 (a + b') ((ones 0 B0).cons 0) Rs
  have h11 : step catalanMersenne16 ⟨6, Tape.mk' (ones (a + b') ((ones 0 B0).cons 0)) Rs⟩ =
      some ⟨7, ⟨0, (ctr 0 (a + b')).cons 0, ones s B0⟩⟩ := by
    dsimp only [Rs]
    rw [mk'_cons]
    have hs := stepR (q := 6) (q' := 7) (a := 1) (b := 0) rfl
      (ones (a + b') ((ones 0 B0).cons 0)) ((ones s B0).cons 0)
    rw [mk'_cons] at hs
    exact hs
  have h12 : step catalanMersenne16 ⟨7, ⟨0, (ctr 0 (a + b')).cons 0, ones s B0⟩⟩ =
      some (passCfg 0 (a + b') 1 s) :=
    stepR (q := 7) (q' := 8) (a := 0) (b := 1) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans (reach_one h4)
      (reach_trans h5 (reach_trans (reach_one h6) (reach_trans h7 (reach_trans (reach_one h8)
        (reach_trans (reach_one h9) (reach_trans h10
          (reach_trans (reach_one h11) (reach_one h12)))))))))))

private theorem dvd_iff_mod (e t : ℕ) : (e + 1) ∣ (e + t + 2) ↔ t % (e + 1) = e := by
  have h1 : e + t + 2 = (t + 1) + (e + 1) := by omega
  rw [h1, Nat.dvd_add_self_right]
  have hlt : t % (e + 1) < e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  constructor
  · intro h
    have h0 : (t + 1) % (e + 1) = 0 := Nat.mod_eq_zero_of_dvd h
    rcases Nat.lt_or_ge (t % (e + 1)) e with hl | hl
    · have hm : (t + 1) % (e + 1) = t % (e + 1) + 1 := succ_mod_lt (by omega)
      omega
    · omega
  · intro h
    exact Nat.dvd_of_mod_eq_zero (succ_mod_eq (by omega))

private theorem rounds (e : ℕ) : ∀ t : ℕ,
    (IsPrime (e + t + 2) → ReachPos (passCfg 0 e 1 t) (primeExitCfg (e + t + 1))) ∧
    (¬ IsPrime (e + t + 2) →
      (∀ d, e + 2 ≤ d → d < e + t + 2 → ¬ d ∣ (e + t + 2)) →
      ∃ c, ReachPos (passCfg 0 e 1 t) c ∧ step catalanMersenne16 c = none) := by
  induction e with
  | zero =>
    intro t
    have hp0 := passes 0 1 t 0
    rw [Nat.zero_add, Nat.mod_one, Nat.sub_self, Nat.add_comm 1 t] at hp0
    have hexit : ReachPos (passCfg 0 0 1 t) (primeExitCfg (0 + t + 1)) := by
      rw [Nat.zero_add]
      exact reach_trans_reachPos hp0 (end_prime (t + 1))
    constructor
    · intro _
      exact hexit
    · intro hnp hhi
      exfalso
      exact hnp ⟨by omega, fun d hd1 hd2 => hhi d (by omega) hd2⟩
  | succ e ih =>
    intro t
    have hlt_bound : t % (e + 1 + 1) < e + 1 + 1 := Nat.mod_lt _ (by omega)
    have hp0 := passes (e + 1) 1 t 0
    rw [Nat.zero_add, Nat.add_comm 1 t] at hp0
    rcases Nat.lt_or_ge (t % (e + 1 + 1)) (e + 1) with hlt | hge
    · have hndvd : ¬ (e + 1 + 1) ∣ (e + 1 + t + 2) :=
        fun hd => absurd ((dvd_iff_mod (e + 1) t).1 hd) (by omega)
      have hsub : e + 1 - t % (e + 1 + 1) = (e - t % (e + 1 + 1)) + 1 := by omega
      rw [hsub] at hp0
      have hnext := end_next_pass (t % (e + 1 + 1)) (e - t % (e + 1 + 1)) (t + 1)
      rw [show t % (e + 1 + 1) + (e - t % (e + 1 + 1)) = e by omega] at hnext
      have hstep : ReachPos (passCfg 0 (e + 1) 1 t) (passCfg 0 e 1 (t + 1)) :=
        reach_trans_reachPos hp0 hnext
      have hrec := ih (t + 1)
      have hsum1 : e + (t + 1) + 2 = e + 1 + t + 2 := by omega
      have hsum2 : e + (t + 1) + 1 = e + 1 + t + 1 := by omega
      rw [hsum1, hsum2] at hrec
      constructor
      · intro hp
        exact reachPos_trans hstep (hrec.1 hp)
      · intro hnp hhi
        have hhi' : ∀ d, e + 2 ≤ d → d < e + 1 + t + 2 → ¬ d ∣ (e + 1 + t + 2) := by
          intro d hd1 hd2
          rcases Nat.eq_or_lt_of_le hd1 with rfl | hgt
          · exact hndvd
          · exact hhi d (by omega) hd2
        obtain ⟨c, hc, hnone⟩ := hrec.2 hnp hhi'
        exact ⟨c, reachPos_trans hstep hc, hnone⟩
    · have hmod : t % (e + 1 + 1) = e + 1 := by omega
      have hdvd : (e + 1 + 1) ∣ (e + 1 + t + 2) := (dvd_iff_mod (e + 1) t).2 hmod
      rw [hmod, Nat.sub_self] at hp0
      obtain ⟨hcomp, hnone⟩ := end_comp e (t + 1)
      have hhalt : ReachPos (passCfg 0 (e + 1) 1 t) (compHaltCfg e (t + 1)) :=
        reach_trans_reachPos hp0 hcomp
      constructor
      · intro hp
        exfalso
        exact hp.2 (e + 1 + 1) (by omega) (by omega) hdvd
      · intro _ _
        exact ⟨compHaltCfg e (t + 1), hhalt, hnone⟩

private theorem kernel_prime {p : ℕ} (hp : IsPrime p) :
    ReachPos (entryCfg p) (primeExitCfg (p - 1)) := by
  have hp2 : 2 ≤ p := hp.1
  obtain ⟨b, rfl⟩ : ∃ b, p = b + 2 := ⟨p - 2, by omega⟩
  have h1 := entry_to_pass b
  have h2 := (rounds b 0).1 (by simpa using hp)
  simpa using reachPos_trans h1 h2

private theorem kernel_composite {p : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ IsPrime p) :
    ∃ c, ReachPos (entryCfg p) c ∧ step catalanMersenne16 c = none := by
  obtain ⟨b, rfl⟩ : ∃ b, p = b + 2 := ⟨p - 2, by omega⟩
  have h1 := entry_to_pass b
  obtain ⟨c, hc, hnone⟩ := (rounds b 0).2 (by simpa using hnp) (fun _ hd1 hd2 => by omega)
  exact ⟨c, reachPos_trans h1 hc, hnone⟩

/-! ### 5-State Mirrored `p ↦ 2^p - 1` Outer Engine (`states 0..4`) & 2-Step Self-Boot -/

private def stageCfg (n : ℕ) : Cfg 16 2 :=
  entryCfg (catalanMersenne n)

private def dCfg (y k : ℕ) : Cfg 16 2 :=
  ⟨2, Tape.mk' (ones y B0) (ones k B0)⟩

private theorem boot_2 :
    nSteps catalanMersenne16 2 init = some (stageCfg 0) := by
  unfold stageCfg entryCfg catalanMersenne
  rfl

private theorem double_loop (a b : ℕ) (R : ListBlank (Fin 2)) :
    Reach ⟨1, Tape.mk' (ones b B0) (ones a (R.cons 0))⟩
      ⟨1, Tape.mk' (ones (2 * a + b) B0) (R.cons 0)⟩ := by
  induction a generalizing b with
  | zero =>
    simpa [ones_zero] using reach_refl ⟨1, Tape.mk' (ones b B0) (R.cons 0)⟩
  | succ a ih =>
    rw [ones_succ, mk'_cons]
    have h1 : step catalanMersenne16 ⟨1, ⟨1, ones b B0, ones a (R.cons 0)⟩⟩ =
        some ⟨4, mkL (ones b B0) ((ones a (R.cons 0)).cons 0)⟩ :=
      stepL (q := 1) (q' := 4) (a := 1) (b := 0) rfl _ _
    have h2 := scanL_q4_1 b B0 ((ones a (R.cons 0)).cons 0)
    have h3 : step catalanMersenne16 ⟨4, mkL B0 (ones b ((ones a (R.cons 0)).cons 0))⟩ =
        some ⟨0, Tape.mk' (B0.cons 1) (ones b ((ones a (R.cons 0)).cons 0))⟩ := by
      rw [mkL_B0]
      exact stepR (q := 4) (q' := 0) (a := 0) (b := 1) rfl _ _
    have h4 := scanR_q0_1 b (B0.cons 1) ((ones a (R.cons 0)).cons 0)
    have h5 : step catalanMersenne16
          ⟨0, Tape.mk' (ones b (B0.cons 1)) ((ones a (R.cons 0)).cons 0)⟩ =
        some ⟨1, Tape.mk' (ones (b + 2) B0) (ones a (R.cons 0))⟩ := by
      rw [mk'_cons]
      have hs := stepR (q := 0) (q' := 1) (a := 0) (b := 1) rfl
        (ones b (B0.cons 1)) (ones a (R.cons 0))
      have hones : (ones b (B0.cons 1)).cons 1 = ones (b + 2) B0 := by
        rw [← ones_succ' b B0, ← ones_succ (b + 1) B0]
      rw [hones] at hs
      exact hs
    have h6 := ih (b + 2)
    rw [show 2 * a + (b + 2) = 2 * (a + 1) + b by omega] at h6
    exact reach_trans (reach_one h1)
      (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4 (reach_trans (reach_one h5) h6))))

private theorem pow_step (y k : ℕ) :
    ReachPos (dCfg y (k + 1)) (dCfg (2 * y + 1) k) := by
  unfold dCfg
  rw [ones_succ k, mk'_cons]
  have h1 : step catalanMersenne16 ⟨2, ⟨1, ones y B0, ones k B0⟩⟩ =
      some ⟨3, mkL (ones y B0) ((ones k B0).cons 0)⟩ :=
    stepL (q := 2) (q' := 3) (a := 1) (b := 0) rfl _ _
  have h2 := scanL_q3_1 y B0 ((ones k B0).cons 0)
  have h3 : step catalanMersenne16 ⟨3, mkL B0 (ones y ((ones k B0).cons 0))⟩ =
      some ⟨1, Tape.mk' (ones 0 B0) (ones y ((ones k B0).cons 0))⟩ := by
    rw [mkL_B0, ones_zero]
    have hs := stepR (q := 3) (q' := 1) (a := 0) (b := 0) rfl B0 (ones y ((ones k B0).cons 0))
    rw [B0_cons_zero] at hs
    exact hs
  have h4 := double_loop y 0 (ones k B0)
  rw [Nat.add_zero] at h4
  have h5 : step catalanMersenne16 ⟨1, Tape.mk' (ones (2 * y) B0) ((ones k B0).cons 0)⟩ =
      some ⟨2, Tape.mk' (ones (2 * y + 1) B0) (ones k B0)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 1) (q' := 2) (a := 0) (b := 1) rfl (ones (2 * y) B0) (ones k B0)
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4 (reach_one h5))))

private theorem pow_loop (k y : ℕ) :
    Reach (dCfg y k) (dCfg (2 ^ k * (y + 1) - 1) 0) := by
  induction k generalizing y with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul, Nat.add_sub_cancel]
    exact reach_refl _
  | succ k ih =>
    have h1 := pow_step y k
    have h2 := ih (2 * y + 1)
    have hEq : 2 ^ k * (2 * y + 1 + 1) - 1 = 2 ^ (k + 1) * (y + 1) - 1 := by
      rw [Nat.pow_succ]
      have : 2 * y + 1 + 1 = 2 * (y + 1) := by omega
      rw [this, ← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 2]
    rw [hEq] at h2
    obtain ⟨s₁, _, hs₁⟩ := h1
    obtain ⟨s₂, hs₂⟩ := h2
    exact ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩

private theorem primeExit_to_next {p : ℕ} (hp2 : 2 ≤ p) :
    ReachPos (primeExitCfg (p - 1)) (entryCfg (2 ^ p - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 : step catalanMersenne16 (primeExitCfg m) =
      some ⟨3, ⟨0, B0, (ones m B0).cons 0⟩⟩ := by
    unfold primeExitCfg
    have hs := stepR (q := 15) (q' := 3) (a := 0) (b := 0) rfl B0 (((ones m B0).cons 0).cons 0)
    rw [B0_cons_zero, mk'_cons] at hs
    exact hs
  have h2 : step catalanMersenne16 ⟨3, ⟨0, B0, (ones m B0).cons 0⟩⟩ =
      some ⟨1, ⟨0, B0, ones m B0⟩⟩ := by
    have hs := stepR (q := 3) (q' := 1) (a := 0) (b := 0) rfl B0 ((ones m B0).cons 0)
    rw [B0_cons_zero, mk'_cons] at hs
    exact hs
  have h3 : step catalanMersenne16 ⟨1, ⟨0, B0, ones m B0⟩⟩ =
      some (dCfg 1 m) := by
    unfold dCfg
    have hs := stepR (q := 1) (q' := 2) (a := 0) (b := 1) rfl B0 (ones m B0)
    rw [ones_succ 0, ones_zero]
    exact hs
  have h4 := pow_loop m 1
  have hpow : 2 ^ m * (1 + 1) - 1 = 2 ^ (m + 1) - 1 := by
    rw [Nat.pow_succ]
  rw [hpow] at h4
  have h5 : dCfg (2 ^ (m + 1) - 1) 0 = entryCfg (2 ^ (m + 1) - 1) := by
    unfold dCfg entryCfg
    rw [ones_zero, mk'_B0]
  rw [h5] at h4
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans (reach_one h2) (reach_trans (reach_one h3) h4))

/-! ### Constructive Halting Equivalence & State Reduction -/

private theorem stage_advance (n : ℕ) (hp : IsPrime (catalanMersenne n)) :
    ReachPos (stageCfg n) (stageCfg (n + 1)) := by
  unfold stageCfg
  exact reachPos_trans (kernel_prime hp)
    (primeExit_to_next (CatalanMersenne18.two_le_catalanMersenne n))

private theorem stage_halt (n : ℕ) (hnp : ¬ IsPrime (catalanMersenne n)) :
    ∃ s c, nSteps catalanMersenne16 s (stageCfg n) = some c ∧
      step catalanMersenne16 c = none := by
  obtain ⟨c, ⟨s, _, hs⟩, hnone⟩ :=
    kernel_composite (CatalanMersenne18.two_le_catalanMersenne n) hnp
  exact ⟨s, c, hs, hnone⟩

private theorem counterexample_or_all_stages (N : ℕ) :
    (∃ n : ℕ, ¬ IsPrime (catalanMersenne n)) ∨ (∀ n < N, IsPrime (catalanMersenne n)) := by
  induction N with
  | zero => exact Or.inr fun n hn => absurd hn (Nat.not_lt_zero n)
  | succ N ih =>
    rcases ih with hce | hall
    · exact Or.inl hce
    · cases Goldbach21.instDecidableIsPrime (catalanMersenne N) with
      | isTrue hN =>
        exact Or.inr fun n hn => by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
          · exact hall n hlt
          · exact hN
      | isFalse hN => exact Or.inl ⟨N, hN⟩

private theorem stage_iter_bounded (N : ℕ) (hall : ∀ n < N, IsPrime (catalanMersenne n)) :
    ∃ s, N ≤ s ∧ nSteps catalanMersenne16 s (stageCfg 0) = some (stageCfg N) := by
  induction N with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ N ih =>
    obtain ⟨s₁, _, hs₁⟩ := ih (fun n hn => hall n (Nat.lt_succ_of_lt hn))
    obtain ⟨s₂, _, hs₂⟩ := stage_advance N (hall N (Nat.lt_succ_self N))
    exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem stage_reach_or_halt (n : ℕ) :
    (∃ s, nSteps catalanMersenne16 s (stageCfg 0) = some (stageCfg n)) ∨
    (∃ s c, nSteps catalanMersenne16 s (stageCfg 0) = some c ∧
      step catalanMersenne16 c = none) := by
  induction n with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ n ih =>
    rcases ih with ⟨s₁, hs₁⟩ | hhalt
    · cases Goldbach21.instDecidableIsPrime (catalanMersenne n) with
      | isTrue hn =>
        obtain ⟨s₂, _, hs₂⟩ := stage_advance n hn
        exact Or.inl ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩
      | isFalse hn =>
        obtain ⟨s₂, c, hs₂, hnone⟩ := stage_halt n hn
        exact Or.inr ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hnone⟩
    · exact Or.inr hhalt

/-- The 16-state machine `catalan_mersenne_16` halts on the blank tape if and only if some term of
the Catalan–Mersenne sequence is composite (constructive, zero `Classical.choice`). -/
theorem halts_catalanMersenne16_iff :
    ConjectureMachines.Halts catalanMersenne16 ↔ ∃ n : ℕ, ¬ IsPrime (catalanMersenne n) := by
  unfold ConjectureMachines.Halts
  rw [reaches_eval' (nSteps_reaches boot_2)]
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
        ∃ s c, nSteps catalanMersenne16 s (stageCfg 0) = some c ∧
          step catalanMersenne16 c = none := by
      rcases stage_reach_or_halt n with ⟨s₁, hs₁⟩ | hhalt
      · obtain ⟨s₂, c, hs₂, hnone⟩ := stage_halt n hn
        exact ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hnone⟩
      · exact hhalt
    obtain ⟨s, c, hs, hnone⟩ := h_halt
    rw [Part.dom_iff_mem]
    exact ⟨c, mem_eval'.mpr ⟨nSteps_reaches hs, hnone⟩⟩

/-- The 16-state candidate machine halts on the blank tape if and only if the 18-state reference
machine `catalan_mersenne_18` does (constructive, zero `Classical.choice`). -/
theorem candidate_equivalent : Halts candidate ↔ Halts reference :=
  halts_catalanMersenne16_iff.trans CatalanMersenne18.halts_catalanMersenne18_iff.symm

/-- The 16-state candidate machine has strictly fewer states than the 18-state reference
(`16 < 18`, zero axioms). -/
theorem candidate_fewer_states : candidate.states < reference.states := by decide

end ConjectureMachines.CatalanMersenne16
