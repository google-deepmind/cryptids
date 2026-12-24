/-
Copyright 2026 The Cryptids contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.BrocardPrimes52Stage

/-!
# Boot path for `brocard_primes_52`

The machine starts on the blank tape and reaches the first stage configuration
`S 3 4 0 3` after a fixed finite prefix.
-/

@[expose] public section

namespace ConjectureMachines.BrocardPrimes52

open Turing (Dir)
open StateTransition
open Core12 (B0 B0_cons_zero nSteps nSteps_zero nSteps_succ nSteps_add nSteps_bind_eq
  step_one reaches_imp_nSteps nSteps_eq_none_of_step_none stepR stepL stepN rep rep_zero
  rep_succ rep_add sweepR sweepL Run Run1 mkL mkL_cons mk'_cons mk'_B0 mkL_B0)

/-- `51` sweeps over ones to the right. -/
theorem sweep51R (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨51, Tape.mk' L (rep 1 k R)⟩ =
      some ⟨51, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR (M := M) (q := 51) (a := 1) (b := 1) (fun L R => stepR rfl L R) k L R

/-- First four steps of the boot path. -/
theorem boot_0_to_4 :
    Run M c0 ⟨15, mkL ((B0.cons 1).cons 1) (B0.cons 1)⟩ := by
  refine Run.step (c₁ := ⟨43, mkL B0 (B0.cons 1)⟩) ?_ ?_
  · unfold c0
    exact stepL (M := M) (q := 0) (q' := 43) (a := 0) (b := 1) rfl B0 B0
  refine Run.step (c₁ := ⟨44, Tape.mk' (B0.cons 1) (B0.cons 1)⟩) ?_ ?_
  · exact stepR (M := M) (q := 43) (q' := 44) (a := 0) (b := 1) rfl B0 (B0.cons 1)
  refine Run.step (c₁ := ⟨50, Tape.mk' ((B0.cons 1).cons 1) B0⟩) ?_ ?_
  · exact stepR (M := M) (q := 44) (q' := 50) (a := 1) (b := 1) rfl (B0.cons 1) B0
  refine Run.step (c₁ := ⟨15, mkL ((B0.cons 1).cons 1) (B0.cons 1)⟩) ?_ ?_
  · exact stepL (M := M) (q := 50) (q' := 15) (a := 0) (b := 1) rfl
      ((B0.cons 1).cons 1) B0
  exact Run.refl _

/-- Steps four through twelve: the boot path reaches state `19` reading `0` on the left. -/
theorem boot_4_to_12 :
    Run M ⟨15, mkL ((B0.cons 1).cons 1) (B0.cons 1)⟩
      ⟨19, mkL B0 (rep 1 4 (B0.cons 0))⟩ := by
  refine Run.sweep (sweep15 2 (B0.cons 1) B0) ?_
  refine Run.step (c₁ := ⟨16, Tape.mk' ((rep 1 2 (B0.cons 1)).cons 0) B0⟩) ?_ ?_
  · exact stepR (M := M) (q := 15) (q' := 16) (a := 0) (b := 0) rfl
      (rep 1 2 (B0.cons 1)) B0
  refine Run.step (c₁ := ⟨17, mkL ((rep 1 2 (B0.cons 1)).cons 0) (B0.cons 0)⟩) ?_ ?_
  · exact stepL (M := M) (q := 16) (q' := 17) (a := 0) (b := 0) rfl
      ((rep 1 2 (B0.cons 1)).cons 0) B0
  refine Run.step (c₁ := ⟨19, mkL (rep 1 2 (B0.cons 1)) ((B0.cons 0).cons 1)⟩) ?_ ?_
  · exact stepL (M := M) (q := 17) (q' := 19) (a := 0) (b := 1) rfl
      (rep 1 2 (B0.cons 1)) (B0.cons 0)
  refine Run.trans (Run.sweep (sweep19L 3 B0 ((B0.cons 0).cons 1)) (Run.refl _)) ?_
  exact Run.eq (by simp only [rep_succ, rep_zero])

/-- Steps twelve through twenty-four: the boot path reaches state `48`. -/
theorem boot_12_to_24 :
    Run M ⟨19, mkL B0 (rep 1 4 (B0.cons 0))⟩
      ⟨48, mkL (rep 1 6 (((B0.cons 1).cons 1).cons 0)) (B0.cons 1)⟩ := by
  let R13 := (rep 1 4 (B0.cons 0)).cons 0
  let L17 := ((B0.cons 1).cons 1).cons 0
  refine Run.step (c₁ := ⟨20, mkL B0 R13⟩) ?_ ?_
  · exact stepL (M := M) (q := 19) (q' := 20) (a := 0) (b := 0) rfl B0
      (rep 1 4 (B0.cons 0))
  refine Run.step (c₁ := ⟨21, mkL B0 (R13.cons 1)⟩) ?_ ?_
  · exact stepL (M := M) (q := 20) (q' := 21) (a := 0) (b := 1) rfl B0 R13
  refine Run.step (c₁ := ⟨34, Tape.mk' (B0.cons 1) (R13.cons 1)⟩) ?_ ?_
  · exact stepR (M := M) (q := 21) (q' := 34) (a := 0) (b := 1) rfl B0 (R13.cons 1)
  refine Run.sweep (sweep34R 1 (B0.cons 1) R13) ?_
  refine Run.step (c₁ := ⟨35, Tape.mk' L17 R13.tail⟩) ?_ ?_
  · exact stepR (M := M) (q := 34) (q' := 35) (a := 0) (b := 0) rfl
      ((B0.cons 1).cons 1) R13.tail
  refine Run.sweep (sweep35R 4 L17 (B0.cons 0)) ?_
  refine Run.step (c₁ := ⟨30, Tape.mk' ((rep 1 4 L17).cons 1) B0⟩) ?_ ?_
  · exact stepR (M := M) (q := 35) (q' := 30) (a := 0) (b := 1) rfl
      (rep 1 4 L17) B0
  refine Run.step (c₁ := ⟨45, Tape.mk' (((rep 1 4 L17).cons 1).cons 1) B0⟩) ?_ ?_
  · exact stepR (M := M) (q := 30) (q' := 45) (a := 0) (b := 1) rfl
      ((rep 1 4 L17).cons 1) B0
  refine Run.step (c₁ := ⟨48, mkL (((rep 1 4 L17).cons 1).cons 1) (B0.cons 1)⟩) ?_ ?_
  · exact stepL (M := M) (q := 45) (q' := 48) (a := 0) (b := 1) rfl
      (((rep 1 4 L17).cons 1).cons 1) B0
  exact Run.eq (by simp [L17, rep_succ])

/-- Steps twenty-four through thirty: sweep the six-cell block to its left zero. -/
theorem boot_24_to_30 :
    Run M ⟨48, mkL (rep 1 6 (((B0.cons 1).cons 1).cons 0)) (B0.cons 1)⟩
      ⟨48, mkL (((B0.cons 1).cons 1).cons 0)
        (rep 1 6 (B0.cons 1))⟩ := by
  let L17 := ((B0.cons 1).cons 1).cons 0
  refine Run.sweep (sweep48L 6 L17 (B0.cons 1)) ?_
  exact Run.refl _

/-- Steps thirty through thirty-nine: the boot path reaches state `51` for its last right sweep. -/
theorem boot_30_to_39 :
    Run M ⟨48, mkL (((B0.cons 1).cons 1).cons 0) (rep 1 6 (B0.cons 1))⟩
      ⟨51, Tape.mk' (((((((B0.cons 1).cons 0).cons 1).cons 1).cons 1).cons 0).cons 1)
        (rep 1 2 (B0.cons 1))⟩ := by
  let L17 := ((B0.cons 1).cons 1).cons 0
  let A := (B0.cons 1).cons 0
  refine Run.step (c₁ := ⟨39, mkL L17.tail ((rep 1 6 (B0.cons 1)).cons 0)⟩) ?_ ?_
  · exact stepL (M := M) (q := 48) (q' := 39) (a := 0) (b := 0) rfl
      L17.tail (rep 1 6 (B0.cons 1))
  refine Run.step (c₁ := ⟨40, Tape.mk' A ((rep 1 6 (B0.cons 1)).cons 0)⟩) ?_ ?_
  · exact stepR (M := M) (q := 39) (q' := 40) (a := 1) (b := 0) rfl
      (B0.cons 1) ((rep 1 6 (B0.cons 1)).cons 0)
  refine Run.step (c₁ := ⟨41, Tape.mk' (A.cons 0) (rep 1 6 (B0.cons 1))⟩) ?_ ?_
  · exact stepR (M := M) (q := 40) (q' := 41) (a := 0) (b := 0) rfl
      A (rep 1 6 (B0.cons 1))
  refine Run.step (c₁ := ⟨42, mkL (A.cons 0) ((rep 1 5 (B0.cons 1)).cons 1)⟩) ?_ ?_
  · exact stepL (M := M) (q := 41) (q' := 42) (a := 1) (b := 1) rfl
      (A.cons 0) (rep 1 5 (B0.cons 1))
  refine Run.step (c₁ := ⟨43, Tape.mk' (A.cons 1) ((rep 1 5 (B0.cons 1)).cons 1)⟩) ?_ ?_
  · exact stepR (M := M) (q := 42) (q' := 43) (a := 0) (b := 1) rfl
      A ((rep 1 5 (B0.cons 1)).cons 1)
  refine Run.step (c₁ := ⟨44, Tape.mk' ((A.cons 1).cons 1) (rep 1 5 (B0.cons 1))⟩) ?_ ?_
  · exact stepR (M := M) (q := 43) (q' := 44) (a := 1) (b := 1) rfl
      (A.cons 1) (rep 1 5 (B0.cons 1))
  refine Run.step (c₁ := ⟨50, Tape.mk' (((A.cons 1).cons 1).cons 1) (rep 1 4 (B0.cons 1))⟩) ?_ ?_
  · exact stepR (M := M) (q := 44) (q' := 50) (a := 1) (b := 1) rfl
      ((A.cons 1).cons 1) (rep 1 4 (B0.cons 1))
  refine Run.step (c₁ := ⟨0, Tape.mk' ((((A.cons 1).cons 1).cons 1).cons 0)
      (rep 1 3 (B0.cons 1))⟩) ?_ ?_
  · exact stepR (M := M) (q := 50) (q' := 0) (a := 1) (b := 0) rfl
      (((A.cons 1).cons 1).cons 1) (rep 1 3 (B0.cons 1))
  refine Run.step (c₁ := ⟨51, Tape.mk' (((((A.cons 1).cons 1).cons 1).cons 0).cons 1)
      (rep 1 2 (B0.cons 1))⟩) ?_ ?_
  · exact stepR (M := M) (q := 0) (q' := 51) (a := 1) (b := 1) rfl
      ((((A.cons 1).cons 1).cons 1).cons 0) (rep 1 2 (B0.cons 1))
  exact Run.refl _

/-- Steps thirty-nine through sixty-four: the remaining sweeps reach the first stage. -/
theorem boot_39_to_64 :
    Run M
      ⟨51, Tape.mk' (((((((B0.cons 1).cons 0).cons 1).cons 1).cons 1).cons 0).cons 1)
        (rep 1 2 (B0.cons 1))⟩
      (S 3 4 0 3) := by
  let L39 := (((((((B0.cons 1).cons 0).cons 1).cons 1).cons 1).cons 0).cons 1)
  let A := (B0.cons 1).cons 0
  let T := rep 1 2 (B0.cons 1)
  let R27 := T.cons 0 |>.cons 0
  let R56 := (rep 1 4 R27).cons 0
  let Lbase := ((rep 1 3 L39).cons 0).cons 0
  refine Run.sweep (sweep51R 3 L39 B0) ?_
  refine Run.step (c₁ := ⟨23, Tape.mk' ((rep 1 3 L39).cons 0) B0⟩) ?_ ?_
  · exact stepR (M := M) (q := 51) (q' := 23) (a := 0) (b := 0) rfl
      (rep 1 3 L39) B0
  refine Run.step (c₁ := ⟨24, Tape.mk' (((rep 1 3 L39).cons 0).cons 0) B0⟩) ?_ ?_
  · exact stepR (M := M) (q := 23) (q' := 24) (a := 0) (b := 0) rfl
      ((rep 1 3 L39).cons 0) B0
  refine Run.step (c₁ := ⟨30, Tape.mk' ((((rep 1 3 L39).cons 0).cons 0).cons 1) B0⟩) ?_ ?_
  · exact stepR (M := M) (q := 24) (q' := 30) (a := 0) (b := 1) rfl
      (((rep 1 3 L39).cons 0).cons 0) B0
  refine Run.step (c₁ := ⟨45, Tape.mk' (((((rep 1 3 L39).cons 0).cons 0).cons 1).cons 1) B0⟩) ?_ ?_
  · exact stepR (M := M) (q := 30) (q' := 45) (a := 0) (b := 1) rfl
      ((((rep 1 3 L39).cons 0).cons 0).cons 1) B0
  refine Run.step (c₁ := ⟨48, mkL (rep 1 2 Lbase) (B0.cons 1)⟩) ?_ ?_
  · exact stepL (M := M) (q := 45) (q' := 48) (a := 0) (b := 1) rfl
      (rep 1 2 Lbase) B0
  refine Run.sweep (sweep48L 2 Lbase (B0.cons 1)) ?_
  refine Run.step (c₁ := ⟨39, mkL ((rep 1 3 L39).cons 0) (T.cons 0)⟩) ?_ ?_
  · exact stepL (M := M) (q := 48) (q' := 39) (a := 0) (b := 0) rfl
      Lbase.tail T
  refine Run.step (c₁ := ⟨27, mkL (rep 1 4 L39.tail) R27⟩) ?_ ?_
  · have hrep : rep 1 3 L39 = rep 1 4 L39.tail := by
      simp [L39, rep_succ, rep_zero]
    simpa only [mkL_cons, T, R27, hrep] using
      (stepL (M := M) (q := 39) (q' := 27) (a := 0) (b := 0) rfl
        (rep 1 3 L39) (T.cons 0))
  refine Run.sweep (sweep27L 4 L39.tail R27) ?_
  refine Run.step (c₁ := ⟨28, mkL (rep 1 3 A) R56⟩) ?_ ?_
  · have hL : L39.tail.tail = rep 1 3 A := by
      simp [A, L39, rep_succ, rep_zero]
    simpa only [mkL_cons, ListBlank.tail_cons, ListBlank.head_cons, L39, A, hL,
      R27, R56, rep_succ, rep_zero] using
      (stepL (M := M) (q := 27) (q' := 28) (a := 0) (b := 0) rfl
        (L39.tail.tail) (rep 1 4 R27))
  refine Run.sweep (sweep28L 3 A R56) ?_
  refine Run.step (c₁ := ⟨29, Tape.mk' ((B0.cons 1).cons 1) (rep 1 3 R56)⟩) ?_ ?_
  · exact stepR (M := M) (q := 28) (q' := 29) (a := 0) (b := 1) rfl
      (B0.cons 1) (rep 1 3 R56)
  refine Run.sweep (sweep29 3 ((B0.cons 1).cons 1) R56) ?_
  refine Run.step (c₁ := ⟨1, mkL (rep 1 3 ((B0.cons 1).cons 1)) ((rep 1 4 R27).cons 0)⟩) ?_ ?_
  · exact stepL (M := M) (q := 29) (q' := 1) (a := 0) (b := 0) rfl
      (rep 1 3 ((B0.cons 1).cons 1)) (rep 1 4 R27)
  refine Run.eq ?_
  rw [show S 3 4 0 3 = ⟨1, ⟨1, rep 1 4 ((B0.cons 0).cons 0),
      (Rcore 4 0 3).cons 0⟩⟩ from rfl]
  simp [mkL, Rcore, T, R27, rep_succ, rep_zero, B0_cons_zero,
    ListBlank.head_cons, ListBlank.tail_cons]

/-- The blank tape reaches the first stage `S 3 4 0 3`. -/
theorem boot : Run M c0 (S 3 4 0 3) :=
  Run.trans boot_0_to_4 <| Run.trans boot_4_to_12 <|
    Run.trans boot_12_to_24 <| Run.trans boot_24_to_30 <|
      Run.trans boot_30_to_39 boot_39_to_64

end ConjectureMachines.BrocardPrimes52
