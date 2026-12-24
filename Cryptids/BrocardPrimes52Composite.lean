/-
Copyright 2026 The Cryptids contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.BrocardPrimes52Machinery

/-!
# Composite-branch macro steps for `brocard_primes_52`

The outer controller's non-square composite branch: after the core reports a composite
with largest proper divisor `j + 1`, it decrements the `a` block, extends the `d` block,
and rebuilds the next candidate block.
-/

@[expose] public section

namespace ConjectureMachines.BrocardPrimes52

open Turing (Dir)
open StateTransition
open Core12 (B0 B0_cons_zero nSteps nSteps_zero nSteps_succ nSteps_add nSteps_bind_eq
  step_one reaches_imp_nSteps nSteps_eq_none_of_step_none stepR stepL stepN rep rep_zero
  rep_succ rep_add sweepR sweepL Run Run1 mkL mkL_cons mk'_cons mk'_B0 mkL_B0)

theorem sweep23 (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨23, Tape.mk' L (rep 1 k R)⟩ = some ⟨23, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR (M := M) (q := 23) (a := 1) (b := 1) (fun L R => stepR rfl L R) k L R

theorem sweep25 (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨25, Tape.mk' L (rep 1 k R)⟩ = some ⟨25, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR (M := M) (q := 25) (a := 1) (b := 1) (fun L R => stepR rfl L R) k L R

theorem sweep27L (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨27, mkL (rep 1 k L) R⟩ = some ⟨27, mkL L (rep 1 k R)⟩ :=
  sweepL (M := M) (q := 27) (a := 1) (b := 1) (fun L R => stepL rfl L R) k L R

theorem sweep28L (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨28, mkL (rep 1 k L) R⟩ = some ⟨28, mkL L (rep 1 k R)⟩ :=
  sweepL (M := M) (q := 28) (a := 1) (b := 1) (fun L R => stepL rfl L R) k L R

theorem sweep29 (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨29, Tape.mk' L (rep 1 k R)⟩ = some ⟨29, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR (M := M) (q := 29) (a := 1) (b := 1) (fun L R => stepR rfl L R) k L R

/-- Rebuild the candidate block after the outer controller has erased a zero to its left. -/
theorem q28_extend (j s : ℕ) (R2 : ListBlank (Fin 2))
    (hR2 : ∃ R2t : ListBlank (Fin 2), R2 = R2t.cons 0) :
    Run M
      ⟨28, mkL (rep 1 (s + 2) ((rep 1 j (B0.cons 0)).cons 0)) R2⟩
      ⟨1, mkL (rep 1 (s + 2) ((rep 1 j (B0.cons 0)).cons 1)) R2⟩ := by
  obtain ⟨R2t, rfl⟩ := hR2
  let L0 := rep 1 j (B0.cons 0)
  have h1 : nSteps M (s + 2) ⟨28, mkL (rep 1 (s + 2) (L0.cons 0)) (R2t.cons 0)⟩ =
      some ⟨28, mkL (L0.cons 0) (rep 1 (s + 2) (R2t.cons 0))⟩ :=
    sweep28L (s + 2) (L0.cons 0) (R2t.cons 0)
  refine Run.sweep h1 ?_
  have h2 : step M ⟨28, mkL (L0.cons 0) (rep 1 (s + 2) (R2t.cons 0))⟩ =
      some ⟨29, Tape.mk' (L0.cons 1) (rep 1 (s + 2) (R2t.cons 0))⟩ := by
    simpa only [mkL_cons] using
      stepR (M := M) (q := 28) (q' := 29) (a := 0) (b := 1) rfl L0
        (rep 1 (s + 2) (R2t.cons 0))
  refine Run.step h2 ?_
  have h3 : nSteps M (s + 2) ⟨29, Tape.mk' (L0.cons 1) (rep 1 (s + 2) (R2t.cons 0))⟩ =
      some ⟨29, Tape.mk' (rep 1 (s + 2) (L0.cons 1)) (R2t.cons 0)⟩ :=
    sweep29 (s + 2) (L0.cons 1) (R2t.cons 0)
  refine Run.sweep h3 ?_
  have h4 : step M ⟨29, Tape.mk' (rep 1 (s + 2) (L0.cons 1)) (R2t.cons 0)⟩ =
      some ⟨1, mkL (rep 1 (s + 2) (L0.cons 1)) (R2t.cons 0)⟩ := by
    simpa only [mk'_cons] using
      stepL (M := M) (q := 29) (q' := 1) (a := 0) (b := 0) rfl
        (rep 1 (s + 2) (L0.cons 1)) R2t
  refine Run.step h4 ?_
  exact Run.refl _

/-- Two leading `1` cells commute past a block of `1`s on the left of a `j` block. -/
lemma left_shift (j s : ℕ) :
    ListBlank.cons (1 : Fin 2) (ListBlank.cons 1 (rep 1 s (ListBlank.cons 1 (rep 1 j B0))))
      = ListBlank.cons 1 (ListBlank.cons 1 (rep 1 j (ListBlank.cons 1 (rep 1 s B0)))) := by
  have hrep : ∀ (k : ℕ) (X : ListBlank (Fin 2)),
      ListBlank.cons (1 : Fin 2) (rep 1 k X) = rep 1 (k + 1) X := by
    intro k X
    rw [rep_succ]
  have h2 : ∀ X : ListBlank (Fin 2),
      ListBlank.cons 1 (ListBlank.cons 1 X) = rep 1 2 X := by
    intro X
    rfl
  calc
    ListBlank.cons 1 (ListBlank.cons 1 (rep 1 s (ListBlank.cons 1 (rep 1 j B0))))
        = rep 1 2 (rep 1 s (ListBlank.cons 1 (rep 1 j B0))) := (h2 _).symm
    _ = rep 1 (2 + s) (ListBlank.cons 1 (rep 1 j B0)) := by rw [rep_add]
    _ = rep 1 (2 + s) (rep 1 (j + 1) B0) := by rw [← hrep j B0]
    _ = rep 1 (2 + s + (j + 1)) B0 := (rep_add 1 (2 + s) (j + 1) B0).symm
    _ = rep 1 (2 + j + (s + 1)) B0 := by congr 1; omega
    _ = rep 1 (2 + j) (rep 1 (s + 1) B0) := by rw [rep_add]
    _ = rep 1 (2 + j) (ListBlank.cons 1 (rep 1 s B0)) := by rw [hrep s B0]
    _ = rep 1 2 (rep 1 j (ListBlank.cons 1 (rep 1 s B0))) :=
        rep_add 1 2 j (ListBlank.cons 1 (rep 1 s B0))
    _ = ListBlank.cons 1 (ListBlank.cons 1 (rep 1 j (ListBlank.cons 1 (rep 1 s B0)))) := h2 _

/-- The composite branch with `a ≥ 2` (and `s ≥ 1`): the stage advances, `a` decreases,
`d` increases, and the countdown is unchanged. -/
theorem composite_macro {b a d c j s : ℕ} (hjs : b = j + s) (hs : 1 ≤ s)
    (ha : 2 ≤ a) (h : Run M (S b a d c) (C12 j s a d c)) :
    Run M (S b a d c) (S (b + 1) (a - 1) (d + 1) c) := by
  let L0 := rep 1 j (B0.cons 0)
  let D := rep 1 d ((rep 1 c B0).cons 0)
  let T := D.cons 0
  let Rq := (D.cons 1).cons 0
  let L1 := (rep 1 (s + 2) (L0.cons 0)).cons 0
  have hstart : Run M (S b a d c) ⟨24, ⟨1, L1, rep 1 (a - 1) T⟩⟩ := by
    refine Run.trans h ?_
    have h12 : step M (C12 j s a d c) =
        some ⟨23, Tape.mk' (L0.cons 0) (rep 1 (s + 2) ((Rcore a d c).cons 0))⟩ := by
      unfold C12
      exact stepR (M := M) (q := 12) (q' := 23) (a := 1) (b := 0) rfl L0
        (rep 1 (s + 2) ((Rcore a d c).cons 0))
    refine Run.step h12 ?_
    have h23 : nSteps M (s + 2)
        ⟨23, Tape.mk' (L0.cons 0) (rep 1 (s + 2) ((Rcore a d c).cons 0))⟩ =
        some ⟨23, Tape.mk' (rep 1 (s + 2) (L0.cons 0)) ((Rcore a d c).cons 0)⟩ :=
      sweep23 (s + 2) (L0.cons 0) ((Rcore a d c).cons 0)
    refine Run.sweep h23 ?_
    have h23z : step M ⟨23, Tape.mk' (rep 1 (s + 2) (L0.cons 0)) ((Rcore a d c).cons 0)⟩ =
        some ⟨24, Tape.mk' L1 (Rcore a d c)⟩ := by
      simpa only [mk'_cons, L1] using
        stepR (M := M) (q := 23) (q' := 24) (a := 0) (b := 0) rfl
          (rep 1 (s + 2) (L0.cons 0)) (Rcore a d c)
    refine Run.step h23z ?_
    have hR : Rcore a d c = rep 1 a T := by simp [Rcore, T, D]
    rw [hR]
    have ha' : a = (a - 1) + 1 := by omega
    rw [ha', rep_succ, mk'_cons]
    exact Run.refl _
  obtain ⟨m, rfl, hm⟩ : ∃ m, a = m + 1 ∧ 1 ≤ m := by
    refine ⟨a - 1, by omega, by omega⟩
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub] at hstart ⊢
  refine Run.trans hstart ?_
  have h24 : step M ⟨24, ⟨1, L1, rep 1 m T⟩⟩ =
      some ⟨25, Tape.mk' (L1.cons 1) (rep 1 m T)⟩ :=
    stepR (M := M) (q := 24) (q' := 25) (a := 1) (b := 1) rfl L1 (rep 1 m T)
  refine Run.step h24 ?_
  have h25 : nSteps M m ⟨25, Tape.mk' (L1.cons 1) (rep 1 m T)⟩ =
      some ⟨25, Tape.mk' (rep 1 m (L1.cons 1)) T⟩ :=
    sweep25 m (L1.cons 1) T
  refine Run.sweep h25 ?_
  have h25z : step M ⟨25, Tape.mk' (rep 1 m (L1.cons 1)) T⟩ =
      some ⟨26, mkL (rep 1 m (L1.cons 1)) (D.cons 1)⟩ := by
    simpa only [T, mk'_cons] using
      stepL (M := M) (q := 25) (q' := 26) (a := 0) (b := 1) rfl
        (rep 1 m (L1.cons 1)) D
  refine Run.step h25z ?_
  have h26 : step M ⟨26, mkL (rep 1 m (L1.cons 1)) (D.cons 1)⟩ =
      some ⟨27, mkL (rep 1 (m - 1) (L1.cons 1)) Rq⟩ := by
    have hrep : rep 1 m (L1.cons 1) = (rep 1 (m - 1) (L1.cons 1)).cons 1 := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, rep_succ]
    have hq26 : (⟨26, mkL (rep 1 m (L1.cons 1)) (D.cons 1)⟩ : Cfg 52 2) =
        ⟨26, ⟨1, rep 1 (m - 1) (L1.cons 1), D.cons 1⟩⟩ := by
      rw [hrep, mkL_cons]
    rw [hq26]
    simpa only [Rq] using
      stepL (M := M) (q := 26) (q' := 27) (a := 1) (b := 0) rfl
        (rep 1 (m - 1) (L1.cons 1)) (D.cons 1)
  refine Run.step h26 ?_
  have h27 : nSteps M (m - 1) ⟨27, mkL (rep 1 (m - 1) (L1.cons 1)) Rq⟩ =
      some ⟨27, mkL (L1.cons 1) (rep 1 (m - 1) Rq)⟩ :=
    sweep27L (m - 1) (L1.cons 1) Rq
  refine Run.sweep h27 ?_
  have h27a : step M ⟨27, mkL (L1.cons 1) (rep 1 (m - 1) Rq)⟩ =
      some ⟨27, mkL L1 ((rep 1 (m - 1) Rq).cons 1)⟩ := by
    simpa only [mkL_cons] using
      stepL (M := M) (q := 27) (q' := 27) (a := 1) (b := 1) rfl L1
        (rep 1 (m - 1) Rq)
  refine Run.step h27a ?_
  have h27b : step M ⟨27, mkL L1 ((rep 1 (m - 1) Rq).cons 1)⟩ =
      some ⟨28, mkL (rep 1 (s + 2) (L0.cons 0)) ((rep 1 m Rq).cons 0)⟩ := by
    have hL1 : L1 = (rep 1 (s + 2) (L0.cons 0)).cons 0 := rfl
    rw [hL1, mkL_cons]
    have hR2eq : (((rep 1 (m - 1) Rq).cons 1).cons 0) = (rep 1 m Rq).cons 0 := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, rep_succ]
    have hx := stepL (M := M) (q := 27) (q' := 28) (a := 0) (b := 0) rfl
      (rep 1 (s + 2) (L0.cons 0)) ((rep 1 (m - 1) Rq).cons 1)
    simpa only [hR2eq] using hx
  refine Run.step h27b ?_
  have hext := q28_extend j s ((rep 1 m Rq).cons 0) ⟨rep 1 m Rq, rfl⟩
  refine Run.trans hext ?_
  have hfinal : (⟨1, mkL (rep 1 (s + 2) (L0.cons 1)) ((rep 1 m Rq).cons 0)⟩ : Cfg 52 2) =
      S (b + 1) m (d + 1) c := by
    have hs' : s = (s - 1) + 1 := by omega
    rw [hjs, hs']
    simp only [S, core, Rcore, Core12.Core.roundCfg, Core12.Core.ctr, L0, Rq, D,
      B0_cons_zero, rep_zero, rep_add, rep_succ, mkL_cons]
    rw [left_shift j (s - 1)]
  exact Run.eq hfinal

/-- The composite branch at `a = 1`: the same controller path, with the `a` block already empty. -/
theorem composite_macro_one {b d c j s : ℕ} (hjs : b = j + s) (hs : 1 ≤ s)
    (h : Run M (S b 1 d c) (C12 j s 1 d c)) :
    Run M (S b 1 d c) (S (b + 1) 0 (d + 1) c) := by
  let L0 := rep 1 j (B0.cons 0)
  let D := rep 1 d ((rep 1 c B0).cons 0)
  let T := D.cons 0
  let Rq := (D.cons 1).cons 0
  let L1 := (rep 1 (s + 2) (L0.cons 0)).cons 0
  have hstart : Run M (S b 1 d c) ⟨24, ⟨1, L1, T⟩⟩ := by
    refine Run.trans h ?_
    have h12 : step M (C12 j s 1 d c) =
        some ⟨23, Tape.mk' (L0.cons 0) (rep 1 (s + 2) ((Rcore 1 d c).cons 0))⟩ := by
      unfold C12
      exact stepR (M := M) (q := 12) (q' := 23) (a := 1) (b := 0) rfl L0
        (rep 1 (s + 2) ((Rcore 1 d c).cons 0))
    refine Run.step h12 ?_
    have h23 : nSteps M (s + 2)
        ⟨23, Tape.mk' (L0.cons 0) (rep 1 (s + 2) ((Rcore 1 d c).cons 0))⟩ =
        some ⟨23, Tape.mk' (rep 1 (s + 2) (L0.cons 0)) ((Rcore 1 d c).cons 0)⟩ :=
      sweep23 (s + 2) (L0.cons 0) ((Rcore 1 d c).cons 0)
    refine Run.sweep h23 ?_
    have h23z : step M ⟨23, Tape.mk' (rep 1 (s + 2) (L0.cons 0)) ((Rcore 1 d c).cons 0)⟩ =
        some ⟨24, Tape.mk' L1 (Rcore 1 d c)⟩ := by
      simpa only [mk'_cons, L1] using
        stepR (M := M) (q := 23) (q' := 24) (a := 0) (b := 0) rfl
          (rep 1 (s + 2) (L0.cons 0)) (Rcore 1 d c)
    refine Run.step h23z ?_
    have hR : Rcore 1 d c = T.cons 1 := by
      rw [show Rcore 1 d c = rep 1 1 T by rfl, rep_succ, rep_zero]
    rw [hR, mk'_cons]
    exact Run.refl _
  refine Run.trans hstart ?_
  have h24 : step M ⟨24, ⟨1, L1, T⟩⟩ =
      some ⟨25, Tape.mk' (L1.cons 1) T⟩ :=
    stepR (M := M) (q := 24) (q' := 25) (a := 1) (b := 1) rfl L1 T
  refine Run.step h24 ?_
  have h25z : step M ⟨25, Tape.mk' (L1.cons 1) T⟩ =
      some ⟨26, mkL (L1.cons 1) (D.cons 1)⟩ := by
    simpa only [T, mk'_cons] using
      stepL (M := M) (q := 25) (q' := 26) (a := 0) (b := 1) rfl (L1.cons 1) D
  refine Run.step h25z ?_
  have h26 : step M ⟨26, mkL (L1.cons 1) (D.cons 1)⟩ =
      some ⟨27, mkL L1 Rq⟩ := by
    simpa only [mkL_cons, Rq] using
      stepL (M := M) (q := 26) (q' := 27) (a := 1) (b := 0) rfl L1 (D.cons 1)
  refine Run.step h26 ?_
  have h27 : step M ⟨27, mkL L1 Rq⟩ =
      some ⟨28, mkL (rep 1 (s + 2) (L0.cons 0)) (Rq.cons 0)⟩ := by
    have hL1 : L1 = (rep 1 (s + 2) (L0.cons 0)).cons 0 := rfl
    rw [hL1, mkL_cons]
    exact stepL (M := M) (q := 27) (q' := 28) (a := 0) (b := 0) rfl
      (rep 1 (s + 2) (L0.cons 0)) Rq
  refine Run.step h27 ?_
  refine Run.trans (q28_extend j s (Rq.cons 0) ⟨Rq, rfl⟩) ?_
  have hfinal : (⟨1, mkL (rep 1 (s + 2) (L0.cons 1)) (Rq.cons 0)⟩ : Cfg 52 2) =
      S (b + 1) 0 (d + 1) c := by
    have hs' : s = (s - 1) + 1 := by omega
    rw [hjs, hs']
    simp only [S, core, Rcore, Core12.Core.roundCfg, Core12.Core.ctr, L0, Rq, D,
      B0_cons_zero, rep_zero, rep_add, rep_succ, mkL_cons]
    rw [left_shift j (s - 1)]
  exact Run.eq hfinal

end ConjectureMachines.BrocardPrimes52
