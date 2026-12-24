/-
Copyright 2026 The Cryptids contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.BrocardPrimes52Square

/-!
# Macro steps at the square checkpoint of `brocard_primes_52`

This file finishes the square branch: the composite-square path through the `q45` loop,
and the two macro steps at `a = 0` (prime square and composite square).
-/

@[expose] public section

namespace ConjectureMachines.BrocardPrimes52

open Turing (Dir)
open StateTransition
open Core12 (B0 B0_cons_zero nSteps nSteps_zero nSteps_succ nSteps_add nSteps_bind_eq
  step_one reaches_imp_nSteps nSteps_eq_none_of_step_none stepR stepL stepN rep rep_zero
  rep_succ rep_add sweepR sweepL Run Run1 mkL mkL_cons mk'_cons mk'_B0 mkL_B0)

/-- `47` sweeps right over ones. -/
theorem sweep47R (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨47, Tape.mk' L (rep 1 k R)⟩ = some ⟨47, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR (M := M) (q := 47) (a := 1) (b := 1) (fun L R => stepR rfl L R) k L R

private theorem rep_one_cons_one (X : ListBlank (Fin 2)) :
    rep 1 1 X = X.cons 1 := by
  rw [rep_succ, rep_zero]

private theorem rep_succ_cons (k : ℕ) (X : ListBlank (Fin 2)) :
    rep 1 (k + 1) X = (rep 1 k X).cons 1 := by
  rw [rep_succ]

/-- From the zero after the `d`-block, the composite-square walker reaches `q39` reading `0`. -/
theorem q30z_to_q39 (j s d c : ℕ) (hc : 1 ≤ c) :
    Run M (Q30z j s d c)
      ⟨39, ⟨0, (A30 j s d).cons 1, (rep 1 c B0).cons 0⟩⟩ := by
  let A := A30 j s d
  rcases c with _ | _ | k
  · omega
  · -- c = 1 the walker passes the single `1` and returns to the check cell.
    have h30 : step M (Q30z j s d 1) =
        some ⟨45, ⟨1, A.cons 1, B0⟩⟩ := by
      unfold Q30z
      have h1 : rep 1 1 B0 = B0.cons 1 := rep_one_cons_one B0
      rw [h1]
      exact stepR (M := M) (q := 30) (q' := 45) (a := 0) (b := 1) rfl A (B0.cons 1)
    refine Run.step h30 ?_
    have h45 : step M (⟨45, ⟨1, A.cons 1, B0⟩⟩ : Cfg 52 2) =
        some ⟨46, ⟨0, (A.cons 1).cons 0, B0⟩⟩ := by
      simpa only [mk'_B0] using
        stepR (M := M) (q := 45) (q' := 46) (a := 1) (b := 0) rfl (A.cons 1) B0
    refine Run.step h45 ?_
    have h46 : step M (⟨46, ⟨0, (A.cons 1).cons 0, B0⟩⟩ : Cfg 52 2) =
        some ⟨45, ⟨0, ((A.cons 1).cons 0).cons 0, B0⟩⟩ := by
      simpa only [mk'_B0] using
        stepR (M := M) (q := 46) (q' := 45) (a := 0) (b := 0) rfl ((A.cons 1).cons 0) B0
    refine Run.step h46 ?_
    have h45b : step M (⟨45, ⟨0, ((A.cons 1).cons 0).cons 0, B0⟩⟩ : Cfg 52 2) =
        some ⟨48, ⟨0, (A.cons 1).cons 0, B0.cons 1⟩⟩ := by
      have hcfg : (⟨45, ⟨0, ((A.cons 1).cons 0).cons 0, B0⟩⟩ : Cfg 52 2) =
          (⟨45, mkL ((((A.cons 1).cons 0).cons 0).cons 0) B0⟩ : Cfg 52 2) := by
        rw [mkL_cons]
      rw [hcfg]
      have hs := stepL (M := M) (q := 45) (q' := 48) (a := 0) (b := 1) rfl
        (((A.cons 1).cons 0).cons 0) B0
      simpa only [mkL_cons] using hs
    refine Run.step h45b ?_
    have h48 : step M (⟨48, ⟨0, (A.cons 1).cons 0, B0.cons 1⟩⟩ : Cfg 52 2) =
        some ⟨39, ⟨0, A.cons 1, (B0.cons 1).cons 0⟩⟩ := by
      have hcfg : (⟨48, ⟨0, (A.cons 1).cons 0, B0.cons 1⟩⟩ : Cfg 52 2) =
          (⟨48, mkL (((A.cons 1).cons 0).cons 0) (B0.cons 1)⟩ : Cfg 52 2) := by
        rw [mkL_cons]
      rw [hcfg]
      have hs := stepL (M := M) (q := 48) (q' := 39) (a := 0) (b := 0) rfl
        ((A.cons 1).cons 0) (B0.cons 1)
      simpa only [mkL_cons] using hs
    have h1 : rep 1 1 B0 = B0.cons 1 := rep_one_cons_one B0
    simpa only [h1] using Run.step h48 (Run.refl _)
  · -- c = k + 2
    let L2 := ((A.cons 1).cons 0).cons 0
    have h30 : step M (Q30z j s d (k + 2)) =
        some ⟨45, ⟨1, A.cons 1, rep 1 (k + 1) B0⟩⟩ := by
      unfold Q30z
      have hrep : rep 1 (k + 2) B0 = (rep 1 (k + 1) B0).cons 1 := rep_succ_cons (k + 1) B0
      simpa only [hrep, mkL, mk'_cons] using
        stepR (M := M) (q := 30) (q' := 45) (a := 0) (b := 1) rfl A (rep 1 (k + 2) B0)
    refine Run.step h30 ?_
    have h45 : step M (⟨45, ⟨1, A.cons 1, rep 1 (k + 1) B0⟩⟩ : Cfg 52 2) =
        some ⟨46, ⟨1, (A.cons 1).cons 0, rep 1 k B0⟩⟩ := by
      have hrep : rep 1 (k + 1) B0 = (rep 1 k B0).cons 1 := rep_succ_cons k B0
      have hs := stepR (M := M) (q := 45) (q' := 46) (a := 1) (b := 0) rfl
        (A.cons 1) (rep 1 (k + 1) B0)
      rw [hrep] at hs
      simpa only [hrep, mk'_cons] using hs
    refine Run.step h45 ?_
    have h46 : step M (⟨46, ⟨1, (A.cons 1).cons 0, rep 1 k B0⟩⟩ : Cfg 52 2) =
        some ⟨47, Tape.mk' L2 (rep 1 k B0)⟩ := by
      have hs := stepR (M := M) (q := 46) (q' := 47) (a := 1) (b := 0) rfl
        ((A.cons 1).cons 0) (rep 1 k B0)
      simpa only [L2] using hs
    refine Run.step h46 ?_
    have h47 : nSteps M k ⟨47, Tape.mk' L2 (rep 1 k B0)⟩ =
        some ⟨47, Tape.mk' (rep 1 k L2) B0⟩ :=
      sweep47R k L2 B0
    refine Run.sweep h47 ?_
    have h47z : step M (⟨47, Tape.mk' (rep 1 k L2) B0⟩ : Cfg 52 2) =
        some ⟨45, ⟨0, (rep 1 k L2).cons 1, B0⟩⟩ := by
      have hs := stepR (M := M) (q := 47) (q' := 45) (a := 0) (b := 1) rfl
        (rep 1 k L2) B0
      simpa only [mk'_B0] using hs
    refine Run.step h47z ?_
    have h45z : step M (⟨45, ⟨0, (rep 1 k L2).cons 1, B0⟩⟩ : Cfg 52 2) =
        some ⟨48, mkL (rep 1 (k + 1) L2) (B0.cons 1)⟩ := by
      have hs := stepL (M := M) (q := 45) (q' := 48) (a := 0) (b := 1) rfl
        ((rep 1 k L2).cons 1) B0
      simpa only [mkL_cons, rep_succ] using hs
    refine Run.step h45z ?_
    have h48sweep : nSteps M (k + 1) ⟨48, mkL (rep 1 (k + 1) L2) (B0.cons 1)⟩ =
        some ⟨48, mkL L2 (rep 1 (k + 1) (B0.cons 1))⟩ :=
      sweep48L (k + 1) L2 (B0.cons 1)
    refine Run.sweep h48sweep ?_
    have hrep : rep 1 (k + 1) (B0.cons 1) = rep 1 (k + 2) B0 := by
      have h1 : B0.cons 1 = rep 1 1 B0 := (rep_one_cons_one B0).symm
      rw [h1, ← rep_add, show k + 1 + 1 = k + 2 by omega]
    rw [hrep]
    have h48z : step M (⟨48, mkL L2 (rep 1 (k + 2) B0)⟩ : Cfg 52 2) =
        some ⟨39, ⟨0, A.cons 1, (rep 1 (k + 2) B0).cons 0⟩⟩ := by
      have hL2' : L2 = ((A.cons 1).cons 0).cons 0 := rfl
      rw [hL2', mkL_cons]
      have hs := stepL (M := M) (q := 48) (q' := 39) (a := 0) (b := 0) rfl
        ((A.cons 1).cons 0) (rep 1 (k + 2) B0)
      simpa only [mkL_cons] using hs
    exact Run.step h48z (Run.refl _)

/-- The final `q28` reset of the square branch reaches the next stage. -/
lemma q28_final_eq (j' s' b d c : ℕ) (hjs' : b = j' + s') (hs' : 1 ≤ s')
    (R2 : ListBlank (Fin 2))
    (hR2 : R2 = (Rcore (d + 2) 0 c).cons 0) :
    (⟨1, mkL (rep 1 (s' + 2) ((rep 1 j' (B0.cons 0)).cons 1)) R2⟩ : Cfg 52 2) =
      S (b + 1) (d + 2) 0 c := by
  rw [hR2]
  have hsE : s' = (s' - 1) + 1 := by omega
  rw [hjs', hsE]
  simp only [S, core, Rcore, Core12.Core.roundCfg, Core12.Core.ctr,
    B0_cons_zero, rep_zero, rep_add, rep_succ, mkL_cons]
  rw [left_shift j' (s' - 1)]

/-- At a prime square (`a = 0`, `c = 1`), the walker reports continuation and resets the
countdown to `5`, with the square size `2m = d + 2` becoming the new `a`. -/
theorem square_prime_continue {b d j s : ℕ} (hjs : b = j + s)
    (hjd : j < d) (hd1 : 1 ≤ d - j - 1) (hb : 1 ≤ b)
    (h : Run M (S b 0 d 1) (C12 j s 0 d 1)) :
    Run M (S b 0 d 1) (S (b + 1) (d + 2) 0 5) := by
  have hd : 1 ≤ d := by omega
  have hpath : Run M (S b 0 d 1) ⟨39, ⟨1, L39 j s d, B0⟩⟩ := by
    refine Run.trans h ?_
    refine Run.trans (C12_to_Q30 (j := j) (s := s) (d := d) (c := 1) hd) ?_
    have hiter := Q30_iterate (j := j) (s := s) (d := d) (c := 1) (n := j) (k := 0)
      (by omega) (by omega)
    have hiter' : Run M (Q30 j s d 1 0) (Q30 j s d 1 j) := by simpa using hiter
    refine Run.trans hiter' ?_
    refine Run.trans (Q30_prime_exit (j := j) (s := s) (d := d) (c := 1) hjd hd1) ?_
    have hq := Q26_to_q39 (j := j) (s := s) (d := d) (c := 1) (by omega) hd1
    simpa only [Nat.sub_self, rep_zero] using hq
  have hleft : L39 j s d =
      (rep 1 (d + 1)
        ((rep 1 (b + 2) ((rep 1 0 (B0.cons 0)).cons 0)).cons 0)).cons 1 := by
    unfold L39 L37
    rw [hjs]
    simp only [rep_zero, show s + 2 + j = j + s + 2 by omega]
  have hq28 := q39_to_q28 (j' := 0) (s' := b) (d := d)
    (Rright := (rep 1 5 B0).cons 0) ⟨rep 1 5 B0, rfl⟩
  rw [← hleft] at hq28
  let R2 := (rep 1 (d + 2) (((rep 1 5 B0).cons 0).cons 0)).cons 0
  have hR2 : R2 = (Rcore (d + 2) 0 5).cons 0 := by
    simp only [R2, Rcore, rep_zero]
  refine Run.trans hpath ?_
  refine Run.trans (q39_c1_reset (L39 j s d)) ?_
  refine Run.trans hq28 ?_
  refine Run.trans (q28_extend 0 b R2 ⟨rep 1 (d + 2) (((rep 1 5 B0).cons 0).cons 0), rfl⟩) ?_
  exact Run.eq (q28_final_eq 0 b b d 5 (by omega) hb R2 hR2)

/-- At a prime square with countdown `c ≥ 2`, the checker reads a `1` and the machine halts. -/
theorem square_prime_halt {b d c j s : ℕ} (_hjs : b = j + s)
    (hjd : j < d) (hd1 : 1 ≤ d - j - 1) (hc : 2 ≤ c)
    (h : Run M (S b 0 d c) (C12 j s 0 d c)) :
    ∃ C : Cfg 52 2, Run M (S b 0 d c) C ∧ step M C = none := by
  have hd : 1 ≤ d := by omega
  have hc1 : 1 ≤ c := by omega
  have hpath : Run M (S b 0 d c) ⟨39, ⟨1, L39 j s d, rep 1 (c - 1) B0⟩⟩ := by
    refine Run.trans h ?_
    refine Run.trans (C12_to_Q30 (j := j) (s := s) (d := d) (c := c) hd) ?_
    have hiter := Q30_iterate (j := j) (s := s) (d := d) (c := c) (n := j) (k := 0)
      (by omega) (by omega)
    have hiter' : Run M (Q30 j s d c 0) (Q30 j s d c j) := by simpa using hiter
    refine Run.trans hiter' ?_
    refine Run.trans (Q30_prime_exit (j := j) (s := s) (d := d) (c := c) hjd hd1) ?_
    exact Q26_to_q39 hc1 hd1
  let L := L39 j s d
  let C : Cfg 52 2 := ⟨40, ⟨1, L.cons 0, rep 1 (c - 2) B0⟩⟩
  have hstep1 : step M (⟨39, ⟨1, L, rep 1 (c - 1) B0⟩⟩ : Cfg 52 2) = some C := by
    have hrep : rep 1 (c - 1) B0 = (rep 1 (c - 2) B0).cons 1 := by
      conv_lhs => rw [show c - 1 = (c - 2) + 1 by omega, rep_succ]
    have hs := stepR (M := M) (q := 39) (q' := 40) (a := 1) (b := 0) rfl
      L (rep 1 (c - 1) B0)
    simpa only [C, hrep, mk'_cons] using hs
  have hnone : step M C = none := by
    exact stepN (M := M) (q := 40) (a := 1) rfl
      (L.cons 0) (rep 1 (c - 2) B0)
  refine ⟨C, ?_, hnone⟩
  exact Run.trans hpath (Run.step hstep1 (Run.refl _))

/-- At a composite square (`a = 0`), the walker reports continuation and resets the
countdown position, with `2m = d + 2` as the new `a`. -/
theorem square_composite_macro {b d c j s : ℕ} (hjs : b = j + s)
    (hjd : d ≤ j) (hd : 1 ≤ d) (hc : 1 ≤ c)
    (h : Run M (S b 0 d c) (C12 j s 0 d c)) :
    Run M (S b 0 d c) (S (b + 1) (d + 2) 0 c) := by
  have hpath : Run M (S b 0 d c)
      ⟨39, ⟨0, (A30 j s d).cons 1, (rep 1 c B0).cons 0⟩⟩ := by
    refine Run.trans h ?_
    refine Run.trans (C12_to_Q30 (j := j) (s := s) (d := d) (c := c) hd) ?_
    have hiter := Q30_iterate (j := j) (s := s) (d := d) (c := c) (n := d - 1) (k := 0)
      (by omega) (by omega)
    have hiter' : Run M (Q30 j s d c 0) (Q30 j s d c (d - 1)) := by simpa using hiter
    refine Run.trans hiter' ?_
    refine Run.trans (Q30_to_z (j := j) (s := s) (d := d) (c := c) (k := d - 1)
      (by omega) (by omega)) ?_
    exact q30z_to_q39 j s d c hc
  have hleft : (A30 j s d).cons 1 =
      (rep 1 (d + 1)
        ((rep 1 (s + d + 2) ((rep 1 (j - d) (B0.cons 0)).cons 0)).cons 0)).cons 1 := by
    unfold A30
    rw [show s + 2 + d = s + d + 2 by omega]
    simp only [B0_cons_zero]
  have hq28 := q39_to_q28 (j' := j - d) (s' := s + d) (d := d)
    (Rright := (rep 1 c B0).cons 0) ⟨rep 1 c B0, rfl⟩
  rw [← hleft] at hq28
  let R2 := (rep 1 (d + 2) (((rep 1 c B0).cons 0).cons 0)).cons 0
  have hR2 : R2 = (Rcore (d + 2) 0 c).cons 0 := by
    simp only [R2, Rcore, rep_zero]
  refine Run.trans hpath ?_
  refine Run.trans hq28 ?_
  refine Run.trans (q28_extend (j - d) (s + d) R2
    ⟨rep 1 (d + 2) (((rep 1 c B0).cons 0).cons 0), rfl⟩) ?_
  exact Run.eq (q28_final_eq (j - d) (s + d) b d c (by omega) (by omega) R2 hR2)

end ConjectureMachines.BrocardPrimes52
