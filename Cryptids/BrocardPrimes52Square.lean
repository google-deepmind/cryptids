/-
Copyright 2026 The Cryptids contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.BrocardPrimes52Composite

/-!
# Square-checkpoint branch of `brocard_primes_52`

The outer controller detects a square candidate (`a = 0`) and enters a walker that
compares the factor found by `Core12` with the square's size.  This file proves the
walker's loop invariant, its two exits, and the resulting macro steps for prime
squares and composite squares.
-/

@[expose] public section

namespace ConjectureMachines.BrocardPrimes52

open Turing (Dir)
open StateTransition
open Core12 (B0 B0_cons_zero nSteps nSteps_zero nSteps_succ nSteps_add nSteps_bind_eq
  step_one reaches_imp_nSteps nSteps_eq_none_of_step_none stepR stepL stepN rep rep_zero
  rep_succ rep_add sweepR sweepL Run Run1 mkL mkL_cons mk'_cons mk'_B0 mkL_B0)

/-- Left context of the square walker after `k` iterations. -/
def A30 (j s k : ℕ) : ListBlank (Fin 2) :=
  rep 1 (k + 1) ((rep 1 (s + 2 + k) ((rep 1 (j - k) B0).cons 0)).cons 0)

/-- Right context of the square walker after `k` iterations. -/
def B30 (d c k : ℕ) : ListBlank (Fin 2) :=
  rep 1 (d - k - 1) ((rep 1 c B0).cons 0)

/-- The square walker while the `d`-block still contains `1`s. -/
def Q30 (j s d c k : ℕ) : Cfg 52 2 :=
  ⟨30, ⟨1, A30 j s k, B30 d c k⟩⟩

/-- The square walker on the `0` after the `d`-block (composite square case). -/
def Q30z (j s d c : ℕ) : Cfg 52 2 :=
  ⟨30, ⟨0, A30 j s d, rep 1 c B0⟩⟩

/-- `31` sweeps left over ones. -/
theorem sweep31L (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨31, mkL (rep 1 k L) R⟩ = some ⟨31, mkL L (rep 1 k R)⟩ :=
  sweepL (M := M) (q := 31) (a := 1) (b := 1) (fun L R => stepL rfl L R) k L R

/-- `32` sweeps left over ones. -/
theorem sweep32L (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨32, mkL (rep 1 k L) R⟩ = some ⟨32, mkL L (rep 1 k R)⟩ :=
  sweepL (M := M) (q := 32) (a := 1) (b := 1) (fun L R => stepL rfl L R) k L R

/-- `34` sweeps right over ones. -/
theorem sweep34R (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨34, Tape.mk' L (rep 1 k R)⟩ = some ⟨34, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR (M := M) (q := 34) (a := 1) (b := 1) (fun L R => stepR rfl L R) k L R

/-- `35` sweeps right over ones. -/
theorem sweep35R (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨35, Tape.mk' L (rep 1 k R)⟩ = some ⟨35, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR (M := M) (q := 35) (a := 1) (b := 1) (fun L R => stepR rfl L R) k L R

/-- `36` sweeps right over ones. -/
theorem sweep36R (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨36, Tape.mk' L (rep 1 k R)⟩ = some ⟨36, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR (M := M) (q := 36) (a := 1) (b := 1) (fun L R => stepR rfl L R) k L R

/-- `37` sweeps right over ones. -/
theorem sweep37R (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨37, Tape.mk' L (rep 1 k R)⟩ = some ⟨37, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR (M := M) (q := 37) (a := 1) (b := 1) (fun L R => stepR rfl L R) k L R

/-- `38` sweeps right over ones. -/
theorem sweep38R (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨38, Tape.mk' L (rep 1 k R)⟩ = some ⟨38, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR (M := M) (q := 38) (a := 1) (b := 1) (fun L R => stepR rfl L R) k L R

/-- From the composite exit of a square candidate, the controller enters the walker. -/
theorem C12_to_Q30 (j s d c : ℕ) (hd : 1 ≤ d) :
    Run M (C12 j s 0 d c) (Q30 j s d c 0) := by
  let L0 := rep 1 j (B0.cons 0)
  let R := (rep 1 d ((rep 1 c B0).cons 0)).cons 0
  have hR : Rcore 0 d c = R := by simp [Rcore, R, rep_zero]
  have h12 : step M (C12 j s 0 d c) =
      some ⟨23, Tape.mk' (L0.cons 0) (rep 1 (s + 2) (R.cons 0))⟩ := by
    unfold C12
    rw [hR]
    exact stepR (M := M) (q := 12) (q' := 23) (a := 1) (b := 0) rfl L0
      (rep 1 (s + 2) (R.cons 0))
  refine Run.step h12 ?_
  have h23 : nSteps M (s + 2)
      ⟨23, Tape.mk' (L0.cons 0) (rep 1 (s + 2) (R.cons 0))⟩ =
      some ⟨23, Tape.mk' (rep 1 (s + 2) (L0.cons 0)) (R.cons 0)⟩ :=
    sweep23 (s + 2) (L0.cons 0) (R.cons 0)
  refine Run.sweep h23 ?_
  have h23z : step M ⟨23, Tape.mk' (rep 1 (s + 2) (L0.cons 0)) (R.cons 0)⟩ =
      some ⟨24, Tape.mk' ((rep 1 (s + 2) (L0.cons 0)).cons 0) R⟩ := by
    simpa only [mk'_cons] using
      stepR (M := M) (q := 23) (q' := 24) (a := 0) (b := 0) rfl
        (rep 1 (s + 2) (L0.cons 0)) R
  refine Run.step h23z ?_
  -- `24` reads the `a`-zero and writes `1`
  obtain ⟨d0, hd0⟩ : ∃ d0, d = d0 + 1 := ⟨d - 1, by omega⟩
  have h24 : (⟨24, Tape.mk' ((rep 1 (s + 2) (L0.cons 0)).cons 0)
      ((rep 1 d ((rep 1 c B0).cons 0)).cons 0)⟩ : Cfg 52 2) =
      ⟨24, ⟨0, (rep 1 (s + 2) (L0.cons 0)).cons 0,
        rep 1 d ((rep 1 c B0).cons 0)⟩⟩ := by
    simp [R, Tape.mk'_head, Tape.mk'_right]
  rw [h24]
  have hstep : step M ⟨24, ⟨0, (rep 1 (s + 2) (L0.cons 0)).cons 0,
      rep 1 d ((rep 1 c B0).cons 0)⟩⟩ =
      some ⟨30, ⟨1, ((rep 1 (s + 2) (L0.cons 0)).cons 0).cons 1,
        rep 1 (d - 1) ((rep 1 c B0).cons 0)⟩⟩ := by
    have hd : rep 1 d ((rep 1 c B0).cons 0) =
        (rep 1 (d - 1) ((rep 1 c B0).cons 0)).cons 1 := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, rep_succ]
    rw [hd]
    simpa only [mk'_cons] using
      stepR (M := M) (q := 24) (q' := 30) (a := 0) (b := 1) rfl
        ((rep 1 (s + 2) (L0.cons 0)).cons 0)
        ((rep 1 (d - 1) ((rep 1 c B0).cons 0)).cons 1)
  have hfinal : (⟨30, ⟨1, ((rep 1 (s + 2) (L0.cons 0)).cons 0).cons 1,
      rep 1 (d - 1) ((rep 1 c B0).cons 0)⟩⟩ : Cfg 52 2) =
      Q30 j s d c 0 := by
    unfold Q30 A30 B30 L0
    simp only [rep_succ, mk'_cons, rep_zero, Nat.sub_zero, B0_cons_zero]
  rw [← hfinal]
  refine Run.step hstep (Run.refl _)

/-- One iteration of the square walker: while `k < j` and the `d`-block still has a `1`,
the walker moves from `Q30 k` to `Q30 (k+1)`. -/
theorem Q30_iter {j s d c k : ℕ} (hkj : k < j) (hkd : k + 1 < d) :
    Run M (Q30 j s d c k) (Q30 j s d c (k + 1)) := by
  let X := (rep 1 (s + 2 + k) ((rep 1 (j - k) B0).cons 0)).cons 0
  let Y := (rep 1 (j - k) B0).cons 0
  let Z := (rep 1 c B0).cons 0
  let Bk := rep 1 (d - k - 1) Z
  let Rk := Bk.cons 0
  let R2 := (rep 1 (k + 1) Rk).cons 0
  let L2 := ((rep 1 (j - k - 1) B0).cons 0).cons 1
  let L3 := (rep 1 (s + 2 + k) L2).cons 0
  have hk1 : k + 1 < d := hkd
  -- Initial step: `30` reads `1`, writes `0`, moves left into `31`.
  have h30 : step M (Q30 j s d c k) = some ⟨31, mkL (rep 1 (k + 1) X) Rk⟩ := by
    have hQ : Q30 j s d c k = ⟨30, ⟨1, rep 1 (k + 1) X, Bk⟩⟩ := by
      unfold Q30 A30 B30
      dsimp only [X, Y, Z, Bk]
    rw [hQ]
    simpa only [Rk] using
      stepL (M := M) (q := 30) (q' := 31) (a := 1) (b := 0) rfl
        (rep 1 (k + 1) X) Bk
  refine Run.step h30 ?_
  -- `31` sweeps left over `k+1` ones.
  have h31sweep : nSteps M (k + 1) ⟨31, mkL (rep 1 (k + 1) X) Rk⟩ =
      some ⟨31, mkL X (rep 1 (k + 1) Rk)⟩ :=
    sweep31L (k + 1) X Rk
  refine Run.sweep h31sweep ?_
  -- `31` reads the central zero, writes `0`, moves left into `32`.
  have h31z : step M ⟨31, mkL X (rep 1 (k + 1) Rk)⟩ =
      some ⟨32, mkL (rep 1 (s + 2 + k) Y) R2⟩ := by
    have hX : X = (rep 1 (s + 2 + k) Y).cons 0 := by
      dsimp only [X, Y]
    rw [hX, mkL_cons]
    simpa only [R2] using
      stepL (M := M) (q := 31) (q' := 32) (a := 0) (b := 0) rfl
        (rep 1 (s + 2 + k) Y) (rep 1 (k + 1) Rk)
  refine Run.step h31z ?_
  -- `32` sweeps left over the central block of `s+2+k` ones.
  have h32sweep : nSteps M (s + 2 + k)
      ⟨32, mkL (rep 1 (s + 2 + k) Y) R2⟩ =
      some ⟨32, mkL Y (rep 1 (s + 2 + k) R2)⟩ :=
    sweep32L (s + 2 + k) Y R2
  refine Run.sweep h32sweep ?_
  -- `32` reads the zero after the central block, moves left into `33`.
  have h32z : step M ⟨32, mkL Y (rep 1 (s + 2 + k) R2)⟩ =
      some ⟨33, mkL (rep 1 (j - k) B0) ((rep 1 (s + 2 + k) R2).cons 0)⟩ := by
    have hY : Y = (rep 1 (j - k) B0).cons 0 := by dsimp only [Y]
    rw [hY, mkL_cons]
    exact stepL (M := M) (q := 32) (q' := 33) (a := 0) (b := 0) rfl
      (rep 1 (j - k) B0) (rep 1 (s + 2 + k) R2)
  refine Run.step h32z ?_
  -- `33` reads `1`, writes `0`, moves right into `21`.
  have h33 : step M ⟨33, mkL (rep 1 (j - k) B0)
      ((rep 1 (s + 2 + k) R2).cons 0)⟩ =
      some ⟨21, ⟨0, (rep 1 (j - k - 1) B0).cons 0, rep 1 (s + 2 + k) R2⟩⟩ := by
    have hrep : rep 1 (j - k) B0 = (rep 1 (j - k - 1) B0).cons 1 := by
      conv_lhs => rw [show j - k = (j - k - 1) + 1 by omega, rep_succ]
    rw [hrep, mkL_cons]
    simpa only [mk'_cons] using
      stepR (M := M) (q := 33) (q' := 21) (a := 1) (b := 0) rfl
        (rep 1 (j - k - 1) B0) ((rep 1 (s + 2 + k) R2).cons 0)
  refine Run.step h33 ?_
  -- `21` reads `0`, writes `1`, moves right into `34`.
  have h21 : step M ⟨21, ⟨0, (rep 1 (j - k - 1) B0).cons 0, rep 1 (s + 2 + k) R2⟩⟩ =
      some ⟨34, ⟨1, L2, rep 1 (s + 2 + k - 1) R2⟩⟩ := by
    have hrep : rep 1 (s + 2 + k) R2 = (rep 1 (s + 2 + k - 1) R2).cons 1 := by
      conv_lhs => rw [show s + 2 + k = (s + 2 + k - 1) + 1 by omega, rep_succ]
    rw [hrep]
    simpa only [L2, mk'_cons] using
      stepR (M := M) (q := 21) (q' := 34) (a := 0) (b := 1) rfl
        ((rep 1 (j - k - 1) B0).cons 0) ((rep 1 (s + 2 + k - 1) R2).cons 1)
  refine Run.step h21 ?_
  -- `34` sweeps right over the central block of `s+2+k` ones.
  have h34sweep : nSteps M (s + 2 + k)
      ⟨34, ⟨1, L2, rep 1 (s + 2 + k - 1) R2⟩⟩ =
      some ⟨34, Tape.mk' (rep 1 (s + 2 + k) L2) R2⟩ := by
    have hcfg : (⟨34, ⟨1, L2, rep 1 (s + 2 + k - 1) R2⟩⟩ : Cfg 52 2) =
        ⟨34, Tape.mk' L2 (rep 1 (s + 2 + k) R2)⟩ := by
      conv_rhs => rw [show s + 2 + k = (s + 2 + k - 1) + 1 by omega, rep_succ, mk'_cons]
    rw [hcfg]
    exact sweep34R (s + 2 + k) L2 R2
  refine Run.sweep h34sweep ?_
  -- `34` reads the zero at the end of the central block, moves right into `35`.
  have h34 : step M ⟨34, Tape.mk' (rep 1 (s + 2 + k) L2) R2⟩ =
      some ⟨35, ⟨1, L3, rep 1 k Rk⟩⟩ := by
    have hR2 : R2 = (rep 1 (k + 1) Rk).cons 0 := by dsimp only [R2]
    rw [hR2]
    have hrep : rep 1 (k + 1) Rk = (rep 1 k Rk).cons 1 := by
      rw [rep_succ]
    rw [hrep]
    simpa only [mk'_cons, L3] using
      stepR (M := M) (q := 34) (q' := 35) (a := 0) (b := 0) rfl
        (rep 1 (s + 2 + k) L2) ((rep 1 k Rk).cons 1)
  refine Run.step h34 ?_
  -- `35` sweeps right over `k+1` ones.
  have h35sweep : nSteps M (k + 1) ⟨35, ⟨1, L3, rep 1 k Rk⟩⟩ =
      some ⟨35, Tape.mk' (rep 1 (k + 1) L3) Rk⟩ := by
    have hcfg : (⟨35, ⟨1, L3, rep 1 k Rk⟩⟩ : Cfg 52 2) =
        ⟨35, Tape.mk' L3 (rep 1 (k + 1) Rk)⟩ := by
      rw [rep_succ, mk'_cons]
    rw [hcfg]
    exact sweep35R (k + 1) L3 Rk
  refine Run.sweep h35sweep ?_
  -- `35` reads `0`, writes `1`, moves right back into `30`.
  have h35z : step M ⟨35, Tape.mk' (rep 1 (k + 1) L3) Rk⟩ =
      some (Q30 j s d c (k + 1)) := by
    have hcfg : (⟨35, Tape.mk' (rep 1 (k + 1) L3) Rk⟩ : Cfg 52 2) =
        ⟨35, ⟨0, rep 1 (k + 1) L3, Bk⟩⟩ := by
      dsimp only [Rk]
      rw [mk'_cons]
    rw [hcfg]
    have hBk : Bk = (rep 1 (d - k - 2) Z).cons 1 := by
      dsimp only [Bk]
      conv_lhs => rw [show d - k - 1 = (d - k - 2) + 1 by omega, rep_succ]
    rw [hBk]
    have hstep : step M ⟨35, ⟨0, rep 1 (k + 1) L3, (rep 1 (d - k - 2) Z).cons 1⟩⟩ =
        some ⟨30, ⟨1, (rep 1 (k + 1) L3).cons 1, rep 1 (d - k - 2) Z⟩⟩ := by
      simpa only [mk'_cons] using
        stepR (M := M) (q := 35) (q' := 30) (a := 0) (b := 1) rfl
          (rep 1 (k + 1) L3) ((rep 1 (d - k - 2) Z).cons 1)
    rw [hstep]
    have hQ : (⟨30, ⟨1, (rep 1 (k + 1) L3).cons 1, rep 1 (d - k - 2) Z⟩⟩ : Cfg 52 2) =
        Q30 j s d c (k + 1) := by
      unfold Q30 A30 B30
      dsimp only [X, Y, Z, Bk, Rk, R2, L2, L3]
      have hL : (rep 1 (k + 1) ((rep 1 (s + 2 + k) (((rep 1 (j - k - 1) B0).cons 0).cons 1)).cons 0)).cons 1 =
          rep 1 (k + 2) ((rep 1 (s + 2 + (k + 1)) ((rep 1 (j - (k + 1)) B0).cons 0)).cons 0) := by
        have hL2 : ((rep 1 (j - k - 1) B0).cons 0).cons 1 =
            rep 1 1 ((rep 1 (j - k - 1) B0).cons 0) := rfl
        rw [hL2]
        have hL3 : rep 1 (s + 2 + k) (rep 1 1 ((rep 1 (j - k - 1) B0).cons 0)) =
            rep 1 (s + 3 + k) ((rep 1 (j - k - 1) B0).cons 0) := by
          conv_lhs =>
            rw [← rep_add (a := 1) (j := s + 2 + k) (k := 1)
              (L := ((rep 1 (j - k - 1) B0).cons 0))]
            rw [show s + 2 + k + 1 = s + 3 + k by omega]
        rw [hL3]
        have hk2 : (rep 1 (k + 1) ((rep 1 (s + 3 + k) ((rep 1 (j - k - 1) B0).cons 0)).cons 0)).cons 1 =
            rep 1 (k + 2) ((rep 1 (s + 3 + k) ((rep 1 (j - k - 1) B0).cons 0)).cons 0) := by
          rw [show k + 2 = (k + 1) + 1 by omega, rep_succ, rep_succ, rep_succ]
        rw [hk2]
        have hs : s + 2 + (k + 1) = s + 3 + k := by omega
        have hj : j - (k + 1) = j - k - 1 := by omega
        rw [hs, hj]
      rw [hL]
      have hd : d - k - 2 = d - (k + 1) - 1 := by omega
      rw [hd]
    rw [← hQ]
  exact Run.step h35z (Run.refl _)

/-- Iterating the walker across `n` steps. -/
theorem Q30_iterate {j s d c : ℕ} (n : ℕ) {k : ℕ} (hkn : k + n ≤ j) (hd : k + n < d) :
    Run M (Q30 j s d c k) (Q30 j s d c (k + n)) := by
  induction n generalizing k with
  | zero => simpa using Run.refl (Q30 j s d c k)
  | succ n ih =>
    have hkj : k < j := by omega
    have hkd : k + 1 < d := by omega
    have h1 : Run M (Q30 j s d c k) (Q30 j s d c (k + 1)) := Q30_iter hkj hkd
    have h2 : Run M (Q30 j s d c (k + 1)) (Q30 j s d c (k + 1 + n)) :=
      ih (k := k + 1) (by omega) (by omega)
    have hsum : k + 1 + n = k + (n + 1) := by omega
    rw [hsum] at h2
    exact Run.trans h1 h2

/-- At `k = d - 1` the walker reaches the zero after the `d`-block, i.e. `Q30z`. -/
theorem Q30_to_z {j s d c k : ℕ} (hkj : k < j) (hk : k + 1 = d) :
    Run M (Q30 j s d c k) (Q30z j s d c) := by
  let X := (rep 1 (s + 2 + k) ((rep 1 (j - k) B0).cons 0)).cons 0
  let Y := (rep 1 (j - k) B0).cons 0
  let Z := (rep 1 c B0).cons 0
  let Bk := rep 1 (d - k - 1) Z
  let Rk := Bk.cons 0
  let R2 := (rep 1 (k + 1) Rk).cons 0
  let L2 := ((rep 1 (j - k - 1) B0).cons 0).cons 1
  let L3 := (rep 1 (s + 2 + k) L2).cons 0
  have h30 : step M (Q30 j s d c k) = some ⟨31, mkL (rep 1 (k + 1) X) Rk⟩ := by
    have hQ : Q30 j s d c k = ⟨30, ⟨1, rep 1 (k + 1) X, Bk⟩⟩ := by
      unfold Q30 A30 B30
      dsimp only [X, Y, Z, Bk]
    rw [hQ]
    simpa only [Rk] using
      stepL (M := M) (q := 30) (q' := 31) (a := 1) (b := 0) rfl
        (rep 1 (k + 1) X) Bk
  refine Run.step h30 ?_
  have h31sweep : nSteps M (k + 1) ⟨31, mkL (rep 1 (k + 1) X) Rk⟩ =
      some ⟨31, mkL X (rep 1 (k + 1) Rk)⟩ :=
    sweep31L (k + 1) X Rk
  refine Run.sweep h31sweep ?_
  have h31z : step M ⟨31, mkL X (rep 1 (k + 1) Rk)⟩ =
      some ⟨32, mkL (rep 1 (s + 2 + k) Y) R2⟩ := by
    have hX : X = (rep 1 (s + 2 + k) Y).cons 0 := by dsimp only [X, Y]
    rw [hX, mkL_cons]
    simpa only [R2] using
      stepL (M := M) (q := 31) (q' := 32) (a := 0) (b := 0) rfl
        (rep 1 (s + 2 + k) Y) (rep 1 (k + 1) Rk)
  refine Run.step h31z ?_
  have h32sweep : nSteps M (s + 2 + k)
      ⟨32, mkL (rep 1 (s + 2 + k) Y) R2⟩ =
      some ⟨32, mkL Y (rep 1 (s + 2 + k) R2)⟩ :=
    sweep32L (s + 2 + k) Y R2
  refine Run.sweep h32sweep ?_
  have h32z : step M ⟨32, mkL Y (rep 1 (s + 2 + k) R2)⟩ =
      some ⟨33, mkL (rep 1 (j - k) B0) ((rep 1 (s + 2 + k) R2).cons 0)⟩ := by
    have hY : Y = (rep 1 (j - k) B0).cons 0 := by dsimp only [Y]
    rw [hY, mkL_cons]
    exact stepL (M := M) (q := 32) (q' := 33) (a := 0) (b := 0) rfl
      (rep 1 (j - k) B0) (rep 1 (s + 2 + k) R2)
  refine Run.step h32z ?_
  have h33 : step M ⟨33, mkL (rep 1 (j - k) B0)
      ((rep 1 (s + 2 + k) R2).cons 0)⟩ =
      some ⟨21, ⟨0, (rep 1 (j - k - 1) B0).cons 0, rep 1 (s + 2 + k) R2⟩⟩ := by
    have hrep : rep 1 (j - k) B0 = (rep 1 (j - k - 1) B0).cons 1 := by
      conv_lhs => rw [show j - k = (j - k - 1) + 1 by omega, rep_succ]
    rw [hrep, mkL_cons]
    simpa only [mk'_cons] using
      stepR (M := M) (q := 33) (q' := 21) (a := 1) (b := 0) rfl
        (rep 1 (j - k - 1) B0) ((rep 1 (s + 2 + k) R2).cons 0)
  refine Run.step h33 ?_
  have h21 : step M ⟨21, ⟨0, (rep 1 (j - k - 1) B0).cons 0, rep 1 (s + 2 + k) R2⟩⟩ =
      some ⟨34, ⟨1, L2, rep 1 (s + 2 + k - 1) R2⟩⟩ := by
    have hrep : rep 1 (s + 2 + k) R2 = (rep 1 (s + 2 + k - 1) R2).cons 1 := by
      conv_lhs => rw [show s + 2 + k = (s + 2 + k - 1) + 1 by omega, rep_succ]
    rw [hrep]
    simpa only [L2, mk'_cons] using
      stepR (M := M) (q := 21) (q' := 34) (a := 0) (b := 1) rfl
        ((rep 1 (j - k - 1) B0).cons 0) ((rep 1 (s + 2 + k - 1) R2).cons 1)
  refine Run.step h21 ?_
  have h34sweep : nSteps M (s + 2 + k)
      ⟨34, ⟨1, L2, rep 1 (s + 2 + k - 1) R2⟩⟩ =
      some ⟨34, Tape.mk' (rep 1 (s + 2 + k) L2) R2⟩ := by
    have hcfg : (⟨34, ⟨1, L2, rep 1 (s + 2 + k - 1) R2⟩⟩ : Cfg 52 2) =
        ⟨34, Tape.mk' L2 (rep 1 (s + 2 + k) R2)⟩ := by
      conv_rhs => rw [show s + 2 + k = (s + 2 + k - 1) + 1 by omega, rep_succ, mk'_cons]
    rw [hcfg]
    exact sweep34R (s + 2 + k) L2 R2
  refine Run.sweep h34sweep ?_
  have h34 : step M ⟨34, Tape.mk' (rep 1 (s + 2 + k) L2) R2⟩ =
      some ⟨35, ⟨1, L3, rep 1 k Rk⟩⟩ := by
    have hR2 : R2 = (rep 1 (k + 1) Rk).cons 0 := by dsimp only [R2]
    rw [hR2]
    have hrep : rep 1 (k + 1) Rk = (rep 1 k Rk).cons 1 := by rw [rep_succ]
    rw [hrep]
    simpa only [mk'_cons, L3] using
      stepR (M := M) (q := 34) (q' := 35) (a := 0) (b := 0) rfl
        (rep 1 (s + 2 + k) L2) ((rep 1 k Rk).cons 1)
  refine Run.step h34 ?_
  have h35sweep : nSteps M (k + 1) ⟨35, ⟨1, L3, rep 1 k Rk⟩⟩ =
      some ⟨35, Tape.mk' (rep 1 (k + 1) L3) Rk⟩ := by
    have hcfg : (⟨35, ⟨1, L3, rep 1 k Rk⟩⟩ : Cfg 52 2) =
        ⟨35, Tape.mk' L3 (rep 1 (k + 1) Rk)⟩ := by
      rw [rep_succ, mk'_cons]
    rw [hcfg]
    exact sweep35R (k + 1) L3 Rk
  refine Run.sweep h35sweep ?_
  -- Here the `d`-block is exhausted: `Bk = Z` and the walker sees the zero.
  have hBk0 : Bk = Z := by
    dsimp only [Bk]
    have hdk : d - k - 1 = 0 := by omega
    rw [hdk, rep_zero]
  have h35z : step M ⟨35, Tape.mk' (rep 1 (k + 1) L3) Rk⟩ =
      some (Q30z j s d c) := by
    have hcfg : (⟨35, Tape.mk' (rep 1 (k + 1) L3) Rk⟩ : Cfg 52 2) =
        ⟨35, ⟨0, rep 1 (k + 1) L3, Z⟩⟩ := by
      dsimp only [Rk]
      rw [hBk0, mk'_cons]
    rw [hcfg]
    have hstep : step M ⟨35, ⟨0, rep 1 (k + 1) L3, Z⟩⟩ =
        some ⟨30, ⟨0, (rep 1 (k + 1) L3).cons 1, rep 1 c B0⟩⟩ := by
      have hZ : Z = (rep 1 c B0).cons 0 := by dsimp only [Z]
      rw [hZ]
      simpa only [mk'_cons] using
        stepR (M := M) (q := 35) (q' := 30) (a := 0) (b := 1) rfl
          (rep 1 (k + 1) L3) ((rep 1 c B0).cons 0)
    rw [hstep]
    have hQ : (⟨30, ⟨0, (rep 1 (k + 1) L3).cons 1, rep 1 c B0⟩⟩ : Cfg 52 2) =
        Q30z j s d c := by
      unfold Q30z
      dsimp only [X, Y, Z, Bk, Rk, R2, L2, L3]
      have hk1 : k + 1 = d := hk
      rw [hk1]
      have hL : (rep 1 d ((rep 1 (s + 2 + k) (((rep 1 (j - k - 1) B0).cons 0).cons 1)).cons 0)).cons 1 =
          A30 j s d := by
        unfold A30
        have hL2 : ((rep 1 (j - k - 1) B0).cons 0).cons 1 =
            rep 1 1 ((rep 1 (j - k - 1) B0).cons 0) := rfl
        rw [hL2]
        have hL3 : rep 1 (s + 2 + k) (rep 1 1 ((rep 1 (j - k - 1) B0).cons 0)) =
            rep 1 (s + 3 + k) ((rep 1 (j - k - 1) B0).cons 0) := by
          conv_lhs =>
            rw [← rep_add (a := 1) (j := s + 2 + k) (k := 1)
              (L := ((rep 1 (j - k - 1) B0).cons 0))]
            rw [show s + 2 + k + 1 = s + 3 + k by omega]
        rw [hL3]
        have hk2 : (rep 1 d ((rep 1 (s + 3 + k) ((rep 1 (j - k - 1) B0).cons 0)).cons 0)).cons 1 =
            rep 1 (d + 1) ((rep 1 (s + 3 + k) ((rep 1 (j - k - 1) B0).cons 0)).cons 0) := by
          rw [show d + 1 = d + 1 by rfl, rep_succ]
        rw [hk2]
        have hs : s + 3 + k = s + 2 + d := by omega
        have hj : j - k - 1 = j - d := by omega
        rw [hs, hj]
      rw [hL]
    rw [← hQ]
  exact Run.step h35z (Run.refl _)

/-- The `q26` configuration reached from the walker's prime exit. -/
def Q26cfg (j s d c : ℕ) : Cfg 52 2 :=
  ⟨26, ⟨0, B0.cons 0,
    rep 1 (s + 2 + j) ((rep 1 (j + 1) ((rep 1 (d - j - 1) ((rep 1 c B0).cons 0)).cons 0)).cons 0)⟩⟩

/-- The `q37` left context after the `q36` sweep. -/
def L37 (j s : ℕ) : ListBlank (Fin 2) :=
  (rep 1 (s + 2 + j) ((B0.cons 0).cons 0)).cons 0

/-- The `q39` left context before the countdown check. -/
def L39 (j s d : ℕ) : ListBlank (Fin 2) :=
  (rep 1 (d + 1) (L37 j s)).cons 1

/-- The walker's prime exit, from `Q30 j` through `q26`. -/
theorem Q30_prime_exit {j s d c : ℕ} (hjd : j < d) (hd1 : 1 ≤ d - j - 1) :
    Run M (Q30 j s d c j) (Q26cfg j s d c) := by
  let M0 := s + 2 + j
  let Y := (rep 1 0 B0).cons 0
  let X := (rep 1 M0 Y).cons 0
  let Z := (rep 1 c B0).cons 0
  let Rk := (rep 1 (d - j - 1) Z).cons 0
  let R2 := (rep 1 (j + 1) Rk).cons 0
  have h30 : step M (Q30 j s d c j) = some ⟨31, mkL (rep 1 (j + 1) X) Rk⟩ := by
    have hQ : Q30 j s d c j = ⟨30, ⟨1, rep 1 (j + 1) X, rep 1 (d - j - 1) Z⟩⟩ := by
      simp only [Q30, A30, B30, X, Y, Z, M0, Nat.sub_self, rep_zero]
    rw [hQ]
    simpa only [Rk] using
      stepL (M := M) (q := 30) (q' := 31) (a := 1) (b := 0) rfl
        (rep 1 (j + 1) X) (rep 1 (d - j - 1) Z)
  refine Run.step h30 ?_
  have h31sweep : nSteps M (j + 1) ⟨31, mkL (rep 1 (j + 1) X) Rk⟩ =
      some ⟨31, mkL X (rep 1 (j + 1) Rk)⟩ :=
    sweep31L (j + 1) X Rk
  refine Run.sweep h31sweep ?_
  have h31z : step M ⟨31, mkL X (rep 1 (j + 1) Rk)⟩ =
      some ⟨32, mkL (rep 1 M0 Y) R2⟩ := by
    have hX : X = (rep 1 M0 Y).cons 0 := by dsimp only [X]
    rw [hX, mkL_cons]
    simpa only [R2] using
      stepL (M := M) (q := 31) (q' := 32) (a := 0) (b := 0) rfl
        (rep 1 M0 Y) (rep 1 (j + 1) Rk)
  refine Run.step h31z ?_
  have h32sweep : nSteps M M0 ⟨32, mkL (rep 1 M0 Y) R2⟩ =
      some ⟨32, mkL Y (rep 1 M0 R2)⟩ :=
    sweep32L M0 Y R2
  refine Run.sweep h32sweep ?_
  have h32z : step M ⟨32, mkL Y (rep 1 M0 R2)⟩ =
      some ⟨33, mkL B0 ((rep 1 M0 R2).cons 0)⟩ := by
    have hstart : (⟨32, mkL Y (rep 1 M0 R2)⟩ : Cfg 52 2) =
        ⟨32, ⟨0, B0, rep 1 M0 R2⟩⟩ := by
      have hY : Y = B0.cons 0 := by dsimp only [Y]; rw [rep_zero]
      rw [hY, mkL_cons]
    rw [hstart]
    exact stepL (M := M) (q := 32) (q' := 33) (a := 0) (b := 0) rfl
      B0 (rep 1 M0 R2)
  refine Run.step h32z ?_
  have h33 : step M ⟨33, mkL B0 ((rep 1 M0 R2).cons 0)⟩ =
      some (Q26cfg j s d c) := by
    have hstart : (⟨33, mkL B0 ((rep 1 M0 R2).cons 0)⟩ : Cfg 52 2) =
        ⟨33, ⟨0, B0, (rep 1 M0 R2).cons 0⟩⟩ := by
      rw [mkL_B0]
    rw [hstart]
    have hstep := stepR (M := M) (q := 33) (q' := 26) (a := 0) (b := 0) rfl
      B0 ((rep 1 M0 R2).cons 0)
    have hfinal : (⟨26, Tape.mk' (B0.cons 0) ((rep 1 M0 R2).cons 0)⟩ : Cfg 52 2) =
        Q26cfg j s d c := by
      simp only [Q26cfg, M0, X, Y, Z, Rk, R2, mk'_cons]
    exact hfinal ▸ hstep
  exact Run.step h33 (Run.refl _)

/-- From the walker's prime exit, the controller sweeps to the countdown check at `q39`. -/
theorem Q26_to_q39 {j s d c : ℕ} (hc : 1 ≤ c) (hd1 : 1 ≤ d - j - 1) :
    Run M (Q26cfg j s d c) ⟨39, ⟨1, L39 j s d, rep 1 (c - 1) B0⟩⟩ := by
  let M0 := s + 2 + j
  let Lq36 := (B0.cons 0).cons 0
  let Z := (rep 1 c B0).cons 0
  let Bk := rep 1 (d - j - 1) Z
  let Rk := Bk.cons 0
  let R2 := (rep 1 (j + 1) Rk).cons 0
  let L38 := (rep 1 (j + 1) (L37 j s)).cons 1
  have hQ : Q26cfg j s d c = ⟨26, ⟨0, B0.cons 0, rep 1 M0 R2⟩⟩ := by
    unfold Q26cfg
    simp only [M0, Z, Bk, Rk, R2]
  have h26 : step M (Q26cfg j s d c) =
      some ⟨36, Tape.mk' Lq36 (rep 1 M0 R2)⟩ := by
    rw [hQ]
    have hstep := stepR (M := M) (q := 26) (q' := 36) (a := 0) (b := 0) rfl
      (B0.cons 0) (rep 1 M0 R2)
    have hL : (B0.cons 0).cons 0 = Lq36 := by simp only [Lq36]
    rw [← hL]
    exact hstep
  refine Run.step h26 ?_
  have h36sweep : nSteps M M0 ⟨36, Tape.mk' Lq36 (rep 1 M0 R2)⟩ =
      some ⟨36, Tape.mk' (rep 1 M0 Lq36) R2⟩ :=
    sweep36R M0 Lq36 R2
  refine Run.sweep h36sweep ?_
  have h36z : step M ⟨36, Tape.mk' (rep 1 M0 Lq36) R2⟩ =
      some ⟨37, Tape.mk' (L37 j s) (rep 1 (j + 1) Rk)⟩ := by
    have hcfg : (⟨36, Tape.mk' (rep 1 M0 Lq36) R2⟩ : Cfg 52 2) =
        ⟨36, ⟨0, rep 1 M0 Lq36, rep 1 (j + 1) Rk⟩⟩ := by
      unfold R2 Tape.mk'
      simp only [ListBlank.head_cons, ListBlank.tail_cons]
    rw [hcfg]
    have hstep := stepR (M := M) (q := 36) (q' := 37) (a := 0) (b := 0) rfl
      (rep 1 M0 Lq36) (rep 1 (j + 1) Rk)
    have hL : (rep 1 M0 Lq36).cons 0 = L37 j s := by
      unfold L37 Lq36
      simp only [M0]
    rw [← hL]
    exact hstep
  refine Run.step h36z ?_
  have h37sweep : nSteps M (j + 1) ⟨37, Tape.mk' (L37 j s) (rep 1 (j + 1) Rk)⟩ =
      some ⟨37, Tape.mk' (rep 1 (j + 1) (L37 j s)) Rk⟩ :=
    sweep37R (j + 1) (L37 j s) Rk
  refine Run.sweep h37sweep ?_
  have h37z : step M ⟨37, Tape.mk' (rep 1 (j + 1) (L37 j s)) Rk⟩ =
      some ⟨38, Tape.mk' L38 Bk⟩ := by
    have hcfg : (⟨37, Tape.mk' (rep 1 (j + 1) (L37 j s)) Rk⟩ : Cfg 52 2) =
        ⟨37, ⟨0, rep 1 (j + 1) (L37 j s), Bk⟩⟩ := by
      unfold Rk Tape.mk'
      simp only [ListBlank.head_cons, ListBlank.tail_cons]
    rw [hcfg]
    have hstep := stepR (M := M) (q := 37) (q' := 38) (a := 0) (b := 1) rfl
      (rep 1 (j + 1) (L37 j s)) Bk
    have hL : (rep 1 (j + 1) (L37 j s)).cons 1 = L38 := by simp only [L38]
    rw [← hL]
    exact hstep
  refine Run.step h37z ?_
  have h38sweep : nSteps M (d - j - 1) ⟨38, Tape.mk' L38 Bk⟩ =
      some ⟨38, Tape.mk' (rep 1 (d - j - 1) L38) Z⟩ := by
    have hBk : Bk = rep 1 (d - j - 1) Z := by simp only [Bk]
    rw [hBk]
    exact sweep38R (d - j - 1) L38 Z
  refine Run.sweep h38sweep ?_
  have h38z : step M ⟨38, Tape.mk' (rep 1 (d - j - 1) L38) Z⟩ =
      some ⟨39, ⟨1, L39 j s d, rep 1 (c - 1) B0⟩⟩ := by
    have hcfg : (⟨38, Tape.mk' (rep 1 (d - j - 1) L38) Z⟩ : Cfg 52 2) =
        ⟨38, ⟨0, rep 1 (d - j - 1) L38, rep 1 c B0⟩⟩ := by
      unfold Z Tape.mk'
      simp only [ListBlank.head_cons, ListBlank.tail_cons]
    rw [hcfg]
    have hstep := stepR (M := M) (q := 38) (q' := 39) (a := 0) (b := 1) rfl
      (rep 1 (d - j - 1) L38) (rep 1 c B0)
    have hZc : (rep 1 c B0).tail = rep 1 (c - 1) B0 := by
      conv_lhs => rw [show c = (c - 1) + 1 by omega, rep_succ]
      simp only [ListBlank.tail_cons]
    have hL : (rep 1 (d - j - 1) L38).cons 1 = L39 j s d := by
      have hL38 : L38 = rep 1 (j + 2) (L37 j s) := by
        unfold L38
        conv_rhs => rw [show j + 2 = (j + 1) + 1 by omega, rep_succ]
      rw [hL38]
      have hrep : rep 1 (d - j - 1) (rep 1 (j + 2) (L37 j s)) =
          rep 1 (d + 1) (L37 j s) := by
        rw [← rep_add]
        congr 1
        omega
      rw [hrep]
      unfold L39
      rfl
    have hhead : (rep 1 c B0 : ListBlank (Fin 2)).head = 1 := by
      conv_lhs => rw [show c = (c - 1) + 1 by omega, rep_succ]
      simp only [ListBlank.head_cons]
    have htape : (Tape.mk' ((rep 1 (d - j - 1) L38).cons 1) (rep 1 c B0) : Tape (Fin 2)) =
        ⟨1, L39 j s d, rep 1 (c - 1) B0⟩ := by
      simp only [Tape.mk']
      rw [hL, hZc, hhead]
    have hfinal : (⟨39, Tape.mk' ((rep 1 (d - j - 1) L38).cons 1) (rep 1 c B0)⟩ : Cfg 52 2) =
        ⟨39, ⟨1, L39 j s d, rep 1 (c - 1) B0⟩⟩ := by
      exact congrArg (fun t => (⟨39, t⟩ : Cfg 52 2)) htape
    have hstep' : step M ⟨38, ⟨0, rep 1 (d - j - 1) L38, rep 1 c B0⟩⟩ =
        some ⟨39, ⟨1, L39 j s d, rep 1 (c - 1) B0⟩⟩ := by
      rw [hstep]
      exact congrArg (fun t => some (⟨39, t⟩ : Cfg 52 2)) htape
    exact hstep'
  exact Run.step h38z (Run.refl _)

/-- Resetting after a checkpoint: from the erased `q39` zero, rebuild the walker tail and
    enter `q28` with the supplied right context. -/
theorem q39_to_q28 (j' s' d : ℕ) (Rright : ListBlank (Fin 2))
    (hRright : ∃ Rt : ListBlank (Fin 2), Rright = Rt.cons 0) :
    Run M
      ⟨39, ⟨0, (rep 1 (d + 1)
          ((rep 1 (s' + 2) ((rep 1 j' (B0.cons 0)).cons 0)).cons 0)).cons 1, Rright⟩⟩
      ⟨28, mkL (rep 1 (s' + 2) ((rep 1 j' (B0.cons 0)).cons 0))
          ((rep 1 (d + 2) (Rright.cons 0)).cons 0)⟩ := by
  let L0 := rep 1 j' (B0.cons 0)
  let Lbase := (rep 1 (s' + 2) (L0.cons 0)).cons 0
  let Rq := Rright.cons 0
  have h39 : step M ⟨39, ⟨0, (rep 1 (d + 1) Lbase).cons 1, Rright⟩⟩ =
      some ⟨27, mkL (rep 1 (d + 2) Lbase) Rq⟩ := by
    have hstep := stepL (M := M) (q := 39) (q' := 27) (a := 0) (b := 0) rfl
      ((rep 1 (d + 1) Lbase).cons 1) Rright
    have hL : (rep 1 (d + 1) Lbase).cons 1 = rep 1 (d + 2) Lbase := by
      conv_rhs => rw [show d + 2 = (d + 1) + 1 by omega, rep_succ]
    rw [hL] at hstep
    rw [hL]
    simpa only [Rq] using hstep
  refine Run.step h39 ?_
  have h27sweep : nSteps M (d + 2) ⟨27, mkL (rep 1 (d + 2) Lbase) Rq⟩ =
      some ⟨27, mkL Lbase (rep 1 (d + 2) Rq)⟩ :=
    sweep27L (d + 2) Lbase Rq
  refine Run.sweep h27sweep ?_
  have h27z : step M ⟨27, mkL Lbase (rep 1 (d + 2) Rq)⟩ =
      some ⟨28, mkL (rep 1 (s' + 2) (L0.cons 0)) ((rep 1 (d + 2) Rq).cons 0)⟩ := by
    have hLbase : Lbase = (rep 1 (s' + 2) (L0.cons 0)).cons 0 := by simp only [Lbase]
    rw [hLbase, mkL_cons]
    have hstep := stepL (M := M) (q := 27) (q' := 28) (a := 0) (b := 0) rfl
      (rep 1 (s' + 2) (L0.cons 0)) (rep 1 (d + 2) Rq)
    simpa only [mkL_cons] using hstep
  exact Run.step h27z (Run.refl _)

/-- `48` sweeps left over ones. -/
theorem sweep48L (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨48, mkL (rep 1 k L) R⟩ = some ⟨48, mkL L (rep 1 k R)⟩ :=
  sweepL (M := M) (q := 48) (a := 1) (b := 1) (fun L R => stepL rfl L R) k L R

/-- When the countdown is exactly `1`, the prime-exit checkpoint resets the countdown to `5`
    and returns to `q39` with the erased zero. -/
theorem q39_c1_reset (L : ListBlank (Fin 2)) :
    Run M ⟨39, ⟨1, L, B0⟩⟩ ⟨39, ⟨0, L, (rep 1 5 B0).cons 0⟩⟩ := by
  let X := (L.cons 0).cons 0
  have h39 : step M ⟨39, ⟨1, L, B0⟩⟩ = some ⟨40, ⟨0, L.cons 0, B0⟩⟩ := by
    simpa only [mk'_B0] using
      stepR (M := M) (q := 39) (q' := 40) (a := 1) (b := 0) rfl L B0
  refine Run.step h39 ?_
  have h40 : step M ⟨40, ⟨0, L.cons 0, B0⟩⟩ =
      some ⟨41, ⟨0, (L.cons 0).cons 0, B0⟩⟩ := by
    simpa only [mk'_B0] using
      stepR (M := M) (q := 40) (q' := 41) (a := 0) (b := 0) rfl (L.cons 0) B0
  refine Run.step h40 ?_
  have h41 : step M ⟨41, ⟨0, (L.cons 0).cons 0, B0⟩⟩ =
      some ⟨42, ⟨0, ((L.cons 0).cons 0).cons 1, B0⟩⟩ := by
    simpa only [mk'_B0] using
      stepR (M := M) (q := 41) (q' := 42) (a := 0) (b := 1) rfl ((L.cons 0).cons 0) B0
  refine Run.step h41 ?_
  have h42 : step M ⟨42, ⟨0, ((L.cons 0).cons 0).cons 1, B0⟩⟩ =
      some ⟨43, ⟨0, (((L.cons 0).cons 0).cons 1).cons 1, B0⟩⟩ := by
    simpa only [mk'_B0] using
      stepR (M := M) (q := 42) (q' := 43) (a := 0) (b := 1) rfl
        (((L.cons 0).cons 0).cons 1) B0
  refine Run.step h42 ?_
  have h43 : step M ⟨43, ⟨0, (((L.cons 0).cons 0).cons 1).cons 1, B0⟩⟩ =
      some ⟨44, ⟨0, ((((L.cons 0).cons 0).cons 1).cons 1).cons 1, B0⟩⟩ := by
    simpa only [mk'_B0] using
      stepR (M := M) (q := 43) (q' := 44) (a := 0) (b := 1) rfl
        ((((L.cons 0).cons 0).cons 1).cons 1) B0
  refine Run.step h43 ?_
  have h44 : step M ⟨44, ⟨0, ((((L.cons 0).cons 0).cons 1).cons 1).cons 1, B0⟩⟩ =
      some ⟨45, ⟨0, (((((L.cons 0).cons 0).cons 1).cons 1).cons 1).cons 1, B0⟩⟩ := by
    simpa only [mk'_B0] using
      stepR (M := M) (q := 44) (q' := 45) (a := 0) (b := 1) rfl
        (((((L.cons 0).cons 0).cons 1).cons 1).cons 1) B0
  refine Run.step h44 ?_
  have h45 : step M ⟨45, ⟨0, (((((L.cons 0).cons 0).cons 1).cons 1).cons 1).cons 1, B0⟩⟩ =
      some ⟨48, mkL (rep 1 4 X) (B0.cons 1)⟩ := by
    have hL45 : (((((L.cons 0).cons 0).cons 1).cons 1).cons 1).cons 1 = rep 1 4 X := by
      simp only [X, rep_succ, rep_zero]
    rw [hL45]
    exact stepL (M := M) (q := 45) (q' := 48) (a := 0) (b := 1) rfl
      (rep 1 4 X) B0
  refine Run.step h45 ?_
  have hR5 : rep 1 4 (B0.cons 1) = rep 1 5 B0 := by
    have h1 : B0.cons 1 = rep 1 1 B0 := by rw [rep_succ]; rfl
    rw [h1, ← rep_add]
  have h48sweep : nSteps M 4 ⟨48, mkL (rep 1 4 X) (B0.cons 1)⟩ =
      some ⟨48, mkL X (rep 1 5 B0)⟩ := by
    have hs := sweep48L 4 X (B0.cons 1)
    rw [hR5] at hs
    exact hs
  refine Run.sweep h48sweep ?_
  have h48z : step M ⟨48, mkL X (rep 1 5 B0)⟩ =
      some ⟨39, ⟨0, L, (rep 1 5 B0).cons 0⟩⟩ := by
    have hX : X = (L.cons 0).cons 0 := by simp only [X]
    rw [hX, mkL_cons]
    simpa only [mkL_cons] using
      stepL (M := M) (q := 48) (q' := 39) (a := 0) (b := 0) rfl
        (L.cons 0) (rep 1 5 B0)
  exact Run.step h48z (Run.refl _)

end ConjectureMachines.BrocardPrimes52
