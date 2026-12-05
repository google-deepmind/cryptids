/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE.SolutionPart0

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE

set_option maxHeartbeats 8000000

namespace Solution

theorem defWall_hs3_and_hs12 :
    (
     (∀ cat < 3, ∀ q < 198, consQZCodeDefWall cat q < 198) ∧
     (∀ (U : List ℕ) (q : ℕ),
       qZCodeDefWall U < 198 ∧ eAnyCodeDefWall q ≤ 3 ∧ eD0CodeDefWall q ≤ 3) ∧
     (∀ U : List ℕ, isBPrefixCodeDefWall (qZCodeDefWall U) = true ↔ bBlkDefWall <+: U) ∧
     (∀ U : List ℕ, psiEvDefWall U ≤ spanZDefWall U) ∧
     (∀ U U' : List ℕ, shallowStepInternalDefWall U = some U' →
       psiEvDefWall U' + eAnyCodeDefWall (qZCodeDefWall U') + 1 ≤
         psiEvDefWall U + eAnyCodeDefWall (qZCodeDefWall U))
    ) ∧ (
     (∀ (isER : Bool) (M Z : List ℕ),
       ∀ (n : ℕ) (isER' : Bool) (M' Z' : List ℕ),
         iterStepDefWall n (isER, M, Z) = some (isER', M', Z') →
         cellSpanDefWall M' Z' ≤ cellSpanDefWall M Z ∨
         ∃ (m : ℕ) (Z₀ Z_m : List ℕ),
           spanZDefWall Z₀ ≤ cellSpanDefWall M Z ∧
           BounceChainDefWall m Z₀ Z_m ∧
           cellSpanDefWall M' Z' ≤ spanZDefWall Z_m + 1) ∧
     (∀ (m : ℕ) (Z₀ Z_m : List ℕ),
       BounceChainDefWall m Z₀ Z_m →
       (m ≤ 3 * spanZDefWall Z₀ + 6 ∧
         ¬ (bBlkDefWall <+: Z_m) ∧ spanZDefWall Z_m ≤ 4 * spanZDefWall Z₀ + 3) ∨
       ∃ (m1 r : ℕ) (Z_ent : List ℕ),
         m = m1 + r ∧
         m1 ≤ 3 * spanZDefWall Z₀ + 7 ∧
         bBlkDefWall <+: Z_ent ∧
         spanZDefWall Z_ent ≤ 4 * spanZDefWall Z₀ + 4 ∧
         BounceChainDefWall r Z_ent Z_m) ∧
     (∀ (k : ℕ) (U Z₁ : List ℕ),
       1 ≤ k → ¬ (bBlkDefWall <+: U) →
       BounceStepDefWall (repBBlkDefWall k U) Z₁ →
       spanZDefWall Z₁ = 9 * k + spanZDefWall U + 1 ∧
       (∀ Z₂ : List ℕ, BounceStepDefWall Z₁ Z₂ →
         ∃ (U' : List ℕ) (dk : ℕ) (isDeep : Bool),
           TCoreStepDefWall U U' dk isDeep ∧ Z₂ = repBBlkDefWall (k + dk) U')) ∧
     (∀ (U U' : List ℕ) (dk : ℕ) (isDeep : Bool),
       TCoreStepDefWall U U' dk isDeep →
       spanZDefWall U' + 9 * dk ≤ spanZDefWall U + 1 ∧
       (isDeep = false → shallowStepInternalDefWall U = some U' ∧ dk = 0) ∧
       (isDeep = true → dk = 0 → ∃ V : List ℕ, U' = 1 :: 1 :: V ∧ shallowStepInternalDefWall U' = none) ∧
       (∀ (V U₂ : List ℕ) (dk₂ : ℕ) (isDeep₂ : Bool),
         U = 1 :: 1 :: V → isDeep = true → dk = 0 →
         TCoreStepDefWall U' U₂ dk₂ isDeep₂ → isDeep₂ = true ∧ 1 ≤ dk₂))
    ) :=
by
 have hs3 :
     (∀ cat < 3, ∀ q < 198, consQZCodeDefWall cat q < 198) ∧
     (∀ (U : List ℕ) (q : ℕ),
       qZCodeDefWall U < 198 ∧ eAnyCodeDefWall q ≤ 3 ∧ eD0CodeDefWall q ≤ 3) ∧
     (∀ U : List ℕ, isBPrefixCodeDefWall (qZCodeDefWall U) = true ↔ bBlkDefWall <+: U) ∧
     (∀ U : List ℕ, psiEvDefWall U ≤ spanZDefWall U) ∧
     (∀ U U' : List ℕ, shallowStepInternalDefWall U = some U' →
       psiEvDefWall U' + eAnyCodeDefWall (qZCodeDefWall U') + 1 ≤
         psiEvDefWall U + eAnyCodeDefWall (qZCodeDefWall U)) := by
  have hBasic : checkS3BasicDefWall = true := by decide +kernel
  have hBPref : checkS3BPrefixDefWall = true := by decide +kernel
  have hShal : checkS3ShallowDefWall = true := by decide +kernel
  have extract_allUpTo : ∀ {n : ℕ} {f : ℕ → Bool},
      allUpToDefWall n f = true → ∀ k < n, f k = true := by
    intro n
    induction n with
    | zero => intro _ _ k hk; omega
    | succ n ih =>
      intro f hf k hk
      simp only [allUpToDefWall, Bool.and_eq_true] at hf
      if hkn : k = n then
        subst hkn; exact hf.1
      else
        exact ih hf.2 k (by omega)
  simp only [checkS3BasicDefWall, Bool.and_eq_true] at hBasic
  rcases hBasic with ⟨hBasic1, hBasic2⟩
  have hConsLt : ∀ cat < 3, ∀ q < 198, consQZCodeDefWall cat q < 198 := by
    intro cat hcat q hq
    have h1 := extract_allUpTo (extract_allUpTo hBasic1 cat hcat) q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1
  have hConsNZ : ∀ cat, (cat = 1 ∨ cat = 2) → ∀ q < 198,
      9 ≤ consQZCodeDefWall cat q ∧ consQZCodeDefWall cat q < 30 := by
    intro cat hcat q hq
    have hlt : cat < 3 := by omega
    have hne0 : (cat == 0) = false := by
      rcases hcat with rfl | rfl <;> rfl
    have h1 := extract_allUpTo (extract_allUpTo hBasic1 cat hlt) q hq
    rw [hne0] at h1
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.2
  have zCat_lt3 : ∀ z : ℕ, zCatDefWall z < 3 := by
    intro z; unfold zCatDefWall; repeat' split
    all_goals omega
  have qZ_lt198 : ∀ U : List ℕ, qZCodeDefWall U < 198 := by
    intro U
    induction U with
    | nil => decide
    | cons z Zs ih =>
      exact hConsLt (zCatDefWall z) (zCat_lt3 z) (qZCodeDefWall Zs) ih
  have eAny_le3 : ∀ q : ℕ, eAnyCodeDefWall q ≤ 3 := by
    intro q
    if hq : q < 198 then
      have h2 := extract_allUpTo hBasic2 q hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact h2.1.1
    else
      unfold eAnyCodeDefWall
      rw [if_neg (by omega), if_neg (by omega), if_neg hq]
      omega
  have eD0_le3 : ∀ q : ℕ, eD0CodeDefWall q ≤ 3 := by
    intro q
    if hq : q < 198 then
      have h2 := extract_allUpTo hBasic2 q hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact h2.1.2
    else
      unfold eD0CodeDefWall
      rw [if_neg (by omega), if_neg (by omega), if_neg hq]
      omega
  have iterZero_9_eq_7 : ∀ q < 198, iterZeroQZDefWall 9 q = iterZeroQZDefWall 7 q := by
    intro q hq
    have h2 := extract_allUpTo hBasic2 q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    exact h2.2
  -- Part (2): B-prefix characterization
  simp only [checkS3BPrefixDefWall, Bool.and_eq_true, Bool.not_eq_true'] at hBPref
  rcases hBPref with ⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hbStep⟩
  have hbStepAt : ∀ (z : ℕ) (q : ℕ), q < 198 →
      let cat := zCatDefWall z
      let q' := consQZCodeDefWall cat q
      (isBPrefixCodeDefWall q' = ((cat == 1) && pB1DefWall q)) ∧
      (pB1DefWall q' = ((cat == 1) && pB2DefWall q)) ∧
      (pB2DefWall q' = ((cat == 1) && pB3DefWall q)) ∧
      (pB3DefWall q' = ((cat == 0) && pB4DefWall q)) ∧
      (pB4DefWall q' = ((cat == 0) && pB5DefWall q)) ∧
      (pB5DefWall q' = (cat == 0)) := by
    intro z q hq
    have hs := extract_allUpTo (extract_allUpTo hbStep (zCatDefWall z) (zCat_lt3 z)) q hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    exact ⟨hs.1.1.1.1.1, hs.1.1.1.1.2, hs.1.1.1.2, hs.1.1.2, hs.1.2, hs.2⟩
  have zCat_eq0 : ∀ z : ℕ, (zCatDefWall z == 0) = true ↔ z = 0 := by
    intro z; unfold zCatDefWall; split <;> rename_i h0
    · simp only [beq_iff_eq] at h0; simp [h0]
    · simp only [beq_iff_eq] at h0; split <;> simp [h0]
  have zCat_eq1 : ∀ z : ℕ, (zCatDefWall z == 1) = true ↔ z = 1 := by
    intro z; unfold zCatDefWall; split <;> rename_i h0
    · simp only [beq_iff_eq] at h0; subst h0; simp
    · simp only [beq_iff_eq] at h0; split <;> rename_i h1
      · simp only [beq_iff_eq] at h1; subst h1; simp
      · simp only [beq_iff_eq] at h1; simp [h1]
  have pB5_iff : ∀ L : List ℕ, pB5DefWall (qZCodeDefWall L) = true ↔ [0] <+: L := by
    intro L; cases L with
    | nil => simp [qZCodeDefWall, qZAndPsiDefWall, hb5]
    | cons z Zs =>
      have hs := (hbStepAt z (qZCodeDefWall Zs) (qZ_lt198 Zs)).2.2.2.2.2
      change pB5DefWall (consQZCodeDefWall (zCatDefWall z) (qZCodeDefWall Zs)) = true ↔ [0] <+: z :: Zs
      rw [hs, zCat_eq0]; simp [eq_comm]
  have pB4_iff : ∀ L : List ℕ, pB4DefWall (qZCodeDefWall L) = true ↔ [0, 0] <+: L := by
    intro L; cases L with
    | nil => simp [qZCodeDefWall, qZAndPsiDefWall, hb4]
    | cons z Zs =>
      have hs := (hbStepAt z (qZCodeDefWall Zs) (qZ_lt198 Zs)).2.2.2.2.1
      change pB4DefWall (consQZCodeDefWall (zCatDefWall z) (qZCodeDefWall Zs)) = true ↔ [0, 0] <+: z :: Zs
      rw [hs, Bool.and_eq_true, zCat_eq0, pB5_iff]; simp [eq_comm]
  have pB3_iff : ∀ L : List ℕ, pB3DefWall (qZCodeDefWall L) = true ↔ [0, 0, 0] <+: L := by
    intro L; cases L with
    | nil => simp [qZCodeDefWall, qZAndPsiDefWall, hb3]
    | cons z Zs =>
      have hs := (hbStepAt z (qZCodeDefWall Zs) (qZ_lt198 Zs)).2.2.2.1
      change pB3DefWall (consQZCodeDefWall (zCatDefWall z) (qZCodeDefWall Zs)) = true ↔ [0, 0, 0] <+: z :: Zs
      rw [hs, Bool.and_eq_true, zCat_eq0, pB4_iff]; simp [eq_comm]
  have pB2_iff : ∀ L : List ℕ, pB2DefWall (qZCodeDefWall L) = true ↔ [1, 0, 0, 0] <+: L := by
    intro L; cases L with
    | nil => simp [qZCodeDefWall, qZAndPsiDefWall, hb2]
    | cons z Zs =>
      have hs := (hbStepAt z (qZCodeDefWall Zs) (qZ_lt198 Zs)).2.2.1
      change pB2DefWall (consQZCodeDefWall (zCatDefWall z) (qZCodeDefWall Zs)) = true ↔ [1, 0, 0, 0] <+: z :: Zs
      rw [hs, Bool.and_eq_true, zCat_eq1, pB3_iff]; simp [eq_comm]
  have pB1_iff : ∀ L : List ℕ, pB1DefWall (qZCodeDefWall L) = true ↔ [1, 1, 0, 0, 0] <+: L := by
    intro L; cases L with
    | nil => simp [qZCodeDefWall, qZAndPsiDefWall, hb1]
    | cons z Zs =>
      have hs := (hbStepAt z (qZCodeDefWall Zs) (qZ_lt198 Zs)).2.1
      change pB1DefWall (consQZCodeDefWall (zCatDefWall z) (qZCodeDefWall Zs)) = true ↔ [1, 1, 0, 0, 0] <+: z :: Zs
      rw [hs, Bool.and_eq_true, zCat_eq1, pB2_iff]; simp [eq_comm]
  have isB_iff : ∀ L : List ℕ, isBPrefixCodeDefWall (qZCodeDefWall L) = true ↔ bBlkDefWall <+: L := by
    intro L; cases L with
    | nil => simp [qZCodeDefWall, qZAndPsiDefWall, hb0, bBlkDefWall]
    | cons z Zs =>
      have hs := (hbStepAt z (qZCodeDefWall Zs) (qZ_lt198 Zs)).1
      change isBPrefixCodeDefWall (consQZCodeDefWall (zCatDefWall z) (qZCodeDefWall Zs)) = true ↔
        [1, 1, 1, 0, 0, 0] <+: z :: Zs
      rw [hs, Bool.and_eq_true, zCat_eq1, pB1_iff]; simp [eq_comm]
  -- Part (3): psiEvDefWall U ≤ spanZDefWall U
  have psi_le_span_both : ∀ U : List ℕ,
      psiEvDefWall U ≤ spanZDefWall U ∧
      (qZCodeDefWall U ≥ 30 → ((qZCodeDefWall U - 30) / 21) % 2 = 1 →
        psiEvDefWall U + 1 ≤ spanZDefWall U) := by
    intro U
    induction U with
    | nil =>
      refine ⟨Nat.zero_le 0, ?_⟩
      simp only [qZCodeDefWall, qZAndPsiDefWall]
      omega
    | cons z Zs ih =>
      cases z with
      | zero =>
        have hpsi : psiEvDefWall (0 :: Zs) = psiEvDefWall Zs := rfl
        simp only [spanZDefWall, hpsi]
        exact ⟨by omega, fun _ _ => by omega⟩
      | succ d =>
        have hcat : zCatDefWall (d + 1) = 1 ∨ zCatDefWall (d + 1) = 2 := by
          cases d <;> simp [zCatDefWall]
        have hnz := hConsNZ (zCatDefWall (d + 1)) hcat (qZCodeDefWall Zs) (qZ_lt198 Zs)
        have hq_lt30 : qZCodeDefWall ((d + 1) :: Zs) < 30 := hnz.2
        refine ⟨?_, fun hge _ => by omega⟩
        change psiEvDefWall Zs + deltaPsiEvCodeDefWall (d + 1) (qZCodeDefWall Zs) ≤
          (d + 2) + spanZDefWall Zs
        unfold deltaPsiEvCodeDefWall
        have hne0 : ((d + 1) == 0) = false := rfl
        rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · omega
        · split
          · rename_i hge30
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hge30
            have h2 := ih.2 hge30.1 hge30.2
            omega
          · omega
  -- Part (4): Shallow step descent
  have iterZero_add : ∀ (a b q : ℕ),
      iterZeroQZDefWall (a + b) q = iterZeroQZDefWall a (iterZeroQZDefWall b q) := by
    intro a
    induction a with
    | zero => intro b q; simp only [Nat.zero_add, iterZeroQZDefWall]
    | succ a ih =>
      intro b q
      rw [Nat.succ_add, iterZeroQZDefWall, ih]
      rfl
  have iterZero_minSep : ∀ (m q : ℕ), q < 198 →
      iterZeroQZDefWall m q = iterZeroQZDefWall (minSepDefWall m) q := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro q hq
      if hm9 : m < 9 then
        unfold minSepDefWall
        if hm7 : m < 7 then
          rw [if_pos hm7]
        else
          rw [if_neg hm7]
          have hcases : m = 7 ∨ m = 8 := by omega
          rcases hcases with rfl | rfl <;> rfl
      else
        have hm_eq : m = (m - 9) + 9 := by omega
        have hm2_eq : m - 2 = (m - 9) + 7 := by omega
        have hmin_eq : minSepDefWall m = minSepDefWall (m - 2) := by
          unfold minSepDefWall
          rw [if_neg (by omega), if_neg (by omega)]
          omega
        conv_lhs => rw [hm_eq]
        rw [iterZero_add (m - 9) 9 q, iterZero_9_eq_7 q hq,
            ← iterZero_add (m - 9) 7 q, ← hm2_eq, ih (m - 2) (by omega) q hq, hmin_eq]
  have qZAndPsi_rep0 : ∀ (m : ℕ) (R : List ℕ),
      qZAndPsiDefWall (List.replicate m 0 ++ R) =
        (iterZeroQZDefWall m (qZCodeDefWall R), psiEvDefWall R) := by
    intro m
    induction m with
    | zero =>
      intro R
      simp only [List.replicate_zero, List.nil_append, iterZeroQZDefWall, qZCodeDefWall, psiEvDefWall]
    | succ m ih =>
      intro R
      simp only [List.replicate_succ, List.cons_append, qZAndPsiDefWall, ih]
      rfl
  have qZ_rep0_minSep : ∀ (m : ℕ) (R : List ℕ),
      qZCodeDefWall (List.replicate m 0 ++ R) = iterZeroQZDefWall (minSepDefWall m) (qZCodeDefWall R) := by
    intro m R
    unfold qZCodeDefWall
    rw [qZAndPsi_rep0, iterZero_minSep m (qZCodeDefWall R) (qZ_lt198 R)]
    rfl
  have psi_rep0 : ∀ (m : ℕ) (R : List ℕ),
      psiEvDefWall (List.replicate m 0 ++ R) = psiEvDefWall R := by
    intro m R
    unfold psiEvDefWall
    rw [qZAndPsi_rep0]
    rfl
  have minSep_lt9 : ∀ m : ℕ, minSepDefWall m < 9 := by
    intro m; unfold minSepDefWall; split <;> omega
  have minSep_mod2 : ∀ m : ℕ, (minSepDefWall m) % 2 = m % 2 := by
    intro m; unfold minSepDefWall; split <;> omega
  have minSep_5 : ∀ L : ℕ, minSepDefWall (L + 5) = minSepDefWall (minSepDefWall L + 5) := by
    intro L; unfold minSepDefWall; repeat' split
    all_goals omega
  have minSep_add5 : ∀ L K : ℕ,
      minSepDefWall (L + K + 5) = minSepDefWall (minSepDefWall L + minSepDefWall K + 5) := by
    intro L K; unfold minSepDefWall; repeat' split
    all_goals omega
  have minSep_add6 : ∀ L K1 : ℕ,
      minSepDefWall (L + K1 + 6) = minSepDefWall (minSepDefWall L + minSepDefWall K1 + 6) := by
    intro L K1; unfold minSepDefWall; repeat' split
    all_goals omega
  have lead_drop_decomp : ∀ X : List ℕ,
      X = List.replicate (leadZerosDefWall X) 0 ++ dropZerosDefWall X := by
    intro X
    induction X with
    | nil => rfl
    | cons x xs ih =>
      cases x with
      | zero =>
        simp only [leadZerosDefWall, dropZerosDefWall, List.replicate_succ, List.cons_append]
        exact congrArg (0 :: ·) ih
      | succ d => rfl
  have delta_shift : ∀ (m k q : ℕ), 1 ≤ m →
      deltaPsiEvCodeDefWall (m + k) q = deltaPsiEvCodeDefWall m q + k := by
    intro m k q hm
    unfold deltaPsiEvCodeDefWall
    have h1 : (m + k == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
    have h2 : (m == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
    rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> try omega
    split <;> omega
  have band_mp : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := by
    intro a b h; simp only [Bool.and_eq_true] at h; exact h
  refine ⟨hConsLt, fun U q => ⟨qZ_lt198 U, eAny_le3 q, eD0_le3 q⟩, isB_iff, fun U => (psi_le_span_both U).1, ?_⟩
  intro U U' hsh
  dsimp only [shallowStepInternalDefWall, shallowHalf1DefWall] at hsh
  have hU_eq := lead_drop_decomp U
  set L := leadZerosDefWall U
  set rest := dropZerosDefWall U
  have hL0_lt : minSepDefWall L < 9 := minSep_lt9 L
  have hL_mod : (minSepDefWall L) % 2 = L % 2 := minSep_mod2 L
  if hLeven : L % 2 = 0 then
    have hLevenB : (L % 2 == 0) = true := by simp [hLeven]
    rw [hLevenB] at hsh; simp only [↓reduceIte] at hsh
    cases hrest : rest with
    | nil => rw [hrest] at hsh; cases hsh
    | cons r0 R1 =>
      rw [hrest] at hsh
      cases r0 with
      | zero => cases hsh
      | succ r0' =>
        cases r0' with
        | succ _ => cases hsh
        | zero =>
          simp only [Nat.zero_add] at hsh
          have hR1_eq := lead_drop_decomp R1
          set K := leadZerosDefWall R1
          set rest2 := dropZerosDefWall R1
          have hK0_lt : minSepDefWall K < 9 := minSep_lt9 K
          have hK_mod : (minSepDefWall K) % 2 = K % 2 := minSep_mod2 K
          if hLKodd : (L + K) % 2 = 1 then
            have hLKoddB : ((L + K) % 2 == 1) = true := by simp [hLKodd]
            rw [hLKoddB] at hsh; simp only [↓reduceIte] at hsh
            cases hrest2 : rest2 with
            | nil => rw [hrest2] at hsh; cases hsh
            | cons a Zs2 =>
              rw [hrest2] at hsh
              cases a with
              | zero => cases hsh
              | succ a' =>
                cases a' with
                | succ _ => cases hsh
                | zero =>
                  simp only [Option.some.injEq] at hsh; subst hsh
                  rw [hrest, hR1_eq, hrest2] at hU_eq
                  have hq := extract_allUpTo hShal (qZCodeDefWall Zs2) (qZ_lt198 Zs2)
                  have hq1 := (band_mp (band_mp (band_mp (band_mp hq).1).1).1).1
                  have hok1 := extract_allUpTo (extract_allUpTo hq1 (minSepDefWall K) hK0_lt)
                    (minSepDefWall L) hL0_lt
                  have hcond : (minSepDefWall L % 2 == 0 && (minSepDefWall L + minSepDefWall K) % 2 == 1) = true := by
                    simp only [Bool.and_eq_true, beq_iff_eq]; omega
                  rw [hcond] at hok1; simp only [↓reduceIte, decide_eq_true_eq] at hok1
                  rw [hU_eq, psi_rep0, psi_rep0, qZ_rep0_minSep, qZ_rep0_minSep, minSep_add5]
                  have hq1 : qZCodeDefWall (1 :: (List.replicate K 0 ++ (1 :: Zs2))) =
                      consQZCodeDefWall 1 (iterZeroQZDefWall (minSepDefWall K) (consQZCodeDefWall 1 (qZCodeDefWall Zs2))) := by
                    change consQZCodeDefWall 1 (qZCodeDefWall (List.replicate K 0 ++ (1 :: Zs2))) = _
                    rw [qZ_rep0_minSep]; rfl
                  have hp1 : psiEvDefWall (1 :: (List.replicate K 0 ++ (1 :: Zs2))) =
                      psiEvDefWall Zs2 + deltaPsiEvCodeDefWall 1 (qZCodeDefWall Zs2) +
                        deltaPsiEvCodeDefWall 1 (iterZeroQZDefWall (minSepDefWall K) (consQZCodeDefWall 1 (qZCodeDefWall Zs2))) := by
                    change psiEvDefWall (List.replicate K 0 ++ (1 :: Zs2)) +
                        deltaPsiEvCodeDefWall 1 (qZCodeDefWall (List.replicate K 0 ++ (1 :: Zs2))) = _
                    rw [psi_rep0, qZ_rep0_minSep]
                    rfl
                  rw [hq1, hp1]
                  omega
          else
            have hLKevenB : ((L + K) % 2 == 1) = false := by simp [hLKodd]
            rw [hLKevenB] at hsh; simp only [Bool.false_eq_true, ↓reduceIte] at hsh
            cases hrest2 : rest2 with
            | nil => rw [hrest2] at hsh; cases hsh
            | cons a Zs2 =>
              rw [hrest2] at hsh
              cases a with
              | zero => cases hsh
              | succ a' =>
                cases a' with
                | zero => cases hsh
                | succ z2 =>
                  simp only [Option.some.injEq] at hsh; subst hsh
                  rw [hrest, hR1_eq, hrest2] at hU_eq
                  have hq := extract_allUpTo hShal (qZCodeDefWall Zs2) (qZ_lt198 Zs2)
                  have hq2 := (band_mp (band_mp (band_mp (band_mp hq).1).1).1).2
                  let z2c := if z2 < 2 then z2 else 2
                  have hz2c_lt : z2c < 3 := by dsimp [z2c]; split <;> omega
                  have hok2 := extract_allUpTo
                    (extract_allUpTo (extract_allUpTo hq2 z2c hz2c_lt) (minSepDefWall K) hK0_lt)
                    (minSepDefWall L) hL0_lt
                  have hcond : (minSepDefWall L % 2 == 0 && (minSepDefWall L + minSepDefWall K) % 2 == 0) = true := by
                    simp only [Bool.and_eq_true, beq_iff_eq]; omega
                  rw [hcond] at hok2; simp only [↓reduceIte, decide_eq_true_eq] at hok2
                  have hzCat_eq : zCatDefWall z2 = zCatDefWall z2c := by
                    dsimp [z2c]; split
                    · rfl
                    · have hz0 : (z2 == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
                      have hz1 : (z2 == 1) = false := by simp only [beq_eq_false_iff_ne]; omega
                      unfold zCatDefWall; rw [hz0, hz1]; rfl
                  have hdel_diff : deltaPsiEvCodeDefWall (z2 + 2) (qZCodeDefWall Zs2) +
                      deltaPsiEvCodeDefWall z2c (qZCodeDefWall Zs2) =
                      deltaPsiEvCodeDefWall z2 (qZCodeDefWall Zs2) +
                      deltaPsiEvCodeDefWall (z2c + 2) (qZCodeDefWall Zs2) := by
                    dsimp [z2c]; split
                    · omega
                    · have h1 := delta_shift 2 (z2 - 2) (qZCodeDefWall Zs2) (by decide)
                      have h2 := delta_shift 4 (z2 - 2) (qZCodeDefWall Zs2) (by decide)
                      have e1 : 2 + (z2 - 2) = z2 := by omega
                      have e2 : 4 + (z2 - 2) = z2 + 2 := by omega
                      have h22 : (2 : ℕ) + 2 = 4 := rfl
                      rw [e1] at h1; rw [e2] at h2; rw [h22]
                      omega
                  rw [hU_eq, psi_rep0, psi_rep0, qZ_rep0_minSep, qZ_rep0_minSep, minSep_add5]
                  have hqOut : qZCodeDefWall (z2 :: Zs2) =
                      consQZCodeDefWall (zCatDefWall z2c) (qZCodeDefWall Zs2) := by
                    change consQZCodeDefWall (zCatDefWall z2) (qZCodeDefWall Zs2) = _
                    rw [hzCat_eq]
                  have hqIn0 : qZCodeDefWall (1 :: (List.replicate K 0 ++ ((z2 + 2) :: Zs2))) =
                      consQZCodeDefWall 1 (iterZeroQZDefWall (minSepDefWall K)
                        (consQZCodeDefWall 2 (qZCodeDefWall Zs2))) := by
                    change consQZCodeDefWall 1 (qZCodeDefWall (List.replicate K 0 ++ ((z2 + 2) :: Zs2))) = _
                    rw [qZ_rep0_minSep]; rfl
                  have hpOut : psiEvDefWall (z2 :: Zs2) =
                      psiEvDefWall Zs2 + deltaPsiEvCodeDefWall z2 (qZCodeDefWall Zs2) := rfl
                  have hpIn : psiEvDefWall (1 :: (List.replicate K 0 ++ ((z2 + 2) :: Zs2))) =
                      psiEvDefWall Zs2 + deltaPsiEvCodeDefWall (z2 + 2) (qZCodeDefWall Zs2) +
                      deltaPsiEvCodeDefWall 1 (iterZeroQZDefWall (minSepDefWall K)
                        (consQZCodeDefWall 2 (qZCodeDefWall Zs2))) := by
                    change psiEvDefWall (List.replicate K 0 ++ ((z2 + 2) :: Zs2)) +
                      deltaPsiEvCodeDefWall 1 (qZCodeDefWall (List.replicate K 0 ++ ((z2 + 2) :: Zs2))) = _
                    rw [psi_rep0, qZ_rep0_minSep]; rfl
                  rw [hqOut, hqIn0, hpOut, hpIn]
                  omega
  else
    have hLoddB : (L % 2 == 0) = false := by simp [hLeven]
    rw [hLoddB] at hsh; simp only [Bool.false_eq_true, ↓reduceIte] at hsh
    cases hrest : rest with
    | nil => rw [hrest] at hsh; cases hsh
    | cons r0 Zs1 =>
      rw [hrest] at hsh
      cases r0 with
      | zero => cases hsh
      | succ r0' =>
        cases r0' with
        | zero => cases hsh
        | succ z1 =>
          cases z1 with
          | zero =>
            simp only [leadZerosDefWall, dropZerosDefWall] at hsh
            have hZs1_eq := lead_drop_decomp Zs1
            set K1 := leadZerosDefWall Zs1
            set rest2 := dropZerosDefWall Zs1
            have hK1_lt : minSepDefWall K1 < 9 := minSep_lt9 K1
            have hK1_mod : (minSepDefWall K1) % 2 = K1 % 2 := minSep_mod2 K1
            if hLKodd : (L + (K1 + 1)) % 2 = 1 then
              have hLKoddB : ((L + (K1 + 1)) % 2 == 1) = true := by simp [hLKodd]
              rw [hLKoddB] at hsh; simp only [↓reduceIte] at hsh
              cases hrest2 : rest2 with
              | nil => rw [hrest2] at hsh; cases hsh
              | cons a Zs2 =>
                rw [hrest2] at hsh
                cases a with
                | zero => cases hsh
                | succ a' =>
                  cases a' with
                  | succ _ => cases hsh
                  | zero =>
                    simp only [Option.some.injEq] at hsh; subst hsh
                    rw [hrest, hZs1_eq, hrest2] at hU_eq
                    have hq := extract_allUpTo hShal (qZCodeDefWall Zs2) (qZ_lt198 Zs2)
                    have hq4 := (band_mp (band_mp hq).1).2
                    have hok4 := extract_allUpTo (extract_allUpTo hq4 (minSepDefWall K1) hK1_lt)
                      (minSepDefWall L) hL0_lt
                    have hcond : (minSepDefWall L % 2 == 1 && (minSepDefWall L + minSepDefWall K1 + 1) % 2 == 1) = true := by
                      simp only [Bool.and_eq_true, beq_iff_eq]; omega
                    rw [hcond] at hok4; simp only [↓reduceIte, decide_eq_true_eq] at hok4
                    have heq6 : L + (K1 + 1) + 5 = L + K1 + 6 := by omega
                    rw [heq6, hU_eq, psi_rep0, psi_rep0, qZ_rep0_minSep, qZ_rep0_minSep, minSep_add6]
                    have hqIn0 : qZCodeDefWall (2 :: (List.replicate K1 0 ++ (1 :: Zs2))) =
                        consQZCodeDefWall 2 (iterZeroQZDefWall (minSepDefWall K1)
                          (consQZCodeDefWall 1 (qZCodeDefWall Zs2))) := by
                      change consQZCodeDefWall 2 (qZCodeDefWall (List.replicate K1 0 ++ (1 :: Zs2))) = _
                      rw [qZ_rep0_minSep]; rfl
                    have hpIn : psiEvDefWall (2 :: (List.replicate K1 0 ++ (1 :: Zs2))) =
                        psiEvDefWall Zs2 + deltaPsiEvCodeDefWall 1 (qZCodeDefWall Zs2) +
                        deltaPsiEvCodeDefWall 2 (iterZeroQZDefWall (minSepDefWall K1)
                          (consQZCodeDefWall 1 (qZCodeDefWall Zs2))) := by
                      change psiEvDefWall (List.replicate K1 0 ++ (1 :: Zs2)) +
                        deltaPsiEvCodeDefWall 2 (qZCodeDefWall (List.replicate K1 0 ++ (1 :: Zs2))) = _
                      rw [psi_rep0, qZ_rep0_minSep]; rfl
                    rw [hqIn0, hpIn]
                    omega
            else
              have hLKevenB : ((L + (K1 + 1)) % 2 == 1) = false := by simp [hLKodd]
              rw [hLKevenB] at hsh; simp only [Bool.false_eq_true, ↓reduceIte] at hsh
              cases hrest2 : rest2 with
              | nil => rw [hrest2] at hsh; cases hsh
              | cons a Zs2 =>
                rw [hrest2] at hsh
                cases a with
                | zero => cases hsh
                | succ a' =>
                  cases a' with
                  | zero => cases hsh
                  | succ z2 =>
                    simp only [Option.some.injEq] at hsh; subst hsh
                    rw [hrest, hZs1_eq, hrest2] at hU_eq
                    have hq := extract_allUpTo hShal (qZCodeDefWall Zs2) (qZ_lt198 Zs2)
                    have hq5 := (band_mp hq).2
                    let z2c := if z2 < 2 then z2 else 2
                    have hz2c_lt : z2c < 3 := by dsimp [z2c]; split <;> omega
                    have hok5 := extract_allUpTo
                      (extract_allUpTo (extract_allUpTo hq5 z2c hz2c_lt) (minSepDefWall K1) hK1_lt)
                      (minSepDefWall L) hL0_lt
                    have hcond : (minSepDefWall L % 2 == 1 && (minSepDefWall L + minSepDefWall K1 + 1) % 2 == 0) = true := by
                      simp only [Bool.and_eq_true, beq_iff_eq]; omega
                    rw [hcond] at hok5; simp only [↓reduceIte, decide_eq_true_eq] at hok5
                    have hzCat_eq : zCatDefWall z2 = zCatDefWall z2c := by
                      dsimp [z2c]; split
                      · rfl
                      · have hz0 : (z2 == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
                        have hz1 : (z2 == 1) = false := by simp only [beq_eq_false_iff_ne]; omega
                        unfold zCatDefWall; rw [hz0, hz1]; rfl
                    have hdel_diff : deltaPsiEvCodeDefWall (z2 + 2) (qZCodeDefWall Zs2) +
                        deltaPsiEvCodeDefWall z2c (qZCodeDefWall Zs2) =
                        deltaPsiEvCodeDefWall z2 (qZCodeDefWall Zs2) +
                        deltaPsiEvCodeDefWall (z2c + 2) (qZCodeDefWall Zs2) := by
                      dsimp [z2c]; split
                      · omega
                      · have h1 := delta_shift 2 (z2 - 2) (qZCodeDefWall Zs2) (by decide)
                        have h2 := delta_shift 4 (z2 - 2) (qZCodeDefWall Zs2) (by decide)
                        have e1 : 2 + (z2 - 2) = z2 := by omega
                        have e2 : 4 + (z2 - 2) = z2 + 2 := by omega
                        have h22 : (2 : ℕ) + 2 = 4 := rfl
                        rw [e1] at h1; rw [e2] at h2; rw [h22]
                        omega
                    have heq6 : L + (K1 + 1) + 5 = L + K1 + 6 := by omega
                    rw [heq6, hU_eq, psi_rep0, psi_rep0, qZ_rep0_minSep, qZ_rep0_minSep, minSep_add6]
                    have hqOut : qZCodeDefWall (z2 :: Zs2) =
                        consQZCodeDefWall (zCatDefWall z2c) (qZCodeDefWall Zs2) := by
                      change consQZCodeDefWall (zCatDefWall z2) (qZCodeDefWall Zs2) = _
                      rw [hzCat_eq]
                    have hqIn0 : qZCodeDefWall (2 :: (List.replicate K1 0 ++ ((z2 + 2) :: Zs2))) =
                        consQZCodeDefWall 2 (iterZeroQZDefWall (minSepDefWall K1)
                          (consQZCodeDefWall 2 (qZCodeDefWall Zs2))) := by
                      change consQZCodeDefWall 2 (qZCodeDefWall (List.replicate K1 0 ++ ((z2 + 2) :: Zs2))) = _
                      rw [qZ_rep0_minSep]; rfl
                    have hpOut : psiEvDefWall (z2 :: Zs2) =
                        psiEvDefWall Zs2 + deltaPsiEvCodeDefWall z2 (qZCodeDefWall Zs2) := rfl
                    have hpIn : psiEvDefWall (2 :: (List.replicate K1 0 ++ ((z2 + 2) :: Zs2))) =
                        psiEvDefWall Zs2 + deltaPsiEvCodeDefWall (z2 + 2) (qZCodeDefWall Zs2) +
                        deltaPsiEvCodeDefWall 2 (iterZeroQZDefWall (minSepDefWall K1)
                          (consQZCodeDefWall 2 (qZCodeDefWall Zs2))) := by
                      change psiEvDefWall (List.replicate K1 0 ++ ((z2 + 2) :: Zs2)) +
                        deltaPsiEvCodeDefWall 2 (qZCodeDefWall (List.replicate K1 0 ++ ((z2 + 2) :: Zs2))) = _
                      rw [psi_rep0, qZ_rep0_minSep]; rfl
                    rw [hqOut, hqIn0, hpOut, hpIn]
                    omega
          | succ d1 =>
            simp only [leadZerosDefWall, dropZerosDefWall, Nat.add_zero] at hsh
            have hLodd1 : (L % 2 == 1) = true := by simp only [beq_iff_eq]; omega
            rw [hLodd1] at hsh; simp only [↓reduceIte] at hsh
            cases d1 with
            | succ _ => cases hsh
            | zero =>
              simp only [Option.some.injEq] at hsh; subst hsh
              rw [hrest] at hU_eq
              have hq := extract_allUpTo hShal (qZCodeDefWall Zs1) (qZ_lt198 Zs1)
              have hq3 := (band_mp (band_mp (band_mp hq).1).1).2
              have hok3 := extract_allUpTo hq3 (minSepDefWall L) hL0_lt
              have hcond : (minSepDefWall L % 2 == 1) = true := by simp only [beq_iff_eq]; omega
              rw [hcond] at hok3; simp only [↓reduceIte, decide_eq_true_eq] at hok3
              rw [hU_eq, psi_rep0, psi_rep0, qZ_rep0_minSep, qZ_rep0_minSep, minSep_5]
              have hqIn0 : qZCodeDefWall (3 :: Zs1) = consQZCodeDefWall 2 (qZCodeDefWall Zs1) := rfl
              have hpIn : psiEvDefWall (3 :: Zs1) =
                  psiEvDefWall Zs1 + deltaPsiEvCodeDefWall 3 (qZCodeDefWall Zs1) := rfl
              rw [hqIn0, hpIn]
              omega
 rcases hs3 with ⟨hcons_lt, hs3_bounds, hisB_iff, s3_psi_le_span, s3_shal_desc⟩
 have hqZ_lt198 : ∀ Z : List ℕ, qZCodeDefWall Z < 198 := fun Z => (hs3_bounds Z 0).1
 have s3_eAny_le3 : ∀ q : ℕ, eAnyCodeDefWall q ≤ 3 := fun q => (hs3_bounds [] q).2.1
 have hisB_imp : ∀ W : List ℕ, isBPrefixCodeDefWall (qZCodeDefWall W) = true → bBlkDefWall <+: W :=
   fun W h => (hisB_iff W).mp h
 have hs12 :
     (∀ (isER : Bool) (M Z : List ℕ),
       ∀ (n : ℕ) (isER' : Bool) (M' Z' : List ℕ),
         iterStepDefWall n (isER, M, Z) = some (isER', M', Z') →
         cellSpanDefWall M' Z' ≤ cellSpanDefWall M Z ∨
         ∃ (m : ℕ) (Z₀ Z_m : List ℕ),
           spanZDefWall Z₀ ≤ cellSpanDefWall M Z ∧
           BounceChainDefWall m Z₀ Z_m ∧
           cellSpanDefWall M' Z' ≤ spanZDefWall Z_m + 1) ∧
     (∀ (m : ℕ) (Z₀ Z_m : List ℕ),
       BounceChainDefWall m Z₀ Z_m →
       (m ≤ 3 * spanZDefWall Z₀ + 6 ∧
         ¬ (bBlkDefWall <+: Z_m) ∧ spanZDefWall Z_m ≤ 4 * spanZDefWall Z₀ + 3) ∨
       ∃ (m1 r : ℕ) (Z_ent : List ℕ),
         m = m1 + r ∧
         m1 ≤ 3 * spanZDefWall Z₀ + 7 ∧
         bBlkDefWall <+: Z_ent ∧
         spanZDefWall Z_ent ≤ 4 * spanZDefWall Z₀ + 4 ∧
         BounceChainDefWall r Z_ent Z_m) ∧
     (∀ (k : ℕ) (U Z₁ : List ℕ),
       1 ≤ k → ¬ (bBlkDefWall <+: U) →
       BounceStepDefWall (repBBlkDefWall k U) Z₁ →
       spanZDefWall Z₁ = 9 * k + spanZDefWall U + 1 ∧
       (∀ Z₂ : List ℕ, BounceStepDefWall Z₁ Z₂ →
         ∃ (U' : List ℕ) (dk : ℕ) (isDeep : Bool),
           TCoreStepDefWall U U' dk isDeep ∧ Z₂ = repBBlkDefWall (k + dk) U')) ∧
     (∀ (U U' : List ℕ) (dk : ℕ) (isDeep : Bool),
       TCoreStepDefWall U U' dk isDeep →
       spanZDefWall U' + 9 * dk ≤ spanZDefWall U + 1 ∧
       (isDeep = false → shallowStepInternalDefWall U = some U' ∧ dk = 0) ∧
       (isDeep = true → dk = 0 → ∃ V : List ℕ, U' = 1 :: 1 :: V ∧ shallowStepInternalDefWall U' = none) ∧
       (∀ (V U₂ : List ℕ) (dk₂ : ℕ) (isDeep₂ : Bool),
         U = 1 :: 1 :: V → isDeep = true → dk = 0 →
         TCoreStepDefWall U' U₂ dk₂ isDeep₂ → isDeep₂ = true ∧ 1 ≤ dk₂)) := by
  -- Foundational iteration helpers
  have iter_add : ∀ (m n : ℕ) (s s' : Bool × List ℕ × List ℕ),
      iterStepDefWall m s = some s' → iterStepDefWall (m + n) s = iterStepDefWall n s' := by
    intro m
    induction m with
    | zero =>
      intro n s s' h0
      simp only [iterStepDefWall, Option.some.injEq] at h0
      subst h0; simp only [Nat.zero_add]
    | succ m ih =>
      intro n s s' hm
      simp only [iterStepDefWall] at hm
      cases hs : stepDefaultDefWall s with
      | none => rw [hs] at hm; cases hm
      | some s1 =>
        rw [hs] at hm
        rw [Nat.succ_add]
        simp only [iterStepDefWall, hs]
        exact ih n s1 s' hm
  have iter_none_mono : ∀ (m n : ℕ) (s : Bool × List ℕ × List ℕ),
      iterStepDefWall m s = none → iterStepDefWall (m + n) s = none := by
    intro m
    induction m with
    | zero => intro _ _ h0; cases h0
    | succ m ih =>
      intro n s hm
      rw [Nat.succ_add]
      simp only [iterStepDefWall] at hm ⊢
      cases hs : stepDefaultDefWall s with
      | none => rfl
      | some s1 => rw [hs] at hm; exact ih n s1 hm
  have iter_split : ∀ {j n : ℕ} {s s_end : Bool × List ℕ × List ℕ},
      j ≤ n → iterStepDefWall n s = some s_end →
      ∃ s_j, iterStepDefWall j s = some s_j ∧ iterStepDefWall (n - j) s_j = some s_end := by
    intro j n s s_end hj hn
    have hsum : j + (n - j) = n := by omega
    cases hsj : iterStepDefWall j s with
    | none =>
      have hbad := iter_none_mono j (n - j) s hsj
      rw [hsum, hn] at hbad; cases hbad
    | some sj =>
      refine ⟨sj, rfl, ?_⟩
      have hadd := iter_add j (n - j) s sj hsj
      rw [hsum, hn] at hadd
      exact hadd.symm
  have dec_least : ∀ (P : ℕ → Prop) [DecidablePred P] (n : ℕ),
      (∃ k ≤ n, P k ∧ ∀ j < k, ¬ P j) ∨ (∀ k ≤ n, ¬ P k) := by
    intro P _ n
    induction n with
    | zero =>
      by_cases h0 : P 0
      · exact Or.inl ⟨0, Nat.le_refl 0, h0, fun _ hj => by omega⟩
      · refine Or.inr (fun k hk => ?_)
        have : k = 0 := by omega
        subst this; exact h0
    | succ n ih =>
      rcases ih with ⟨k, hk, hPk, hmin⟩ | hall
      · exact Or.inl ⟨k, by omega, hPk, hmin⟩
      · by_cases hn1 : P (n + 1)
        · exact Or.inl ⟨n + 1, Nat.le_refl _, hn1, fun j hj => hall j (by omega)⟩
        · refine Or.inr (fun k hk => ?_)
          by_cases hkn : k ≤ n
          · exact hall k hkn
          · have : k = n + 1 := by omega
            subst this; exact hn1
  have spanZ_push0_le : ∀ Zs : List ℕ, spanZDefWall (push0ZWall Zs) ≤ spanZDefWall Zs + 1 := by
    intro Zs
    cases Zs with
    | nil => simp [push0ZWall, spanZDefWall]
    | cons z Zs' => simp [push0ZWall, spanZDefWall]; omega
  have step_span_non_w0 : ∀ {b b' : Bool} {M M' Z Z' : List ℕ},
      stepDefaultDefWall (b, M, Z) = some (b', M', Z') →
      ¬(b = true ∧ M = []) →
      cellSpanDefWall M' Z' ≤ cellSpanDefWall M Z ∧
      (b = true ∧ M = [1] → b' = true ∧ M' = [] ∧ Z' = 1 :: Z ∧
        cellSpanDefWall M' Z' + 1 = cellSpanDefWall M Z) := by
    intro b b' M M' Z Z' hs hnw0
    cases b with
    | true =>
      cases M with
      | nil => exact absurd ⟨rfl, rfl⟩ hnw0
      | cons m1 Ms =>
        cases m1 with
        | zero =>
          simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, rfl, rfl⟩
          refine ⟨?_, fun ⟨_, hbad⟩ => by cases hbad⟩
          simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
        | succ m1' =>
          cases m1' with
          | zero =>
            cases Ms with
            | nil =>
              simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl, rfl⟩
              refine ⟨?_, fun _ => ⟨rfl, rfl, rfl, ?_⟩⟩
              · simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
              · simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
            | cons m2 Ms' =>
              simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl, rfl⟩
              refine ⟨?_, fun ⟨_, hbad⟩ => by cases hbad⟩
              simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
          | succ m =>
            simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, rfl, rfl⟩
            refine ⟨?_, fun ⟨_, hbad⟩ => by cases hbad⟩
            simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
    | false =>
      refine ⟨?_, fun ⟨hb, _⟩ => by cases hb⟩
      cases Z with
      | nil => cases hs
      | cons z0 Zs =>
        cases z0 with
        | zero =>
          cases Zs with
          | nil => cases hs
          | cons z1 Zs' =>
            cases z1 with
            | zero =>
              simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl, rfl⟩
              simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
            | succ z1' =>
              cases z1' with
              | zero =>
                simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
              | succ z1'' =>
                simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
        | succ z0' =>
          cases z0' with
          | zero =>
            cases Zs with
            | nil => cases hs
            | cons z1 Zs' =>
              cases z1 with
              | zero =>
                cases Zs' with
                | nil => cases hs
                | cons z2 Zs'' =>
                  cases z2 with
                  | zero =>
                    simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
                    rcases hs with ⟨rfl, rfl, rfl⟩
                    have hp := spanZ_push0_le Zs''
                    simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
                  | succ _ => cases hs
              | succ z1' =>
                cases z1' with
                | zero =>
                  simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
                  rcases hs with ⟨rfl, rfl, rfl⟩
                  simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
                | succ z1'' =>
                  cases z1'' with
                  | zero =>
                    simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
                    rcases hs with ⟨rfl, rfl, rfl⟩
                    simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
                  | succ z1''' =>
                    simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
                    rcases hs with ⟨rfl, rfl, rfl⟩
                    simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
          | succ z0'' =>
            simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, rfl, rfl⟩
            simp only [cellSpanDefWall, spanZDefWall]; omega
  have iter_span_non_w0 : ∀ (k : ℕ) (b b' : Bool) (M M' Z Z' : List ℕ),
      iterStepDefWall k (b, M, Z) = some (b', M', Z') →
      (∀ j < k, ∀ bj Mj Zj, iterStepDefWall j (b, M, Z) = some (bj, Mj, Zj) → ¬(bj = true ∧ Mj = [])) →
      cellSpanDefWall M' Z' ≤ cellSpanDefWall M Z := by
    intro k
    induction k with
    | zero =>
      intro b b' M M' Z Z' h0 _
      simp only [iterStepDefWall, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨rfl, rfl, rfl⟩; exact Nat.le_refl _
    | succ k ih =>
      intro b b' M M' Z Z' hk hno
      have h0 := hno 0 (by omega) b M Z rfl
      simp only [iterStepDefWall] at hk
      cases hs : stepDefaultDefWall (b, M, Z) with
      | none => rw [hs] at hk; cases hk
      | some s1 =>
        rcases s1 with ⟨b1, M1, Z1⟩
        rw [hs] at hk
        have h1 := (step_span_non_w0 hs h0).1
        have h2 := ih b1 b' M1 M' Z1 Z' hk (fun j hj bj Mj Zj hmj => by
          apply hno (j + 1) (by omega) bj Mj Zj
          simp only [iterStepDefWall, hs]; exact hmj)
        omega
  -- Part [s1](1): Trajectory to BounceChain
  let isW0State : Bool × List ℕ × List ℕ → Bool := fun s => s.1 && s.2.1.isEmpty
  have isW0_iff : ∀ b M Z, isW0State (b, M, Z) = true ↔ (b = true ∧ M = []) := by
    intro b M Z
    simp only [isW0State, Bool.and_eq_true, List.isEmpty_iff]
  have bounce_decomp_from_w0 : ∀ (rem : ℕ) (Z₀ : List ℕ) (isER' : Bool) (M' Z' : List ℕ),
      iterStepDefWall rem (true, [], Z₀) = some (isER', M', Z') →
      ∃ (m : ℕ) (Z_m : List ℕ), BounceChainDefWall m Z₀ Z_m ∧
        cellSpanDefWall M' Z' ≤ spanZDefWall Z_m + 1 := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | h rem ih =>
      intro Z₀ isER' M' Z' hrem
      cases rem with
      | zero =>
        simp only [iterStepDefWall, Option.some.injEq, Prod.mk.injEq] at hrem
        rcases hrem with ⟨rfl, rfl, rfl⟩
        exact ⟨0, Z₀, rfl, by simp [cellSpanDefWall, spanMDefWall]⟩
      | succ r' =>
        let P : ℕ → Prop := fun i =>
          match iterStepDefWall (i + 1) (true, [], Z₀) with
          | some s => isW0State s = true
          | none => False
        have hdecP : DecidablePred P := fun i => by
          dsimp only [P]
          cases iterStepDefWall (i + 1) (true, [], Z₀) <;> infer_instance
        rcases @dec_least P hdecP r' with ⟨i, hi, hPi, hmin⟩ | hnone_w0
        · dsimp only [P] at hPi
          rcases iter_split (j := i + 1) (by omega) hrem with ⟨s1, hs1, hrest⟩
          rcases s1 with ⟨b1, M1, Z₁⟩
          rw [hs1] at hPi; dsimp only at hPi; rw [isW0_iff] at hPi
          rcases hPi with ⟨rfl, rfl⟩
          have hbstep : BounceStepDefWall Z₀ Z₁ := by
            refine ⟨i + 1, by omega, hs1, fun j hj0 hji bj Mj Zj hmj => ?_⟩
            have hnm := hmin (j - 1) (by omega)
            dsimp only [P] at hnm
            have hj_eq : j - 1 + 1 = j := by omega
            rw [hj_eq, hmj] at hnm; dsimp only at hnm; rw [isW0_iff] at hnm
            exact hnm
          rcases ih (r' + 1 - (i + 1)) (by omega) Z₁ isER' M' Z' hrest with ⟨m', Z_m, hch, hsp⟩
          exact ⟨m' + 1, Z_m, ⟨Z₁, hbstep, hch⟩, hsp⟩
        · simp only [iterStepDefWall, stepDefaultDefWall] at hrem
          have hno : ∀ j < r', ∀ bj Mj Zj,
              iterStepDefWall j (false, [], 0 :: Z₀) = some (bj, Mj, Zj) → ¬(bj = true ∧ Mj = []) := by
            intro j hj bj Mj Zj hmj
            have hn := hnone_w0 j (by omega)
            dsimp only [P] at hn
            simp only [iterStepDefWall, stepDefaultDefWall, hmj, isW0_iff] at hn
            exact hn
          have hle := iter_span_non_w0 r' false isER' [] M' (0 :: Z₀) Z' hrem hno
          refine ⟨0, Z₀, rfl, ?_⟩
          simp only [cellSpanDefWall, spanMDefWall, spanZDefWall] at hle ⊢
          omega
  have s1_part1 : ∀ (isER : Bool) (M Z : List ℕ) (n : ℕ) (isER' : Bool) (M' Z' : List ℕ),
      iterStepDefWall n (isER, M, Z) = some (isER', M', Z') →
      cellSpanDefWall M' Z' ≤ cellSpanDefWall M Z ∨
      ∃ (m : ℕ) (Z₀ Z_m : List ℕ),
        spanZDefWall Z₀ ≤ cellSpanDefWall M Z ∧
        BounceChainDefWall m Z₀ Z_m ∧
        cellSpanDefWall M' Z' ≤ spanZDefWall Z_m + 1 := by
    intro isER M Z n isER' M' Z' hn
    let Q : ℕ → Prop := fun j =>
      match iterStepDefWall j (isER, M, Z) with
      | some s => isW0State s = true
      | none => False
    have hdecQ : DecidablePred Q := fun j => by
      dsimp only [Q]
      cases iterStepDefWall j (isER, M, Z) <;> infer_instance
    rcases @dec_least Q hdecQ n with ⟨j0, hj0, hQj0, hmin0⟩ | hnever
    · dsimp only [Q] at hQj0
      rcases iter_split hj0 hn with ⟨s0, hs0, hrem⟩
      rcases s0 with ⟨b0, M0, Z₀⟩
      rw [hs0] at hQj0; dsimp only at hQj0; rw [isW0_iff] at hQj0
      rcases hQj0 with ⟨rfl, rfl⟩
      have hsp0 : cellSpanDefWall [] Z₀ ≤ cellSpanDefWall M Z := by
        apply iter_span_non_w0 j0 isER true M [] Z Z₀ hs0
        intro j hj bj Mj Zj hmj
        have hn0 := hmin0 j hj
        dsimp only [Q] at hn0
        rw [hmj] at hn0; dsimp only at hn0; rw [isW0_iff] at hn0
        exact hn0
      simp only [cellSpanDefWall, spanMDefWall, Nat.zero_add] at hsp0
      rcases bounce_decomp_from_w0 (n - j0) Z₀ isER' M' Z' hrem with ⟨m, Z_m, hch, hsp_m⟩
      exact Or.inr ⟨m, Z₀, Z_m, hsp0, hch, hsp_m⟩
    · refine Or.inl (iter_span_non_w0 n isER isER' M M' Z Z' hn ?_)
      intro j hj bj Mj Zj hmj
      have hn0 := hnever j (by omega)
      dsimp only [Q] at hn0
      rw [hmj] at hn0; dsimp only at hn0; rw [isW0_iff] at hn0
      exact hn0
  -- Shared stack-suffix & multi-step building blocks for [s1](2) and [s2]
  have false_step_decomp : ∀ Z : List ℕ,
      (∀ M, stepDefaultDefWall (false, M, Z) = none) ∨
      ∃ (b1 : Bool) (pfx Z1 : List ℕ),
        (∀ x ∈ pfx, x ≤ 3) ∧
        (pfx = [] → b1 = true ∧ ∃ z0 Zs, Z = (z0 + 2) :: Zs ∧ Z1 = 0 :: 0 :: z0 :: Zs) ∧
        (∀ M, stepDefaultDefWall (false, M, Z) = some (b1, pfx ++ M, Z1)) := by
    intro Z
    have hnil : ∀ x ∈ ([] : List ℕ), x ≤ 3 := fun _ h => by cases h
    have h0 : ∀ x ∈ ([0] : List ℕ), x ≤ 3 := by simp
    have h1 : ∀ x ∈ ([1] : List ℕ), x ≤ 3 := by simp
    have h2 : ∀ x ∈ ([2] : List ℕ), x ≤ 3 := by simp
    have h3 : ∀ x ∈ ([3] : List ℕ), x ≤ 3 := by simp
    cases Z with
    | nil => exact Or.inl (fun _ => rfl)
    | cons z0 Zs =>
      cases z0 with
      | zero =>
        cases Zs with
        | nil => exact Or.inl (fun _ => rfl)
        | cons z1 Zs' =>
          cases z1 with
          | zero => exact Or.inr ⟨false, [0], Zs', h0, (fun h => by cases h), fun _ => rfl⟩
          | succ z1' =>
            cases z1' with
            | zero => exact Or.inr ⟨true, [0], 0 :: Zs', h0, (fun h => by cases h), fun _ => rfl⟩
            | succ z1'' => exact Or.inr ⟨false, [1], z1'' :: Zs', h1, (fun h => by cases h), fun _ => rfl⟩
      | succ z0' =>
        cases z0' with
        | zero =>
          cases Zs with
          | nil => exact Or.inl (fun _ => rfl)
          | cons z1 Zs' =>
            cases z1 with
            | zero =>
              cases Zs' with
              | nil => exact Or.inl (fun _ => rfl)
              | cons z2 Zs'' =>
                cases z2 with
                | zero => exact Or.inr ⟨true, [1], push0ZWall Zs'', h1, (fun h => by cases h), fun _ => rfl⟩
                | succ _ => exact Or.inl (fun _ => rfl)
            | succ z1' =>
              cases z1' with
              | zero => exact Or.inr ⟨false, [2], Zs', h2, (fun h => by cases h), fun _ => rfl⟩
              | succ z1'' =>
                cases z1'' with
                | zero => exact Or.inr ⟨true, [2], 0 :: Zs', h2, (fun h => by cases h), fun _ => rfl⟩
                | succ z1''' => exact Or.inr ⟨false, [3], z1''' :: Zs', h3, (fun h => by cases h), fun _ => rfl⟩
        | succ z0'' =>
          exact Or.inr ⟨true, [], 0 :: 0 :: z0'' :: Zs, hnil,
            fun _ => ⟨rfl, z0'', Zs, rfl, rfl⟩, fun _ => rfl⟩
  have isDeep_false_indep : ∀ (M1 M2 Z : List ℕ),
      isDeepMicroStepDefWall (false, M1, Z) = isDeepMicroStepDefWall (false, M2, Z) := by
    intro M1 M2 Z
    cases Z with
    | nil => rfl
    | cons z0 Zs =>
      cases z0 with
      | zero =>
        cases Zs with
        | nil => rfl
        | cons z1 Zs' =>
          cases z1 with
          | zero => rfl
          | succ a => cases a <;> rfl
      | succ z0' =>
        cases z0' with
        | succ _ => rfl
        | zero =>
          cases Zs with
          | nil => rfl
          | cons z1 Zs' =>
            cases z1 with
            | zero =>
              cases Zs' with
              | nil => rfl
              | cons z2 Zs'' =>
                cases z2 with
                | succ _ => rfl
                | zero => cases Zs'' <;> rfl
            | succ b =>
              cases b with
              | zero => rfl
              | succ c => cases c <;> rfl
  have unwind_above_suffix : ∀ (k : ℕ) (b b_end : Bool) (P S M_end Z Z_end : List ℕ),
      1 ≤ P.sum → M_end.length ≤ S.length →
      iterStepDefWall k (b, P ++ S, Z) = some (b_end, M_end, Z_end) →
      ∃ i < k, ∃ W,
        iterStepDefWall i (b, P ++ S, Z) = some (true, 1 :: S, W) ∧
        ∀ j < i, ∀ bj Mj Zj, iterStepDefWall j (b, P ++ S, Z) = some (bj, Mj, Zj) →
          S.length < Mj.length := by
    intro k
    induction k with
    | zero =>
      intro b b_end P S M_end Z Z_end hP hlen h0
      simp only [iterStepDefWall, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨_, hMeq, _⟩
      have hPne : 0 < P.length := by
        cases P with
        | nil => simp at hP
        | cons _ _ => simp
      have hlenPS : (P ++ S).length = P.length + S.length := List.length_append
      rw [hMeq] at hlenPS; omega
    | succ k ih =>
      intro b b_end P S M_end Z Z_end hP hlen hk
      have hP_pos : 0 < P.length := by
        cases P with
        | nil => simp at hP
        | cons _ _ => simp
      if hb1 : b = true ∧ P = [1] then
        rcases hb1 with ⟨rfl, rfl⟩
        exact ⟨0, by omega, Z, rfl, fun _ hj => by omega⟩
      else
        cases b with
        | false =>
          rcases false_step_decomp Z with hnone | ⟨b1, pfx, Z1, _, _, hstep⟩
          · simp only [iterStepDefWall, hnone] at hk; cases hk
          · simp only [iterStepDefWall, hstep, ← List.append_assoc] at hk
            have hpfxP : 1 ≤ (pfx ++ P).sum := by rw [List.sum_append]; omega
            rcases ih b1 b_end (pfx ++ P) S M_end Z1 Z_end hpfxP hlen hk with ⟨i, hi, W, hiW, hmin⟩
            refine ⟨i + 1, by omega, W, ?_, ?_⟩
            · simp only [iterStepDefWall, hstep, ← List.append_assoc]; exact hiW
            · intro j hj bj Mj Zj hmj
              cases j with
              | zero =>
                simp only [iterStepDefWall, Option.some.injEq, Prod.mk.injEq] at hmj
                rcases hmj with ⟨_, rfl, _⟩; rw [List.length_append]; omega
              | succ j' =>
                simp only [iterStepDefWall, hstep, ← List.append_assoc] at hmj
                exact hmin j' (by omega) bj Mj Zj hmj
        | true =>
          cases P with
          | nil => simp at hP
          | cons p0 Ps =>
            cases p0 with
            | zero =>
              simp only [List.sum_cons, Nat.zero_add] at hP
              simp only [List.cons_append, iterStepDefWall, stepDefaultDefWall] at hk
              rcases ih true b_end Ps S M_end (0 :: 0 :: Z) Z_end hP hlen hk with ⟨i, hi, W, hiW, hmin⟩
              refine ⟨i + 1, by omega, W, hiW, ?_⟩
              intro j hj bj Mj Zj hmj
              cases j with
              | zero =>
                simp only [iterStepDefWall, Option.some.injEq, Prod.mk.injEq] at hmj
                rcases hmj with ⟨_, rfl, _⟩; (simp [List.length_append]; try omega)
              | succ j' =>
                simp only [List.cons_append, iterStepDefWall, stepDefaultDefWall] at hmj
                exact hmin j' (by omega) bj Mj Zj hmj
            | succ p0' =>
              cases p0' with
              | zero =>
                cases Ps with
                | nil => exact absurd ⟨rfl, rfl⟩ hb1
                | cons p1 Ps' =>
                  simp only [List.cons_append, iterStepDefWall, stepDefaultDefWall] at hk
                  have hp1_pos : 1 ≤ ((p1 + 1) :: Ps').sum := by simp only [List.sum_cons]; omega
                  have hk' : iterStepDefWall k (true, ((p1 + 1) :: Ps') ++ S, 1 :: Z) =
                      some (b_end, M_end, Z_end) := by simpa only [List.cons_append] using hk
                  rcases ih true b_end ((p1 + 1) :: Ps') S M_end (1 :: Z) Z_end hp1_pos hlen hk' with
                    ⟨i, hi, W, hiW, hmin⟩
                  refine ⟨i + 1, by omega, W, ?_, ?_⟩
                  · simp only [List.cons_append, iterStepDefWall, stepDefaultDefWall]
                    simpa only [List.cons_append] using hiW
                  · intro j hj bj Mj Zj hmj
                    cases j with
                    | zero =>
                      simp only [iterStepDefWall, Option.some.injEq, Prod.mk.injEq] at hmj
                      rcases hmj with ⟨_, rfl, _⟩; (simp [List.length_append]; try omega)
                    | succ j' =>
                      simp only [List.cons_append, iterStepDefWall, stepDefaultDefWall] at hmj
                      exact hmin j' (by omega) bj Mj Zj (by simpa only [List.cons_append] using hmj)
              | succ m =>
                simp only [List.cons_append, iterStepDefWall, stepDefaultDefWall] at hk
                have hm_pos : 1 ≤ ((m + 1) :: Ps).sum := by simp only [List.sum_cons]; omega
                have hk' : iterStepDefWall k (false, ((m + 1) :: Ps) ++ S, 0 :: Z) =
                    some (b_end, M_end, Z_end) := by simpa only [List.cons_append] using hk
                rcases ih false b_end ((m + 1) :: Ps) S M_end (0 :: Z) Z_end hm_pos hlen hk' with
                  ⟨i, hi, W, hiW, hmin⟩
                refine ⟨i + 1, by omega, W, ?_, ?_⟩
                · simp only [List.cons_append, iterStepDefWall, stepDefaultDefWall]
                  simpa only [List.cons_append] using hiW
                · intro j hj bj Mj Zj hmj
                  cases j with
                  | zero =>
                    simp only [iterStepDefWall, Option.some.injEq, Prod.mk.injEq] at hmj
                    rcases hmj with ⟨_, rfl, _⟩; (simp [List.length_append]; try omega)
                  | succ j' =>
                    simp only [List.cons_append, iterStepDefWall, stepDefaultDefWall] at hmj
                    exact hmin j' (by omega) bj Mj Zj (by simpa only [List.cons_append] using hmj)
  -- Bottom [c, 0, 0] frame lemma
  have step_b00_frame : ∀ (b : Bool) (Mc M_bot : List ℕ) (c : ℕ) (Z : List ℕ) (s_next : Bool × List ℕ × List ℕ),
      InvB00DefWall b Mc c Z → ¬(b = true ∧ Mc = [] ∧ c = 1) →
      stepDefaultDefWall (b, Mc ++ [c, 0, 0] ++ M_bot, Z) = some s_next →
      (∃ Z_end, s_next = (true, [1, 0, 0] ++ M_bot, 0 :: 0 :: 0 :: Z_end) ∧
        ∀ M_bot', stepDefaultDefWall (b, Mc ++ [c, 0, 0] ++ M_bot', Z) =
          some (true, [1, 0, 0] ++ M_bot', 0 :: 0 :: 0 :: Z_end)) ∨
      ∃ b' Mc' c' Z', InvB00DefWall b' Mc' c' Z' ∧ ¬(b' = true ∧ Mc' = [] ∧ c' = 1) ∧
        s_next = (b', Mc' ++ [c', 0, 0] ++ M_bot, Z') ∧
        ∀ M_bot', stepDefaultDefWall (b, Mc ++ [c, 0, 0] ++ M_bot', Z) =
          some (b', Mc' ++ [c', 0, 0] ++ M_bot', Z') := by
    intro b Mc M_bot c Z s_next hinv hnot1 hs
    rcases hinv with ⟨hc1, hf100, ht0100⟩
    cases b with
    | false =>
      rcases false_step_decomp Z with hnone | ⟨b1, pfx, Z1, _, hpfx_nil, hstep⟩
      · rw [hnone] at hs; cases hs
      · rw [hstep] at hs; simp only [Option.some.injEq] at hs; subst hs
        cases hpfx : pfx with
        | nil =>
          rcases hpfx_nil hpfx with ⟨rfl, z0, Zs, rfl, rfl⟩
          have hnot_mc_c1 : ¬(Mc = [] ∧ c = 1) := by
            rintro ⟨rfl, rfl⟩
            rcases hf100 ⟨rfl, rfl, rfl⟩ with ⟨R, hbad⟩
            cases hbad
          refine Or.inr ⟨true, Mc, c, 0 :: 0 :: z0 :: Zs, ?_, ?_, rfl, fun M_bot' => ?_⟩
          · exact ⟨hc1, fun ⟨hb, _⟩ => (by cases hb), fun _ => ⟨0 :: z0 :: Zs, rfl⟩⟩
          · rintro ⟨_, hmc, hc⟩; exact hnot_mc_c1 ⟨hmc, hc⟩
          · simpa only [hpfx, List.nil_append] using hstep (Mc ++ [c, 0, 0] ++ M_bot')
        | cons d ps =>
          refine Or.inr ⟨b1, (d :: ps) ++ Mc, c, Z1, ?_, ?_, ?_, fun M_bot' => ?_⟩
          · refine ⟨hc1, fun ⟨_, hbad, _⟩ => (by cases hbad), ?_⟩
            rintro ⟨rfl, heq0, rfl⟩
            have hd0 : d = 0 ∧ ps = [] ∧ Mc = [] := by
              simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at heq0
              exact ⟨heq0.1, heq0.2.1, heq0.2.2⟩
            rcases hd0 with ⟨rfl, rfl, rfl⟩
            have hD7 := hstep []
            rw [hpfx] at hD7
            cases Z with
            | nil => cases hD7
            | cons a Zs =>
              cases a with
              | zero =>
                cases Zs with
                | nil => cases hD7
                | cons a1 Zs' =>
                  cases a1 with
                  | zero => simp [stepDefaultDefWall] at hD7
                  | succ a1' =>
                    cases a1' with
                    | zero =>
                      simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hD7
                      exact ⟨Zs', hD7.2.2.symm⟩
                    | succ _ => simp [stepDefaultDefWall] at hD7
              | succ a' =>
                cases a' with
                | succ _ => simp [stepDefaultDefWall] at hD7
                | zero =>
                  cases Zs with
                  | nil => cases hD7
                  | cons a1 Zs' =>
                    cases a1 with
                    | zero =>
                      cases Zs' with
                      | nil => cases hD7
                      | cons a2 Zs'' => cases a2 <;> simp [stepDefaultDefWall] at hD7
                    | succ b' =>
                      cases b' with
                      | zero => simp [stepDefaultDefWall] at hD7
                      | succ c' => cases c' <;> simp [stepDefaultDefWall] at hD7
          · rintro ⟨_, hbad, _⟩; cases hbad
          · simp only [← hpfx, List.append_assoc]
          · rw [← hpfx]; simpa only [List.append_assoc] using hstep (Mc ++ [c, 0, 0] ++ M_bot')
    | true =>
      cases Mc with
      | nil =>
        cases c with
        | zero => omega
        | succ c' =>
          cases c' with
          | zero => exact absurd ⟨rfl, rfl, rfl⟩ hnot1
          | succ m =>
            simp only [List.nil_append, List.cons_append, stepDefaultDefWall, Option.some.injEq] at hs
            subst hs
            refine Or.inr ⟨false, [], m + 1, 0 :: Z, ?_, ?_, rfl, fun _ => rfl⟩
            · exact ⟨by omega, fun _ => ⟨Z, rfl⟩, fun ⟨hb, _⟩ => by cases hb⟩
            · rintro ⟨hb, _⟩; cases hb
      | cons m0 Ms =>
        cases m0 with
        | zero =>
          simp only [List.cons_append, stepDefaultDefWall, Option.some.injEq] at hs
          subst hs
          if hhit : Ms = [] ∧ c = 1 then
            rcases hhit with ⟨rfl, rfl⟩
            rcases ht0100 ⟨rfl, rfl, rfl⟩ with ⟨Z_end, rfl⟩
            exact Or.inl ⟨Z_end, rfl, fun _ => rfl⟩
          else
            refine Or.inr ⟨true, Ms, c, 0 :: 0 :: Z, ?_, ?_, ?_, fun _ => rfl⟩
            · exact ⟨hc1, fun ⟨hb, _⟩ => (by cases hb), fun _ => ⟨0 :: Z, rfl⟩⟩
            · rintro ⟨_, hMs, hc⟩; exact hhit ⟨hMs, hc⟩
            · simp only [List.append_assoc, List.cons_append, List.nil_append]
        | succ m0' =>
          cases m0' with
          | zero =>
            cases Ms with
            | nil =>
              simp only [List.cons_append, List.nil_append, stepDefaultDefWall, Option.some.injEq] at hs
              subst hs
              refine Or.inr ⟨true, [], c + 1, 1 :: Z, ?_, ?_, rfl, fun _ => rfl⟩
              · exact ⟨by omega, fun ⟨hb, _⟩ => (by cases hb), fun ⟨_, hbad, _⟩ => (by cases hbad)⟩
              · rintro ⟨_, _, hbad⟩; omega
            | cons m1 Ms' =>
              simp only [List.cons_append, stepDefaultDefWall, Option.some.injEq] at hs
              subst hs
              refine Or.inr ⟨true, (m1 + 1) :: Ms', c, 1 :: Z, ?_, ?_, ?_, fun _ => rfl⟩
              · exact ⟨hc1, fun ⟨hb, _⟩ => (by cases hb), fun ⟨_, hbad, _⟩ => (by cases hbad)⟩
              · rintro ⟨_, hbad, _⟩; cases hbad
              · simp only [List.cons_append]
          | succ m =>
            simp only [List.cons_append, stepDefaultDefWall, Option.some.injEq] at hs
            subst hs
            refine Or.inr ⟨false, (m + 1) :: Ms, c, 0 :: Z, ?_, ?_, ?_, fun _ => rfl⟩
            · exact ⟨hc1, fun ⟨_, hbad, _⟩ => (by cases hbad), fun ⟨hb, _⟩ => (by cases hb)⟩
            · rintro ⟨hb, _⟩; cases hb
            · simp only [List.cons_append]
  have bottom_b00_frame : ∀ (k : ℕ) (b b_end : Bool) (Mc M_bot M_end Z Z_end_full : List ℕ) (c : ℕ),
      InvB00DefWall b Mc c Z → ¬(b = true ∧ Mc = [] ∧ c = 1) →
      M_end.length < 3 + M_bot.length →
      iterStepDefWall k (b, Mc ++ [c, 0, 0] ++ M_bot, Z) = some (b_end, M_end, Z_end_full) →
      ∃ n ≤ k, ∃ Z_end,
        0 < n ∧
        (∀ M_bot', iterStepDefWall n (b, Mc ++ [c, 0, 0] ++ M_bot', Z) =
          some (true, [1, 0, 0] ++ M_bot', 0 :: 0 :: 0 :: Z_end)) ∧
        (∀ j < n, ∃ bj Mcj cj Zj,
          ¬(bj = true ∧ Mcj = [] ∧ cj = 1) ∧
          ∀ M_bot', iterStepDefWall j (b, Mc ++ [c, 0, 0] ++ M_bot', Z) =
            some (bj, Mcj ++ [cj, 0, 0] ++ M_bot', Zj)) := by
    intro k
    induction k with
    | zero =>
      intro b b_end Mc M_bot M_end Z Z_end_full c _ _ hlen h0
      simp only [iterStepDefWall, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨_, hMeq, _⟩
      have hlen_ge : (Mc ++ [c, 0, 0] ++ M_bot).length = Mc.length + 3 + M_bot.length := by
        simp [List.length_append]; omega
      rw [hMeq] at hlen_ge; omega
    | succ k ih =>
      intro b b_end Mc M_bot M_end Z Z_end_full c hinv hnot1 hlen hk
      simp only [iterStepDefWall] at hk
      cases hs : stepDefaultDefWall (b, Mc ++ [c, 0, 0] ++ M_bot, Z) with
      | none => rw [hs] at hk; cases hk
      | some s_next =>
        rw [hs] at hk
        rcases step_b00_frame b Mc M_bot c Z s_next hinv hnot1 hs with
          ⟨Z_end, rfl, hhit_all⟩ | ⟨b', Mc', c', Z', hinv', hnot1', rfl, hcont_all⟩
        · refine ⟨1, by omega, Z_end, by omega, fun M_bot' => ?_, fun j hj => ?_⟩
          · simp only [iterStepDefWall, hhit_all]
          · have : j = 0 := by omega
            subst this
            exact ⟨b, Mc, c, Z, hnot1, fun _ => rfl⟩
        · rcases ih b' b_end Mc' M_bot M_end Z' Z_end_full c' hinv' hnot1' hlen hk with
            ⟨n', hn', Z_end, hn'0, hhit', hmid'⟩
          refine ⟨n' + 1, by omega, Z_end, by omega, fun M_bot' => ?_, fun j hj => ?_⟩
          · simp only [iterStepDefWall, hcont_all]; exact hhit' M_bot'
          · cases j with
            | zero => exact ⟨b, Mc, c, Z, hnot1, fun _ => rfl⟩
            | succ j' =>
              rcases hmid' j' (by omega) with ⟨bj, Mcj, cj, Zj, hnotj, hallj⟩
              refine ⟨bj, Mcj, cj, Zj, hnotj, fun M_bot' => ?_⟩
              simp only [iterStepDefWall, hcont_all]; exact hallj M_bot'
  -- Multi-step D6, E1, E2a helpers
  have rep_zero_comm : ∀ (q : ℕ) (M : List ℕ),
      List.replicate q 0 ++ (0 :: M) = List.replicate (q + 1) 0 ++ M := by
    intro q
    induction q with
    | zero => intro M; rfl
    | succ q ih =>
      intro M
      simp only [List.replicate_succ, List.cons_append]
      exact congrArg (0 :: ·) (ih M)
  have iter_D6 : ∀ (q : ℕ) (M R : List ℕ),
      iterStepDefWall q (false, M, List.replicate (2 * q) 0 ++ R) =
        some (false, List.replicate q 0 ++ M, R) ∧
      (∀ j < q, ∃ Mj Rj,
        iterStepDefWall j (false, M, List.replicate (2 * q) 0 ++ R) = some (false, Mj, Rj) ∧
        isDeepMicroStepDefWall (false, Mj, Rj) = false) := by
    intro q
    induction q with
    | zero =>
      intro M R
      exact ⟨rfl, fun _ hj => by omega⟩
    | succ q ih =>
      intro M R
      have h2q : 2 * (q + 1) = 2 * q + 2 := by omega
      have hhead : List.replicate (2 * (q + 1)) 0 ++ R = 0 :: 0 :: (List.replicate (2 * q) 0 ++ R) := by
        rw [h2q, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
      refine ⟨?_, ?_⟩
      · rw [hhead]
        simp only [iterStepDefWall, stepDefaultDefWall, (ih (0 :: M) R).1, rep_zero_comm]
      · intro j hj
        rw [hhead]
        cases j with
        | zero => exact ⟨M, 0 :: 0 :: (List.replicate (2 * q) 0 ++ R), rfl, rfl⟩
        | succ j' =>
          simp only [iterStepDefWall, stepDefaultDefWall]
          exact (ih (0 :: M) R).2 j' (by omega)
  have iter_E1 : ∀ (q : ℕ) (M Z : List ℕ),
      iterStepDefWall q (true, List.replicate q 0 ++ M, Z) =
        some (true, M, List.replicate (2 * q) 0 ++ Z) ∧
      (∀ j < q, ∃ rj Zj, rj ≥ 1 ∧
        iterStepDefWall j (true, List.replicate q 0 ++ M, Z) =
          some (true, List.replicate rj 0 ++ M, Zj)) := by
    intro q
    induction q with
    | zero =>
      intro M Z; exact ⟨rfl, fun _ hj => by omega⟩
    | succ q ih =>
      intro M Z
      have h2q : 2 * (q + 1) = 2 * q + 2 := by omega
      have hrep2 : List.replicate (2 * q) 0 ++ (0 :: 0 :: Z) = List.replicate (2 * (q + 1)) 0 ++ Z := by
        rw [rep_zero_comm, rep_zero_comm, h2q]
      refine ⟨?_, ?_⟩
      · simp only [List.replicate_succ, List.cons_append, iterStepDefWall, stepDefaultDefWall,
          (ih M (0 :: 0 :: Z)).1, hrep2]
      · intro j hj
        cases j with
        | zero => exact ⟨q + 1, Z, by omega, rfl⟩
        | succ j' =>
          simp only [List.replicate_succ, List.cons_append, iterStepDefWall, stepDefaultDefWall]
          exact (ih M (0 :: 0 :: Z)).2 j' (by omega)
  have rep_one_comm : ∀ (q : ℕ) (Z : List ℕ),
      List.replicate q 1 ++ (1 :: Z) = List.replicate (q + 1) 1 ++ Z := by
    intro q
    induction q with
    | zero => intro Z; rfl
    | succ q ih =>
      intro Z
      simp only [List.replicate_succ, List.cons_append]
      exact congrArg (1 :: ·) (ih Z)
  have iter_E2a : ∀ (q : ℕ) (M Z : List ℕ),
      iterStepDefWall q (true, 1 :: (List.replicate q 0 ++ M), Z) =
        some (true, 1 :: M, List.replicate q 1 ++ Z) ∧
      (∀ j < q, ∃ rj Zj, rj ≥ 1 ∧
        iterStepDefWall j (true, 1 :: (List.replicate q 0 ++ M), Z) =
          some (true, 1 :: (List.replicate rj 0 ++ M), Zj)) := by
    intro q
    induction q with
    | zero => intro M Z; exact ⟨rfl, fun _ hj => by omega⟩
    | succ q ih =>
      intro M Z
      refine ⟨?_, ?_⟩
      · simp only [List.replicate_succ, List.cons_append, iterStepDefWall, stepDefaultDefWall,
          (ih M (1 :: Z)).1, rep_one_comm]
      · intro j hj
        cases j with
        | zero => exact ⟨q + 1, Z, by omega, rfl⟩
        | succ j' =>
          simp only [List.replicate_succ, List.cons_append, iterStepDefWall, stepDefaultDefWall]
          exact (ih M (1 :: Z)).2 j' (by omega)
  have splitPairs_aux : ∀ (len : ℕ) (X : List ℕ), X.length ≤ len →
      X = List.replicate (2 * (splitPairsDefWall X).1) 0 ++ (splitPairsDefWall X).2 ∧
      ¬ ([0, 0] <+: (splitPairsDefWall X).2) := by
    intro len
    induction len using Nat.strong_induction_on with
    | h len ih =>
      intro X hlen
      cases X with
      | nil => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
      | cons x xs =>
        cases x with
        | succ _ => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
        | zero =>
          cases xs with
          | nil => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
          | cons x2 xs2 =>
            cases x2 with
            | succ _ => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
            | zero =>
              simp only [List.length_cons] at hlen
              rcases ih xs2.length (by omega) xs2 (Nat.le_refl _) with ⟨heq2, hnp2⟩
              have hrec : splitPairsDefWall (0 :: 0 :: xs2) =
                  ((splitPairsDefWall xs2).1 + 1, (splitPairsDefWall xs2).2) := rfl
              rw [hrec]
              dsimp only
              have h2 : 2 * ((splitPairsDefWall xs2).1 + 1) = 2 * (splitPairsDefWall xs2).1 + 2 := by omega
              refine ⟨?_, hnp2⟩
              rw [h2, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append, ← heq2]
  have splitPairs_spec : ∀ X : List ℕ,
      X = List.replicate (2 * (splitPairsDefWall X).1) 0 ++ (splitPairsDefWall X).2 ∧
      ¬ ([0, 0] <+: (splitPairsDefWall X).2) :=
    fun X => splitPairs_aux X.length X (Nat.le_refl _)
  have bounce_det_eq : ∀ {Z Z_det Z' : List ℕ} {n0 : ℕ},
      0 < n0 →
      iterStepDefWall n0 (true, [], Z) = some (true, [], Z_det) →
      (∀ j, 0 < j → j < n0 → ∀ b M1 Z1,
        iterStepDefWall j (true, [], Z) = some (b, M1, Z1) → ¬(b = true ∧ M1 = [])) →
      BounceStepDefWall Z Z' → Z' = Z_det := by
    intro Z Z_det Z' n0 hn0 hdet hno0 ⟨n, hn, hiter, hno⟩
    if hlt1 : n < n0 then
      exfalso; exact hno0 n hn hlt1 true [] Z' hiter ⟨rfl, rfl⟩
    else if hlt2 : n0 < n then
      exfalso; exact hno n0 hn0 hlt2 true [] Z_det hdet ⟨rfl, rfl⟩
    else
      have heq : n = n0 := by omega
      subst heq
      rw [hdet] at hiter
      simp only [Option.some.injEq, Prod.mk.injEq] at hiter
      exact hiter.2.2.symm
  have spanZ_rep : ∀ (k z : ℕ) (R : List ℕ),
      spanZDefWall (List.replicate k z ++ R) = k * (z + 1) + spanZDefWall R := by
    intro k z R
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, spanZDefWall, ih]
      ring
  have sum_rep0 : ∀ (k : ℕ) (R : List ℕ), (List.replicate k 0 ++ R).sum = R.sum := by
    intro k R
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih]
  have spanZ_ge_sum : ∀ L : List ℕ, L.sum ≤ spanZDefWall L := by
    intro L
    induction L with
    | nil => simp [spanZDefWall]
    | cons z Zs ih => simp only [List.sum_cons, spanZDefWall]; omega
  -- Helper: validPosBottom preservation before W1
  have validPos_append : ∀ (pfx M : List ℕ),
      validPosBottomDefWall M = true → validPosBottomDefWall (pfx ++ M) = true := by
    intro pfx
    induction pfx with
    | nil => intro M h; exact h
    | cons x xs ih =>
      intro M h
      have hne : xs ++ M ≠ [] := by
        intro hemp
        rw [List.append_eq_nil_iff] at hemp
        rw [hemp.2] at h; cases h
      cases hxsM : xs ++ M with
      | nil => exact absurd hxsM hne
      | cons y ys =>
        have h1 := ih M h
        rw [hxsM] at h1
        simpa only [List.cons_append, hxsM, validPosBottomDefWall] using h1
  have step_validPos : ∀ {b b' : Bool} {M M' Z Z' : List ℕ},
      validPosBottomDefWall M = true →
      ¬(b = true ∧ M = [1]) →
      stepDefaultDefWall (b, M, Z) = some (b', M', Z') →
      validPosBottomDefWall M' = true := by
    intro b b' M M' Z Z' hv hnotW1 hs
    cases b with
    | false =>
      rcases false_step_decomp Z with hnone | ⟨b1, pfx, Z1, _, _, hstep⟩
      · rw [hnone] at hs; cases hs
      · rw [hstep] at hs
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨_, rfl, _⟩
        exact validPos_append pfx M hv
    | true =>
      cases M with
      | nil => cases hv
      | cons m0 Ms =>
        cases m0 with
        | zero =>
          cases Ms with
          | nil => simp [validPosBottomDefWall] at hv
          | cons m1 Ms' =>
            simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨_, rfl, _⟩
            exact hv
        | succ m0' =>
          cases m0' with
          | zero =>
            cases Ms with
            | nil => exact absurd ⟨rfl, rfl⟩ hnotW1
            | cons m1 Ms' =>
              simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨_, rfl, _⟩
              cases Ms' with
              | nil => simp [validPosBottomDefWall]
              | cons m2 Ms'' => exact hv
          | succ m =>
            simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨_, rfl, _⟩
            cases Ms with
            | nil => simp [validPosBottomDefWall]
            | cons m1 Ms' => exact hv
  have iter_validPos : ∀ (k : ℕ) (b b' : Bool) (M M' Z Z' : List ℕ),
      validPosBottomDefWall M = true →
      iterStepDefWall k (b, M, Z) = some (b', M', Z') →
      (∀ j < k, ∀ bj Mj Zj, iterStepDefWall j (b, M, Z) = some (bj, Mj, Zj) → 0 < Mj.length ∧ ¬(bj = true ∧ Mj = [1])) →
      validPosBottomDefWall M' = true := by
    intro k
    induction k with
    | zero =>
      intro b b' M M' Z Z' hv h0 _
      simp only [iterStepDefWall, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨_, rfl, _⟩; exact hv
    | succ k ih =>
      intro b b' M M' Z Z' hv hk hno
      have hnot0 := (hno 0 (by omega) b M Z rfl).2
      simp only [iterStepDefWall] at hk
      cases hs : stepDefaultDefWall (b, M, Z) with
      | none => rw [hs] at hk; cases hk
      | some s1 =>
        rcases s1 with ⟨b1, M1, Z1⟩
        rw [hs] at hk
        have hv1 := step_validPos hv hnot0 hs
        exact ih b1 b' M1 M' Z1 Z' hv1 hk (fun j hj bj Mj Zj hmj => by
          apply hno (j + 1) (by omega) bj Mj Zj
          simp only [iterStepDefWall, hs]; exact hmj)
  -- Classify any single BounceStepDefWall Z Z'
  have bounce_classify : ∀ {Z Z' : List ℕ}, BounceStepDefWall Z Z' →
      (spanZDefWall Z' = spanZDefWall Z + 1 ∧ Z'.sum + 1 ≤ Z.sum ∧
        ([0, 0, 0, 0] <+: Z → [0, 0, 0, 0] <+: Z')) ∨
      (spanZDefWall Z' ≤ spanZDefWall Z ∧
        let q := (splitPairsDefWall (0 :: Z)).1
        ∃ W₀ : List ℕ, Z' = List.replicate (q + 1) 1 ++ W₀ ∧
          (q = 0 → ∃ R' : List ℕ, W₀ = 0 :: 0 :: R')) := by
    intro Z Z' hb
    have hsp := splitPairs_spec (0 :: Z)
    set q := (splitPairsDefWall (0 :: Z)).1
    set R := (splitPairsDefWall (0 :: Z)).2
    rcases hsp with ⟨h0Z_eq, hno00⟩
    have hd6_0 : iterStepDefWall (1 + q) (true, [], Z) =
        some (false, List.replicate q 0, R) := by
      simp only [Nat.add_comm 1 q]
      change iterStepDefWall q (false, [], 0 :: Z) = some (false, List.replicate q 0, R)
      rw [h0Z_eq]
      simpa only [List.append_nil] using (iter_D6 q [] R).1
    have hd6_no_w0 : ∀ j, 0 < j → j ≤ 1 + q → ∀ bj Mj Zj,
        iterStepDefWall j (true, [], Z) = some (bj, Mj, Zj) → bj = false := by
      intro j hj0 hjle bj Mj Zj hmj
      cases j with
      | zero => omega
      | succ j' =>
        simp only [iterStepDefWall, stepDefaultDefWall] at hmj
        rw [h0Z_eq] at hmj
        if hjq : j' < q then
          rcases (iter_D6 q [] R).2 j' hjq with ⟨Mj', Rj', hmj', _⟩
          rw [hmj'] at hmj
          simp only [Option.some.injEq, Prod.mk.injEq] at hmj
          exact hmj.1.symm
        else
          have hjeq : j' = q := by omega
          rw [hjeq] at hmj
          have h1 := (iter_D6 q [] R).1
          rw [h1] at hmj
          simp only [Option.some.injEq, Prod.mk.injEq] at hmj
          exact hmj.1.symm
    rcases hb with ⟨n_tot, hn_pos, hn_iter, hn_min⟩
    have hn_gt : 1 + q < n_tot := by
      by_contra hle
      have hle' : n_tot ≤ 1 + q := by omega
      have hf := hd6_no_w0 n_tot hn_pos hle' true [] Z' hn_iter
      cases hf
    rcases iter_split (j := 1 + q) (by omega) hn_iter with ⟨sq, hsq, hrem_q⟩
    rw [hd6_0] at hsq; simp only [Option.some.injEq] at hsq; subst hsq
    set rem := n_tot - (1 + q)
    have hrem_pos : 0 < rem := by omega
    have classII_finish : ∀ (b1 : Bool) (m1 : ℕ) (Z1 : List ℕ),
        1 ≤ m1 →
        stepDefaultDefWall (false, List.replicate q 0, R) =
          some (b1, [m1] ++ List.replicate q 0, Z1) →
        spanZDefWall Z' ≤ spanZDefWall Z ∧
        ∃ W₀ : List ℕ, Z' = List.replicate (q + 1) 1 ++ W₀ ∧
          (q = 0 → ∃ R' : List ℕ, W₀ = 0 :: 0 :: R') := by
      intro b1 m1 Z1 hm1 hstepR
      cases hrem_eq : rem with
      | zero => omega
      | succ r2 =>
        rw [hrem_eq] at hrem_q
        simp only [iterStepDefWall, hstepR] at hrem_q
        have hP_all : 1 ≤ ([m1] ++ List.replicate q 0).sum := by
          simp; omega
        have hr2_nil : iterStepDefWall r2 (b1, ([m1] ++ List.replicate q 0) ++ [], Z1) =
            some (true, [], Z') := by simpa only [List.append_nil] using hrem_q
        rcases unwind_above_suffix r2 b1 true ([m1] ++ List.replicate q 0) [] [] Z1 Z'
            hP_all (Nat.le_refl 0) hr2_nil with ⟨i_all, hi_all, W_fin, hi_fin, hmin_all⟩
        simp only [List.append_nil] at hi_fin hmin_all
        have hi1_step : iterStepDefWall (i_all + 1) (b1, [m1] ++ List.replicate q 0, Z1) =
            some (true, [], 1 :: W_fin) := by
          rw [iter_add i_all 1 _ _ hi_fin]
          rfl
        have hi1_tot : iterStepDefWall ((1 + q + 1) + (i_all + 1)) (true, [], Z) =
            some (true, [], 1 :: W_fin) := by
          have h12 : iterStepDefWall (1 + q + 1) (true, [], Z) =
              some (b1, [m1] ++ List.replicate q 0, Z1) := by
            rw [iter_add (1 + q) 1 _ _ hd6_0]
            simp only [iterStepDefWall, hstepR]
          rw [iter_add (1 + q + 1) (i_all + 1) _ _ h12]
          exact hi1_step
        have hr2_eq : i_all + 1 = r2 := by
          by_contra hne
          have hlt_tot : (1 + q + 1) + (i_all + 1) < n_tot := by omega
          exact hn_min ((1 + q + 1) + (i_all + 1)) (by omega) hlt_tot true [] (1 :: W_fin) hi1_tot ⟨rfl, rfl⟩
        have hsp_mid : cellSpanDefWall [1] W_fin ≤ spanZDefWall Z + 1 := by
          have hfrom1 : iterStepDefWall (q + 1 + i_all) (false, [], 0 :: Z) =
              some (true, [1], W_fin) := by
            have hq1 : iterStepDefWall (q + 1) (false, [], 0 :: Z) =
                some (b1, [m1] ++ List.replicate q 0, Z1) := by
              rw [h0Z_eq, iter_add q 1 _ _ (by simpa only [List.append_nil] using (iter_D6 q [] R).1)]
              simp only [iterStepDefWall, hstepR]
            rw [iter_add (q + 1) i_all _ _ hq1]
            exact hi_fin
          have hle := iter_span_non_w0 (q + 1 + i_all) false true [] [1] (0 :: Z) W_fin hfrom1
            (fun j hj bj Mj Zj hmj => by
              have htotj : iterStepDefWall (1 + j) (true, [], Z) = some (bj, Mj, Zj) := by
                simpa only [Nat.one_add, iterStepDefWall, stepDefaultDefWall] using hmj
              exact hn_min (1 + j) (by omega) (by omega) bj Mj Zj htotj)
          simp only [cellSpanDefWall, spanMDefWall, spanZDefWall] at hle ⊢
          omega
        have hZ'_wfin : Z' = 1 :: W_fin := by
          rw [← hr2_eq, hi1_step] at hrem_q
          simp only [Option.some.injEq, Prod.mk.injEq] at hrem_q
          exact hrem_q.2.2.symm
        have hsp_Z' : spanZDefWall Z' ≤ spanZDefWall Z := by
          rw [hZ'_wfin]
          simp only [cellSpanDefWall, spanMDefWall, spanZDefWall] at hsp_mid ⊢
          omega
        rcases unwind_above_suffix r2 b1 true [m1] (List.replicate q 0) [] Z1 Z'
            (by simp; omega) (Nat.zero_le _) hrem_q with ⟨iq, hiq, W₀, hiqW, _⟩
        have he2a_fin : iterStepDefWall (q + 1) (true, 1 :: List.replicate q 0, W₀) =
            some (true, [], List.replicate (q + 1) 1 ++ W₀) := by
          have hq0 : iterStepDefWall q (true, 1 :: (List.replicate q 0 ++ []), W₀) =
              some (true, [1], List.replicate q 1 ++ W₀) := (iter_E2a q [] W₀).1
          simp only [List.append_nil] at hq0
          rw [iter_add q 1 _ _ hq0]
          simp only [iterStepDefWall, stepDefaultDefWall]
          rw [List.replicate_succ, List.cons_append]
        have htot_q : iterStepDefWall ((1 + q + 1) + iq + (q + 1)) (true, [], Z) =
            some (true, [], List.replicate (q + 1) 1 ++ W₀) := by
          have h12 : iterStepDefWall ((1 + q + 1) + iq) (true, [], Z) =
              some (true, 1 :: List.replicate q 0, W₀) := by
            have h1 : iterStepDefWall (1 + q + 1) (true, [], Z) =
                some (b1, [m1] ++ List.replicate q 0, Z1) := by
              rw [iter_add (1 + q) 1 _ _ hd6_0]
              simp only [iterStepDefWall, hstepR]
            rw [iter_add (1 + q + 1) iq _ _ h1]
            exact hiqW
          rw [iter_add ((1 + q + 1) + iq) (q + 1) _ _ h12]
          exact he2a_fin
        have hno_early_q : ∀ j, 0 < j → j < (1 + q + 1) + iq + (q + 1) → ∀ bj Mj Zj,
            iterStepDefWall j (true, [], Z) = some (bj, Mj, Zj) → ¬(bj = true ∧ Mj = []) := by
          intro j hj0 hjlt bj Mj Zj hmj
          if hj_before : j ≤ (1 + q + 1) + iq then
            exact hn_min j hj0 (by omega) bj Mj Zj hmj
          else
            have h12 : iterStepDefWall ((1 + q + 1) + iq) (true, [], Z) =
                some (true, 1 :: List.replicate q 0, W₀) := by
              have h1 : iterStepDefWall (1 + q + 1) (true, [], Z) =
                  some (b1, [m1] ++ List.replicate q 0, Z1) := by
                rw [iter_add (1 + q) 1 _ _ hd6_0]
                simp only [iterStepDefWall, hstepR]
              rw [iter_add (1 + q + 1) iq _ _ h1]
              exact hiqW
            have heq_j : j = ((1 + q + 1) + iq) + (j - ((1 + q + 1) + iq)) := by omega
            rw [heq_j, iter_add _ _ _ _ h12] at hmj
            if hd_lt : j - ((1 + q + 1) + iq) < q then
              rcases (iter_E2a q [] W₀).2 (j - ((1 + q + 1) + iq)) hd_lt with ⟨rj, Zj', _, hrj⟩
              simp only [List.append_nil] at hrj
              rw [hrj] at hmj
              simp only [Option.some.injEq, Prod.mk.injEq] at hmj
              rintro ⟨_, hMnil⟩
              rw [← hmj.2.1] at hMnil
              cases hMnil
            else
              have hd_eq : j - ((1 + q + 1) + iq) = q := by omega
              rw [hd_eq] at hmj
              have hq0 := (iter_E2a q [] W₀).1
              simp only [List.append_nil] at hq0
              rw [hq0] at hmj
              simp only [Option.some.injEq, Prod.mk.injEq] at hmj
              rintro ⟨_, hMnil⟩
              rw [← hmj.2.1] at hMnil
              cases hMnil
        have hZ'_eq : Z' = List.replicate (q + 1) 1 ++ W₀ :=
          bounce_det_eq (by omega) htot_q hno_early_q ⟨n_tot, hn_pos, hn_iter, hn_min⟩
        refine ⟨hsp_Z', W₀, hZ'_eq, fun hq0 => ?_⟩
        have hR_eq : 0 :: Z = R := by
          simpa only [hq0, Nat.mul_zero, List.replicate_zero, List.nil_append] using h0Z_eq
        have hb1_false : b1 = false ∧ m1 = 1 := by
          rw [hq0, List.replicate_zero, List.append_nil] at hstepR
          rw [← hR_eq] at hstepR
          cases Z with
          | nil => cases hstepR
          | cons z1 Zs =>
            cases z1 with
            | zero => exfalso; exact hno00 ⟨Zs, by rw [← hR_eq]; rfl⟩
            | succ z1' =>
              cases z1' with
              | zero =>
                simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hstepR
                omega
              | succ z1'' =>
                simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hstepR
                exact ⟨hstepR.1.symm, hstepR.2.1.1.symm⟩
        rcases hb1_false with ⟨hb1f, hm1_1⟩
        have hW0_eq : W₀ = W_fin := by
          have heqZ' : 1 :: W₀ = 1 :: W_fin := by
            have h1 : Z' = 1 :: W₀ := by simpa only [hq0, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] using hZ'_eq
            exact h1.symm.trans hZ'_wfin
          exact (List.cons.inj heqZ').2
        rw [hW0_eq]
        rw [hq0, List.replicate_zero, List.append_nil, hb1f, hm1_1] at hi_fin hmin_all
        have hi_pos : 0 < i_all := by
          cases i_all with
          | zero => simp [iterStepDefWall] at hi_fin
          | succ _ => omega
        rcases iter_split (j := i_all - 1) (by omega) hi_fin with ⟨sprev, hsprev, hlast1⟩
        rcases sprev with ⟨bp, Mp, Zp⟩
        have hsub1 : i_all - (i_all - 1) = 1 := by omega
        rw [hsub1] at hlast1
        simp only [iterStepDefWall] at hlast1
        cases hs_last : stepDefaultDefWall (bp, Mp, Zp) with
        | none => rw [hs_last] at hlast1; cases hlast1
        | some s_end =>
          rw [hs_last] at hlast1
          simp only [Option.some.injEq] at hlast1
          subst hlast1
          have hv_prev : validPosBottomDefWall Mp = true := by
            apply iter_validPos (i_all - 1) false bp [1] Mp Z1 Zp rfl hsprev
            intro j hj bj Mj Zj hmj
            have hlenj := hmin_all j (by omega) bj Mj Zj hmj
            simp only [List.length_nil] at hlenj
            refine ⟨hlenj, ?_⟩
            rintro ⟨rfl, rfl⟩
            have hj1 : iterStepDefWall (j + 1) (false, [1], Z1) = some (true, [], 1 :: Zj) := by
              rw [iter_add j 1 _ _ hmj]; rfl
            have hbad := hmin_all (j + 1) (by omega) true [] (1 :: Zj) hj1
            simp at hbad
          cases bp with
          | false =>
            rcases false_step_decomp Zp with hnone | ⟨b_out, pfx, Z_out, _, hpfx_nil, hstep⟩
            · rw [hnone] at hs_last; cases hs_last
            · rw [hstep] at hs_last
              simp only [Option.some.injEq, Prod.mk.injEq] at hs_last
              rcases hs_last with ⟨rfl, hpfxM, rfl⟩
              have hMp_pos : 0 < Mp.length := by
                cases Mp with
                | nil => cases hv_prev
                | cons _ _ => simp
              have hpfx_e : pfx = [] := by
                have hlen1 := congrArg List.length hpfxM
                simp only [List.length_append, List.length_singleton] at hlen1
                cases pfx with
                | nil => rfl
                | cons _ _ => simp at hlen1; omega
              rcases (hpfx_nil hpfx_e).2 with ⟨z0, Zs, _, hZout⟩
              exact ⟨z0 :: Zs, hZout⟩
          | true =>
            cases Mp with
            | nil => cases hv_prev
            | cons m0 Ms =>
              cases m0 with
              | zero =>
                simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs_last
                exact ⟨Zp, hs_last.2.2.symm⟩
              | succ m0' =>
                cases m0' with
                | zero =>
                  cases Ms with
                  | nil => simp [stepDefaultDefWall] at hs_last
                  | cons m1' Ms' =>
                    simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hs_last
                    rcases hs_last with ⟨_, ⟨hm1_0, hMs_nil⟩, _⟩
                    have : m1' = 0 := by omega
                    subst this; subst hMs_nil
                    cases hv_prev
                | succ _ => simp [stepDefaultDefWall] at hs_last
    have hstep0 : ∃ s_after, stepDefaultDefWall (false, List.replicate q 0, R) = some s_after := by
      cases hrem_c : rem with
      | zero => omega
      | succ r' =>
        rw [hrem_c] at hrem_q
        simp only [iterStepDefWall] at hrem_q
        cases hs : stepDefaultDefWall (false, List.replicate q 0, R) with
        | none => rw [hs] at hrem_q; cases hrem_q
        | some sa => exact ⟨sa, rfl⟩
    rcases hstep0 with ⟨s_after, hsR⟩
    cases hR : R with
    | nil => rw [hR] at hsR; cases hsR
    | cons r0 Rs =>
      rw [hR] at hsR
      cases r0 with
      | zero =>
        cases Rs with
        | nil => cases hsR
        | cons r1 Zs =>
          cases r1 with
          | zero => exfalso; exact hno00 ⟨Zs, by rw [hR]; rfl⟩
          | succ r1' =>
            cases r1' with
            | zero =>
              left
              have he1_all : iterStepDefWall ((1 + q) + 1 + (q + 1)) (true, [], Z) =
                  some (true, [], List.replicate (2 * q + 3) 0 ++ Zs) := by
                have h1 : iterStepDefWall ((1 + q) + 1) (true, [], Z) =
                    some (true, List.replicate (q + 1) 0 ++ [], 0 :: Zs) := by
                  rw [iter_add (1 + q) 1 _ _ hd6_0, hR]
                  simp only [iterStepDefWall, stepDefaultDefWall, List.replicate_succ, List.append_nil]
                rw [iter_add ((1 + q) + 1) (q + 1) _ _ h1]
                have he1 := (iter_E1 (q + 1) [] (0 :: Zs)).1
                have hrep : List.replicate (2 * (q + 1)) 0 ++ (0 :: Zs) =
                    List.replicate (2 * q + 3) 0 ++ Zs := by
                  rw [rep_zero_comm]
                  have : 2 * (q + 1) + 1 = 2 * q + 3 := by omega
                  rw [this]
                rw [he1, hrep]
              have hno_e1 : ∀ j, 0 < j → j < (1 + q) + 1 + (q + 1) → ∀ bj Mj Zj,
                  iterStepDefWall j (true, [], Z) = some (bj, Mj, Zj) → ¬(bj = true ∧ Mj = []) := by
                intro j hj0 hjlt bj Mj Zj hmj
                if hj1 : j ≤ 1 + q then
                  have hf := hd6_no_w0 j hj0 hj1 bj Mj Zj hmj
                  rintro ⟨hbj, _⟩; rw [hf] at hbj; cases hbj
                else
                  have h1 : iterStepDefWall ((1 + q) + 1) (true, [], Z) =
                      some (true, List.replicate (q + 1) 0 ++ [], 0 :: Zs) := by
                    rw [iter_add (1 + q) 1 _ _ hd6_0, hR]
                    simp only [iterStepDefWall, stepDefaultDefWall, List.replicate_succ, List.append_nil]
                  have heqj : j = ((1 + q) + 1) + (j - ((1 + q) + 1)) := by omega
                  rw [heqj, iter_add _ _ _ _ h1] at hmj
                  rcases (iter_E1 (q + 1) [] (0 :: Zs)).2 (j - ((1 + q) + 1)) (by omega) with ⟨rj, Zj', hrj1, hrj⟩
                  rw [hrj] at hmj
                  simp only [Option.some.injEq, Prod.mk.injEq] at hmj
                  rintro ⟨_, hMnil⟩
                  rw [← hmj.2.1] at hMnil
                  cases rj with
                  | zero => omega
                  | succ _ => cases hMnil
              have hZ'_eq : Z' = List.replicate (2 * q + 3) 0 ++ Zs :=
                bounce_det_eq (by omega) he1_all hno_e1 ⟨n_tot, hn_pos, hn_iter, hn_min⟩
              have hZ_eq : Z = List.replicate (2 * q) 0 ++ (1 :: Zs) := by
                rw [hR] at h0Z_eq
                have h2q1 : List.replicate (2 * q) 0 ++ (0 :: 1 :: Zs) =
                    0 :: (List.replicate (2 * q) 0 ++ (1 :: Zs)) := by
                  rw [rep_zero_comm, List.replicate_succ, List.cons_append]
                rw [h2q1] at h0Z_eq
                exact (List.cons.inj h0Z_eq).2
              rw [hZ'_eq, hZ_eq]
              refine ⟨?_, ?_, ?_⟩
              · simp only [spanZ_rep, spanZDefWall]; omega
              · simp only [sum_rep0, List.sum_cons]; omega
              · intro h4
                have hq2 : 2 ≤ q := by
                  cases hqc : q with
                  | zero => rw [hqc] at h4; rcases h4 with ⟨t, ht⟩; cases ht
                  | succ q1 =>
                    cases q1 with
                    | zero => rw [hqc] at h4; rcases h4 with ⟨t, ht⟩; cases ht
                    | succ _ => omega
                have hrep4 : 2 * q + 3 = 4 + (2 * q - 1) := by omega
                rw [hrep4, List.replicate_add, List.append_assoc]
                exact ⟨_, rfl⟩
            | succ z1 =>
              exact Or.inr (classII_finish false 1 (z1 :: Zs) (by decide) (by rw [hR]; rfl))
      | succ r0' =>
        cases r0' with
        | zero =>
          cases Rs with
          | nil => cases hsR
          | cons r1 Zs =>
            cases r1 with
            | zero =>
              cases Zs with
              | nil => cases hsR
              | cons r2 Zs' =>
                cases r2 with
                | succ _ => cases hsR
                | zero =>
                  exact Or.inr (classII_finish true 1 (push0ZWall Zs') (by decide) (by rw [hR]; rfl))
            | succ r1' =>
              cases r1' with
              | zero => exact Or.inr (classII_finish false 2 Zs (by decide) (by rw [hR]; rfl))
              | succ r1'' =>
                cases r1'' with
                | zero => exact Or.inr (classII_finish true 2 (0 :: Zs) (by decide) (by rw [hR]; rfl))
                | succ z1 => exact Or.inr (classII_finish false 3 (z1 :: Zs) (by decide) (by rw [hR]; rfl))
        | succ z0 =>
          left
          have hq_pos : 1 ≤ q := by
            cases hqc : q with
            | zero =>
              rw [hqc, hR] at h0Z_eq
              cases h0Z_eq
            | succ _ => omega
          have he1_all : iterStepDefWall ((1 + q) + 1 + q) (true, [], Z) =
              some (true, [], List.replicate (2 * q + 2) 0 ++ (z0 :: Rs)) := by
            have h1 : iterStepDefWall ((1 + q) + 1) (true, [], Z) =
                some (true, List.replicate q 0 ++ [], 0 :: 0 :: z0 :: Rs) := by
              rw [iter_add (1 + q) 1 _ _ hd6_0, hR]
              simp only [iterStepDefWall, stepDefaultDefWall, List.append_nil]
            rw [iter_add ((1 + q) + 1) q _ _ h1]
            have he1 := (iter_E1 q [] (0 :: 0 :: z0 :: Rs)).1
            have hrep : List.replicate (2 * q) 0 ++ (0 :: 0 :: z0 :: Rs) =
                List.replicate (2 * q + 2) 0 ++ (z0 :: Rs) := by
              rw [rep_zero_comm, rep_zero_comm]
            rw [he1, hrep]
          have hno_e1 : ∀ j, 0 < j → j < (1 + q) + 1 + q → ∀ bj Mj Zj,
              iterStepDefWall j (true, [], Z) = some (bj, Mj, Zj) → ¬(bj = true ∧ Mj = []) := by
            intro j hj0 hjlt bj Mj Zj hmj
            if hj1 : j ≤ 1 + q then
              have hf := hd6_no_w0 j hj0 hj1 bj Mj Zj hmj
              rintro ⟨hbj, _⟩; rw [hf] at hbj; cases hbj
            else
              have h1 : iterStepDefWall ((1 + q) + 1) (true, [], Z) =
                  some (true, List.replicate q 0 ++ [], 0 :: 0 :: z0 :: Rs) := by
                rw [iter_add (1 + q) 1 _ _ hd6_0, hR]
                simp only [iterStepDefWall, stepDefaultDefWall, List.append_nil]
              have heqj : j = ((1 + q) + 1) + (j - ((1 + q) + 1)) := by omega
              rw [heqj, iter_add _ _ _ _ h1] at hmj
              rcases (iter_E1 q [] (0 :: 0 :: z0 :: Rs)).2 (j - ((1 + q) + 1)) (by omega) with ⟨rj, Zj', hrj1, hrj⟩
              rw [hrj] at hmj
              simp only [Option.some.injEq, Prod.mk.injEq] at hmj
              rintro ⟨_, hMnil⟩
              rw [← hmj.2.1] at hMnil
              cases rj with
              | zero => omega
              | succ _ => cases hMnil
          have hZ'_eq : Z' = List.replicate (2 * q + 2) 0 ++ (z0 :: Rs) :=
            bounce_det_eq (by omega) he1_all hno_e1 ⟨n_tot, hn_pos, hn_iter, hn_min⟩
          have hZ_eq : Z = List.replicate (2 * q - 1) 0 ++ ((z0 + 2) :: Rs) := by
            rw [hR] at h0Z_eq
            have h2q : 2 * q = (2 * q - 1) + 1 := by omega
            rw [h2q, List.replicate_succ, List.cons_append] at h0Z_eq
            exact (List.cons.inj h0Z_eq).2
          rw [hZ'_eq, hZ_eq]
          refine ⟨?_, ?_, ?_⟩
          · simp only [spanZ_rep, spanZDefWall]; omega
          · simp only [sum_rep0, List.sum_cons]; omega
          · intro h4
            have hq3 : 3 ≤ q := by
              cases hqc : q with
              | zero => omega
              | succ q1 =>
                cases q1 with
                | zero => rw [hqc] at h4; rcases h4 with ⟨t, ht⟩; cases ht
                | succ q2 =>
                  cases q2 with
                  | zero => rw [hqc] at h4; rcases h4 with ⟨t, ht⟩; cases ht
                  | succ _ => omega
            have hrep4 : 2 * q + 2 = 4 + (2 * q - 2) := by omega
            rw [hrep4, List.replicate_add, List.append_assoc]
            exact ⟨_, rfl⟩
  -- Deterministic 3-step D7+E1 bounce on 1 :: Zs
  have bounce_head1 : ∀ {Zs Z' : List ℕ},
      BounceStepDefWall (1 :: Zs) Z' → Z' = [0, 0, 0] ++ Zs ∧ spanZDefWall Z' = spanZDefWall (1 :: Zs) + 1 := by
    intro Zs Z' hb
    have hdet : iterStepDefWall 3 (true, [], 1 :: Zs) = some (true, [], [0, 0, 0] ++ Zs) := rfl
    have hno : ∀ j, 0 < j → j < 3 → ∀ b M1 Z1,
        iterStepDefWall j (true, [], 1 :: Zs) = some (b, M1, Z1) → ¬(b = true ∧ M1 = []) := by
      intro j hj0 hj3 b M1 Z1 hmj
      have hcases : j = 1 ∨ j = 2 := by omega
      rcases hcases with rfl | rfl
      · simp only [iterStepDefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hmj
        rintro ⟨hb, _⟩; rw [← hmj.1] at hb; cases hb
      · simp only [iterStepDefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hmj
        rintro ⟨_, hM⟩; rw [← hmj.2.1] at hM; cases hM
    have heq := bounce_det_eq (by decide) hdet hno hb
    refine ⟨heq, ?_⟩
    rw [heq]; simp only [List.cons_append, List.nil_append, spanZDefWall]; omega
  -- Helper: from (b0, [c0, 0, 0], V) with c0 in {2, 3}, completion to (true, [], Z_out) forces bBlkDefWall <+: Z_out
  have b00_forces_bBlk : ∀ {k : ℕ} {b0 : Bool} {c0 : ℕ} {V Z_out : List ℕ},
      2 ≤ c0 →
      iterStepDefWall k (b0, [c0, 0, 0], V) = some (true, [], Z_out) →
      (∀ j < k, ∀ bj Mj Zj, iterStepDefWall j (b0, [c0, 0, 0], V) = some (bj, Mj, Zj) → ¬(bj = true ∧ Mj = [])) →
      bBlkDefWall <+: Z_out := by
    intro k b0 c0 V Z_out hc2 hk hno
    have hinv : InvB00DefWall b0 [] c0 V :=
      ⟨by omega, fun ⟨_, _, h1⟩ => by omega, fun ⟨_, hbad, _⟩ => by cases hbad⟩
    have hnot1 : ¬(b0 = true ∧ ([] : List ℕ) = [] ∧ c0 = 1) := by rintro ⟨_, _, h1⟩; omega
    have hk' : iterStepDefWall k (b0, ([] : List ℕ) ++ [c0, 0, 0] ++ [], V) = some (true, [], Z_out) := by
      simpa only [List.nil_append, List.append_nil] using hk
    rcases bottom_b00_frame k b0 true [] [] [] V Z_out c0 hinv hnot1 (by simp) hk' with
      ⟨n1, hn1_le, Z_end, _, hhit, _⟩
    have hhit0 := hhit []
    simp only [List.nil_append, List.append_nil] at hhit0
    have h3 : iterStepDefWall (n1 + 3) (b0, [c0, 0, 0], V) =
        some (true, [], bBlkDefWall ++ Z_end) := by
      rw [iter_add n1 3 _ _ hhit0]; rfl
    if hlt : n1 + 3 < k then
      exfalso; exact hno (n1 + 3) hlt true [] (bBlkDefWall ++ Z_end) h3 ⟨rfl, rfl⟩
    else if hgt : k < n1 + 3 then
      have hcases : k = n1 ∨ k = n1 + 1 ∨ k = n1 + 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · rw [hhit0] at hk; simp at hk
      · rw [iter_add n1 1 _ _ hhit0] at hk; simp [iterStepDefWall, stepDefaultDefWall] at hk
      · rw [iter_add n1 2 _ _ hhit0] at hk; simp [iterStepDefWall, stepDefaultDefWall] at hk
    else
      have heq : k = n1 + 3 := by omega
      subst heq
      rw [h3] at hk
      simp only [Option.some.injEq, Prod.mk.injEq] at hk
      rw [← hk.2.2]
      exact ⟨Z_end, rfl⟩
  -- 4-Stage Pre-Shield Bound on BounceChainNoBDefWall
  have stage3_bound : ∀ {m : ℕ} {Z_a Z_m : List ℕ},
      [1, 1, 1] <+: Z_a → BounceChainNoBDefWall m Z_a Z_m →
      m ≤ 1 ∧ spanZDefWall Z_m ≤ spanZDefWall Z_a + 1 := by
    intro m Z_a Z_m ⟨V, hZa⟩ hch
    simp only [List.cons_append, List.nil_append] at hZa
    subst hZa
    cases m with
    | zero => rcases hch with ⟨_, rfl⟩; exact ⟨by omega, by omega⟩
    | succ m1 =>
      rcases hch with ⟨_, Z1, hb1, hch1⟩
      rcases bounce_head1 hb1 with ⟨rfl, hsp1⟩
      cases m1 with
      | zero => rcases hch1 with ⟨_, rfl⟩; exact ⟨by omega, by omega⟩
      | succ m2 =>
        exfalso
        rcases hch1 with ⟨_, Z2, hb2, hch2⟩
        have hnoB2 : ¬ (bBlkDefWall <+: Z2) := by
          cases m2 with
          | zero => exact hch2.1
          | succ _ => exact hch2.1
        rcases hb2 with ⟨n2, hn2_pos, hn2_iter, hn2_min⟩
        have h4 : iterStepDefWall 4 (true, [], ([0, 0, 0] : List ℕ) ++ (1 :: 1 :: V)) =
            some (false, [2, 0, 0], V) := rfl
        have hn2_gt4 : 4 < n2 := by
          have hle_bad : n2 ≤ 4 → False := by
            intro hle
            have hc : n2 = 1 ∨ n2 = 2 ∨ n2 = 3 ∨ n2 = 4 := by omega
            rcases hc with rfl | rfl | rfl | rfl <;>
              simp [iterStepDefWall, stepDefaultDefWall] at hn2_iter
          by_contra hng; exact hle_bad (by omega)
        rcases iter_split (j := 4) (by omega) hn2_iter with ⟨s4, hs4, hrem4⟩
        rw [h4] at hs4; simp only [Option.some.injEq] at hs4; subst hs4
        have hB := b00_forces_bBlk (by decide) hrem4 (fun j hj bj Mj Zj hmj => by
          apply hn2_min (4 + j) (by omega) (by omega) bj Mj Zj
          rw [iter_add 4 j _ _ h4]; exact hmj)
        exact hnoB2 hB
  have stage2_bound : ∀ {m : ℕ} {Z_a Z_m : List ℕ},
      [1, 1] <+: Z_a → BounceChainNoBDefWall m Z_a Z_m →
      m ≤ 3 ∧ spanZDefWall Z_m ≤ spanZDefWall Z_a + 2 := by
    intro m Z_a Z_m ⟨W₀, hZa⟩ hch
    simp only [List.cons_append, List.nil_append] at hZa
    subst hZa
    cases m with
    | zero => rcases hch with ⟨_, rfl⟩; exact ⟨by omega, by omega⟩
    | succ m1 =>
      rcases hch with ⟨_, Z1, hb1, hch1⟩
      rcases bounce_head1 hb1 with ⟨rfl, hsp1⟩
      cases m1 with
      | zero => rcases hch1 with ⟨_, rfl⟩; exact ⟨by omega, by omega⟩
      | succ m2 =>
        rcases hch1 with ⟨_, Z2, hb2, hch2⟩
        have hnoB2 : ¬ (bBlkDefWall <+: Z2) := by
          cases m2 with
          | zero => exact hch2.1
          | succ _ => exact hch2.1
        rcases hb2 with ⟨n2, hn2_pos, hn2_iter, hn2_min⟩
        have h3 : iterStepDefWall 3 (true, [], ([0, 0, 0] : List ℕ) ++ (1 :: W₀)) =
            some (false, [0, 0], 1 :: W₀) := rfl
        have hn2_gt3 : 3 < n2 := by
          by_contra hng
          have hc : n2 = 1 ∨ n2 = 2 ∨ n2 = 3 := by omega
          rcases hc with rfl | rfl | rfl <;>
            simp [iterStepDefWall, stepDefaultDefWall] at hn2_iter
        rcases iter_split (j := 3) (by omega) hn2_iter with ⟨s3, hs3, hrem3⟩
        rw [h3] at hs3; simp only [Option.some.injEq] at hs3; subst hs3
        cases hr3 : n2 - 3 with
        | zero => omega
        | succ r3 =>
          rw [hr3] at hrem3
          have b00_contra : ∀ (b4 : Bool) (c4 : ℕ) (V4 : List ℕ),
              2 ≤ c4 →
              stepDefaultDefWall (false, [0, 0], 1 :: W₀) = some (b4, [c4, 0, 0], V4) → False := by
            intro b4 c4 V4 hc4 hs4
            simp only [iterStepDefWall, hs4] at hrem3
            have h4 : iterStepDefWall 4 (true, [], ([0, 0, 0] : List ℕ) ++ (1 :: W₀)) =
                some (b4, [c4, 0, 0], V4) := by
              rw [iter_add 3 1 _ _ h3]; simp only [iterStepDefWall, hs4]
            have hB := b00_forces_bBlk hc4 hrem3 (fun j hj bj Mj Zj hmj => by
              apply hn2_min (4 + j) (by omega) (by omega) bj Mj Zj
              rw [iter_add 4 j _ _ h4]; exact hmj)
            exact hnoB2 hB
          cases W₀ with
          | nil => simp [iterStepDefWall, stepDefaultDefWall] at hrem3
          | cons w0 Ws =>
            cases w0 with
            | zero =>
              cases Ws with
              | nil => simp [iterStepDefWall, stepDefaultDefWall] at hrem3
              | cons w1 Zs =>
                cases w1 with
                | succ _ => simp [iterStepDefWall, stepDefaultDefWall] at hrem3
                | zero =>
                  have h7 : iterStepDefWall 7 (true, [], ([0, 0, 0] : List ℕ) ++ (1 :: 0 :: 0 :: Zs)) =
                      some (true, [], [1, 1, 1] ++ push0ZWall Zs) := rfl
                  have hno7 : ∀ j, 0 < j → j < 7 → ∀ b M1 Z1,
                      iterStepDefWall j (true, [], ([0, 0, 0] : List ℕ) ++ (1 :: 0 :: 0 :: Zs)) =
                        some (b, M1, Z1) → ¬(b = true ∧ M1 = []) := by
                    intro j hj0 hj7 b M1 Z1 hmj
                    have hc : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
                    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
                      simp [iterStepDefWall, stepDefaultDefWall] at hmj <;>
                      rintro ⟨rfl, rfl⟩ <;> simp at hmj
                  have hZ2_eq : Z2 = [1, 1, 1] ++ push0ZWall Zs :=
                    bounce_det_eq (by decide) h7 hno7 ⟨n2, hn2_pos, hn2_iter, hn2_min⟩
                  rw [hZ2_eq] at hch2
                  rcases stage3_bound ⟨push0ZWall Zs, rfl⟩ hch2 with ⟨hm2_le, hst3⟩
                  have hp := spanZ_push0_le Zs
                  simp only [List.cons_append, List.nil_append, spanZDefWall] at hst3 ⊢
                  exact ⟨by omega, by omega⟩
            | succ w0' =>
              cases w0' with
              | zero => exact False.elim (b00_contra false 2 Ws (by decide) rfl)
              | succ w0'' =>
                cases w0'' with
                | zero => exact False.elim (b00_contra true 2 (0 :: Ws) (by decide) rfl)
                | succ z1 => exact False.elim (b00_contra false 3 (z1 :: Ws) (by decide) rfl)
  have stage1_bound : ∀ (m : ℕ) {Z_a Z_m : List ℕ},
      [0, 0, 0, 0] <+: Z_a → BounceChainNoBDefWall m Z_a Z_m →
      m ≤ Z_a.sum + 2 ∧ spanZDefWall Z_m ≤ spanZDefWall Z_a + Z_a.sum + 1 := by
    intro m
    induction m with
    | zero =>
      intro Z_a Z_m _ hch
      rcases hch with ⟨_, rfl⟩; exact ⟨by omega, by omega⟩
    | succ m1 ih =>
      intro Z_a Z_m h4 hch
      rcases hch with ⟨_, Z1, hb1, hch1⟩
      rcases bounce_classify hb1 with ⟨hsp1, hsum1, h4_pres⟩ | ⟨hsp1, W₀, hZ1_eq, _⟩
      · rcases ih (h4_pres h4) hch1 with ⟨hm1_le, ih1⟩
        exact ⟨by omega, by omega⟩
      · rcases h4 with ⟨Zr, hZa⟩
        have hq2 : 2 ≤ (splitPairsDefWall (0 :: Z_a)).1 := by
          rw [← hZa]
          simp only [List.cons_append, List.nil_append, splitPairsDefWall]
          omega
        set q := (splitPairsDefWall (0 :: Z_a)).1
        have h3pref : [1, 1, 1] <+: Z1 := by
          have hq_eq : q + 1 = 3 + (q - 2) := by omega
          rw [hZ1_eq, hq_eq, List.replicate_add, List.append_assoc]
          exact ⟨_, rfl⟩
        rcases stage3_bound h3pref hch1 with ⟨hm1_le, hst3⟩
        exact ⟨by omega, by omega⟩
  have stage0_bound : ∀ (m : ℕ) {Z₀ Z_m : List ℕ},
      BounceChainNoBDefWall m Z₀ Z_m →
      m ≤ spanZDefWall Z₀ + 2 * Z₀.sum + 6 ∧
        spanZDefWall Z_m ≤ 2 * spanZDefWall Z₀ + 2 * Z₀.sum + 3 := by
    intro m
    induction m with
    | zero =>
      intro Z₀ Z_m hch
      rcases hch with ⟨_, rfl⟩; exact ⟨by omega, by omega⟩
    | succ m1 ih =>
      intro Z₀ Z_m hch
      rcases hch with ⟨_, Z1, hb1, hch1⟩
      rcases bounce_classify hb1 with ⟨hsp1, hsum1, _⟩ | ⟨hsp1, W₀, hZ1_eq, hq0_spec⟩
      · rcases ih hch1 with ⟨hm1_le, ih1⟩
        exact ⟨by omega, by omega⟩
      · set q := (splitPairsDefWall (0 :: Z₀)).1
        if hq2 : 2 ≤ q then
          have h3pref : [1, 1, 1] <+: Z1 := by
            have hq_eq : q + 1 = 3 + (q - 2) := by omega
            rw [hZ1_eq, hq_eq, List.replicate_add, List.append_assoc]
            exact ⟨_, rfl⟩
          rcases stage3_bound h3pref hch1 with ⟨hm1_le, hst3⟩
          exact ⟨by omega, by omega⟩
        else if hq1 : q = 1 then
          have h2pref : [1, 1] <+: Z1 := by
            rw [hZ1_eq, hq1]
            exact ⟨W₀, rfl⟩
          rcases stage2_bound h2pref hch1 with ⟨hm1_le, hst2⟩
          exact ⟨by omega, by omega⟩
        else
          have hq0 : q = 0 := by omega
          rcases hq0_spec hq0 with ⟨R', hW0⟩
          have hZ1_00 : Z1 = 1 :: 0 :: 0 :: R' := by
            rw [hZ1_eq, hq0, hW0]; rfl
          cases m1 with
          | zero =>
            rcases hch1 with ⟨_, rfl⟩; exact ⟨by omega, by omega⟩
          | succ m2 =>
            rcases hch1 with ⟨_, Z2, hb2, hch2⟩
            rw [hZ1_00] at hb2
            rcases bounce_head1 hb2 with ⟨hZ2_eq, hsp2⟩
            have h4pref : [0, 0, 0, 0] <+: Z2 := by
              rw [hZ2_eq]; exact ⟨0 :: R', rfl⟩
            rcases stage1_bound m2 h4pref hch2 with ⟨hm2_le, hst1⟩
            have hsum2 := spanZ_ge_sum Z2
            rw [← hZ1_00] at hsp2
            exact ⟨by omega, by omega⟩
  have noB_last : ∀ (m : ℕ) {Z₀ Z_m : List ℕ},
      BounceChainNoBDefWall m Z₀ Z_m → ¬ (bBlkDefWall <+: Z_m) := by
    intro m
    induction m with
    | zero => intro Z₀ Z_m ⟨hno, rfl⟩; exact hno
    | succ m1 ih => intro Z₀ Z_m ⟨_, _, _, hch1⟩; exact ih hch1
  have split_first_B : ∀ (m : ℕ) (Z₀ Z_m : List ℕ),
      BounceChainDefWall m Z₀ Z_m →
      BounceChainNoBDefWall m Z₀ Z_m ∨
      (bBlkDefWall <+: Z₀ ∧ BounceChainDefWall m Z₀ Z_m) ∨
      ∃ (m1 r : ℕ) (Z_prev Z_ent : List ℕ),
        m = m1 + 1 + r ∧
        BounceChainNoBDefWall m1 Z₀ Z_prev ∧
        BounceStepDefWall Z_prev Z_ent ∧
        bBlkDefWall <+: Z_ent ∧
        BounceChainDefWall r Z_ent Z_m := by
    intro m
    induction m with
    | zero =>
      intro Z₀ Z_m hch
      by_cases hB : bBlkDefWall <+: Z₀
      · exact Or.inr (Or.inl ⟨hB, hch⟩)
      · exact Or.inl ⟨hB, hch⟩
    | succ m' ih =>
      intro Z₀ Z_m ⟨Z1, hb1, hch1⟩
      by_cases hB0 : bBlkDefWall <+: Z₀
      · exact Or.inr (Or.inl ⟨hB0, ⟨Z1, hb1, hch1⟩⟩)
      · rcases ih Z1 Z_m hch1 with hno1 | ⟨hB1, hch1'⟩ | ⟨m1, r, Z_prev, Z_ent, hm_eq, hno1, hb_ent, hB_ent, hrem⟩
        · exact Or.inl ⟨hB0, Z1, hb1, hno1⟩
        · exact Or.inr (Or.inr ⟨0, m', Z₀, Z1, by omega, ⟨hB0, rfl⟩, hb1, hB1, hch1'⟩)
        · exact Or.inr (Or.inr ⟨m1 + 1, r, Z_prev, Z_ent, by omega, ⟨hB0, Z1, hb1, hno1⟩, hb_ent, hB_ent, hrem⟩)
  have s1_part2 : ∀ (m : ℕ) (Z₀ Z_m : List ℕ),
      BounceChainDefWall m Z₀ Z_m →
      (m ≤ 3 * spanZDefWall Z₀ + 6 ∧
        ¬ (bBlkDefWall <+: Z_m) ∧ spanZDefWall Z_m ≤ 4 * spanZDefWall Z₀ + 3) ∨
      ∃ (m1 r : ℕ) (Z_ent : List ℕ),
        m = m1 + r ∧
        m1 ≤ 3 * spanZDefWall Z₀ + 7 ∧
        bBlkDefWall <+: Z_ent ∧
        spanZDefWall Z_ent ≤ 4 * spanZDefWall Z₀ + 4 ∧
        BounceChainDefWall r Z_ent Z_m := by
    intro m Z₀ Z_m hch
    have hsum0 := spanZ_ge_sum Z₀
    rcases split_first_B m Z₀ Z_m hch with hno | ⟨hB0, hch0⟩ | ⟨m1, r, Z_prev, Z_ent, hm_eq, hno1, hb_ent, hB_ent, hrem⟩
    · left
      rcases stage0_bound m hno with ⟨hm_le, hst0⟩
      exact ⟨by omega, noB_last m hno, by omega⟩
    · right
      exact ⟨0, m, Z₀, by omega, by omega, hB0, by omega, hch0⟩
    · right
      rcases stage0_bound m1 hno1 with ⟨hm1_le, hst0⟩
      have hsp_ent : spanZDefWall Z_ent ≤ spanZDefWall Z_prev + 1 := by
        rcases bounce_classify hb_ent with ⟨heq, _, _⟩ | ⟨hle, _⟩ <;> omega
      exact ⟨m1 + 1, r, Z_ent, by omega, by omega, hB_ent, by omega, hrem⟩
  -- Helpers for [s2]
  have spanZ_repBBlk : ∀ (d : ℕ) (W : List ℕ),
      spanZDefWall (repBBlkDefWall d W) = 9 * d + spanZDefWall W := by
    intro d
    induction d with
    | zero => intro W; simp [repBBlkDefWall]
    | succ d ih =>
      intro W
      simp only [repBBlkDefWall, bBlkDefWall, List.cons_append, List.nil_append, spanZDefWall, ih]
      omega
  have repBBlk_add : ∀ (a b : ℕ) (W : List ℕ),
      repBBlkDefWall a (repBBlkDefWall b W) = repBBlkDefWall (a + b) W := by
    intro a
    induction a with
    | zero => intro b W; simp [repBBlkDefWall]
    | succ a ih =>
      intro b W
      rw [Nat.succ_add]
      simp only [repBBlkDefWall, ih]
  have stripBBlk_spec : ∀ (fuel : ℕ) (W : List ℕ), W.length ≤ fuel →
      W = repBBlkDefWall (stripBBlkAuxDefWall fuel W).1 (stripBBlkAuxDefWall fuel W).2 ∧
      ¬ (bBlkDefWall <+: (stripBBlkAuxDefWall fuel W).2) := by
    intro fuel
    induction fuel with
    | zero =>
      intro W hlen
      cases W with
      | nil => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
      | cons _ _ => simp at hlen
    | succ fuel ih =>
      intro W hlen
      cases W with
      | nil => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
      | cons z0 W1 =>
        cases z0 with
        | zero => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
        | succ z0' =>
          cases z0' with
          | succ _ => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
          | zero =>
            cases W1 with
            | nil => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
            | cons z1 W2 =>
              cases z1 with
              | zero => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
              | succ z1' =>
                cases z1' with
                | succ _ => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
                | zero =>
                  cases W2 with
                  | nil => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
                  | cons z2 W3 =>
                    cases z2 with
                    | zero => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
                    | succ z2' =>
                      cases z2' with
                      | succ _ => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
                      | zero =>
                        cases W3 with
                        | nil => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
                        | cons z3 W4 =>
                          cases z3 with
                          | succ _ => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
                          | zero =>
                            cases W4 with
                            | nil => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
                            | cons z4 W5 =>
                              cases z4 with
                              | succ _ => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
                              | zero =>
                                cases W5 with
                                | nil => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
                                | cons z5 rest =>
                                  cases z5 with
                                  | succ _ => exact ⟨rfl, by rintro ⟨t, ht⟩; cases ht⟩
                                  | zero =>
                                    simp only [List.length_cons] at hlen
                                    rcases ih rest (by omega) with ⟨heq_r, hno_r⟩
                                    have hrec : stripBBlkAuxDefWall (fuel + 1) (1 :: 1 :: 1 :: 0 :: 0 :: 0 :: rest) =
                                        ((stripBBlkAuxDefWall fuel rest).1 + 1, (stripBBlkAuxDefWall fuel rest).2) := rfl
                                    rw [hrec]
                                    refine ⟨?_, hno_r⟩
                                    dsimp only
                                    simp only [repBBlkDefWall, bBlkDefWall, List.cons_append, List.nil_append]
                                    exact congrArg (fun X => 1 :: 1 :: 1 :: 0 :: 0 :: 0 :: X) heq_r
  have rep0100_comm : ∀ (d : ℕ) (M_bot : List ℕ),
      rep0100DefWall d ++ ([0, 1, 0, 0] ++ M_bot) = [0, 1, 0, 0] ++ (rep0100DefWall d ++ M_bot) := by
    intro d
    induction d with
    | zero => intro M_bot; rfl
    | succ d ih =>
      intro M_bot
      simp only [rep0100DefWall, List.cons_append, List.nil_append]
      exact congrArg (fun X => 0 :: 1 :: 0 :: 0 :: X) (ih M_bot)
  have inflow_one : ∀ (M_bot W : List ℕ),
      iterStepDefWall 9 (false, [0, 2, 0, 0] ++ M_bot, 0 :: (bBlkDefWall ++ W)) =
        some (false, [0, 2, 0, 0] ++ ([0, 1, 0, 0] ++ M_bot), 0 :: W) ∧
      (∀ j < 9, ∀ b1 M1 Z1,
        iterStepDefWall j (false, [0, 2, 0, 0] ++ M_bot, 0 :: (bBlkDefWall ++ W)) = some (b1, M1, Z1) →
        M1 ≠ []) := by
    intro M_bot W
    refine ⟨rfl, ?_⟩
    intro j hj b1 M1 Z1 hmj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [bBlkDefWall, iterStepDefWall, stepDefaultDefWall] at hmj <;>
      rcases hmj with ⟨_, rfl, _⟩ <;> simp
  have inflow_iter : ∀ (d : ℕ) (M_bot W : List ℕ),
      iterStepDefWall (9 * d) (false, [0, 2, 0, 0] ++ M_bot, 0 :: repBBlkDefWall d W) =
        some (false, [0, 2, 0, 0] ++ (rep0100DefWall d ++ M_bot), 0 :: W) ∧
      (∀ j < 9 * d, ∀ b1 M1 Z1,
        iterStepDefWall j (false, [0, 2, 0, 0] ++ M_bot, 0 :: repBBlkDefWall d W) = some (b1, M1, Z1) →
        M1 ≠ []) := by
    intro d
    induction d with
    | zero =>
      intro M_bot W
      exact ⟨rfl, fun _ hj => by omega⟩
    | succ d ih =>
      intro M_bot W
      have hmul : 9 * (d + 1) = 9 + 9 * d := by omega
      rcases inflow_one M_bot (repBBlkDefWall d W) with ⟨h9, hno9⟩
      rcases ih ([0, 1, 0, 0] ++ M_bot) W with ⟨hd, hnod⟩
      refine ⟨?_, ?_⟩
      · rw [hmul, repBBlkDefWall, iter_add 9 (9 * d) _ _ h9, hd, rep0100_comm]
        rfl
      · intro j hj b1 M1 Z1 hmj
        rw [repBBlkDefWall] at hmj
        if hj9 : j < 9 then
          exact hno9 j hj9 b1 M1 Z1 hmj
        else
          have heq : j = 9 + (j - 9) := by omega
          rw [heq, iter_add 9 (j - 9) _ _ h9] at hmj
          exact hnod (j - 9) (by omega) b1 M1 Z1 hmj
  have outflow_one : ∀ (M_bot W : List ℕ),
      iterStepDefWall 7 (true, [1, 0, 0] ++ ([0, 1, 0, 0] ++ M_bot), 0 :: 0 :: 0 :: W) =
        some (true, [1, 0, 0] ++ M_bot, 0 :: 0 :: 0 :: (bBlkDefWall ++ W)) ∧
      (∀ j < 7, ∀ b1 M1 Z1,
        iterStepDefWall j (true, [1, 0, 0] ++ ([0, 1, 0, 0] ++ M_bot), 0 :: 0 :: 0 :: W) = some (b1, M1, Z1) →
        M1 ≠ []) := by
    intro M_bot W
    refine ⟨rfl, ?_⟩
    intro j hj b1 M1 Z1 hmj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [iterStepDefWall, stepDefaultDefWall] at hmj <;>
      rcases hmj with ⟨_, rfl, _⟩ <;> simp
  have outflow_iter : ∀ (d : ℕ) (M_bot W : List ℕ),
      iterStepDefWall (7 * d) (true, [1, 0, 0] ++ (rep0100DefWall d ++ M_bot), 0 :: 0 :: 0 :: W) =
        some (true, [1, 0, 0] ++ M_bot, 0 :: 0 :: 0 :: repBBlkDefWall d W) ∧
      (∀ j < 7 * d, ∀ b1 M1 Z1,
        iterStepDefWall j (true, [1, 0, 0] ++ (rep0100DefWall d ++ M_bot), 0 :: 0 :: 0 :: W) = some (b1, M1, Z1) →
        M1 ≠ []) := by
    intro d
    induction d with
    | zero =>
      intro M_bot W
      exact ⟨rfl, fun _ hj => by omega⟩
    | succ d ih =>
      intro M_bot W
      have hmul : 7 * (d + 1) = 7 + 7 * d := by omega
      have hhead : rep0100DefWall (d + 1) ++ M_bot = [0, 1, 0, 0] ++ (rep0100DefWall d ++ M_bot) := rfl
      rcases outflow_one (rep0100DefWall d ++ M_bot) W with ⟨h7, hno7⟩
      rcases ih M_bot (bBlkDefWall ++ W) with ⟨hd, hnod⟩
      have hrep_comm : ∀ (m : ℕ) (X : List ℕ), repBBlkDefWall m (bBlkDefWall ++ X) = bBlkDefWall ++ repBBlkDefWall m X := by
        intro m
        induction m with
        | zero => intro X; rfl
        | succ m ihm => intro X; simp only [repBBlkDefWall, ihm]
      refine ⟨?_, ?_⟩
      · rw [hmul, hhead, iter_add 7 (7 * d) _ _ h7, hd, hrep_comm]
        rfl
      · intro j hj b1 M1 Z1 hmj
        rw [hhead] at hmj
        if hj7 : j < 7 then
          exact hno7 j hj7 b1 M1 Z1 hmj
        else
          have heq : j = 7 + (j - 7) := by omega
          rw [heq, iter_add 7 (j - 7) _ _ h7] at hmj
          exact hnod (j - 7) (by omega) b1 M1 Z1 hmj
  have s2_part12 : ∀ (k : ℕ) (U Z₁ : List ℕ),
      1 ≤ k → ¬ (bBlkDefWall <+: U) →
      BounceStepDefWall (repBBlkDefWall k U) Z₁ →
      spanZDefWall Z₁ = 9 * k + spanZDefWall U + 1 ∧
      (∀ Z₂ : List ℕ, BounceStepDefWall Z₁ Z₂ →
        ∃ (U' : List ℕ) (dk : ℕ) (isDeep : Bool),
          TCoreStepDefWall U U' dk isDeep ∧ Z₂ = repBBlkDefWall (k + dk) U') := by
    intro k U Z₁ hk1 hnoB_U hb1
    cases k with
    | zero => omega
    | succ d =>
      have hrep_head : repBBlkDefWall (d + 1) U = 1 :: (1 :: 1 :: 0 :: 0 :: 0 :: repBBlkDefWall d U) := rfl
      rw [hrep_head] at hb1
      rcases bounce_head1 hb1 with ⟨hZ1_eq, hsp1⟩
      rw [← hrep_head, spanZ_repBBlk] at hsp1
      refine ⟨by omega, fun Z₂ hb2 => ?_⟩
      rcases hb2 with ⟨n2, hn2_pos, hn2_iter, hn2_min⟩
      have h5 : iterStepDefWall 5 (true, [], Z₁) =
          some (false, [0, 2, 0, 0] ++ [], 0 :: repBBlkDefWall d U) := by
        rw [hZ1_eq]; rfl
      have hno5 : ∀ j, 0 < j → j ≤ 5 → ∀ bj Mj Zj,
          iterStepDefWall j (true, [], Z₁) = some (bj, Mj, Zj) → ¬(bj = true ∧ Mj = []) := by
        intro j hj0 hj5 bj Mj Zj hmj
        rw [hZ1_eq] at hmj
        have hc : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl <;>
          simp [iterStepDefWall, stepDefaultDefWall] at hmj <;>
          rintro ⟨rfl, rfl⟩ <;> simp at hmj
      rcases inflow_iter d [] U with ⟨hin_d, hno_in_d⟩
      simp only [List.append_nil] at h5 hin_d hno_in_d
      have h_in_tot : iterStepDefWall (5 + 9 * d) (true, [], Z₁) =
          some (false, [0, 2, 0, 0] ++ rep0100DefWall d, 0 :: U) := by
        rw [iter_add 5 (9 * d) _ _ h5]; exact hin_d
      have hno_in_tot : ∀ j, 0 < j → j ≤ 5 + 9 * d → ∀ bj Mj Zj,
          iterStepDefWall j (true, [], Z₁) = some (bj, Mj, Zj) → ¬(bj = true ∧ Mj = []) := by
        intro j hj0 hjle bj Mj Zj hmj
        if hj5 : j ≤ 5 then
          exact hno5 j hj0 hj5 bj Mj Zj hmj
        else
          have heq : j = 5 + (j - 5) := by omega
          rw [heq, iter_add 5 (j - 5) _ _ h5] at hmj
          if hlt : j - 5 < 9 * d then
            have hne := hno_in_d (j - 5) hlt bj Mj Zj hmj
            rintro ⟨_, hM⟩; exact hne hM
          else
            have heqd : j - 5 = 9 * d := by omega
            rw [heqd, hin_d] at hmj
            simp only [Option.some.injEq, Prod.mk.injEq] at hmj
            rintro ⟨hb, _⟩; rw [← hmj.1] at hb; cases hb
      have hn2_gt : 5 + 9 * d < n2 := by
        by_contra hle
        exact hno_in_tot n2 hn2_pos (by omega) true [] Z₂ hn2_iter ⟨rfl, rfl⟩
      rcases iter_split (j := 5 + 9 * d) (by omega) hn2_iter with ⟨sin, hsin, hrem_in⟩
      rw [h_in_tot] at hsin; simp only [Option.some.injEq] at hsin; subst hsin
      have hinv0 : InvB00DefWall false [0] 2 (0 :: U) :=
        ⟨by decide, fun ⟨_, hbad, _⟩ => (by cases hbad), fun ⟨hb, _⟩ => (by cases hb)⟩
      have hnot1_0 : ¬(false = true ∧ ([0] : List ℕ) = [] ∧ 2 = 1) := fun ⟨hb, _⟩ => by cases hb
      have hrem_in' : iterStepDefWall (n2 - (5 + 9 * d)) (false, [0] ++ [2, 0, 0] ++ rep0100DefWall d, 0 :: U) =
          some (true, [], Z₂) := by simpa only [List.cons_append, List.nil_append] using hrem_in
      rcases bottom_b00_frame (n2 - (5 + 9 * d)) false true [0] (rep0100DefWall d) [] (0 :: U) Z₂ 2
          hinv0 hnot1_0 (by simp) hrem_in' with ⟨n_core, hnc_le, Z_end, hnc_pos, hhit_all, hmid_all⟩
      have hhit_nil : iterStepDefWall n_core (false, [0, 2, 0, 0], 0 :: U) =
          some (true, [1, 0, 0], 0 :: 0 :: 0 :: Z_end) := by
        simpa only [List.cons_append, List.nil_append, List.append_nil] using hhit_all []
      have hhit_rep : iterStepDefWall n_core (false, [0, 2, 0, 0] ++ rep0100DefWall d, 0 :: U) =
          some (true, [1, 0, 0] ++ rep0100DefWall d, 0 :: 0 :: 0 :: Z_end) := by
        simpa only [List.cons_append, List.nil_append] using hhit_all (rep0100DefWall d)
      have hmin_core : ∀ j < n_core, ∀ b_j M_j Z_j,
          iterStepDefWall j (false, [0, 2, 0, 0], 0 :: U) = some (b_j, M_j, Z_j) →
          ¬(b_j = true ∧ M_j = [1, 0, 0]) := by
        intro j hj b_j M_j Z_j hmj
        rcases hmid_all j hj with ⟨bj', Mcj, cj, Zj', hnotj, hallj⟩
        have hj0 := hallj []
        simp only [List.cons_append, List.nil_append, List.append_nil] at hj0
        rw [hj0] at hmj
        simp only [Option.some.injEq, Prod.mk.injEq] at hmj
        rcases hmj with ⟨rfl, hMeq, _⟩
        rintro ⟨rfl, h100⟩
        rw [← hMeq] at h100
        have hlen := congrArg List.length h100
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hMc_nil : Mcj = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hMc_nil
        simp only [List.nil_append, List.cons.injEq] at h100
        exact hnotj ⟨rfl, rfl, h100.1⟩
      rcases outflow_iter d [] Z_end with ⟨hout_d, hno_out_d⟩
      simp only [List.append_nil] at hout_d hno_out_d
      have h3_end : iterStepDefWall 3 (true, [1, 0, 0], 0 :: 0 :: 0 :: repBBlkDefWall d Z_end) =
          some (true, [], repBBlkDefWall (d + 1) Z_end) := rfl
      have htot_b2 : iterStepDefWall ((5 + 9 * d) + n_core + (7 * d) + 3) (true, [], Z₁) =
          some (true, [], repBBlkDefWall (d + 1) Z_end) := by
        have hA : iterStepDefWall ((5 + 9 * d) + n_core) (true, [], Z₁) =
            some (true, [1, 0, 0] ++ rep0100DefWall d, 0 :: 0 :: 0 :: Z_end) := by
          rw [iter_add (5 + 9 * d) n_core _ _ h_in_tot]; exact hhit_rep
        have hB : iterStepDefWall ((5 + 9 * d) + n_core + 7 * d) (true, [], Z₁) =
            some (true, [1, 0, 0], 0 :: 0 :: 0 :: repBBlkDefWall d Z_end) := by
          rw [iter_add ((5 + 9 * d) + n_core) (7 * d) _ _ hA]; exact hout_d
        rw [iter_add ((5 + 9 * d) + n_core + 7 * d) 3 _ _ hB]; exact h3_end
      have hno_tot_b2 : ∀ j, 0 < j → j < (5 + 9 * d) + n_core + (7 * d) + 3 → ∀ bj Mj Zj,
          iterStepDefWall j (true, [], Z₁) = some (bj, Mj, Zj) → ¬(bj = true ∧ Mj = []) := by
        intro j hj0 hjlt bj Mj Zj hmj
        if hj1 : j ≤ 5 + 9 * d then
          exact hno_in_tot j hj0 hj1 bj Mj Zj hmj
        else if hj2 : j < (5 + 9 * d) + n_core then
          have heq : j = (5 + 9 * d) + (j - (5 + 9 * d)) := by omega
          rw [heq, iter_add (5 + 9 * d) _ _ _ h_in_tot] at hmj
          rcases hmid_all (j - (5 + 9 * d)) (by omega) with ⟨bj', Mcj, cj, Zj', _, hallj⟩
          have hjr := hallj (rep0100DefWall d)
          simp only [List.cons_append, List.nil_append] at hjr hmj
          rw [hjr] at hmj
          simp only [Option.some.injEq, Prod.mk.injEq] at hmj
          rintro ⟨_, hM⟩
          rw [← hmj.2.1] at hM
          have hlen := congrArg List.length hM
          simp [List.length_append] at hlen
        else if hj3 : j < (5 + 9 * d) + n_core + 7 * d then
          have hA : iterStepDefWall ((5 + 9 * d) + n_core) (true, [], Z₁) =
              some (true, [1, 0, 0] ++ rep0100DefWall d, 0 :: 0 :: 0 :: Z_end) := by
            rw [iter_add (5 + 9 * d) n_core _ _ h_in_tot]; exact hhit_rep
          have heq : j = ((5 + 9 * d) + n_core) + (j - ((5 + 9 * d) + n_core)) := by omega
          rw [heq, iter_add ((5 + 9 * d) + n_core) _ _ _ hA] at hmj
          have hne := hno_out_d (j - ((5 + 9 * d) + n_core)) (by omega) bj Mj Zj hmj
          rintro ⟨_, hM⟩; exact hne hM
        else
          have hB : iterStepDefWall ((5 + 9 * d) + n_core + 7 * d) (true, [], Z₁) =
              some (true, [1, 0, 0], 0 :: 0 :: 0 :: repBBlkDefWall d Z_end) := by
            have hA : iterStepDefWall ((5 + 9 * d) + n_core) (true, [], Z₁) =
                some (true, [1, 0, 0] ++ rep0100DefWall d, 0 :: 0 :: 0 :: Z_end) := by
              rw [iter_add (5 + 9 * d) n_core _ _ h_in_tot]; exact hhit_rep
            rw [iter_add ((5 + 9 * d) + n_core) (7 * d) _ _ hA]; exact hout_d
          have heq : j = ((5 + 9 * d) + n_core + 7 * d) + (j - ((5 + 9 * d) + n_core + 7 * d)) := by omega
          rw [heq, iter_add _ _ _ _ hB] at hmj
          have hc : j - ((5 + 9 * d) + n_core + 7 * d) = 0 ∨
                    j - ((5 + 9 * d) + n_core + 7 * d) = 1 ∨
                    j - ((5 + 9 * d) + n_core + 7 * d) = 2 := by omega
          rcases hc with hd0 | hd1 | hd2
          · rw [hd0] at hmj; simp [iterStepDefWall] at hmj
            rintro ⟨_, hM⟩; rw [← hmj.2.1] at hM; cases hM
          · rw [hd1] at hmj; simp [iterStepDefWall, stepDefaultDefWall] at hmj
            rintro ⟨_, hM⟩; rw [← hmj.2.1] at hM; cases hM
          · rw [hd2] at hmj; simp [iterStepDefWall, stepDefaultDefWall] at hmj
            rintro ⟨_, hM⟩; rw [← hmj.2.1] at hM; cases hM
      have hZ2_eq : Z₂ = repBBlkDefWall (d + 1) Z_end :=
        bounce_det_eq (by omega) htot_b2 hno_tot_b2 ⟨n2, hn2_pos, hn2_iter, hn2_min⟩
      rcases stripBBlk_spec Z_end.length Z_end (Nat.le_refl _) with ⟨hZend_eq, hnoB_U'⟩
      set dk := (stripBBlkAuxDefWall Z_end.length Z_end).1
      set U' := (stripBBlkAuxDefWall Z_end.length Z_end).2
      have hZ2_final : Z₂ = repBBlkDefWall (d + 1 + dk) U' := by
        rw [hZ2_eq, hZend_eq, repBBlk_add]
      by_cases hD : ∃ j < n_core, ∃ s_j,
          iterStepDefWall j (false, [0, 2, 0, 0], 0 :: U) = some s_j ∧
          isDeepMicroStepDefWall s_j = true
      · exact ⟨U', dk, true,
          ⟨hnoB_U, hnoB_U', n_core, Z_end, hnc_pos, hhit_nil, hZend_eq, hmin_core,
            ⟨fun _ => hD, fun _ => rfl⟩⟩,
          hZ2_final⟩
      · exact ⟨U', dk, false,
          ⟨hnoB_U, hnoB_U', n_core, Z_end, hnc_pos, hhit_nil, hZend_eq, hmin_core,
            ⟨fun h => Bool.noConfusion h, fun h => absurd h hD⟩⟩,
          hZ2_final⟩
  -- Part [s2](3): TCoreStepDefWall properties (3a), (3b), (3c), (3d)
  have lead_drop_spec : ∀ X : List ℕ,
      X = List.replicate (leadZerosDefWall X) 0 ++ dropZerosDefWall X ∧
      ∀ Y, dropZerosDefWall X ≠ 0 :: Y := by
    intro X
    induction X with
    | nil => exact ⟨rfl, fun _ h => by cases h⟩
    | cons x xs ih =>
      cases x with
      | zero =>
        refine ⟨?_, ih.2⟩
        simp only [leadZerosDefWall, dropZerosDefWall]
        rw [Nat.add_comm _ 1, List.replicate_add, List.replicate_succ, List.replicate_zero,
          List.cons_append, List.nil_append]
        exact congrArg (0 :: ·) ih.1
      | succ d => exact ⟨rfl, fun _ h => by cases h⟩
  have deep_on_one : ∀ (M_mid Zs1 : List ℕ) (s_next : Bool × List ℕ × List ℕ),
      stepDefaultDefWall (false, M_mid, 1 :: Zs1) = some s_next →
      isDeepMicroStepDefWall (false, M_mid, 1 :: Zs1) = true ∧
      ∃ b1 m1 Z1, 1 ≤ m1 ∧ s_next = (b1, [m1] ++ M_mid, Z1) := by
    intro M_mid Zs1 s_next hs
    cases Zs1 with
    | nil => cases hs
    | cons a Zs2 =>
      cases a with
      | zero =>
        cases Zs2 with
        | nil => cases hs
        | cons a2 Zs3 =>
          cases a2 with
          | succ _ => cases hs
          | zero =>
            simp only [stepDefaultDefWall, Option.some.injEq] at hs
            subst hs
            refine ⟨?_, true, 1, push0ZWall Zs3, by decide, rfl⟩
            cases Zs3 <;> rfl
      | succ a' =>
        cases a' with
        | zero =>
          simp only [stepDefaultDefWall, Option.some.injEq] at hs; subst hs
          exact ⟨rfl, false, 2, Zs2, by decide, rfl⟩
        | succ a'' =>
          cases a'' with
          | zero =>
            simp only [stepDefaultDefWall, Option.some.injEq] at hs; subst hs
            exact ⟨rfl, true, 2, 0 :: Zs2, by decide, rfl⟩
          | succ z2 =>
            simp only [stepDefaultDefWall, Option.some.injEq] at hs; subst hs
            exact ⟨rfl, false, 3, z2 :: Zs2, by decide, rfl⟩
  have tcore_frame_and_det : ∀ {U Z_end : List ℕ} {n : ℕ},
      0 < n →
      iterStepDefWall n (false, [0, 2, 0, 0], 0 :: U) = some (true, [1, 0, 0], 0 :: 0 :: 0 :: Z_end) →
      (∀ j < n, ∀ b_j M_j Z_j,
        iterStepDefWall j (false, [0, 2, 0, 0], 0 :: U) = some (b_j, M_j, Z_j) →
        ¬(b_j = true ∧ M_j = [1, 0, 0])) →
      (∀ j < n, ∀ b_j M_j Z_j,
        iterStepDefWall j (false, [0, 2, 0, 0], 0 :: U) = some (b_j, M_j, Z_j) → 3 ≤ M_j.length) ∧
      (∀ {n0 : ℕ} {Z_det : List ℕ}, 0 < n0 →
        iterStepDefWall n0 (false, [0, 2, 0, 0], 0 :: U) = some (true, [1, 0, 0], 0 :: 0 :: 0 :: Z_det) →
        (∀ j < n0, ∀ b_j M_j Z_j,
          iterStepDefWall j (false, [0, 2, 0, 0], 0 :: U) = some (b_j, M_j, Z_j) →
          ¬(b_j = true ∧ M_j = [1, 0, 0])) →
        n = n0 ∧ Z_end = Z_det) := by
    intro U Z_end n hn_pos hn hmin
    have hinv0 : InvB00DefWall false [0] 2 (0 :: U) :=
      ⟨by decide, fun ⟨_, hbad, _⟩ => (by cases hbad), fun ⟨hb, _⟩ => (by cases hb)⟩
    have hnot1_0 : ¬(false = true ∧ ([0] : List ℕ) = [] ∧ 2 = 1) := fun ⟨hb, _⟩ => by cases hb
    have hn3 : iterStepDefWall (n + 3) (false, [0] ++ [2, 0, 0] ++ [], 0 :: U) =
        some (true, [], bBlkDefWall ++ Z_end) := by
      have h0 : iterStepDefWall n (false, [0] ++ [2, 0, 0] ++ [], 0 :: U) =
          some (true, [1, 0, 0], 0 :: 0 :: 0 :: Z_end) := by
        simpa only [List.cons_append, List.nil_append, List.append_nil] using hn
      rw [iter_add n 3 _ _ h0]; rfl
    rcases bottom_b00_frame (n + 3) false true [0] [] [] (0 :: U) (bBlkDefWall ++ Z_end) 2
        hinv0 hnot1_0 (by simp) hn3 with ⟨n1, _, Z_end1, _, hhit1, hmid1⟩
    have hhit1_0 : iterStepDefWall n1 (false, [0, 2, 0, 0], 0 :: U) =
        some (true, [1, 0, 0], 0 :: 0 :: 0 :: Z_end1) := by
      simpa only [List.cons_append, List.nil_append, List.append_nil] using hhit1 []
    have hn1_eq : n1 = n := by
      if hlt : n1 < n then
        exfalso; exact hmin n1 hlt true [1, 0, 0] (0 :: 0 :: 0 :: Z_end1) hhit1_0 ⟨rfl, rfl⟩
      else if hgt : n < n1 then
        exfalso
        rcases hmid1 n hgt with ⟨bj, Mcj, cj, Zj, hnotj, hallj⟩
        have hj0 := hallj []
        simp only [List.cons_append, List.nil_append, List.append_nil] at hj0
        rw [hn] at hj0
        simp only [Option.some.injEq, Prod.mk.injEq] at hj0
        rcases hj0 with ⟨hb, hMeq, _⟩
        have hlen := congrArg List.length hMeq
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hMc_nil : Mcj = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hMc_nil; subst hb
        simp only [List.nil_append, List.cons.injEq] at hMeq
        exact hnotj ⟨rfl, rfl, hMeq.1.symm⟩
      else omega
    rw [hn1_eq] at hmid1
    refine ⟨?_, ?_⟩
    · intro j hj b_j M_j Z_j hmj
      rcases hmid1 j hj with ⟨bj, Mcj, cj, Zj, _, hallj⟩
      have hj0 := hallj []
      simp only [List.cons_append, List.nil_append, List.append_nil] at hj0
      rw [hj0] at hmj
      simp only [Option.some.injEq, Prod.mk.injEq] at hmj
      rw [← hmj.2.1]; simp [List.length_append]
    · intro n0 Z_det _ hn0 hmin0
      if hlt1 : n < n0 then
        exfalso; exact hmin0 n hlt1 true [1, 0, 0] (0 :: 0 :: 0 :: Z_end) hn ⟨rfl, rfl⟩
      else if hlt2 : n0 < n then
        exfalso; exact hmin n0 hlt2 true [1, 0, 0] (0 :: 0 :: 0 :: Z_det) hn0 ⟨rfl, rfl⟩
      else
        have heq : n = n0 := by omega
        subst heq
        rw [hn] at hn0
        simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hn0
        exact ⟨rfl, hn0.2.2.2.2.2⟩
  -- Structural dichotomy for any core trajectory from (false, [0, 2, 0, 0], 0 :: U)
  have tcore_classify : ∀ {U Z_end : List ℕ} {n : ℕ},
      0 < n →
      iterStepDefWall n (false, [0, 2, 0, 0], 0 :: U) = some (true, [1, 0, 0], 0 :: 0 :: 0 :: Z_end) →
      (∀ j < n, ∀ b_j M_j Z_j,
        iterStepDefWall j (false, [0, 2, 0, 0], 0 :: U) = some (b_j, M_j, Z_j) →
        ¬(b_j = true ∧ M_j = [1, 0, 0])) →
      (∃ U_sh d0, shallowStepInternalDefWall U = some U_sh ∧ U_sh = 0 :: d0 ∧ Z_end = U_sh ∧
        ∀ j < n, ∀ sj, iterStepDefWall j (false, [0, 2, 0, 0], 0 :: U) = some sj →
          isDeepMicroStepDefWall sj = false) ∨
      (∃ j0 < n, ∃ sj0, iterStepDefWall j0 (false, [0, 2, 0, 0], 0 :: U) = some sj0 ∧
        isDeepMicroStepDefWall sj0 = true ∧
        ∃ b1 m1 s Z1, 1 ≤ m1 ∧ 1 ≤ s ∧ j0 + 1 ≤ n ∧
          iterStepDefWall (j0 + 1) (false, [0, 2, 0, 0], 0 :: U) =
            some (b1, [m1] ++ (List.replicate s 0 ++ [2, 0, 0]), Z1)) ∨
      (∃ j0 < n, ∃ sj0, iterStepDefWall j0 (false, [0, 2, 0, 0], 0 :: U) = some sj0 ∧
        isDeepMicroStepDefWall sj0 = true ∧
        ∃ b1 m1 p Z1, 1 ≤ m1 ∧ 3 ≤ p ∧ j0 + 1 ≤ n ∧
          iterStepDefWall (j0 + 1) (false, [0, 2, 0, 0], 0 :: U) =
            some (b1, [m1] ++ (List.replicate p 0 ++ [1, 0, 0]), Z1)) := by
    intro U Z_end n hn_pos hn hmin
    rcases tcore_frame_and_det hn_pos hn hmin with ⟨_, hdet_helper⟩
    have half1 :
        (∃ R1 n1, shallowHalf1DefWall U = some (leadZerosDefWall U, R1) ∧ n1 < n ∧
          iterStepDefWall n1 (false, [0, 2, 0, 0], 0 :: U) =
            some (false, [1, 0, 0], List.replicate (leadZerosDefWall U + 6) 0 ++ R1) ∧
          ∀ j < n1, ∀ sj, iterStepDefWall j (false, [0, 2, 0, 0], 0 :: U) = some sj →
            isDeepMicroStepDefWall sj = false) ∨
        (∃ j0 < n, ∃ sj0, iterStepDefWall j0 (false, [0, 2, 0, 0], 0 :: U) = some sj0 ∧
          isDeepMicroStepDefWall sj0 = true ∧
          ∃ b1 m1 s Z1, 1 ≤ m1 ∧ 1 ≤ s ∧ j0 + 1 ≤ n ∧
            iterStepDefWall (j0 + 1) (false, [0, 2, 0, 0], 0 :: U) =
              some (b1, [m1] ++ (List.replicate s 0 ++ [2, 0, 0]), Z1)) := by
      rcases lead_drop_spec U with ⟨hU_eq, hrest_nz⟩
      set L := leadZerosDefWall U
      set rest := dropZerosDefWall U
      if hLeven : L % 2 = 0 then
        set q := L / 2
        have hL_eq : L = 2 * q := by omega
        have h0U : 0 :: U = List.replicate (2 * q) 0 ++ (0 :: rest) := by
          rw [hU_eq, hL_eq, rep_zero_comm, List.replicate_succ, List.cons_append]
        rcases iter_D6 q [0, 2, 0, 0] (0 :: rest) with ⟨hd6, hd6_nd⟩
        have hd6' : iterStepDefWall q (false, [0, 2, 0, 0], 0 :: U) =
            some (false, List.replicate (q + 1) 0 ++ [2, 0, 0], 0 :: rest) := by
          rw [h0U, hd6, rep_zero_comm]
        have hq_lt : q < n := by
          by_contra hge
          have hle : n ≤ q := by omega
          if hnq : n = q then
            rw [hnq, hd6'] at hn; simp at hn
          else
            rw [h0U] at hn
            rcases hd6_nd n (by omega) with ⟨Mj, Rj, hmj, _⟩
            rw [hmj] at hn; simp at hn
        rcases iter_split (j := q) (by omega) hn with ⟨sq, hsq, hrem_q⟩
        rw [hd6'] at hsq; simp only [Option.some.injEq] at hsq; subst hsq
        cases hrq : n - q with
        | zero => omega
        | succ rq =>
          rw [hrq] at hrem_q
          cases hrest_c : rest with
          | nil => rw [hrest_c] at hrem_q; simp [iterStepDefWall, stepDefaultDefWall] at hrem_q
          | cons r0 Zs1 =>
            cases r0 with
            | zero => exfalso; exact hrest_nz Zs1 hrest_c
            | succ r0' =>
              cases r0' with
              | zero =>
                left
                have hsh1 : shallowHalf1DefWall U = some (L, Zs1) := by
                  unfold shallowHalf1DefWall; dsimp only
                  have hb : (L % 2 == 0) = true := by simp [hLeven]
                  rw [show leadZerosDefWall U = L from rfl, show dropZerosDefWall U = rest from rfl, hb, hrest_c]
                  rfl
                have hstep_d7 : iterStepDefWall (q + 1) (false, [0, 2, 0, 0], 0 :: U) =
                    some (true, List.replicate (q + 2) 0 ++ [2, 0, 0], 0 :: Zs1) := by
                  rw [iter_add q 1 _ _ hd6', hrest_c]
                  simp only [iterStepDefWall, stepDefaultDefWall, List.replicate_succ, List.cons_append]
                rcases iter_E1 (q + 2) [2, 0, 0] (0 :: Zs1) with ⟨he1, he1_mid⟩
                have he1_all : iterStepDefWall ((q + 1) + (q + 2)) (false, [0, 2, 0, 0], 0 :: U) =
                    some (true, [2, 0, 0], List.replicate (2 * (q + 2)) 0 ++ (0 :: Zs1)) := by
                  rw [iter_add (q + 1) (q + 2) _ _ hstep_d7]; exact he1
                have hn1_step : iterStepDefWall (((q + 1) + (q + 2)) + 1) (false, [0, 2, 0, 0], 0 :: U) =
                    some (false, [1, 0, 0], List.replicate (L + 6) 0 ++ Zs1) := by
                  rw [iter_add ((q + 1) + (q + 2)) 1 _ _ he1_all]
                  simp only [iterStepDefWall, stepDefaultDefWall]
                  have hrep : 0 :: (List.replicate (2 * (q + 2)) 0 ++ (0 :: Zs1)) =
                      List.replicate (L + 6) 0 ++ Zs1 := by
                    calc 0 :: (List.replicate (2 * (q + 2)) 0 ++ (0 :: Zs1))
                        = 0 :: (List.replicate (2 * (q + 2) + 1) 0 ++ Zs1) := by rw [rep_zero_comm]
                      _ = List.replicate ((2 * (q + 2) + 1) + 1) 0 ++ Zs1 := by rw [← List.cons_append, ← List.replicate_succ]
                      _ = List.replicate (L + 6) 0 ++ Zs1 := by congr 2; omega
                  rw [hrep]
                set n1 := ((q + 1) + (q + 2)) + 1
                have hn1_lt : n1 < n := by
                  by_contra hge
                  if hn_le1 : n ≤ q + 1 then
                    have hnq1 : n = q + 1 := by omega
                    rw [hnq1, hstep_d7] at hn
                    simp only [Option.some.injEq, Prod.mk.injEq] at hn
                    have hlen := congrArg List.length hn.2.1
                    simp [List.length_append] at hlen
                  else if hlt2 : n < (q + 1) + (q + 2) then
                    have heq : n = (q + 1) + (n - (q + 1)) := by omega
                    rw [heq, iter_add (q + 1) _ _ _ hstep_d7] at hn
                    rcases he1_mid (n - (q + 1)) (by omega) with ⟨rj, Zj, _, hrj⟩
                    rw [hrj] at hn
                    simp only [Option.some.injEq, Prod.mk.injEq] at hn
                    have hlen := congrArg List.length hn.2.1
                    simp [List.length_append] at hlen; omega
                  else if heq2 : n = (q + 1) + (q + 2) then
                    rw [heq2, he1_all] at hn; simp at hn
                  else
                    have heq : n = n1 := by dsimp only [n1] at hge ⊢; omega
                    rw [heq, hn1_step] at hn; simp at hn
                refine ⟨Zs1, n1, hsh1, hn1_lt, hn1_step, fun j hj sj hmj => ?_⟩
                if hjq : j < q then
                  rw [h0U] at hmj
                  rcases hd6_nd j hjq with ⟨Mj, Rj, hmj', hnd⟩
                  rw [hmj'] at hmj; simp only [Option.some.injEq] at hmj; subst hmj; exact hnd
                else if hjeq : j = q then
                  rw [hjeq, hd6', hrest_c] at hmj
                  simp only [Option.some.injEq] at hmj; subst hmj; rfl
                else if hj_n1 : j < (q + 1) + (q + 2) then
                  have heq : j = (q + 1) + (j - (q + 1)) := by omega
                  rw [heq, iter_add (q + 1) _ _ _ hstep_d7] at hmj
                  rcases he1_mid (j - (q + 1)) (by omega) with ⟨rj, Zj, _, hrj⟩
                  rw [hrj] at hmj; simp only [Option.some.injEq] at hmj; subst hmj; rfl
                else
                  have heq : j = (q + 1) + (q + 2) := by omega
                  rw [heq, he1_all] at hmj; simp only [Option.some.injEq] at hmj; subst hmj; rfl
              | succ z1 =>
                right
                refine ⟨q, hq_lt, (false, List.replicate (q + 1) 0 ++ [2, 0, 0], 0 :: rest), hd6',
                  by rw [hrest_c]; rfl, false, 1, q + 1, z1 :: Zs1, by decide, by omega, by omega, ?_⟩
                rw [iter_add q 1 _ _ hd6', hrest_c]; rfl
      else
        set q := L / 2
        have hL_eq : L = 2 * q + 1 := by omega
        have h0U : 0 :: U = List.replicate (2 * (q + 1)) 0 ++ rest := by
          calc 0 :: U
              = 0 :: (List.replicate (2 * q + 1) 0 ++ rest) := by rw [hU_eq, hL_eq]
            _ = List.replicate ((2 * q + 1) + 1) 0 ++ rest := by rw [← List.cons_append, ← List.replicate_succ]
            _ = List.replicate (2 * (q + 1)) 0 ++ rest := rfl
        rcases iter_D6 (q + 1) [0, 2, 0, 0] rest with ⟨hd6, hd6_nd⟩
        have hd6' : iterStepDefWall (q + 1) (false, [0, 2, 0, 0], 0 :: U) =
            some (false, List.replicate (q + 2) 0 ++ [2, 0, 0], rest) := by
          rw [h0U, hd6, rep_zero_comm]
        have hq_lt : q + 1 < n := by
          by_contra hge
          if hnq : n = q + 1 then
            rw [hnq, hd6'] at hn; simp at hn
          else
            rw [h0U] at hn
            rcases hd6_nd n (by omega) with ⟨Mj, Rj, hmj, _⟩
            rw [hmj] at hn; simp at hn
        rcases iter_split (j := q + 1) (by omega) hn with ⟨sq, hsq, hrem_q⟩
        rw [hd6'] at hsq; simp only [Option.some.injEq] at hsq; subst hsq
        cases hrq : n - (q + 1) with
        | zero => omega
        | succ rq =>
          rw [hrq] at hrem_q
          cases hrest_c : rest with
          | nil => rw [hrest_c] at hrem_q; simp [iterStepDefWall, stepDefaultDefWall] at hrem_q
          | cons r0 Zs1 =>
            cases r0 with
            | zero => exfalso; exact hrest_nz Zs1 hrest_c
            | succ r0' =>
              cases r0' with
              | zero =>
                right
                rw [hrest_c] at hrem_q
                simp only [iterStepDefWall] at hrem_q
                cases hs_one : stepDefaultDefWall (false, List.replicate (q + 2) 0 ++ [2, 0, 0], 1 :: Zs1) with
                | none => rw [hs_one] at hrem_q; cases hrem_q
                | some s_next =>
                  rcases deep_on_one _ Zs1 s_next hs_one with ⟨hisd, b1, m1, Z1, hm1, rfl⟩
                  refine ⟨q + 1, hq_lt, _, hd6', by rw [hrest_c]; exact hisd,
                    b1, m1, q + 2, Z1, hm1, by omega, by omega, ?_⟩
                  rw [iter_add (q + 1) 1 _ _ hd6', hrest_c]
                  simp only [iterStepDefWall, Nat.zero_add, hs_one]
              | succ z1 =>
                left
                have hsh1 : shallowHalf1DefWall U = some (L, z1 :: Zs1) := by
                  unfold shallowHalf1DefWall; dsimp only
                  have hb : (L % 2 == 0) = false := by simp [hLeven]
                  rw [show leadZerosDefWall U = L from rfl, show dropZerosDefWall U = rest from rfl, hb, hrest_c]
                  rfl
                have hstep_d14 : iterStepDefWall ((q + 1) + 1) (false, [0, 2, 0, 0], 0 :: U) =
                    some (true, List.replicate (q + 2) 0 ++ [2, 0, 0], 0 :: 0 :: z1 :: Zs1) := by
                  rw [iter_add (q + 1) 1 _ _ hd6', hrest_c]; rfl
                rcases iter_E1 (q + 2) [2, 0, 0] (0 :: 0 :: z1 :: Zs1) with ⟨he1, he1_mid⟩
                have he1_all : iterStepDefWall (((q + 1) + 1) + (q + 2)) (false, [0, 2, 0, 0], 0 :: U) =
                    some (true, [2, 0, 0], List.replicate (2 * (q + 2)) 0 ++ (0 :: 0 :: z1 :: Zs1)) := by
                  rw [iter_add ((q + 1) + 1) (q + 2) _ _ hstep_d14]; exact he1
                have hn1_step : iterStepDefWall ((((q + 1) + 1) + (q + 2)) + 1) (false, [0, 2, 0, 0], 0 :: U) =
                    some (false, [1, 0, 0], List.replicate (L + 6) 0 ++ (z1 :: Zs1)) := by
                  rw [iter_add (((q + 1) + 1) + (q + 2)) 1 _ _ he1_all]
                  simp only [iterStepDefWall, stepDefaultDefWall]
                  have hrep : 0 :: (List.replicate (2 * (q + 2)) 0 ++ (0 :: 0 :: z1 :: Zs1)) =
                      List.replicate (L + 6) 0 ++ (z1 :: Zs1) := by
                    calc 0 :: (List.replicate (2 * (q + 2)) 0 ++ (0 :: 0 :: z1 :: Zs1))
                        = 0 :: (List.replicate (2 * (q + 2) + 1 + 1) 0 ++ (z1 :: Zs1)) := by
                          rw [rep_zero_comm, rep_zero_comm]
                      _ = List.replicate ((2 * (q + 2) + 1 + 1) + 1) 0 ++ (z1 :: Zs1) := by
                          rw [← List.cons_append, ← List.replicate_succ]
                      _ = List.replicate (L + 6) 0 ++ (z1 :: Zs1) := by congr 2; omega
                  rw [hrep]
                set n1 := (((q + 1) + 1) + (q + 2)) + 1
                have hn1_lt : n1 < n := by
                  by_contra hge
                  if hn_le1 : n ≤ (q + 1) + 1 then
                    have hnq1 : n = (q + 1) + 1 := by omega
                    rw [hnq1, hstep_d14] at hn
                    simp only [Option.some.injEq, Prod.mk.injEq] at hn
                    have hlen := congrArg List.length hn.2.1
                    simp [List.length_append] at hlen
                  else if hlt2 : n < ((q + 1) + 1) + (q + 2) then
                    have heq : n = ((q + 1) + 1) + (n - ((q + 1) + 1)) := by omega
                    rw [heq, iter_add ((q + 1) + 1) _ _ _ hstep_d14] at hn
                    rcases he1_mid (n - ((q + 1) + 1)) (by omega) with ⟨rj, Zj, _, hrj⟩
                    rw [hrj] at hn
                    simp only [Option.some.injEq, Prod.mk.injEq] at hn
                    have hlen := congrArg List.length hn.2.1
                    simp [List.length_append] at hlen; omega
                  else if heq2 : n = ((q + 1) + 1) + (q + 2) then
                    rw [heq2, he1_all] at hn; simp at hn
                  else
                    have heq : n = n1 := by dsimp only [n1] at hge ⊢; omega
                    rw [heq, hn1_step] at hn; simp at hn
                refine ⟨z1 :: Zs1, n1, hsh1, hn1_lt, hn1_step, fun j hj sj hmj => ?_⟩
                if hjq : j < q + 1 then
                  rw [h0U] at hmj
                  rcases hd6_nd j hjq with ⟨Mj, Rj, hmj', hnd⟩
                  rw [hmj'] at hmj; simp only [Option.some.injEq] at hmj; subst hmj; exact hnd
                else if hjeq : j = q + 1 then
                  rw [hjeq, hd6', hrest_c] at hmj
                  simp only [Option.some.injEq] at hmj; subst hmj; rfl
                else if hj_n1 : j < ((q + 1) + 1) + (q + 2) then
                  have heq : j = ((q + 1) + 1) + (j - ((q + 1) + 1)) := by omega
                  rw [heq, iter_add ((q + 1) + 1) _ _ _ hstep_d14] at hmj
                  rcases he1_mid (j - ((q + 1) + 1)) (by omega) with ⟨rj, Zj, _, hrj⟩
                  rw [hrj] at hmj; simp only [Option.some.injEq] at hmj; subst hmj; rfl
                else
                  have heq : j = ((q + 1) + 1) + (q + 2) := by omega
                  rw [heq, he1_all] at hmj; simp only [Option.some.injEq] at hmj; subst hmj; rfl
    rcases half1 with ⟨R1, n1, hsh1, hn1_lt, hn1_step, hn1_nd⟩ | hD1
    · set L := leadZerosDefWall U
      rcases lead_drop_spec R1 with ⟨hR1_eq, hrest2_nz⟩
      set K := leadZerosDefWall R1
      set rest2 := dropZerosDefWall R1
      have hZ_n1 : List.replicate (L + 6) 0 ++ R1 = List.replicate (L + K + 6) 0 ++ rest2 := by
        rw [hR1_eq, ← List.append_assoc, ← List.replicate_add]
        have : L + 6 + K = L + K + 6 := by omega
        rw [this]
      rw [hZ_n1] at hn1_step
      if hLKodd : (L + K) % 2 = 1 then
        set p := (L + K + 6) / 2
        have hp_eq : L + K + 6 = 2 * p + 1 := by omega
        have hp_ge3 : 3 ≤ p := by omega
        have hZ_p : List.replicate (L + K + 6) 0 ++ rest2 = List.replicate (2 * p) 0 ++ (0 :: rest2) := by
          rw [hp_eq, ← rep_zero_comm]
        rcases iter_D6 p [1, 0, 0] (0 :: rest2) with ⟨hd6, hd6_nd⟩
        have hd6_tot : iterStepDefWall (n1 + p) (false, [0, 2, 0, 0], 0 :: U) =
            some (false, List.replicate p 0 ++ [1, 0, 0], 0 :: rest2) := by
          rw [iter_add n1 p _ _ hn1_step, hZ_p]; exact hd6
        have hp_lt : n1 + p < n := by
          by_contra hge
          if hnp : n = n1 + p then
            rw [hnp, hd6_tot] at hn; simp at hn
          else
            have heq : n = n1 + (n - n1) := by omega
            rw [heq, iter_add n1 _ _ _ hn1_step, hZ_p] at hn
            rcases hd6_nd (n - n1) (by omega) with ⟨Mj, Rj, hmj, _⟩
            rw [hmj] at hn; simp at hn
        rcases iter_split (j := n1 + p) (by omega) hn with ⟨sp, hsp, hrem_p⟩
        rw [hd6_tot] at hsp; simp only [Option.some.injEq] at hsp; subst hsp
        cases hrp : n - (n1 + p) with
        | zero => omega
        | succ rp =>
          rw [hrp] at hrem_p
          cases hrest2_c : rest2 with
          | nil => rw [hrest2_c] at hrem_p; simp [iterStepDefWall, stepDefaultDefWall] at hrem_p
          | cons r2 Zs2 =>
            cases r2 with
            | zero => exfalso; exact hrest2_nz Zs2 hrest2_c
            | succ r2' =>
              cases r2' with
              | zero =>
                left
                have hsh_tot : shallowStepInternalDefWall U =
                    some (List.replicate (L + K + 5) 0 ++ Zs2) := by
                  unfold shallowStepInternalDefWall
                  rw [hsh1]; dsimp only
                  have hb : ((L + K) % 2 == 1) = true := by simp [hLKodd]
                  rw [show leadZerosDefWall R1 = K from rfl, show dropZerosDefWall R1 = rest2 from rfl, hb, hrest2_c]
                  rfl
                have hstep_d7 : iterStepDefWall (n1 + p + 1) (false, [0, 2, 0, 0], 0 :: U) =
                    some (true, List.replicate (p + 1) 0 ++ [1, 0, 0], 0 :: Zs2) := by
                  rw [iter_add (n1 + p) 1 _ _ hd6_tot, hrest2_c]
                  simp only [iterStepDefWall, stepDefaultDefWall, List.replicate_succ, List.cons_append]
                rcases iter_E1 (p + 1) [1, 0, 0] (0 :: Zs2) with ⟨he1, he1_mid⟩
                have htot_sh : iterStepDefWall ((n1 + p + 1) + (p + 1)) (false, [0, 2, 0, 0], 0 :: U) =
                    some (true, [1, 0, 0], 0 :: 0 :: 0 :: (List.replicate (L + K + 5) 0 ++ Zs2)) := by
                  rw [iter_add (n1 + p + 1) (p + 1) _ _ hstep_d7, he1]
                  have hrep : List.replicate (2 * (p + 1)) 0 ++ (0 :: Zs2) =
                      0 :: 0 :: 0 :: (List.replicate (L + K + 5) 0 ++ Zs2) := by
                    rw [rep_zero_comm]
                    have heq3 : 2 * (p + 1) + 1 = 3 + (L + K + 5) := by omega
                    rw [heq3, List.replicate_add]; rfl
                  rw [hrep]
                have hno_sh : ∀ j < (n1 + p + 1) + (p + 1), ∀ b_j M_j Z_j,
                    iterStepDefWall j (false, [0, 2, 0, 0], 0 :: U) = some (b_j, M_j, Z_j) →
                    ¬(b_j = true ∧ M_j = [1, 0, 0]) := by
                  intro j hj b_j M_j Z_j hmj
                  if hj_p1 : j ≤ n1 + p + 1 then
                    if hj_lt_n : j < n then
                      exact hmin j hj_lt_n b_j M_j Z_j hmj
                    else
                      have hjeq : j = n1 + p + 1 := by omega
                      rw [hjeq, hstep_d7] at hmj
                      simp only [Option.some.injEq, Prod.mk.injEq] at hmj
                      rintro ⟨_, h100⟩
                      rw [← hmj.2.1] at h100
                      have hlen := congrArg List.length h100
                      simp [List.length_append] at hlen
                  else
                    have heq : j = (n1 + p + 1) + (j - (n1 + p + 1)) := by omega
                    rw [heq, iter_add (n1 + p + 1) _ _ _ hstep_d7] at hmj
                    rcases he1_mid (j - (n1 + p + 1)) (by omega) with ⟨rj, Zj, hrj1, hrj⟩
                    rw [hrj] at hmj
                    simp only [Option.some.injEq, Prod.mk.injEq] at hmj
                    rintro ⟨_, h100⟩
                    rw [← hmj.2.1] at h100
                    have hlen := congrArg List.length h100
                    simp [List.length_append] at hlen; omega
                rcases hdet_helper (by omega) htot_sh hno_sh with ⟨_, hZend_eq⟩
                have hd0_ex : ∃ d0, List.replicate (L + K + 5) 0 ++ Zs2 = 0 :: d0 := by
                  have h5 : L + K + 5 = (L + K + 4) + 1 := by omega
                  rw [h5, List.replicate_succ, List.cons_append]
                  exact ⟨_, rfl⟩
                rcases hd0_ex with ⟨d0, hd0⟩
                refine ⟨_, d0, hsh_tot, hd0, hZend_eq, fun j hj sj hmj => ?_⟩
                if hj1 : j < n1 then
                  exact hn1_nd j hj1 sj hmj
                else if hj2 : j < n1 + p then
                  have heq : j = n1 + (j - n1) := by omega
                  rw [heq, iter_add n1 _ _ _ hn1_step, hZ_p] at hmj
                  rcases hd6_nd (j - n1) (by omega) with ⟨Mj, Rj, hmj', hnd⟩
                  rw [hmj'] at hmj; simp only [Option.some.injEq] at hmj; subst hmj; exact hnd
                else if hj3 : j = n1 + p then
                  rw [hj3, hd6_tot, hrest2_c] at hmj
                  simp only [Option.some.injEq] at hmj; subst hmj; rfl
                else
                  have heq : j = (n1 + p + 1) + (j - (n1 + p + 1)) := by omega
                  rw [heq, iter_add (n1 + p + 1) _ _ _ hstep_d7] at hmj
                  rcases he1_mid (j - (n1 + p + 1)) (by omega) with ⟨rj, Zj, _, hrj⟩
                  rw [hrj] at hmj; simp only [Option.some.injEq] at hmj; subst hmj; rfl
              | succ z2 =>
                right; right
                refine ⟨n1 + p, hp_lt, _, hd6_tot, by rw [hrest2_c]; rfl,
                  false, 1, p, z2 :: Zs2, by decide, hp_ge3, by omega, ?_⟩
                rw [iter_add (n1 + p) 1 _ _ hd6_tot, hrest2_c]; rfl
      else
        set p := (L + K + 6) / 2
        have hp_eq : L + K + 6 = 2 * p := by omega
        have hp_ge3 : 3 ≤ p := by omega
        rcases iter_D6 p [1, 0, 0] rest2 with ⟨hd6, hd6_nd⟩
        have hd6_tot : iterStepDefWall (n1 + p) (false, [0, 2, 0, 0], 0 :: U) =
            some (false, List.replicate p 0 ++ [1, 0, 0], rest2) := by
          rw [iter_add n1 p _ _ hn1_step, hp_eq]; exact hd6
        have hp_lt : n1 + p < n := by
          by_contra hge
          if hnp : n = n1 + p then
            rw [hnp, hd6_tot] at hn; simp at hn
          else
            have heq : n = n1 + (n - n1) := by omega
            rw [heq, iter_add n1 _ _ _ hn1_step, hp_eq] at hn
            rcases hd6_nd (n - n1) (by omega) with ⟨Mj, Rj, hmj, _⟩
            rw [hmj] at hn; simp at hn
        rcases iter_split (j := n1 + p) (by omega) hn with ⟨sp, hsp, hrem_p⟩
        rw [hd6_tot] at hsp; simp only [Option.some.injEq] at hsp; subst hsp
        cases hrp : n - (n1 + p) with
        | zero => omega
        | succ rp =>
          rw [hrp] at hrem_p
          cases hrest2_c : rest2 with
          | nil => rw [hrest2_c] at hrem_p; simp [iterStepDefWall, stepDefaultDefWall] at hrem_p
          | cons r2 Zs2 =>
            cases r2 with
            | zero => exfalso; exact hrest2_nz Zs2 hrest2_c
            | succ r2' =>
              cases r2' with
              | zero =>
                right; right
                rw [hrest2_c] at hrem_p
                simp only [iterStepDefWall] at hrem_p
                cases hs_one : stepDefaultDefWall (false, List.replicate p 0 ++ [1, 0, 0], 1 :: Zs2) with
                | none => rw [hs_one] at hrem_p; cases hrem_p
                | some s_next =>
                  rcases deep_on_one _ Zs2 s_next hs_one with ⟨hisd, b1, m1, Z1, hm1, rfl⟩
                  refine ⟨n1 + p, hp_lt, _, hd6_tot, by rw [hrest2_c]; exact hisd,
                    b1, m1, p, Z1, hm1, hp_ge3, by omega, ?_⟩
                  rw [iter_add (n1 + p) 1 _ _ hd6_tot, hrest2_c]
                  simp only [iterStepDefWall, Nat.zero_add, hs_one]
              | succ z2 =>
                left
                have hsh_tot : shallowStepInternalDefWall U =
                    some (List.replicate (L + K + 5) 0 ++ (z2 :: Zs2)) := by
                  unfold shallowStepInternalDefWall
                  rw [hsh1]; dsimp only
                  have hb : ((L + K) % 2 == 1) = false := by simp [hLKodd]
                  rw [show leadZerosDefWall R1 = K from rfl, show dropZerosDefWall R1 = rest2 from rfl, hb, hrest2_c]
                  rfl
                have hstep_d14 : iterStepDefWall (n1 + p + 1) (false, [0, 2, 0, 0], 0 :: U) =
                    some (true, List.replicate p 0 ++ [1, 0, 0], 0 :: 0 :: z2 :: Zs2) := by
                  rw [iter_add (n1 + p) 1 _ _ hd6_tot, hrest2_c]; rfl
                rcases iter_E1 p [1, 0, 0] (0 :: 0 :: z2 :: Zs2) with ⟨he1, he1_mid⟩
                have htot_sh : iterStepDefWall ((n1 + p + 1) + p) (false, [0, 2, 0, 0], 0 :: U) =
                    some (true, [1, 0, 0], 0 :: 0 :: 0 :: (List.replicate (L + K + 5) 0 ++ (z2 :: Zs2))) := by
                  rw [iter_add (n1 + p + 1) p _ _ hstep_d14, he1]
                  have hrep : List.replicate (2 * p) 0 ++ (0 :: 0 :: z2 :: Zs2) =
                      0 :: 0 :: 0 :: (List.replicate (L + K + 5) 0 ++ (z2 :: Zs2)) := by
                    rw [rep_zero_comm, rep_zero_comm]
                    have heq3 : 2 * p + 2 = 3 + (L + K + 5) := by omega
                    rw [heq3, List.replicate_add]; rfl
                  rw [hrep]
                have hno_sh : ∀ j < (n1 + p + 1) + p, ∀ b_j M_j Z_j,
                    iterStepDefWall j (false, [0, 2, 0, 0], 0 :: U) = some (b_j, M_j, Z_j) →
                    ¬(b_j = true ∧ M_j = [1, 0, 0]) := by
                  intro j hj b_j M_j Z_j hmj
                  if hj_p1 : j ≤ n1 + p + 1 then
                    if hj_lt_n : j < n then
                      exact hmin j hj_lt_n b_j M_j Z_j hmj
                    else
                      have hjeq : j = n1 + p + 1 := by omega
                      rw [hjeq, hstep_d14] at hmj
                      simp only [Option.some.injEq, Prod.mk.injEq] at hmj
                      rintro ⟨_, h100⟩
                      rw [← hmj.2.1] at h100
                      have hlen := congrArg List.length h100
                      simp [List.length_append] at hlen; omega
                  else
                    have heq : j = (n1 + p + 1) + (j - (n1 + p + 1)) := by omega
                    rw [heq, iter_add (n1 + p + 1) _ _ _ hstep_d14] at hmj
                    rcases he1_mid (j - (n1 + p + 1)) (by omega) with ⟨rj, Zj, hrj1, hrj⟩
                    rw [hrj] at hmj
                    simp only [Option.some.injEq, Prod.mk.injEq] at hmj
                    rintro ⟨_, h100⟩
                    rw [← hmj.2.1] at h100
                    have hlen := congrArg List.length h100
                    simp [List.length_append] at hlen; omega
                rcases hdet_helper (by omega) htot_sh hno_sh with ⟨_, hZend_eq⟩
                have hd0_ex : ∃ d0, List.replicate (L + K + 5) 0 ++ (z2 :: Zs2) = 0 :: d0 := by
                  have h5 : L + K + 5 = (L + K + 4) + 1 := by omega
                  rw [h5, List.replicate_succ, List.cons_append]
                  exact ⟨_, rfl⟩
                rcases hd0_ex with ⟨d0, hd0⟩
                refine ⟨_, d0, hsh_tot, hd0, hZend_eq, fun j hj sj hmj => ?_⟩
                if hj1 : j < n1 then
                  exact hn1_nd j hj1 sj hmj
                else if hj2 : j < n1 + p then
                  have heq : j = n1 + (j - n1) := by omega
                  rw [heq, iter_add n1 _ _ _ hn1_step, hp_eq] at hmj
                  rcases hd6_nd (j - n1) (by omega) with ⟨Mj, Rj, hmj', hnd⟩
                  rw [hmj'] at hmj; simp only [Option.some.injEq] at hmj; subst hmj; exact hnd
                else if hj3 : j = n1 + p then
                  rw [hj3, hd6_tot, hrest2_c] at hmj
                  simp only [Option.some.injEq] at hmj; subst hmj; rfl
                else
                  have heq : j = (n1 + p + 1) + (j - (n1 + p + 1)) := by omega
                  rw [heq, iter_add (n1 + p + 1) _ _ _ hstep_d14] at hmj
                  rcases he1_mid (j - (n1 + p + 1)) (by omega) with ⟨rj, Zj, _, hrj⟩
                  rw [hrj] at hmj; simp only [Option.some.injEq] at hmj; subst hmj; rfl
    · exact Or.inr (Or.inl hD1)
  -- Helper for (3d): starting from (false, [0, 2, 0, 0], 0 :: 1 :: 1 :: V), classify outcome
  have u11_trace : ∀ {V Z_end : List ℕ} {n : ℕ},
      0 < n →
      iterStepDefWall n (false, [0, 2, 0, 0], 0 :: 1 :: 1 :: V) =
        some (true, [1, 0, 0], 0 :: 0 :: 0 :: Z_end) →
      (∀ j < n, ∀ b_j M_j Z_j,
        iterStepDefWall j (false, [0, 2, 0, 0], 0 :: 1 :: 1 :: V) = some (b_j, M_j, Z_j) →
        ¬(b_j = true ∧ M_j = [1, 0, 0])) →
      (∃ Zs, V = 0 :: 0 :: Zs ∧ Z_end = 1 :: 1 :: 1 :: push0ZWall Zs) ∨
      ((∃ j < n, ∃ sj,
        iterStepDefWall j (false, [0, 2, 0, 0], 0 :: 1 :: 1 :: V) = some sj ∧
        isDeepMicroStepDefWall sj = true) ∧
       bBlkDefWall <+: Z_end) := by
    intro V Z_end n hn_pos hn hmin
    rcases tcore_frame_and_det hn_pos hn hmin with ⟨_, hdet_v⟩
    have h7 : iterStepDefWall 7 (false, [0, 2, 0, 0], 0 :: 1 :: 1 :: V) =
        some (false, [0, 0, 0, 1, 0, 0], 1 :: V) := rfl
    have hn_gt7 : 7 < n := by
      by_contra hle
      have hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [iterStepDefWall, stepDefaultDefWall] at hn
    rcases iter_split (j := 7) (by omega) hn with ⟨s7, hs7, hrem7⟩
    rw [h7] at hs7; simp only [Option.some.injEq] at hs7; subst hs7
    cases hr7 : n - 7 with
    | zero => omega
    | succ r7 =>
      rw [hr7] at hrem7
      have b00_hit_B : ∀ (b8 : Bool) (c8 : ℕ) (Z8 : List ℕ),
          2 ≤ c8 →
          isDeepMicroStepDefWall (false, [0, 0, 0, 1, 0, 0], 1 :: V) = true →
          stepDefaultDefWall (false, [0, 0, 0, 1, 0, 0], 1 :: V) =
            some (b8, [c8, 0, 0] ++ [0, 1, 0, 0], Z8) →
          (∃ j < n, ∃ sj,
            iterStepDefWall j (false, [0, 2, 0, 0], 0 :: 1 :: 1 :: V) = some sj ∧
            isDeepMicroStepDefWall sj = true) ∧
          bBlkDefWall <+: Z_end := by
        intro b8 c8 Z8 hc8 hisd7 hs8
        refine ⟨⟨7, hn_gt7, _, h7, hisd7⟩, ?_⟩
        simp only [iterStepDefWall, hs8] at hrem7
        have hinv8 : InvB00DefWall b8 [] c8 Z8 :=
          ⟨by omega, fun ⟨_, _, h1⟩ => by omega, fun ⟨_, hbad, _⟩ => by cases hbad⟩
        have hnot8 : ¬(b8 = true ∧ ([] : List ℕ) = [] ∧ c8 = 1) := by rintro ⟨_, _, h1⟩; omega
        have hrem7' : iterStepDefWall r7 (b8, [] ++ [c8, 0, 0] ++ [0, 1, 0, 0], Z8) =
            some (true, [1, 0, 0], 0 :: 0 :: 0 :: Z_end) := by
          simpa only [List.nil_append] using hrem7
        rcases bottom_b00_frame r7 b8 true [] [0, 1, 0, 0] [1, 0, 0] Z8 (0 :: 0 :: 0 :: Z_end) c8
            hinv8 hnot8 (by simp) hrem7' with ⟨nb, hnb_le, Z_mid, _, hhit_b, hmid_b⟩
        have hhit_0100 : iterStepDefWall nb (b8, [c8, 0, 0] ++ [0, 1, 0, 0], Z8) =
            some (true, [1, 0, 0] ++ ([0, 1, 0, 0] ++ []), 0 :: 0 :: 0 :: Z_mid) := by
          simpa only [List.nil_append, List.append_nil] using hhit_b [0, 1, 0, 0]
        rcases outflow_one [] Z_mid with ⟨hout1, hno_out1⟩
        have h8 : iterStepDefWall 8 (false, [0, 2, 0, 0], 0 :: 1 :: 1 :: V) =
            some (b8, [c8, 0, 0] ++ [0, 1, 0, 0], Z8) := by
          rw [iter_add 7 1 _ _ h7]; simp only [iterStepDefWall, hs8]
        have htot_B : iterStepDefWall (8 + nb + 7) (false, [0, 2, 0, 0], 0 :: 1 :: 1 :: V) =
            some (true, [1, 0, 0], 0 :: 0 :: 0 :: (bBlkDefWall ++ Z_mid)) := by
          have hA : iterStepDefWall (8 + nb) (false, [0, 2, 0, 0], 0 :: 1 :: 1 :: V) =
              some (true, [1, 0, 0] ++ ([0, 1, 0, 0] ++ []), 0 :: 0 :: 0 :: Z_mid) := by
            rw [iter_add 8 nb _ _ h8]; exact hhit_0100
          rw [iter_add (8 + nb) 7 _ _ hA]
          simpa only [List.append_nil] using hout1
        have hno_B : ∀ j < 8 + nb + 7, ∀ b_j M_j Z_j,
            iterStepDefWall j (false, [0, 2, 0, 0], 0 :: 1 :: 1 :: V) = some (b_j, M_j, Z_j) →
            ¬(b_j = true ∧ M_j = [1, 0, 0]) := by
          intro j hj b_j M_j Z_j hmj
          if hj8 : j < 8 then
            exact hmin j (by omega) b_j M_j Z_j hmj
          else if hj_nb : j < 8 + nb then
            have heq : j = 8 + (j - 8) := by omega
            rw [heq, iter_add 8 _ _ _ h8] at hmj
            rcases hmid_b (j - 8) (by omega) with ⟨bj', Mcj, cj, Zj', _, hallj⟩
            have hjr := hallj [0, 1, 0, 0]
            simp only [List.nil_append] at hjr
            rw [hjr] at hmj
            simp only [Option.some.injEq, Prod.mk.injEq] at hmj
            rintro ⟨_, h100⟩
            rw [← hmj.2.1] at h100
            have hlen := congrArg List.length h100
            simp [List.length_append] at hlen
          else
            have hA : iterStepDefWall (8 + nb) (false, [0, 2, 0, 0], 0 :: 1 :: 1 :: V) =
                some (true, [1, 0, 0] ++ ([0, 1, 0, 0] ++ []), 0 :: 0 :: 0 :: Z_mid) := by
              rw [iter_add 8 nb _ _ h8]; exact hhit_0100
            have heq : j = (8 + nb) + (j - (8 + nb)) := by omega
            rw [heq, iter_add (8 + nb) _ _ _ hA] at hmj
            have hc : j - (8 + nb) = 0 ∨ j - (8 + nb) = 1 ∨ j - (8 + nb) = 2 ∨ j - (8 + nb) = 3 ∨
                      j - (8 + nb) = 4 ∨ j - (8 + nb) = 5 ∨ j - (8 + nb) = 6 := by omega
            rcases hc with hd | hd | hd | hd | hd | hd | hd <;> rw [hd] at hmj <;>
              simp [iterStepDefWall, stepDefaultDefWall] at hmj <;>
              rintro ⟨rfl, rfl⟩ <;> simp at hmj
        rcases hdet_v (by omega) htot_B hno_B with ⟨_, hZend_B⟩
        rw [hZend_B]; exact ⟨Z_mid, rfl⟩
      cases V with
      | nil => simp [iterStepDefWall, stepDefaultDefWall] at hrem7
      | cons v0 Vs =>
        cases v0 with
        | zero =>
          cases Vs with
          | nil => simp [iterStepDefWall, stepDefaultDefWall] at hrem7
          | cons v1 Zs =>
            cases v1 with
            | succ _ => simp [iterStepDefWall, stepDefaultDefWall] at hrem7
            | zero =>
              left
              have h15 : iterStepDefWall 15 (false, [0, 2, 0, 0], 0 :: 1 :: 1 :: 0 :: 0 :: Zs) =
                  some (true, [1, 0, 0], 0 :: 0 :: 0 :: (1 :: 1 :: 1 :: push0ZWall Zs)) := rfl
              have hno15 : ∀ j < 15, ∀ b_j M_j Z_j,
                  iterStepDefWall j (false, [0, 2, 0, 0], 0 :: 1 :: 1 :: 0 :: 0 :: Zs) =
                    some (b_j, M_j, Z_j) → ¬(b_j = true ∧ M_j = [1, 0, 0]) := by
                intro j hj b_j M_j Z_j hmj
                have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
                          j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
                rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                               rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  simp [iterStepDefWall, stepDefaultDefWall] at hmj <;>
                  rintro ⟨rfl, rfl⟩ <;> simp at hmj
              rcases hdet_v (by decide) h15 hno15 with ⟨_, hZend_15⟩
              exact ⟨Zs, rfl, hZend_15⟩
        | succ v0' =>
          cases v0' with
          | zero => exact Or.inr (b00_hit_B false 2 Vs (by decide) rfl rfl)
          | succ v0'' =>
            cases v0'' with
            | zero => exact Or.inr (b00_hit_B true 2 (0 :: Vs) (by decide) rfl rfl)
            | succ z1 => exact Or.inr (b00_hit_B false 3 (z1 :: Vs) (by decide) rfl rfl)
  have s2_part3 : ∀ (U U' : List ℕ) (dk : ℕ) (isDeep : Bool),
      TCoreStepDefWall U U' dk isDeep →
      spanZDefWall U' + 9 * dk ≤ spanZDefWall U + 1 ∧
      (isDeep = false → shallowStepInternalDefWall U = some U' ∧ dk = 0) ∧
      (isDeep = true → dk = 0 → ∃ V : List ℕ, U' = 1 :: 1 :: V ∧ shallowStepInternalDefWall U' = none) ∧
      (∀ (V U₂ : List ℕ) (dk₂ : ℕ) (isDeep₂ : Bool),
        U = 1 :: 1 :: V → isDeep = true → dk = 0 →
        TCoreStepDefWall U' U₂ dk₂ isDeep₂ → isDeep₂ = true ∧ 1 ≤ dk₂) := by
    intro U U' dk isDeep ⟨hnoB_U, hnoB_U', n, Z_end, hn_pos, hn, hZend_rep, hmin, hdeep_iff⟩
    rcases tcore_frame_and_det hn_pos hn hmin with ⟨hlen_ge3, hdet_eq⟩
    -- (3a) Span bound
    have h3a : spanZDefWall U' + 9 * dk ≤ spanZDefWall U + 1 := by
      have hsp := iter_span_non_w0 n false true [0, 2, 0, 0] [1, 0, 0] (0 :: U) (0 :: 0 :: 0 :: Z_end) hn
        (fun j hj bj Mj Zj hmj => by
          have h3 := hlen_ge3 j hj bj Mj Zj hmj
          rintro ⟨_, rfl⟩; simp at h3)
      rw [hZend_rep] at hsp
      simp only [cellSpanDefWall, spanMDefWall, spanZDefWall, spanZ_repBBlk] at hsp
      omega
    -- (3b) Shallow step
    have h3b : isDeep = false → shallowStepInternalDefWall U = some U' ∧ dk = 0 := by
      intro hisf
      rcases tcore_classify hn_pos hn hmin with
        ⟨U_sh, d0, hsh, hUsh_0, hZend_sh, _⟩ |
        ⟨j0, hj0, sj0, hmj0, hisd0, _⟩ |
        ⟨j0, hj0, sj0, hmj0, hisd0, _⟩
      · have hdk0 : dk = 0 := by
          cases dk with
          | zero => rfl
          | succ dk' =>
            rw [hZend_sh, hUsh_0] at hZend_rep
            simp [repBBlkDefWall, bBlkDefWall] at hZend_rep
        rw [hdk0, repBBlkDefWall] at hZend_rep
        rw [← hZend_rep, hZend_sh]
        exact ⟨hsh, hdk0⟩
      · exfalso
        have ht := hdeep_iff.mpr ⟨j0, hj0, sj0, hmj0, hisd0⟩
        rw [hisf] at ht; cases ht
      · exfalso
        have ht := hdeep_iff.mpr ⟨j0, hj0, sj0, hmj0, hisd0⟩
        rw [hisf] at ht; cases ht
    -- (3c) Deep dk = 0 produces U' = 1 :: 1 :: V with shallowStepInternalDefWall U' = none
    have h3c : isDeep = true → dk = 0 →
        ∃ V : List ℕ, U' = 1 :: 1 :: V ∧ shallowStepInternalDefWall U' = none := by
      intro hist hdk0
      have hZend_U' : Z_end = U' := by simpa only [hdk0, repBBlkDefWall] using hZend_rep
      rcases tcore_classify hn_pos hn hmin with
        ⟨_, _, _, _, _, hall_nd⟩ |
        ⟨j0, hj0, _, _, _, b1, m1, s, Z1, hm1, hs1, hj0_le, hj0_step⟩ |
        ⟨j0, hj0, _, _, _, b1, m1, p, Z1, hm1, hp3, hj0_le, hj0_step⟩
      · exfalso
        rcases hdeep_iff.mp hist with ⟨jd, hjd, sjd, hmjd, hisd⟩
        have hnd := hall_nd jd hjd sjd hmjd
        rw [hnd] at hisd; cases hisd
      · -- Deep Half 1
        rcases iter_split (j := j0 + 1) hj0_le hn with ⟨sj1, hsj1, hrem_d1⟩
        rw [hj0_step] at hsj1; simp only [Option.some.injEq] at hsj1; subst hsj1
        rcases unwind_above_suffix (n - (j0 + 1)) b1 true [m1] (List.replicate s 0 ++ [2, 0, 0])
            [1, 0, 0] Z1 (0 :: 0 :: 0 :: Z_end) (by simp; omega) (by simp [List.length_append]) hrem_d1 with
          ⟨iu, hiu, W₀, hiuW, _⟩
        have ht1 : iterStepDefWall ((j0 + 1) + iu) (false, [0, 2, 0, 0], 0 :: U) =
            some (true, 1 :: (List.replicate s 0 ++ [2, 0, 0]), W₀) := by
          rw [iter_add (j0 + 1) iu _ _ hj0_step]; exact hiuW
        rcases iter_E2a s [2, 0, 0] W₀ with ⟨he2a, he2a_mid⟩
        have ht2 : iterStepDefWall (((j0 + 1) + iu) + s) (false, [0, 2, 0, 0], 0 :: U) =
            some (true, [1, 2, 0, 0], List.replicate s 1 ++ W₀) := by
          rw [iter_add ((j0 + 1) + iu) s _ _ ht1]; exact he2a
        have ht2_lt : ((j0 + 1) + iu) + s < n := by
          by_contra hge
          if hlt : n < ((j0 + 1) + iu) + s then
            have heq : n = ((j0 + 1) + iu) + (n - ((j0 + 1) + iu)) := by omega
            rw [heq, iter_add ((j0 + 1) + iu) _ _ _ ht1] at hn
            rcases he2a_mid (n - ((j0 + 1) + iu)) (by omega) with ⟨rj, Zj, _, hrj⟩
            rw [hrj] at hn
            simp only [Option.some.injEq, Prod.mk.injEq] at hn
            have hlen := congrArg List.length hn.2.1
            simp [List.length_append] at hlen
          else
            have heq : n = ((j0 + 1) + iu) + s := by omega
            rw [heq, ht2] at hn; simp at hn
        have hs_split : ∃ W₁, List.replicate s 1 ++ W₀ = 1 :: W₁ := by
          have hs_eq : s = 1 + (s - 1) := by omega
          rw [hs_eq, List.replicate_add, List.replicate_succ, List.replicate_zero,
            List.cons_append, List.nil_append]
          exact ⟨_, rfl⟩
        rcases hs_split with ⟨W₁, hW1⟩
        rw [hW1] at ht2
        have h7_d1 : iterStepDefWall 7 (true, [1, 2, 0, 0], 1 :: W₁) =
            some (false, [0, 0, 1, 0, 0], 1 :: W₁) := rfl
        have ht3 : iterStepDefWall ((((j0 + 1) + iu) + s) + 7) (false, [0, 2, 0, 0], 0 :: U) =
            some (false, [0, 0, 1, 0, 0], 1 :: W₁) := by
          rw [iter_add (((j0 + 1) + iu) + s) 7 _ _ ht2]; exact h7_d1
        have ht3_lt : (((j0 + 1) + iu) + s) + 7 < n := by
          by_contra hge
          have heq : n = (((j0 + 1) + iu) + s) + (n - (((j0 + 1) + iu) + s)) := by omega
          rw [heq, iter_add (((j0 + 1) + iu) + s) _ _ _ ht2] at hn
          have hc : n - (((j0 + 1) + iu) + s) = 1 ∨ n - (((j0 + 1) + iu) + s) = 2 ∨
                    n - (((j0 + 1) + iu) + s) = 3 ∨ n - (((j0 + 1) + iu) + s) = 4 ∨
                    n - (((j0 + 1) + iu) + s) = 5 ∨ n - (((j0 + 1) + iu) + s) = 6 ∨
                    n - (((j0 + 1) + iu) + s) = 7 := by omega
          rcases hc with hd | hd | hd | hd | hd | hd | hd <;> rw [hd] at hn <;>
            simp [iterStepDefWall, stepDefaultDefWall] at hn
        rcases iter_split (j := (((j0 + 1) + iu) + s) + 7) (by omega) hn with ⟨st3, hst3, hrem_t3⟩
        rw [ht3] at hst3; simp only [Option.some.injEq] at hst3; subst hst3
        cases hrt3 : n - ((((j0 + 1) + iu) + s) + 7) with
        | zero => omega
        | succ rt3 =>
          rw [hrt3] at hrem_t3
          have d1_b00_finish : ∀ (b8 : Bool) (c8 : ℕ) (Z8 : List ℕ),
              2 ≤ c8 →
              stepDefaultDefWall (false, [0, 0, 1, 0, 0], 1 :: W₁) =
                some (b8, [c8, 0, 0] ++ [1, 0, 0], Z8) →
              ∃ V : List ℕ, U' = 1 :: 1 :: V ∧ shallowStepInternalDefWall U' = none := by
            intro b8 c8 Z8 hc8 hs8
            simp only [iterStepDefWall, hs8] at hrem_t3
            have hinv8 : InvB00DefWall b8 [] c8 Z8 :=
              ⟨by omega, fun ⟨_, _, h1⟩ => by omega, fun ⟨_, hbad, _⟩ => by cases hbad⟩
            have hnot8 : ¬(b8 = true ∧ ([] : List ℕ) = [] ∧ c8 = 1) := by rintro ⟨_, _, h1⟩; omega
            have hrem_t3' : iterStepDefWall rt3 (b8, [] ++ [c8, 0, 0] ++ [1, 0, 0], Z8) =
                some (true, [1, 0, 0], 0 :: 0 :: 0 :: Z_end) := by simpa only [List.nil_append] using hrem_t3
            rcases bottom_b00_frame rt3 b8 true [] [1, 0, 0] [1, 0, 0] Z8 (0 :: 0 :: 0 :: Z_end) c8
                hinv8 hnot8 (by simp) hrem_t3' with ⟨nb, _, Z_mid, _, hhit_b, hmid_b⟩
            have hhit_100 : iterStepDefWall nb (b8, [c8, 0, 0] ++ [1, 0, 0], Z8) =
                some (true, [1, 0, 0, 1, 0, 0], 0 :: 0 :: 0 :: Z_mid) := by
              simpa only [List.nil_append, List.cons_append] using hhit_b [1, 0, 0]
            have ht4 : iterStepDefWall (((((j0 + 1) + iu) + s) + 7) + 1) (false, [0, 2, 0, 0], 0 :: U) =
                some (b8, [c8, 0, 0] ++ [1, 0, 0], Z8) := by
              rw [iter_add _ 1 _ _ ht3]; simp only [iterStepDefWall, hs8]
            have h6_end : iterStepDefWall 6 (true, [1, 0, 0, 1, 0, 0], 0 :: 0 :: 0 :: Z_mid) =
                some (true, [1, 0, 0], 0 :: 0 :: 0 :: (1 :: 1 :: 0 :: 0 :: 0 :: Z_mid)) := rfl
            have htot_d1 : iterStepDefWall ((((((j0 + 1) + iu) + s) + 7) + 1) + nb + 6)
                (false, [0, 2, 0, 0], 0 :: U) =
                some (true, [1, 0, 0], 0 :: 0 :: 0 :: (1 :: 1 :: 0 :: 0 :: 0 :: Z_mid)) := by
              have hA : iterStepDefWall ((((((j0 + 1) + iu) + s) + 7) + 1) + nb)
                  (false, [0, 2, 0, 0], 0 :: U) =
                  some (true, [1, 0, 0, 1, 0, 0], 0 :: 0 :: 0 :: Z_mid) := by
                rw [iter_add _ nb _ _ ht4]; exact hhit_100
              rw [iter_add _ 6 _ _ hA]; exact h6_end
            have hno_d1 : ∀ j < ((((((j0 + 1) + iu) + s) + 7) + 1) + nb + 6), ∀ b_j M_j Z_j,
                iterStepDefWall j (false, [0, 2, 0, 0], 0 :: U) = some (b_j, M_j, Z_j) →
                ¬(b_j = true ∧ M_j = [1, 0, 0]) := by
              intro j hj b_j M_j Z_j hmj
              set base := ((((j0 + 1) + iu) + s) + 7) + 1
              if hj_base : j < base then
                exact hmin j (by omega) b_j M_j Z_j hmj
              else if hj_nb : j < base + nb then
                have heq : j = base + (j - base) := by omega
                rw [heq, iter_add base _ _ _ ht4] at hmj
                rcases hmid_b (j - base) (by omega) with ⟨bj', Mcj, cj, Zj', _, hallj⟩
                have hjr := hallj [1, 0, 0]
                simp only [List.nil_append] at hjr
                rw [hjr] at hmj
                simp only [Option.some.injEq, Prod.mk.injEq] at hmj
                rintro ⟨_, h100⟩
                rw [← hmj.2.1] at h100
                have hlen := congrArg List.length h100
                simp [List.length_append] at hlen
              else
                have hA : iterStepDefWall (base + nb) (false, [0, 2, 0, 0], 0 :: U) =
                    some (true, [1, 0, 0, 1, 0, 0], 0 :: 0 :: 0 :: Z_mid) := by
                  rw [iter_add base nb _ _ ht4]; exact hhit_100
                have heq : j = (base + nb) + (j - (base + nb)) := by omega
                rw [heq, iter_add (base + nb) _ _ _ hA] at hmj
                have hc : j - (base + nb) = 0 ∨ j - (base + nb) = 1 ∨ j - (base + nb) = 2 ∨
                          j - (base + nb) = 3 ∨ j - (base + nb) = 4 ∨ j - (base + nb) = 5 := by omega
                rcases hc with hd | hd | hd | hd | hd | hd <;> rw [hd] at hmj <;>
                  simp [iterStepDefWall, stepDefaultDefWall] at hmj <;>
                  rintro ⟨rfl, rfl⟩ <;> simp at hmj
            rcases hdet_eq (by omega) htot_d1 hno_d1 with ⟨_, hZend_eq⟩
            rw [← hZend_U', hZend_eq]
            exact ⟨0 :: 0 :: 0 :: Z_mid, rfl, rfl⟩
          cases W₁ with
          | nil => simp [iterStepDefWall, stepDefaultDefWall] at hrem_t3
          | cons w0 Ws =>
            cases w0 with
            | zero =>
              cases Ws with
              | nil => simp [iterStepDefWall, stepDefaultDefWall] at hrem_t3
              | cons w1 Zs =>
                cases w1 with
                | succ _ => simp [iterStepDefWall, stepDefaultDefWall] at hrem_t3
                | zero =>
                  have h7_00 : iterStepDefWall 7 (false, [0, 0, 1, 0, 0], 1 :: 0 :: 0 :: Zs) =
                      some (true, [1, 0, 0], 0 :: 0 :: 0 :: (1 :: 1 :: push0ZWall Zs)) := rfl
                  have htot_00 : iterStepDefWall (((((j0 + 1) + iu) + s) + 7) + 7)
                      (false, [0, 2, 0, 0], 0 :: U) =
                      some (true, [1, 0, 0], 0 :: 0 :: 0 :: (1 :: 1 :: push0ZWall Zs)) := by
                    rw [iter_add _ 7 _ _ ht3]; exact h7_00
                  have hno_00 : ∀ j < (((((j0 + 1) + iu) + s) + 7) + 7), ∀ b_j M_j Z_j,
                      iterStepDefWall j (false, [0, 2, 0, 0], 0 :: U) = some (b_j, M_j, Z_j) →
                      ¬(b_j = true ∧ M_j = [1, 0, 0]) := by
                    intro j hj b_j M_j Z_j hmj
                    set base := (((j0 + 1) + iu) + s) + 7
                    if hj_b : j ≤ base then
                      exact hmin j (by omega) b_j M_j Z_j hmj
                    else
                      have heq : j = base + (j - base) := by omega
                      rw [heq, iter_add base _ _ _ ht3] at hmj
                      have hc : j - base = 1 ∨ j - base = 2 ∨ j - base = 3 ∨
                                j - base = 4 ∨ j - base = 5 ∨ j - base = 6 := by omega
                      rcases hc with hd | hd | hd | hd | hd | hd <;> rw [hd] at hmj <;>
                        simp [iterStepDefWall, stepDefaultDefWall] at hmj <;>
                        rintro ⟨rfl, rfl⟩ <;> simp at hmj
                  rcases hdet_eq (by omega) htot_00 hno_00 with ⟨_, hZend_eq⟩
                  rw [← hZend_U', hZend_eq]
                  exact ⟨push0ZWall Zs, rfl, rfl⟩
            | succ w0' =>
              cases w0' with
              | zero => exact d1_b00_finish false 2 Ws (by decide) rfl
              | succ w0'' =>
                cases w0'' with
                | zero => exact d1_b00_finish true 2 (0 :: Ws) (by decide) rfl
                | succ z2 => exact d1_b00_finish false 3 (z2 :: Ws) (by decide) rfl
      · -- Deep Half 2
        rcases iter_split (j := j0 + 1) hj0_le hn with ⟨sj1, hsj1, hrem_d2⟩
        rw [hj0_step] at hsj1; simp only [Option.some.injEq] at hsj1; subst hsj1
        rcases unwind_above_suffix (n - (j0 + 1)) b1 true [m1] (List.replicate p 0 ++ [1, 0, 0])
            [1, 0, 0] Z1 (0 :: 0 :: 0 :: Z_end) (by simp; omega) (by simp [List.length_append]) hrem_d2 with
          ⟨iu, _, W₀, hiuW, _⟩
        have ht1 : iterStepDefWall ((j0 + 1) + iu) (false, [0, 2, 0, 0], 0 :: U) =
            some (true, 1 :: (List.replicate p 0 ++ [1, 0, 0]), W₀) := by
          rw [iter_add (j0 + 1) iu _ _ hj0_step]; exact hiuW
        rcases iter_E2a p [1, 0, 0] W₀ with ⟨he2a, he2a_mid⟩
        have ht2 : iterStepDefWall (((j0 + 1) + iu) + p) (false, [0, 2, 0, 0], 0 :: U) =
            some (true, [1, 1, 0, 0], List.replicate p 1 ++ W₀) := by
          rw [iter_add ((j0 + 1) + iu) p _ _ ht1]; exact he2a
        have ht2_lt : ((j0 + 1) + iu) + p < n := by
          by_contra hge
          if hlt : n < ((j0 + 1) + iu) + p then
            have heq : n = ((j0 + 1) + iu) + (n - ((j0 + 1) + iu)) := by omega
            rw [heq, iter_add ((j0 + 1) + iu) _ _ _ ht1] at hn
            rcases he2a_mid (n - ((j0 + 1) + iu)) (by omega) with ⟨rj, Zj, _, hrj⟩
            rw [hrj] at hn
            simp only [Option.some.injEq, Prod.mk.injEq] at hn
            have hlen := congrArg List.length hn.2.1
            simp [List.length_append] at hlen
          else
            have heq : n = ((j0 + 1) + iu) + p := by omega
            rw [heq, ht2] at hn; simp at hn
        have hp_split : ∃ W₂, List.replicate p 1 ++ W₀ = 1 :: 1 :: 1 :: W₂ := by
          have hp_eq : p = 3 + (p - 3) := by omega
          rw [hp_eq, List.replicate_add]
          exact ⟨List.replicate (p - 3) 1 ++ W₀, rfl⟩
        rcases hp_split with ⟨W₂, hW2⟩
        rw [hW2] at ht2
        have h4_d2 : iterStepDefWall 4 (true, [1, 1, 0, 0], 1 :: 1 :: 1 :: W₂) =
            some (true, [1, 0, 0], 0 :: 0 :: 0 :: (1 :: 1 :: 1 :: W₂)) := rfl
        have htot_d2 : iterStepDefWall ((((j0 + 1) + iu) + p) + 4) (false, [0, 2, 0, 0], 0 :: U) =
            some (true, [1, 0, 0], 0 :: 0 :: 0 :: (1 :: 1 :: 1 :: W₂)) := by
          rw [iter_add (((j0 + 1) + iu) + p) 4 _ _ ht2]; exact h4_d2
        have hno_d2 : ∀ j < ((((j0 + 1) + iu) + p) + 4), ∀ b_j M_j Z_j,
            iterStepDefWall j (false, [0, 2, 0, 0], 0 :: U) = some (b_j, M_j, Z_j) →
            ¬(b_j = true ∧ M_j = [1, 0, 0]) := by
          intro j hj b_j M_j Z_j hmj
          set base := ((j0 + 1) + iu) + p
          if hj_b : j ≤ base then
            exact hmin j (by omega) b_j M_j Z_j hmj
          else
            have heq : j = base + (j - base) := by omega
            rw [heq, iter_add base _ _ _ ht2] at hmj
            have hc : j - base = 1 ∨ j - base = 2 ∨ j - base = 3 := by omega
            rcases hc with hd | hd | hd <;> rw [hd] at hmj <;>
              simp [iterStepDefWall, stepDefaultDefWall] at hmj <;>
              rintro ⟨rfl, rfl⟩ <;> simp at hmj
        rcases hdet_eq (by omega) htot_d2 hno_d2 with ⟨_, hZend_eq⟩
        rw [← hZend_U', hZend_eq]
        exact ⟨1 :: W₂, rfl, rfl⟩
    -- (3d) Two consecutive D_0 steps from U = 1 :: 1 :: V force isDeep₂ = true ∧ 1 ≤ dk₂
    refine ⟨h3a, h3b, h3c, fun V U₂ dk₂ isDeep₂ hU11 _ hdk0 htcore2 => ?_⟩
    have hZend_U' : Z_end = U' := by simpa only [hdk0, repBBlkDefWall] using hZend_rep
    rw [hU11] at hn hmin
    rcases u11_trace hn_pos hn hmin with ⟨Zs, _, hZend_111⟩ | ⟨_, hB_Zend⟩
    · rw [hZend_U'] at hZend_111
      rcases htcore2 with ⟨_, hnoB_U2, n2, Z_end2, hn2_pos, hn2, hZend2_rep, hmin2, hdeep2_iff⟩
      rw [hZend_111] at hn2 hmin2 hdeep2_iff
      rcases u11_trace hn2_pos hn2 hmin2 with ⟨Zs2, hbad, _⟩ | ⟨hdeep2_ex, hB_Zend2⟩
      · cases hbad
      · refine ⟨hdeep2_iff.mpr hdeep2_ex, ?_⟩
        cases dk₂ with
        | zero =>
          rw [repBBlkDefWall] at hZend2_rep
          rw [hZend2_rep] at hB_Zend2
          exact False.elim (hnoB_U2 hB_Zend2)
        | succ _ => omega
    · rw [hZend_U'] at hB_Zend
      exact False.elim (hnoB_U' hB_Zend)
  exact ⟨s1_part1, s1_part2, s2_part12, s2_part3⟩
 exact ⟨⟨hcons_lt, hs3_bounds, hisB_iff, s3_psi_le_span, s3_shal_desc⟩, hs12⟩

end Solution

end BusyBeaver.M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE
