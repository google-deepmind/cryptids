/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.CProofArith

/-!
# Arithmetic Soundness of `C_NEQ + G_B2` Enumerator (`CEnumSoundnessBase`)

Proves inside **any** first-order model `A ⊨ PA`:
1. Closure of `CProofA A` under `0`, all 5 schema rules (`A16`, `A2`, `A5'`, `A7`, `G`),
   Modus Ponens (`cIA`), and Generalization (`cQA`).
2. Preservation of the definable proof-stack invariant `CStoreProofInv A st` across every
   `cEnumStepA A` transition, plus extraction of `CInconsistentA A` whenever `cEnumStepA A st =
   none`.
3. Non-stuttering `cEnumStepA A st = some st' → st' ≠ st`.
-/

@[expose] public section

namespace ZfcIndependentTm.Sigma1

open FirstOrder FirstOrder.Language

/-! ## 1. Closure Properties of `CProofA A` Inside Any `A ⊨ PA` -/

section CProofAClosure

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem pa_four_pos : ltA A (zeroA A) (ofNatA A 4) :=
  (pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 4)

theorem pa_left_le_cM (x y : A) : leA A x (cMA A x y) :=
  pa_le_trans hPA (pa_left_le_pairC hPA x y)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ (pa_four_pos hPA))
      (pa_le_add_self_right _ _))

theorem pa_right_le_cM (x y : A) : leA A y (cMA A x y) :=
  pa_le_trans hPA (pa_right_le_pairC hPA x y)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ (pa_four_pos hPA))
      (pa_le_add_self_right _ _))

theorem pa_left_le_cE (x y : A) : leA A x (cEA A x y) :=
  pa_le_trans hPA (pa_left_le_pairC hPA x y)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ (pa_four_pos hPA))
      (pa_le_add_self_right _ _))

theorem pa_right_le_cE (x y : A) : leA A y (cEA A x y) :=
  pa_le_trans hPA (pa_right_le_pairC hPA x y)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ (pa_four_pos hPA))
      (pa_le_add_self_right _ _))

/-- Single-step `CProofA` constructor when `φ` satisfies `IsCProofStepA` at index `0`. -/
private theorem cProofA_single {φ : A}
    (hstep : ∀ a b : A, betaA A a b (zeroA A) = φ → IsCProofStepA A a b (zeroA A)) :
    CProofA A φ := by
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) φ with ⟨a, b, _, h0⟩
  refine ⟨cPairA A (zeroA A) (cPairA A a b), ?_, ?_⟩
  · intro i hi
    have hi0 : i = zeroA A :=
      pa_le_antisymm hPA (by simpa [cFstA, pa_cUnpair_cPair hPA] using hi) (pa_zero_le hPA i)
    subst hi0
    simpa [cFstA, cSndA, pa_cUnpair_cPair hPA] using hstep a b h0
  · simpa [cFstA, cSndA, pa_cUnpair_cPair hPA] using h0

theorem cProofA_zero : CProofA A (zeroA A) :=
  cProofA_single hPA fun _ _ h0 => Or.inl h0

theorem cProofA_axA16 (a d h : A) : CProofA A (cAxA16A A a d h) :=
  cProofA_single hPA fun _ _ h0 => by
    right; left
    refine ⟨a, d, h, ?_, ?_, ?_, h0⟩
    · rw [h0]
      exact pa_le_trans hPA (pa_right_le_cI hPA _ a) (pa_right_le_cI hPA _ _)
    · rw [h0]
      exact pa_le_trans hPA (pa_right_le_cQ hPA h d)
        (pa_le_trans hPA (pa_left_le_cI hPA _ _)
          (pa_le_trans hPA (pa_left_le_cI hPA _ _) (pa_right_le_cI hPA _ _)))
    · rw [h0]
      exact pa_le_trans hPA (pa_left_le_cQ hPA h d)
        (pa_le_trans hPA (pa_left_le_cI hPA _ _)
          (pa_le_trans hPA (pa_left_le_cI hPA _ _) (pa_right_le_cI hPA _ _)))

theorem cProofA_axA2 (d h : A) : CProofA A (cAxA2A A d h) :=
  cProofA_single hPA fun _ _ h0 => by
    right; right; left
    refine ⟨d, h, ?_, ?_, h0⟩
    · rw [h0]
      exact pa_le_trans hPA (pa_left_le_cE hPA d h)
        (pa_le_trans hPA (pa_right_le_cQ hPA h _) (pa_left_le_cI hPA _ _))
    · rw [h0]
      exact pa_le_trans hPA (pa_left_le_cQ hPA h _) (pa_left_le_cI hPA _ _)

theorem cProofA_axA5' (a d h : A) : CProofA A (cAxA5'A A a d h) :=
  cProofA_single hPA fun _ _ h0 => by
    right; right; right; left
    refine ⟨a, d, h, ?_, ?_, ?_, h0⟩
    · rw [h0]
      exact pa_le_trans hPA (pa_left_le_cQ hPA a h)
        (pa_le_trans hPA (pa_right_le_cQ hPA d _) (pa_left_le_cI hPA _ _))
    · rw [h0]
      exact pa_le_trans hPA (pa_left_le_cQ hPA d _) (pa_left_le_cI hPA _ _)
    · rw [h0]
      exact pa_le_trans hPA (pa_right_le_cQ hPA a h)
        (pa_le_trans hPA (pa_right_le_cQ hPA d _) (pa_left_le_cI hPA _ _))

theorem cProofA_axA7 {a d h u : A} (hu : leA A u d) : CProofA A (cAxA7A A a d h u) :=
  cProofA_single hPA fun _ _ h0 => by
    right; right; right; right; left
    refine ⟨a, d, h, u, ?_, ?_, ?_, hu, h0⟩
    · rw [h0]
      exact pa_le_trans hPA (pa_right_le_cI hPA h a) (pa_le_trans hPA (pa_right_le_cI hPA _ _)
        (pa_right_le_cI hPA _ _))
    · rw [h0]
      exact pa_le_trans hPA (pa_right_le_cI hPA _ d) (pa_left_le_cI hPA _ _)
    · rw [h0]
      exact pa_le_trans hPA (pa_left_le_cI hPA h a) (pa_le_trans hPA (pa_right_le_cI hPA _ _)
        (pa_right_le_cI hPA _ _))

theorem cProofA_axG {a d h : A} (had : a ≠ d) (hah : a ≠ h) : CProofA A (cAxGA A a d h) :=
  cProofA_single hPA fun _ _ h0 => by
    right; right; right; right; right; left
    refine ⟨a, d, h, ?_, ?_, ?_, had, hah, h0⟩
    · rw [h0]
      exact pa_le_trans hPA (pa_left_le_cQ hPA a _)
        (pa_le_trans hPA (pa_right_le_cI hPA _ _)
          (pa_le_trans hPA (pa_left_le_cI hPA _ _) (pa_left_le_cI hPA _ _)))
    · rw [h0]
      exact pa_le_trans hPA (pa_left_le_cM hPA d h)
        (pa_le_trans hPA (pa_left_le_cI hPA _ _)
          (pa_le_trans hPA (pa_left_le_cI hPA _ _) (pa_left_le_cI hPA _ _)))
    · rw [h0]
      exact pa_le_trans hPA (pa_right_le_cM hPA d h)
        (pa_le_trans hPA (pa_left_le_cI hPA _ _)
          (pa_le_trans hPA (pa_left_le_cI hPA _ _) (pa_left_le_cI hPA _ _)))

private theorem isCProofStepA_congr_prefix {a₁ b₁ a₂ b₂ i : A}
    (hag : ∀ j : A, leA A j i → betaA A a₁ b₁ j = betaA A a₂ b₂ j)
    (h : IsCProofStepA A a₁ b₁ i) : IsCProofStepA A a₂ b₂ i := by
  have hi : betaA A a₁ b₁ i = betaA A a₂ b₂ i := hag i (pa_le_refl hPA i)
  unfold IsCProofStepA at h ⊢
  dsimp only at h ⊢
  rw [← hi]
  rcases h with h0 | h126 | h34 | h5 | h7 | hG | ⟨j1, j2, hj1, hj2, hmp⟩ | ⟨j, d0, hj, hd0, hgen⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h126)
  · exact Or.inr (Or.inr (Or.inl h34))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hG)))))
  · right; right; right; right; right; right; left
    refine ⟨j1, j2, hj1, hj2, ?_⟩
    rw [← hag j1 ((pa_lt_iff_le_and_ne hPA).mp hj1).1,
      ← hag j2 ((pa_lt_iff_le_and_ne hPA).mp hj2).1]
    exact hmp
  · right; right; right; right; right; right; right
    refine ⟨j, d0, hj, hd0, ?_⟩
    rw [← hag j ((pa_lt_iff_le_and_ne hPA).mp hj).1]
    exact hgen

/-- Transport `IsCProofStepA` across an index shift `j ↦ offset + j`. -/
private theorem isCProofStepA_shift {a₁ b₁ a₂ b₂ offset i : A}
    (hag : ∀ j : A, leA A j i → betaA A a₂ b₂ (addA A offset j) = betaA A a₁ b₁ j)
    (h : IsCProofStepA A a₁ b₁ i) : IsCProofStepA A a₂ b₂ (addA A offset i) := by
  have hi : betaA A a₂ b₂ (addA A offset i) = betaA A a₁ b₁ i := hag i (pa_le_refl hPA i)
  unfold IsCProofStepA at h ⊢
  dsimp only at h ⊢
  rw [hi]
  rcases h with h0 | h126 | h34 | h5 | h7 | hG | ⟨j1, j2, hj1, hj2, hmp⟩ | ⟨j, d0, hj, hd0, hgen⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h126)
  · exact Or.inr (Or.inr (Or.inl h34))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hG)))))
  · right; right; right; right; right; right; left
    refine ⟨addA A offset j1, addA A offset j2, ?_, ?_, ?_⟩
    · rw [pa_add_comm hPA offset j1, pa_add_comm hPA offset i]; exact pa_lt_add_right hPA offset hj1
    · rw [pa_add_comm hPA offset j2, pa_add_comm hPA offset i]; exact pa_lt_add_right hPA offset hj2
    · rw [hag j1 ((pa_lt_iff_le_and_ne hPA).mp hj1).1, hag j2 ((pa_lt_iff_le_and_ne hPA).mp hj2).1]
      exact hmp
  · right; right; right; right; right; right; right
    refine ⟨addA A offset j, d0, ?_, hd0, ?_⟩
    · rw [pa_add_comm hPA offset j, pa_add_comm hPA offset i]; exact pa_lt_add_right hPA offset hj
    · rw [hag j ((pa_lt_iff_le_and_ne hPA).mp hj).1]
      exact hgen

theorem cProofA_gen (d : A) {φ : A} (hφ : CProofA A φ) : CProofA A (cQA A d φ) := by
  rcases hφ with ⟨n, hsteps, hend⟩
  let len := cFstA A n
  let a := cFstA A (cSndA A n)
  let b := cSndA A (cSndA A n)
  rcases pa_beta_extend hPA a b (succA A len) (cQA A d φ) with ⟨a', b', hagree, hs⟩
  refine ⟨cPairA A (succA A len) (cPairA A a' b'), ?_, ?_⟩
  · intro i hi
    simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at hi ⊢
    rcases (pa_le_succ_iff_le_or_eq hPA).mp hi with hile | rfl
    · exact isCProofStepA_congr_prefix hPA
        (fun j hj => (hagree j ((pa_lt_succ_iff_le hPA).mpr (pa_le_trans hPA hj hile))).symm)
        (hsteps i hile)
    · right; right; right; right; right; right; right
      have hlt : ltA A len (succA A len) := (pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA len)
      refine ⟨len, d, hlt, ?_, ?_⟩
      · rw [hs]; exact pa_left_le_cQ hPA d φ
      · rw [hs, hagree len hlt, hend]
  · simpa [cFstA, cSndA, pa_cUnpair_cPair hPA] using hs

/-- Concatenate two `β`-sequences: `[0..k₁] ↦ beta a₁ b₁` and `[k₁+1 .. k₁+1+k₂] ↦ beta a₂ b₂`. -/
private theorem pa_beta_concat_seq (k₁ a₁ b₁ k₂ a₂ b₂ : A) :
    ∃ a b : A,
      (∀ i : A, leA A i k₁ → betaA A a b i = betaA A a₁ b₁ i) ∧
      (∀ j : A, leA A j k₂ → betaA A a b (addA A (succA A k₁) j) = betaA A a₂ b₂ j) := by
  let off := succA A k₁
  have hP : Definable1 A (fun m => ∃ a b : A,
      (∀ i : A, leA A i k₁ → betaA A a b i = betaA A a₁ b₁ i) ∧
      (∀ j : A, leA A j m → betaA A a b (addA A off j) = betaA A a₂ b₂ j)) := by
    let fm : A → A := cFstA A
    let fa : A → A := fun u => cFstA A (cSndA A u)
    let fb : A → A := fun u => cSndA A (cSndA A u)
    have hfm : DefinableFun1 A fm := pa_definableFun1_cFst hPA
    have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hbeta_u_i : DefinableFun2 A (fun u i => betaA A (fa u) (fb u) i) := by
      have heq : (fun u i => betaA A (fa u) (fb u) i) =
          fun u i => modA A (fa u) (addA A (ofNatA A 1) (mulA A (succA A i) (fb u))) := by
        funext u i; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
      rw [heq]
      exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
          (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.comp_right DefinableFun1.succ)
            (DefinableFun2.comp_left hfb)))
    have hbeta_u_oj : DefinableFun2 A (fun u j => betaA A (fa u) (fb u) (addA A off j)) := by
      have heq : (fun u j => betaA A (fa u) (fb u) (addA A off j)) =
          fun u j => modA A (fa u) (addA A (ofNatA A 1)
            (mulA A (addA A (ofNatA A 1) (addA A off j)) (fb u))) := by
        funext u j; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
      rw [heq]
      exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
          (DefinableFun2.app2 DefinableFun2.mul
            (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
              (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const off) DefinableFun2.snd))
            (DefinableFun2.comp_left hfb)))
    have hb1 : DefinableFun1 A (fun i => betaA A a₁ b₁ i) :=
      pa_definableFun1_beta hPA (DefinableFun1.const a₁) (DefinableFun1.const b₁) DefinableFun1.id
    have hb2 : DefinableFun1 A (fun j => betaA A a₂ b₂ j) :=
      pa_definableFun1_beta hPA (DefinableFun1.const a₂) (DefinableFun1.const b₂) DefinableFun1.id
    have hc1 : Definable1 A (fun u => ∀ i : A,
      leA A i k₁ → betaA A (fa u) (fb u) i = betaA A a₁ b₁ i) :=
      Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd (DefinableFun2.const k₁)).imp
        (Definable2.eq_fun2 hbeta_u_i (DefinableFun2.comp_right hb1)))
    have hc2 : Definable1 A (fun u => ∀ j : A,
      leA A j (fm u) → betaA A (fa u) (fb u) (addA A off j) = betaA A a₂ b₂ j) :=
      Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd
        (DefinableFun2.comp_left hfm)).imp
        (Definable2.eq_fun2 hbeta_u_oj (DefinableFun2.comp_right hb2)))
    exact Definable1.ex_pair hPA
      (R := fun m a b =>
        (∀ i : A, leA A i k₁ → betaA A a b i = betaA A a₁ b₁ i) ∧
        (∀ j : A, leA A j m → betaA A a b (addA A off j) = betaA A a₂ b₂ j))
      (hc1.and hc2)
  have hall : ∀ m : A, ∃ a b : A,
      (∀ i : A, leA A i k₁ → betaA A a b i = betaA A a₁ b₁ i) ∧
      (∀ j : A, leA A j m → betaA A a b (addA A off j) = betaA A a₂ b₂ j) := by
    refine pa_induction hPA hP ?_ ?_
    · rcases pa_beta_extend hPA a₁ b₁ off (betaA A a₂ b₂ (zeroA A)) with ⟨a', b', hag, hs⟩
      refine ⟨a', b', fun i hi => hag i ((pa_lt_succ_iff_le hPA).mpr hi), fun j hj => ?_⟩
      rw [pa_le_antisymm hPA hj (pa_zero_le hPA j), pa_add_zero hPA, hs]
    · rintro m ⟨a, b, ha1, ha2⟩
      rcases pa_beta_extend hPA a b (addA A off (succA A m)) (betaA A a₂ b₂ (succA A m)) with
        ⟨a', b', hag, hs⟩
      refine ⟨a', b', fun i hi => ?_, fun j hj => ?_⟩
      · have hilt : ltA A i (addA A off (succA A m)) := by
          rcases hi with ⟨d, hd⟩
          refine ⟨addA A d (succA A m), ?_⟩
          rw [pa_add_succ hPA, ← pa_add_assoc hPA, hd, ← pa_succ_add hPA]
        exact (hag i hilt).trans (ha1 i hi)
      · rcases (pa_le_succ_iff_le_or_eq hPA).mp hj with hjm | rfl
        · have hjlt : ltA A (addA A off j) (addA A off (succA A m)) := by
            rcases hjm with ⟨d, hd⟩
            exact ⟨d, by rw [← hd, pa_add_succ hPA, pa_add_assoc hPA, pa_add_succ hPA]⟩
          exact (hag _ hjlt).trans (ha2 j hjm)
        · exact hs
  exact hall k₂

theorem cProofA_mp {φ ψ : A} (himp : CProofA A (cIA A φ ψ)) (hφ : CProofA A φ) :
    CProofA A ψ := by
  rcases himp with ⟨n₁, hst1, hend1⟩
  rcases hφ with ⟨n₂, hst2, hend2⟩
  let k₁ := cFstA A n₁
  let a₁ := cFstA A (cSndA A n₁)
  let b₁ := cSndA A (cSndA A n₁)
  let k₂ := cFstA A n₂
  let a₂ := cFstA A (cSndA A n₂)
  let b₂ := cSndA A (cSndA A n₂)
  rcases pa_beta_concat_seq hPA k₁ a₁ b₁ k₂ a₂ b₂ with ⟨a₀, b₀, ha1, ha2⟩
  let kEnd := succA A (addA A (succA A k₁) k₂)
  rcases pa_beta_extend hPA a₀ b₀ kEnd ψ with ⟨a, b, hag, hψ⟩
  refine ⟨cPairA A kEnd (cPairA A a b), ?_, ?_⟩
  · intro i hi
    simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at hi ⊢
    rcases (pa_le_succ_iff_le_or_eq hPA).mp hi with hile | rfl
    · have hag_le : ∀ t : A, leA A t (addA A (succA A k₁) k₂) → betaA A a b t = betaA A a₀ b₀ t :=
        fun t ht => hag t ((pa_lt_succ_iff_le hPA).mpr ht)
      rcases pa_le_total hPA i k₁ with hik1 | hk1i
      · exact isCProofStepA_congr_prefix hPA
          (fun j hj => by
            have hjk1 := pa_le_trans hPA hj hik1
            have hj_end : leA A j (addA A (succA A k₁) k₂) :=
              pa_le_trans hPA hjk1 (pa_le_trans hPA ⟨ofNatA A 1, by rw [pa_ofNat_succ,
                pa_ofNat_zero, pa_add_succ hPA, pa_add_zero hPA]⟩ (pa_le_add_self_right _ _))
            rw [hag_le j hj_end, ha1 j hjk1])
          (hst1 i hik1)
      · by_cases hik1' : i = k₁
        · subst hik1'
          exact isCProofStepA_congr_prefix hPA
            (fun j hj => by
              have hj_end' : leA A j (addA A (succA A k₁) k₂) :=
                pa_le_trans hPA hj (pa_le_trans hPA ⟨ofNatA A 1, by rw [pa_ofNat_succ,
                  pa_ofNat_zero, pa_add_succ hPA, pa_add_zero hPA]⟩ (pa_le_add_self_right _ _))
              rw [hag_le j hj_end', ha1 j hj])
            (hst1 k₁ (pa_le_refl hPA k₁))
        · have hk1_lt : ltA A k₁ i := (pa_lt_iff_le_and_ne hPA).mpr ⟨hk1i, fun h => hik1' h.symm⟩
          rcases hk1_lt with ⟨j, hj⟩
          have hi_eq : i = addA A (succA A k₁) j := by rw [pa_succ_add hPA, ← pa_add_succ hPA, hj]
          have hj_le : leA A j k₂ := by
            rw [hi_eq] at hile
            rcases hile with ⟨d, hd⟩
            rw [pa_add_assoc hPA] at hd
            exact ⟨d, pa_add_left_cancel hPA hd⟩
          rw [hi_eq]
          exact isCProofStepA_shift hPA (offset := succA A k₁)
            (fun t ht => by
              have ht2 := pa_le_trans hPA ht hj_le
              have ht_end : leA A (addA A (succA A k₁) t) (addA A (succA A k₁) k₂) := by
                rcases ht2 with ⟨d, hd⟩; exact ⟨d, by rw [pa_add_assoc hPA, hd]⟩
              rw [hag_le _ ht_end, ha2 t ht2])
            (hst2 j hj_le)
    · right; right; right; right; right; right; left
      have hk1_le : leA A k₁ (addA A (succA A k₁) k₂) :=
        pa_le_trans hPA ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA,
          pa_add_zero hPA]⟩
          (pa_le_add_self_right _ _)
      have hj1_lt : ltA A k₁ kEnd := (pa_lt_succ_iff_le hPA).mpr hk1_le
      have hj2_lt : ltA A (addA A (succA A k₁) k₂) kEnd :=
        (pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA _)
      refine ⟨k₁, addA A (succA A k₁) k₂, hj1_lt, hj2_lt, ?_⟩
      rw [hag k₁ hj1_lt, ha1 k₁ (pa_le_refl hPA k₁), hend1,
        hag _ hj2_lt, ha2 k₂ (pa_le_refl hPA k₂), hend2, hψ]
  · simpa [cFstA, cSndA, pa_cUnpair_cPair hPA] using hψ

theorem pa_definable1_cProofA : Definable1 A (CProofA A) := by
  exact Definable1.ex (Definable2.of_pair hPA
    (Definable1.comp2 (pa_definable2_certC hPA)
      (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA)))

private theorem cpA_luk1 (v0 v1 v2 v3 : A) (h0 : leA A v1 v2) :
    CProofA A (cIA A (cIA A (cIA A v0 v1) v2) (cIA A (cIA A v2 v0) (cIA A v3 v0))) :=
  cProofA_axA7 hPA h0

private theorem cpA_luk2 (v0 v1 v2 v3 v4 : A) (h0 : leA A v3 v0) :
    CProofA A (cIA A (cIA A (cIA A (cIA A v0 v1) (cIA A v2 v1)) (cIA A v1 v3)) (cIA A v4
      (cIA A v1 v3))) :=
  cProofA_mp hPA (cpA_luk1 hPA (cIA A v1 v3) v0 (cIA A (cIA A v0 v1) (cIA A v2 v1)) v4
    (pa_le_trans hPA (pa_left_le_cI hPA v0 v1) (pa_left_le_cI hPA _ _)))
      (cpA_luk1 hPA v1 v3 v0 v2 h0)

private theorem cpA_luk3 (v0 v1 v2 v3 v4 v5 : A) (h0 : leA A v2 v3) :
    CProofA A (cIA A (cIA A (cIA A v0 (cIA A v1 v2)) (cIA A (cIA A v3 v1) (cIA A v4 v1)))
      (cIA A v5 (cIA A (cIA A v3 v1) (cIA A v4 v1)))) :=
  cProofA_mp hPA (cpA_luk1 hPA (cIA A (cIA A v3 v1) (cIA A v4 v1)) (cIA A v1 v2)
    (cIA A v0 (cIA A v1 v2)) v5
    (pa_right_le_cI hPA v0 (cIA A v1 v2))) (cpA_luk2 hPA v3 v1 v4 v2 v0 h0)

private theorem cpA_luk4 (v0 v1 v2 v3 : A) :
    CProofA A (cIA A v0 (cIA A (cIA A (cIA A v1 v2) v1) (cIA A v3 v1))) :=
  cProofA_mp hPA (cpA_luk3 hPA (cIA A v1 (zeroA A)) v1 v2 (cIA A v1 v2) v3 v0
    (pa_right_le_cI hPA v1 v2))
    (cpA_luk1 hPA v1 (zeroA A) (cIA A v1 v2) v3 (pa_zero_le hPA _))

private theorem cpA_luk5 (v0 v1 v2 : A) :
    CProofA A (cIA A (cIA A (cIA A v0 v1) v0) (cIA A v2 v0)) :=
  cProofA_mp hPA (cpA_luk4 hPA (zeroA A) v0 v1 v2) (cProofA_zero hPA)

private theorem cpA_luk6 (v0 v1 v2 v3 : A) :
    CProofA A (cIA A (cIA A (cIA A v0 v1) (cIA A v1 v2)) (cIA A v3 (cIA A v1 v2))) :=
  cProofA_mp hPA (cpA_luk1 hPA (cIA A v1 v2) v1 (cIA A v0 v1) v3 (pa_right_le_cI hPA v0 v1))
    (cpA_luk5 hPA v1 v2 v0)

private theorem cpA_luk7 (v0 v1 v2 v3 v4 : A) :
    CProofA A (cIA A (cIA A (cIA A v0 (cIA A v1 v2)) (cIA A v3 v1)) (cIA A v4 (cIA A v3 v1))) :=
  cProofA_mp hPA (cpA_luk1 hPA (cIA A v3 v1) (cIA A v1 v2) (cIA A v0 (cIA A v1 v2)) v4
    (pa_right_le_cI hPA v0 (cIA A v1 v2))) (cpA_luk6 hPA v3 v1 v2 v0)

private theorem cpA_luk8 (v0 v1 v2 v3 v4 v5 : A) :
    CProofA A (cIA A (cIA A (cIA A v0 (cIA A v1 v2)) (cIA A v3 (cIA A v2 v4))) (cIA A v5
      (cIA A v3 (cIA A v2 v4)))) :=
  cProofA_mp hPA (cpA_luk1 hPA (cIA A v3 (cIA A v2 v4)) (cIA A v1 v2) (cIA A v0 (cIA A v1 v2)) v5
    (pa_right_le_cI hPA v0 (cIA A v1 v2))) (cpA_luk7 hPA v3 v2 v4 v1 v0)

private theorem cpA_luk9 (v0 v1 v2 v3 : A) :
    CProofA A (cIA A v0 (cIA A (cIA A (cIA A v1 v2) v3) (cIA A v2 v3))) :=
  cProofA_mp hPA (cpA_luk8 hPA (cIA A v3 (zeroA A)) v1 v2 (cIA A (cIA A v1 v2) v3) v3 v0)
    (cpA_luk1 hPA v3 (zeroA A) (cIA A v1 v2) v2 (pa_zero_le hPA _))

private theorem cpA_luk10 (v0 v1 v2 : A) :
    CProofA A (cIA A (cIA A (cIA A v0 v1) v2) (cIA A v1 v2)) :=
  cProofA_mp hPA (cpA_luk9 hPA (zeroA A) v0 v1 v2) (cProofA_zero hPA)

private theorem cpA_luk11 (v0 v1 v2 : A) :
    CProofA A (cIA A v0 (cIA A (cIA A v0 v1) (cIA A v2 v1))) :=
  cProofA_mp hPA (cpA_luk10 hPA (cIA A v1 (zeroA A)) v0 (cIA A (cIA A v0 v1) (cIA A v2 v1)))
    (cpA_luk1 hPA v1 (zeroA A) v0 v2 (pa_zero_le hPA _))

private theorem cpA_luk12 (v0 v1 v2 v3 v4 : A) :
    CProofA A (cIA A (cIA A (cIA A (cIA A (cIA A v0 v1) v2) (cIA A v3 v2)) v0) (cIA A v4 v0)) :=
  cProofA_mp hPA (cpA_luk1 hPA v0 v1 (cIA A (cIA A (cIA A v0 v1) v2) (cIA A v3 v2)) v4
    (pa_le_trans hPA (pa_le_trans hPA (pa_right_le_cI hPA v0 v1) (pa_left_le_cI hPA _ _))
      (pa_left_le_cI hPA _ _)))
    (cpA_luk11 hPA (cIA A v0 v1) v2 v3)

private theorem cpA_luk13 (v0 v1 v2 v3 v4 v5 : A) :
    CProofA A (cIA A (cIA A (cIA A v0 v1) (cIA A (cIA A (cIA A v1 v2) v3) (cIA A v4 v3)))
      (cIA A v5 (cIA A (cIA A (cIA A v1 v2) v3) (cIA A v4 v3)))) :=
  cProofA_mp hPA (cpA_luk1 hPA (cIA A (cIA A (cIA A v1 v2) v3) (cIA A v4 v3)) v1 (cIA A v0 v1) v5
    (pa_right_le_cI hPA v0 v1)) (cpA_luk12 hPA v1 v2 v3 v4 v0)

private theorem cpA_luk14 (v0 v1 v2 v3 v4 v5 v6 : A) :
    CProofA A (cIA A (cIA A (cIA A v0 (cIA A (cIA A (cIA A v1 v2) v3) (cIA A v4 v3))) (cIA A v5 v1))
      (cIA A v6 (cIA A v5 v1))) :=
  cProofA_mp hPA (cpA_luk1 hPA (cIA A v5 v1) (cIA A (cIA A (cIA A v1 v2) v3) (cIA A v4 v3))
    (cIA A v0 (cIA A (cIA A (cIA A v1 v2) v3) (cIA A v4 v3))) v6
    (pa_right_le_cI hPA v0 _)) (cpA_luk13 hPA v5 v1 v2 v3 v4 v0)

private theorem cpA_luk15 (v0 v1 v2 v3 v4 v5 v6 v7 : A) :
    CProofA A (cIA A (cIA A (cIA A v0 (cIA A v1 v2)) (cIA A v3 (cIA A (cIA A (cIA A v2 v4) v5)
      (cIA A v6 v5))))
      (cIA A v7 (cIA A v3 (cIA A (cIA A (cIA A v2 v4) v5) (cIA A v6 v5))))) :=
  cProofA_mp hPA (cpA_luk1 hPA (cIA A v3 (cIA A (cIA A (cIA A v2 v4) v5) (cIA A v6 v5)))
    (cIA A v1 v2)
    (cIA A v0 (cIA A v1 v2)) v7 (pa_right_le_cI hPA v0 (cIA A v1 v2)))
      (cpA_luk14 hPA v3 v2 v4 v5 v6 v1 v0)

private theorem cpA_luk16 (v0 v1 v2 v3 v4 v5 : A) :
    CProofA A (cIA A v0 (cIA A (cIA A (cIA A v1 v2) (cIA A v3 v4)) (cIA A (cIA A (cIA A v2 v5) v4)
      (cIA A v3 v4)))) :=
  cProofA_mp hPA (cpA_luk15 hPA (cIA A (cIA A v3 v4) (zeroA A)) v1 v2 (cIA A (cIA A v1 v2)
    (cIA A v3 v4)) v5 v4 v3 v0)
    (cpA_luk1 hPA (cIA A v3 v4) (zeroA A) (cIA A v1 v2) (cIA A (cIA A v2 v5) v4) (pa_zero_le hPA _))

private theorem cpA_luk17 (v0 v1 v2 v3 v4 : A) :
    CProofA A (cIA A (cIA A (cIA A v0 v1) (cIA A v2 v3)) (cIA A (cIA A (cIA A v1 v4) v3)
      (cIA A v2 v3))) :=
  cProofA_mp hPA (cpA_luk16 hPA (zeroA A) v0 v1 v2 v3 v4) (cProofA_zero hPA)

private theorem cpA_luk18 (v0 v1 v2 v3 : A) :
    CProofA A (cIA A (cIA A (cIA A v0 v1) (cIA A v2 v3)) (cIA A (cIA A v0 v3) (cIA A v2 v3))) :=
  cProofA_mp hPA (cpA_luk17 hPA (cIA A v3 (zeroA A)) v0 (cIA A v0 v3) (cIA A v2 v3) v1)
    (cpA_luk1 hPA v3 (zeroA A) v0 v2 (pa_zero_le hPA _))

private theorem cpA_luk19 (v0 v1 v2 v3 : A) :
    CProofA A (cIA A (cIA A v0 (cIA A v1 v2)) (cIA A (cIA A (cIA A v0 v3) v2) (cIA A v1 v2))) :=
  cProofA_mp hPA (cpA_luk18 hPA v0 v3 (cIA A (cIA A v0 v3) v2) (cIA A v1 v2)) (cpA_luk11 hPA
    (cIA A v0 v3) v2 v1)

private theorem cpA_luk20 (v0 v1 v2 v3 v4 : A) (h0 : leA A v1 v2) :
    CProofA A (cIA A (cIA A (cIA A (cIA A (cIA A v0 v1) v2) v3) (cIA A v4 v0)) (cIA A (cIA A v2 v0)
      (cIA A v4 v0))) :=
  cProofA_mp hPA (cpA_luk19 hPA (cIA A (cIA A v0 v1) v2) (cIA A v2 v0) (cIA A v4 v0) v3)
    (cpA_luk1 hPA v0 v1 v2 v4 h0)

private theorem cpA_luk21 (v0 v1 v2 v3 v4 v5 : A) (h0 : leA A v3 v0) :
    CProofA A (cIA A (cIA A (cIA A (cIA A v0 v1) (cIA A v2 v1)) (cIA A (cIA A (cIA A v1 v3) v0) v4))
      (cIA A v5 (cIA A (cIA A (cIA A v1 v3) v0) v4))) :=
  cProofA_mp hPA (cpA_luk1 hPA (cIA A (cIA A (cIA A v1 v3) v0) v4) (cIA A v2 v1)
    (cIA A (cIA A v0 v1) (cIA A v2 v1)) v5
    (pa_right_le_cI hPA (cIA A v0 v1) (cIA A v2 v1))) (cpA_luk20 hPA v1 v3 v0 v4 v2 h0)

private theorem cpA_luk22 (v0 v1 v2 v3 v4 v5 : A) (h0 : leA A v3 (cIA A v4 v2)) (h1 : leA A v5 v4) :
    CProofA A (cIA A v0 (cIA A (cIA A (cIA A (cIA A v1 v2) v3) (cIA A v4 v2))
      (cIA A (cIA A (cIA A v2 v5) v4) (cIA A v1 v2)))) :=
  cProofA_mp hPA (cpA_luk21 hPA (cIA A v4 v2) (cIA A v1 v2) (cIA A (cIA A v2 v5) v4) v3
    (cIA A (cIA A (cIA A v2 v5) v4) (cIA A v1 v2)) v0 h0)
    (cpA_luk21 hPA v4 v2 v1 v5 (cIA A v1 v2) (cIA A (cIA A (cIA A v1 v2) v3) (cIA A v4 v2)) h1)

private theorem cpA_luk23 (v0 v1 v2 v3 v4 : A) (h0 : leA A v2 (cIA A v3 v1)) (h1 : leA A v4 v3) :
    CProofA A (cIA A (cIA A (cIA A (cIA A v0 v1) v2) (cIA A v3 v1)) (cIA A (cIA A (cIA A v1 v4) v3)
      (cIA A v0 v1))) :=
  cProofA_mp hPA (cpA_luk22 hPA (zeroA A) v0 v1 v2 v3 v4 h0 h1) (cProofA_zero hPA)

private theorem cpA_luk24 (v0 v1 v2 v3 v4 : A) (h0 : leA A v4 v0) :
    CProofA A (cIA A (cIA A (cIA A (cIA A v0 v1) v2) (cIA A v3 v1)) (cIA A (cIA A (cIA A v1 v4) v0)
      (cIA A v3 v1))) :=
  cProofA_mp hPA (cpA_luk17 hPA (cIA A (cIA A v3 v1) (zeroA A)) (cIA A v0 v1)
    (cIA A (cIA A v1 v4) v0) (cIA A v3 v1) v2)
    (cpA_luk23 hPA v3 v1 (zeroA A) v0 v4 (pa_zero_le hPA _) h0)

private theorem cpA_luk25 (v0 v1 v2 v3 : A) (h0 : leA A v2 v3) :
    CProofA A (cIA A (cIA A (cIA A (cIA A v0 v1) v2) v3) (cIA A (cIA A v3 v1) (cIA A v0 v1))) :=
  cProofA_mp hPA (cpA_luk24 hPA v3 (cIA A v0 v1) (cIA A v0 v1) (cIA A v3 v1) v2 h0)
    (cpA_luk18 hPA v3 (cIA A v0 v1) v0 v1)

private theorem cpA_luk26 (v0 v1 : A) : CProofA A (cIA A v0 (cIA A v1 v1)) :=
  cProofA_mp hPA (cpA_luk6 hPA (cIA A v1 (zeroA A)) v1 v1 v0) (cpA_luk5 hPA v1 (zeroA A) v1)

private theorem cpA_cId (a : A) : CProofA A (cIA A a a) :=
  cProofA_mp hPA (cpA_luk26 hPA (zeroA A) a) (cProofA_zero hPA)

private theorem cpA_luk28 (v0 v1 v2 : A) (h0 : leA A v1 v2) :
    CProofA A (cIA A (cIA A (cIA A v0 v1) v2) (cIA A (cIA A v2 v0) v0)) :=
  cProofA_mp hPA (cpA_luk24 hPA v2 v0 v0 (cIA A v2 v0) v1 h0) (cpA_cId hPA (cIA A (cIA A v2 v0) v0))

private theorem cpA_luk29 (v0 v1 : A) : CProofA A (cIA A v0 (cIA A (cIA A v0 v1) v1)) :=
  cProofA_mp hPA (cpA_luk10 hPA (cIA A v1 (zeroA A)) v0 (cIA A (cIA A v0 v1) v1)) (cpA_luk28 hPA v1
    (zeroA A) v0 (pa_zero_le hPA _))

private theorem cpA_luk30 (v0 v1 v2 : A) :
    CProofA A (cIA A (cIA A v0 v1) (cIA A (cIA A (cIA A v0 v2) v1) v1)) :=
  cProofA_mp hPA (cpA_luk18 hPA v0 v2 (cIA A (cIA A v0 v2) v1) v1) (cpA_luk29 hPA (cIA A v0 v2) v1)

private theorem cpA_luk31 (v0 v1 v2 v3 : A) :
    CProofA A (cIA A (cIA A (cIA A (cIA A v0 v1) v2) (cIA A (cIA A (cIA A v0 v3) v1) v1))
      (cIA A (cIA A (cIA A v0 v3) v1) v1)) :=
  cProofA_mp hPA (cpA_luk30 hPA (cIA A v0 v1) (cIA A (cIA A (cIA A v0 v3) v1) v1) v2)
    (cpA_luk30 hPA v0 v1 v3)

private theorem cpA_luk32 (v0 v1 v2 v3 : A) :
    CProofA A (cIA A (cIA A (cIA A (cIA A (cIA A v0 v1) v2) v2) v3) (cIA A (cIA A v0 v2) v3)) :=
  cProofA_mp hPA (cpA_luk25 hPA (cIA A v0 v2) v3 (cIA A (cIA A (cIA A v0 v1) v2) v2)
    (cIA A (cIA A (cIA A v0 v1) v2) v2) (pa_le_refl hPA _)) (cpA_luk31 hPA v0 v2 v3 v1)

private theorem cpA_cB (a b c : A) :
    CProofA A (cIA A (cIA A a b) (cIA A (cIA A b c) (cIA A a c))) :=
  cProofA_mp hPA (cpA_luk32 hPA a c b (cIA A (cIA A b c) (cIA A a c))) (cpA_luk25 hPA a c b b
    (pa_le_refl hPA _))

private theorem cpA_cPeirce (a b : A) : CProofA A (cIA A (cIA A (cIA A a b) a) a) :=
  cProofA_mp hPA (cpA_luk30 hPA a a b) (cpA_cId hPA a)

private theorem cpA_cK (a b : A) : CProofA A (cIA A a (cIA A b a)) :=
  cProofA_mp hPA (cpA_luk10 hPA (cIA A (zeroA A) b) a (cIA A b a)) (cpA_luk10 hPA (zeroA A) b a)

private theorem cpA_cComp {a b c : A} (hab : CProofA A (cIA A a b)) (hbc : CProofA A (cIA A b c)) :
    CProofA A (cIA A a c) :=
  cProofA_mp hPA (cProofA_mp hPA (cpA_cB hPA a b c) hab) hbc

private theorem cpA_cSwap (a b c : A) :
    CProofA A (cIA A (cIA A a (cIA A b c)) (cIA A b (cIA A a c))) :=
  cpA_cComp hPA (cpA_cB hPA a (cIA A b c) c) (cProofA_mp hPA (cpA_cB hPA b (cIA A (cIA A b c) c)
    (cIA A a c)) (cpA_luk29 hPA b c))

private theorem cpA_cB' (a b c : A) :
    CProofA A (cIA A (cIA A b c) (cIA A (cIA A a b) (cIA A a c))) :=
  cProofA_mp hPA (cpA_cSwap hPA (cIA A a b) (cIA A b c) (cIA A a c)) (cpA_cB hPA a b c)

/-- Unconstrained `cAxA7A` inside any `A ⊨ PA` (no `u ≤ d` side condition). -/
theorem cProofA_axA7_any (a d h u : A) : CProofA A (cAxA7A A a d h u) := by
  unfold cAxA7A
  have hpeirK : CProofA A (cIA A (cIA A (cIA A a u) a) (cIA A h a)) :=
    cpA_cComp hPA (cpA_cPeirce hPA a u) (cpA_cK hPA a h)
  have hstep :
    CProofA A (cIA A (cIA A (cIA A d a) (cIA A (cIA A a u) a)) (cIA A (cIA A d a) (cIA A h a))) :=
    cProofA_mp hPA (cpA_cB' hPA (cIA A d a) (cIA A (cIA A a u) a) (cIA A h a)) hpeirK
  exact cpA_cComp hPA (cpA_cB hPA (cIA A a u) d a) hstep

theorem pa_swA_cISwA (a b : A) :
    swA A hPA (cISwA A a b) = cIA A (swA A hPA a) (swA A hPA b) := by
  have h := congrArg (swA A hPA) (pa_swA_cIA hPA (swA A hPA a) (swA A hPA b))
  simpa only [pa_swA_invol hPA] using h.symm

theorem pa_swA_cQSwA (x a : A) :
    swA A hPA (cQSwA A x a) = cQA A (swA A hPA x) (swA A hPA a) := by
  have h := congrArg (swA A hPA) (pa_swA_cQA hPA (swA A hPA x) (swA A hPA a))
  simpa only [pa_swA_invol hPA] using h.symm

theorem pa_swA_cAxA16SwA (a d h : A) :
    swA A hPA (cAxA16SwA A a d h) = cAxA16A A (swA A hPA a) (swA A hPA d) (swA A hPA h) := by
  have h0 := congrArg (swA A hPA) (pa_swA_cAxA16A hPA (swA A hPA a) (swA A hPA d) (swA A hPA h))
  simpa only [pa_swA_invol hPA] using h0.symm

theorem pa_swA_cAxA2SwA (d h : A) :
    swA A hPA (cAxA2SwA A d h) = cAxA2A A (swA A hPA d) (swA A hPA h) := by
  have h0 := congrArg (swA A hPA) (pa_swA_cAxA2A hPA (swA A hPA d) (swA A hPA h))
  simpa only [pa_swA_invol hPA] using h0.symm

theorem pa_swA_cAxA5'SwA (a d h : A) :
    swA A hPA (cAxA5'SwA A a d h) = cAxA5'A A (swA A hPA a) (swA A hPA d) (swA A hPA h) := by
  have h0 := congrArg (swA A hPA) (pa_swA_cAxA5'A hPA (swA A hPA a) (swA A hPA d) (swA A hPA h))
  simpa only [pa_swA_invol hPA] using h0.symm

theorem pa_swA_cAxA7SwA (a d h u : A) :
    swA A hPA (cAxA7SwA A a d h u) =
      cAxA7A A (swA A hPA a) (swA A hPA d) (swA A hPA h) (swA A hPA u) := by
  have h0 :=
    congrArg (swA A hPA) (pa_swA_cAxA7A hPA (swA A hPA a) (swA A hPA d) (swA A hPA h) (swA A hPA u))
  simpa only [pa_swA_invol hPA] using h0.symm

theorem pa_swA_cAxGSwA (a d h : A) :
    swA A hPA (cAxGSwA A a d h) = cAxGA A (swA A hPA a) (swA A hPA d) (swA A hPA h) := by
  have h0 := congrArg (swA A hPA) (pa_swA_cAxGA hPA (swA A hPA a) (swA A hPA d) (swA A hPA h))
  simpa only [pa_swA_invol hPA] using h0.symm

end CProofAClosure

/-- Swapped-`OP_4P` provability predicate `CProofA A (swA A hPA φ)`, bridging the machine's
swapped-operand codes back to unswapped `CProofA A`. -/
noncomputable def CProofSwA (A : Type) [L_arith.Structure A] (hPA : A ⊨ PA) (φ : A) : Prop :=
  CProofA A (swA A hPA φ)

section CProofSwAClosure

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem cProofSwA_zero : CProofSwA A hPA (zeroA A) := by
  unfold CProofSwA; rw [pa_swA_zero hPA]; exact cProofA_zero hPA

theorem cProofSwA_axA16 (a d h : A) : CProofSwA A hPA (cAxA16SwA A a d h) := by
  unfold CProofSwA; rw [pa_swA_cAxA16SwA hPA]; exact cProofA_axA16 hPA _ _ _

theorem cProofSwA_axA2 (d h : A) : CProofSwA A hPA (cAxA2SwA A d h) := by
  unfold CProofSwA; rw [pa_swA_cAxA2SwA hPA]; exact cProofA_axA2 hPA _ _

theorem cProofSwA_axA5' (a d h : A) : CProofSwA A hPA (cAxA5'SwA A a d h) := by
  unfold CProofSwA; rw [pa_swA_cAxA5'SwA hPA]; exact cProofA_axA5' hPA _ _ _

theorem cProofSwA_axA7 (a d h u : A) : CProofSwA A hPA (cAxA7SwA A a d h u) := by
  unfold CProofSwA; rw [pa_swA_cAxA7SwA hPA]; exact cProofA_axA7_any hPA _ _ _ _

theorem cProofSwA_axG {a d h : A} (had : a ≠ d) (hah : a ≠ h) :
    CProofSwA A hPA (cAxGSwA A a d h) := by
  unfold CProofSwA; rw [pa_swA_cAxGSwA hPA]
  exact cProofA_axG hPA (fun heq => had (pa_swA_inj hPA heq)) (fun heq => hah (pa_swA_inj hPA heq))

theorem cProofSwA_mp {φ ψ : A} (himp : CProofSwA A hPA (cISwA A φ ψ))
    (hφ : CProofSwA A hPA φ) : CProofSwA A hPA ψ := by
  unfold CProofSwA at himp hφ ⊢
  rw [pa_swA_cISwA hPA] at himp
  exact cProofA_mp hPA himp hφ

theorem cProofSwA_gen (d : A) {φ : A} (hφ : CProofSwA A hPA φ) :
    CProofSwA A hPA (cQSwA A d φ) := by
  unfold CProofSwA at hφ ⊢
  rw [pa_swA_cQSwA hPA]
  exact cProofA_gen hPA (swA A hPA d) hφ

theorem pa_definable1_cProofSwA : Definable1 A (CProofSwA A hPA) :=
  Definable1.equiv (fun _ => Iff.rfl)
    ((pa_definable1_cProofA hPA).comp_fun (pa_definableFun1_swA hPA))

end CProofSwAClosure

/-! ## 2. Proof-Stack Invariant `CStackAllProofA` & `CStoreProofInv` (Swapped `OP_4P`) -/

/-- `w` is a `pairC`-coded stack whose elements all satisfy `CProofSwA A hPA`. -/
noncomputable def CStackAllProofA (A : Type) [L_arith.Structure A] (hPA : A ⊨ PA) (w : A) : Prop :=
  ∃ depth sc sd : A,
    betaA A sc sd (zeroA A) = zeroA A ∧
    (∀ j : A, ltA A j depth →
      CProofSwA A hPA (fstC A (betaA A sc sd (succA A j))) ∧
      sndC A (betaA A sc sd (succA A j)) = betaA A sc sd j) ∧
    betaA A sc sd depth = w

/-- Full soundness invariant on `CStoreA A`: `t`, `h`, and every element on stack `w` satisfy
`CProofSwA`. -/
noncomputable def CStoreProofInv (A : Type) [L_arith.Structure A] (hPA : A ⊨ PA) (st : CStoreA A) :
    Prop :=
  CProofSwA A hPA st.mem.t ∧ CProofSwA A hPA st.mem.h ∧ CStackAllProofA A hPA st.mem.w

section StoreProofInv

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem cStackAllProofA_zero : CStackAllProofA A hPA (zeroA A) := by
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (zeroA A) with ⟨sc, sd, _, h0⟩
  exact ⟨zeroA A, sc, sd, h0, fun j hj => absurd hj (pa_not_lt_zero hPA j), h0⟩

theorem cStackAllProofA_push {f w : A} (hf : CProofSwA A hPA f) (hw : CStackAllProofA A hPA w) :
    CStackAllProofA A hPA (pairC A f w) := by
  rcases hw with ⟨depth, sc, sd, h0, hsteps, hend⟩
  rcases pa_beta_extend hPA sc sd (succA A depth) (pairC A f w) with ⟨sc', sd', hag, hs⟩
  have h0_lt : ltA A (zeroA A) (succA A depth) :=
    (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA depth)
  refine ⟨succA A depth, sc', sd', (hag (zeroA A) h0_lt).trans h0, fun j hj => ?_, hs⟩
  have hj_le : leA A j depth := (pa_lt_succ_iff_le hPA).mp hj
  by_cases hjd : j = depth
  · subst hjd
    rw [hs, hag j hj, hend, pa_fstC_pairC hPA, pa_sndC_pairC hPA]
    exact ⟨hf, rfl⟩
  · have hj_lt : ltA A j depth := (pa_lt_iff_le_and_ne hPA).mpr ⟨hj_le, hjd⟩
    have hsj_lt : ltA A (succA A j) (succA A depth) := by
      rcases hj_lt with ⟨d, hd⟩
      exact (pa_lt_succ_iff_le hPA).mpr ⟨d, by rw [pa_succ_add hPA, ← pa_add_succ hPA, hd]⟩
    rw [hag (succA A j) hsj_lt, hag j hj]
    exact hsteps j hj_lt

theorem cStackAllProofA_pop {w : A} (hw : CStackAllProofA A hPA w) :
    CProofSwA A hPA (fstC A w) ∧ CStackAllProofA A hPA (sndC A w) := by
  rcases hw with ⟨depth, sc, sd, h0, hsteps, hend⟩
  rcases pa_cases hPA depth with rfl | ⟨d', rfl⟩
  · have hw0 : w = zeroA A := hend.symm.trans h0
    have hfst0 : fstC A (zeroA A) = zeroA A := by
      have hp := (pa_pairC_eq_zero_iff hPA (zeroA A) (zeroA A)).mpr ⟨rfl, rfl⟩
      simpa [hp] using pa_fstC_pairC hPA (zeroA A) (zeroA A)
    have hsnd0 : sndC A (zeroA A) = zeroA A := by
      have hp := (pa_pairC_eq_zero_iff hPA (zeroA A) (zeroA A)).mpr ⟨rfl, rfl⟩
      simpa [hp] using pa_sndC_pairC hPA (zeroA A) (zeroA A)
    rw [hw0, hfst0, hsnd0]
    exact ⟨cProofSwA_zero hPA, cStackAllProofA_zero hPA⟩
  · have hd'_lt : ltA A d' (succA A d') := (pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA d')
    rcases hsteps d' hd'_lt with ⟨hfst, hsnd⟩
    rw [hend] at hfst hsnd
    refine ⟨hfst, d', sc, sd, h0, fun j hj => hsteps j ?_, hsnd.symm⟩
    exact pa_lt_trans hPA hj hd'_lt

theorem pa_definable1_cStackAllProofA : Definable1 A (CStackAllProofA A hPA) := by
  let R : A → A → Prop := fun w p =>
    let depth := cFstA A p
    let sc := cFstA A (cSndA A p)
    let sd := cSndA A (cSndA A p)
    betaA A sc sd (zeroA A) = zeroA A ∧
    (∀ j : A, ltA A j depth →
      CProofSwA A hPA (fstC A (betaA A sc sd (succA A j))) ∧
      sndC A (betaA A sc sd (succA A j)) = betaA A sc sd j) ∧
    betaA A sc sd depth = w
  let fdep : A → A := fun u => cFstA A (cSndA A u)
  let fsc : A → A := fun u => cFstA A (cSndA A (cSndA A u))
  let fsd : A → A := fun u => cSndA A (cSndA A (cSndA A u))
  have hfdep : DefinableFun1 A fdep := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
  have hfsc : DefinableFun1 A fsc :=
    (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA))
  have hfsd : DefinableFun1 A fsd :=
    (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA))
  have hbeta0 : DefinableFun1 A (fun u => betaA A (fsc u) (fsd u) (zeroA A)) :=
    pa_definableFun1_beta hPA hfsc hfsd (DefinableFun1.const (zeroA A))
  have hbetad : DefinableFun1 A (fun u => betaA A (fsc u) (fsd u) (fdep u)) :=
    pa_definableFun1_beta hPA hfsc hfsd hfdep
  have hBody : Definable1 A (fun u => R (cFstA A u) (cSndA A u)) := by
    have h1 := Definable1.eq_const_right (c := zeroA A) hbeta0
    have h2 : Definable1 A (fun u => ∀ j : A, ltA A j (fdep u) →
        CProofSwA A hPA (fstC A (betaA A (fsc u) (fsd u) (succA A j))) ∧
        sndC A (betaA A (fsc u) (fsd u) (succA A j)) = betaA A (fsc u) (fsd u) j) := by
      refine Definable1.all (Definable2.of_pair hPA ?_)
      have hu : DefinableFun1 A (cFstA A) := pa_definableFun1_cFst hPA
      have hj : DefinableFun1 A (cSndA A) := pa_definableFun1_cSnd hPA
      have hlt : Definable1 A (fun x => ltA A (cSndA A x) (fdep (cFstA A x))) :=
        pa_lt_funs_definable hj (hfdep.comp hu)
      have hbJ :
        DefinableFun1 A (fun x => betaA A (fsc (cFstA A x)) (fsd (cFstA A x)) (cSndA A x)) :=
        pa_definableFun1_beta hPA (hfsc.comp hu) (hfsd.comp hu) hj
      have hbSJ :
        DefinableFun1 A (fun x => betaA A (fsc (cFstA A x)) (fsd (cFstA A x))
        (succA A (cSndA A x))) :=
        pa_definableFun1_beta hPA (hfsc.comp hu) (hfsd.comp hu) (DefinableFun1.succ.comp hj)
      have hcp :
        Definable1 A (fun x => CProofSwA A hPA (fstC A (betaA A (fsc (cFstA A x)) (fsd (cFstA A x))
        (succA A (cSndA A x))))) :=
        Definable1.comp_fun (pa_definable1_cProofSwA hPA) ((pa_definableFun1_fstC hPA).comp hbSJ)
      have hsn :
        Definable1 A (fun x => sndC A (betaA A (fsc (cFstA A x)) (fsd (cFstA A x))
        (succA A (cSndA A x))) =
          betaA A (fsc (cFstA A x)) (fsd (cFstA A x)) (cSndA A x)) :=
        Definable1.eq_funs ((pa_definableFun1_sndC hPA).comp hbSJ) hbJ
      exact hlt.imp (hcp.and hsn)
    have h3 := Definable1.eq_funs hbetad (pa_definableFun1_cFst hPA)
    exact h1.and (h2.and h3)
  refine Definable1.equiv (fun w => ?_) (pa_definable1_ex hPA hBody)
  constructor
  · rintro ⟨depth, sc, sd, h0, hsteps, hend⟩
    refine ⟨cPairA A depth (cPairA A sc sd), ?_⟩
    simp only [R, cFstA, cSndA, pa_cUnpair_cPair hPA]
    exact ⟨h0, hsteps, hend⟩
  · rintro ⟨p, h0, hsteps, hend⟩
    exact ⟨cFstA A p, cFstA A (cSndA A p), cSndA A (cSndA A p), h0, hsteps, hend⟩

theorem cStoreProofInv_init : CStoreProofInv A hPA (cInitStoreA A) :=
  ⟨cProofSwA_zero hPA, cProofSwA_zero hPA, cStackAllProofA_zero hPA⟩

private theorem pa_add_eq_one_cases {x y : A} (h : addA A x y = ofNatA A 1) :
    x = ofNatA A 1 ∨ y = ofNatA A 1 := by
  rcases pa_cases hPA x with rfl | ⟨x', rfl⟩
  · right; rwa [pa_zero_add hPA] at h
  · left
    rw [pa_succ_add hPA] at h
    have hxy0 : addA A x' y = zeroA A := pa_succ_inj hPA h
    have hx'0 : x' = zeroA A := ((pa_add_eq_zero_iff hPA).mp hxy0).1
    rw [hx'0]; rfl

/-- A raw `cStepCmdA` step preserves the proof invariant, and yields `CInconsistentA A` on `none`.
-/
theorem cStoreProofInv_stepCmd {m : CMemA A} (ht : CProofSwA A hPA m.t) (hh : CProofSwA A hPA m.h)
    (hw : CStackAllProofA A hPA m.w) (cmd : CCmdA A) :
    match cStepCmdA A cmd m with
    | none => CInconsistentA A
    | some m' => CProofSwA A hPA m'.t ∧ CProofSwA A hPA m'.h ∧ CStackAllProofA A hPA m'.w := by
  classical
  cases cmd with
  | shift =>
    simp only [cStepCmdA]
    by_cases hsum : addA A m.t m.h = ofNatA A 1
    · simp only [hsum, ↓reduceIte]
      rcases pa_add_eq_one_cases hPA hsum with ht1 | hh1
      · unfold CInconsistentA; unfold CProofSwA at ht; rw [ht1, pa_swA_one hPA] at ht; exact ht
      · unfold CInconsistentA; unfold CProofSwA at hh; rw [hh1, pa_swA_one hPA] at hh; exact hh
    · simp only [hsum, ↓reduceIte]
      rcases cStackAllProofA_pop hPA hw with ⟨hfst, hsnd⟩
      exact ⟨hh, hfst, hsnd⟩
  | mp x =>
    simp only [cStepCmdA]
    by_cases hmp : m.h = cISwA A m.t (addA A m.d x)
    · simp only [hmp, ↓reduceIte]
      have hv : CProofSwA A hPA (addA A m.d x) :=
        cProofSwA_mp hPA (by rwa [← hmp]) ht
      exact ⟨hv, cProofSwA_zero hPA, cStackAllProofA_push hPA (cProofSwA_zero hPA) hw⟩
    · simp only [hmp, ↓reduceIte]
      exact ⟨cProofSwA_zero hPA, cProofSwA_zero hPA, hw⟩
  | ax a x y =>
    simp only [cStepCmdA]
    set d2 := addA A m.d x
    set h2 := addA A m.h y
    have hw0 := cStackAllProofA_push hPA ht hw
    have hw1 := cStackAllProofA_push hPA (cProofSwA_gen hPA m.d hh) hw0
    have hw2 := cStackAllProofA_push hPA (cProofSwA_axA7 hPA a d2 h2 m.d) hw1
    have hw3 := cStackAllProofA_push hPA (cProofSwA_axA2 hPA d2 h2) hw2
    have hw4 := cStackAllProofA_push hPA (cProofSwA_axA5' hPA a d2 h2) hw3
    have hw5 := cStackAllProofA_push hPA (cProofSwA_axA16 hPA a d2 h2) hw4
    have ht' : CProofSwA A hPA (if a ≠ d2 ∧ a ≠ h2 then cAxGSwA A a d2 h2 else zeroA A) := by
      by_cases hne : a ≠ d2 ∧ a ≠ h2
      · rw [ite_eq_left hne]; exact cProofSwA_axG hPA hne.1 hne.2
      · rw [ite_eq_right hne]; exact cProofSwA_zero hPA
    exact ⟨ht', cProofSwA_zero hPA, hw5⟩

/-- A `GATE_EQ` `cStepPlA` step preserves the proof invariant, and yields `CInconsistentA A` on
`none`. -/
theorem cStoreProofInv_stepPl {m : CMemA A} (ht : CProofSwA A hPA m.t) (hh : CProofSwA A hPA m.h)
    (hw : CStackAllProofA A hPA m.w) (code : A) :
    match cStepPlA A code m with
    | none => CInconsistentA A
    | some (_, m') => CProofSwA A hPA m'.t ∧ CProofSwA A hPA m'.h ∧ CStackAllProofA A hPA m'.w := by
  classical
  have key := cStoreProofInv_stepCmd hPA ht hh hw (cDecodeStepA A code).1
  unfold cStepPlA
  dsimp only
  cases hd : (cDecodeStepA A code).1 with
  | shift =>
    rw [hd] at key
    try dsimp only
    cases hc : cStepCmdA A .shift m with
    | none => rw [hc] at key; exact key
    | some m' => rw [hc] at key; exact key
  | mp x =>
    rw [hd] at key
    try dsimp only
    cases hc : cStepCmdA A (.mp x) m with
    | none => rw [hc] at key; exact key
    | some m' => rw [hc] at key; exact key
  | ax a x y =>
    rw [hd] at key
    try dsimp only
    cases hc : cStepCmdA A (.ax a x y) m with
    | none => rw [hc] at key; exact key
    | some m' =>
      rw [hc] at key
      dsimp only
      by_cases had : a = addA A m.d x
      · rw [ite_eq_left had]; dsimp only; exact ⟨cProofSwA_zero hPA, cProofSwA_zero hPA, key.2.2⟩
      · rw [ite_eq_right had]; exact key

/-- Every `cEnumStepA` preserves `CStoreProofInv` on `some st'`, and yields `CInconsistentA A` on
`none`. -/
theorem cStoreProofInv_step {st : CStoreA A} (hinv : CStoreProofInv A hPA st) :
    match cEnumStepA A st with
    | none => CInconsistentA A
    | some st' => CStoreProofInv A hPA st' := by
  classical
  rcases hinv with ⟨ht, hh, hw⟩
  have key := cStoreProofInv_stepPl hPA ht hh hw
    (if st.pl = zeroA A then st.np else subA A st.pl (ofNatA A 1))
  unfold cEnumStepA
  dsimp only
  cases hc : cStepPlA A (if st.pl = zeroA A then st.np else subA A st.pl (ofNatA A 1)) st.mem with
  | none => rw [hc] at key; exact key
  | some res =>
    rcases res with ⟨pl', m'⟩
    rw [hc] at key
    exact key

/-- Every `some` step of `cEnumStepA` strictly changes `(np, pl)`, hence `st' ≠ st`. -/
theorem cEnumStepA_ne_of_some {st st' : CStoreA A} (h : cEnumStepA A st = some st') :
    st'.np ≠ st.np ∨ st'.pl ≠ st.pl := by
  classical
  unfold cEnumStepA at h
  dsimp only at h
  cases hstep :
    cStepPlA A (if st.pl = zeroA A then st.np else subA A st.pl (ofNatA A 1)) st.mem with
  | none => simp [hstep] at h
  | some res =>
    rcases res with ⟨pl', mem'⟩
    have hle := pa_cStepPlA_snd_le hPA hstep
    simp only [hstep, Option.some.injEq] at h
    subst h
    dsimp only
    by_cases hpl : st.pl = zeroA A
    · left
      rw [ite_eq_left hpl]
      intro heq
      have hlt : ltA A st.np (succA A st.np) :=
        ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩
      rw [heq] at hlt
      exact pa_lt_irrefl hPA _ hlt
    · right
      rw [ite_eq_right hpl] at hle
      have hpos : ltA A (zeroA A) st.pl :=
        (pa_lt_iff_le_and_ne hPA).mpr ⟨pa_zero_le hPA st.pl, fun h => hpl h.symm⟩
      have hsub_lt : ltA A (subA A st.pl (ofNatA A 1)) st.pl := by
        have h1_le : leA A (ofNatA A 1) st.pl := by
          rcases hpos with ⟨w, hw⟩
          exact ⟨w, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, ← pa_add_succ hPA, ← hw,
            pa_zero_add hPA]⟩
        exact pa_sub_lt_self hPA h1_le ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 1))
      have hlt := pa_lt_of_le_of_lt' hPA hle hsub_lt
      intro heq
      rw [heq] at hlt
      exact pa_lt_irrefl hPA _ hlt

end StoreProofInv

end ZfcIndependentTm.Sigma1
