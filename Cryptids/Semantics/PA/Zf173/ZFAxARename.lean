/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.InternalND

/-!
# General-Position Variable Renaming for `ZFAxA` Inside `PAModel` (`ZFAxARename`)

Proves `ndProvA_rename_zfAx : ∀ rArg ψ : PAM M, ZFAxA ψ → NDProvA ZFAxA 0 (renameA rArg ψ)`
directly inside `NDProvA ZFAxA` with zero circularity:
- The 4 concrete axioms (`foAxExtA`, `foAxPowA`, `foAxUniA`, `foAxInfA`) via `ndProvA_alphaRename`,
  `ndProvA_exAlpha`, and `ndProvA_allI`/`ndProvA_allE`.
- The replacement schema `foAxRepA φ` via internal `freshAlphaA` and general-position renaming
  mirroring `ZFBasicSets1.repStmt`.
-/

@[expose] public section


namespace ConjectureMachines.Semantics.PA.Zf173

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM

section Helpers

variable {M : Type} [PAStructure M] [PAModel M]

private theorem pam_nat_lt {j k : ℕ} (h : j < k) : (j : PAM M) < (k : PAM M) :=
  natCast_lt_iff.mpr h

private theorem pam_one_lt {k : ℕ} (h : 1 < k) : (1 : PAM M) < (k : PAM M) := by
  simpa using pam_nat_lt h

private theorem pam_zero_lt_one : (0 : PAM M) < (1 : PAM M) := by
  simpa using pam_nat_lt (by decide : 0 < 1)

private theorem pam_nat_ne {j k : ℕ} (h : j ≠ k) : (j : PAM M) ≠ (k : PAM M) :=
  fun e ↦ h (natCast_inj_pam.mp e)

private theorem pam_one_ne {k : ℕ} (h : 1 ≠ k) : (1 : PAM M) ≠ (k : PAM M) := by
  simpa using pam_nat_ne h

private theorem pam_ne_one {j : ℕ} (h : j ≠ 1) : (j : PAM M) ≠ (1 : PAM M) := by
  simpa using pam_nat_ne h

private theorem rEval_nat_ne (rArg : PAM M) {j k : ℕ} (h : j ≠ k) :
    rEval rArg (j : PAM M) ≠ rEval rArg (k : PAM M) :=
  fun e ↦ h (natCast_inj_pam.mp (rEval_inj rArg e))

private theorem rEval_one_ne (rArg : PAM M) {k : ℕ} (h : 1 ≠ k) :
    rEval rArg 1 ≠ rEval rArg (k : PAM M) := by
  simpa using rEval_nat_ne rArg h

private theorem rEval_ne_one (rArg : PAM M) {j : ℕ} (h : j ≠ 1) :
    rEval rArg (j : PAM M) ≠ rEval rArg 1 := by
  simpa using rEval_nat_ne rArg h

private theorem pam_add_lt_add (a : PAM M) {j k : ℕ} (h : j < k) :
    a + (j : PAM M) < a + (k : PAM M) :=
  add_lt_add_left_pam (pam_nat_lt h) a

private theorem pam_lt_add_one (a : PAM M) : a < a + 1 := by
  simp

private theorem pam_lt_add_two (a : PAM M) : a < a + 2 := by
  simpa using pam_add_lt_add a (by decide : 0 < 2)

private theorem pam_lt_add_three (a : PAM M) : a < a + 3 := by
  simpa using pam_add_lt_add a (by decide : 0 < 3)

private theorem pam_add_one_lt_add (a : PAM M) {k : ℕ} (h : 1 < k) :
    a + 1 < a + (k : PAM M) := by
  simpa using pam_add_lt_add a h

private theorem pam_add_one_lt_add_two (a : PAM M) : a + 1 < a + 2 := by
  simpa using pam_add_lt_add a (by decide : 1 < 2)

private theorem pam_add_one_lt_add_three (a : PAM M) : a + 1 < a + 3 := by
  simpa using pam_add_lt_add a (by decide : 1 < 3)

private theorem pam_add_two_lt_add_three (a : PAM M) : a + 2 < a + 3 := by
  simpa using pam_add_lt_add a (by decide : 2 < 3)

private theorem pam_zero_ne_one : (0 : PAM M) ≠ 1 := (one_ne_zero_pam (M := M)).symm

private theorem pam_zero_ne_two : (0 : PAM M) ≠ 2 := by
  simpa using pam_nat_ne (M := M) (by decide : 0 ≠ 2)

private theorem pam_zero_ne_three : (0 : PAM M) ≠ 3 := by
  simpa using pam_nat_ne (M := M) (by decide : 0 ≠ 3)

private theorem pam_one_ne_two : (1 : PAM M) ≠ 2 := by
  simpa using pam_nat_ne (M := M) (by decide : 1 ≠ 2)

private theorem pam_one_ne_three : (1 : PAM M) ≠ 3 := by
  simpa using pam_nat_ne (M := M) (by decide : 1 ≠ 3)

private theorem pam_two_ne_three : (2 : PAM M) ≠ 3 := by
  simpa using pam_nat_ne (M := M) (by decide : 2 ≠ 3)

private theorem pam_lt_add_succ (a : PAM M) (k : ℕ) : a < a + ((k + 1 : ℕ) : PAM M) := by
  simpa using pam_add_lt_add a (Nat.zero_lt_succ k)

private theorem pam_nat_le_add (k : ℕ) (a : PAM M) : (k : PAM M) ≤ a + (k : PAM M) := by
  simpa [add_comm] using le_add_right_pam (k : PAM M) a

private theorem pam_lt_of_lt_of_add {x M₀ : PAM M} (hx : x < M₀) (k : PAM M) :
    x < M₀ + k :=
  lt_of_lt_of_le hx (le_add_right_pam M₀ k)

/-! ## 1. Connective Syntax Helpers & Substitution Commutation -/

@[simp] theorem hasBoundA_neg (v φ : PAM M) : hasBoundA v (fNegA φ) = hasBoundA v φ := by
  rcases hasBoundA_bit v φ with h | h <;> simp [fNegA, bOrA, h, one_ne_zero_pam]

@[simp] theorem usesVarA_neg (v φ : PAM M) : usesVarA v (fNegA φ) = usesVarA v φ := by
  rcases usesVarA_bit v φ with h | h <;> simp [fNegA, bOrA, h, one_ne_zero_pam]

@[simp] theorem hasFreeA_neg (v φ : PAM M) : hasFreeA v (fNegA φ) = hasFreeA v φ := by
  rcases hasFreeA_bit v φ with h | h <;> simp [fNegA, bOrA, h, one_ne_zero_pam]

@[simp] theorem substA_neg (x y φ : PAM M) : substA x y (fNegA φ) = fNegA (substA x y φ) := by
  simp [fNegA]

@[simp] theorem renameA_neg (rArg φ : PAM M) : renameA rArg (fNegA φ) = fNegA (renameA rArg φ) := by
  simp [fNegA]

theorem hasBoundA_and_zero {v φ ψ : PAM M} :
    hasBoundA v (fAndA φ ψ) = 0 ↔ hasBoundA v φ = 0 ∧ hasBoundA v ψ = 0 := by
  simp [fAndA]

theorem usesVarA_and_zero {v φ ψ : PAM M} :
    usesVarA v (fAndA φ ψ) = 0 ↔ usesVarA v φ = 0 ∧ usesVarA v ψ = 0 := by
  simp [fAndA]

theorem hasFreeA_and_zero {v φ ψ : PAM M} :
    hasFreeA v (fAndA φ ψ) = 0 ↔ hasFreeA v φ = 0 ∧ hasFreeA v ψ = 0 := by
  simp [fAndA]

@[simp] theorem substA_and (x y φ ψ : PAM M) :
    substA x y (fAndA φ ψ) = fAndA (substA x y φ) (substA x y ψ) := by
  simp [fAndA]

@[simp] theorem renameA_and (rArg φ ψ : PAM M) :
    renameA rArg (fAndA φ ψ) = fAndA (renameA rArg φ) (renameA rArg ψ) := by
  simp [fAndA]

theorem hasBoundA_iff_zero {v φ ψ : PAM M} :
    hasBoundA v (fIffA φ ψ) = 0 ↔ hasBoundA v φ = 0 ∧ hasBoundA v ψ = 0 := by
  simp [fIffA, hasBoundA_and_zero]; tauto

theorem usesVarA_iff_zero {v φ ψ : PAM M} :
    usesVarA v (fIffA φ ψ) = 0 ↔ usesVarA v φ = 0 ∧ usesVarA v ψ = 0 := by
  simp [fIffA, usesVarA_and_zero]; tauto

theorem hasFreeA_iff_zero {v φ ψ : PAM M} :
    hasFreeA v (fIffA φ ψ) = 0 ↔ hasFreeA v φ = 0 ∧ hasFreeA v ψ = 0 := by
  simp [fIffA, hasFreeA_and_zero]; tauto

@[simp] theorem substA_iff (x y φ ψ : PAM M) :
    substA x y (fIffA φ ψ) = fIffA (substA x y φ) (substA x y ψ) := by
  simp [fIffA]

@[simp] theorem renameA_iff (rArg φ ψ : PAM M) :
    renameA rArg (fIffA φ ψ) = fIffA (renameA rArg φ) (renameA rArg ψ) := by
  simp [fIffA]

theorem hasBoundA_ex_zero {v x φ : PAM M} :
    hasBoundA v (fExA x φ) = 0 ↔ v ≠ x ∧ hasBoundA v φ = 0 := by
  simp [fExA]

theorem usesVarA_ex_zero {v x φ : PAM M} :
    usesVarA v (fExA x φ) = 0 ↔ v ≠ x ∧ usesVarA v φ = 0 := by
  simp [fExA]

theorem hasFreeA_ex_zero {v x φ : PAM M} :
    hasFreeA v (fExA x φ) = 0 ↔ v = x ∨ hasFreeA v φ = 0 := by
  simp [fExA]

@[simp] theorem substA_ex (x y z φ : PAM M) :
    substA x y (fExA z φ) = if z = x then fExA z φ else fExA z (substA x y φ) := by
  simp only [fExA, substA_neg, substA_all]
  split_ifs <;> rfl

@[simp] theorem renameA_ex (rArg x φ : PAM M) :
    renameA rArg (fExA x φ) = fExA (rEval rArg x) (renameA rArg φ) := by
  simp [fExA]

theorem fListSubstA_comm {x y u v c : PAM M} (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) :
    fListSubstA u v (fListSubstA x y c) = fListSubstA x y (fListSubstA u v c) := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ x₀ y₀ u₀ v₀ : PAM M,
      x₀ ≠ u₀ → x₀ ≠ v₀ → y₀ ≠ u₀ →
      fListSubstA u₀ v₀ (fListSubstA x₀ y₀ c₀) =
        fListSubstA x₀ y₀ (fListSubstA u₀ v₀ c₀)) := by
    have hbody : PADefN 5 (fun xs : Fin 5 → PAM M ↦
        xs 1 ≠ xs 3 → xs 1 ≠ xs 4 → xs 2 ≠ xs 3 →
        fListSubstA (xs 3) (xs 4) (fListSubstA (xs 1) (xs 2) (xs 0)) =
          fListSubstA (xs 1) (xs 2) (fListSubstA (xs 3) (xs 4) (xs 0))) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 3)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 4)))
          (paDef_imp (paDef_not (paDef_eq (paFun_proj 2) (paFun_proj 3)))
            (paDef_eq
              (paFun_fListSubstA (paFun_proj 3) (paFun_proj 4)
                (paFun_fListSubstA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))
              (paFun_fListSubstA (paFun_proj 1) (paFun_proj 2)
                (paFun_fListSubstA (paFun_proj 3) (paFun_proj 4) (paFun_proj 0))))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all (paDef_all hbody))))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ forall_congr' fun u₀ ↦
      forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 5) = ((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 5) = (((Fin.last 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 5) = ((Fin.last 2).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 5) = (Fin.last 3).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 5) = Fin.last 4 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih x₀ y₀ u₀ v₀ h1 h2 h3 ↦ ?_) c x y u v hxu hxv hyu
  by_cases hc : c₀ = 0
  · subst hc; simp [fListSubstA_zero]
  · have hc' := fConsA_eta hc
    conv_lhs => rw [hc', fListSubstA_cons, fListSubstA_cons]
    conv_rhs => rw [hc', fListSubstA_cons, fListSubstA_cons]
    rw [ih (fListTailA c₀) (fListTailA_lt hc) x₀ y₀ u₀ v₀ h1 h2 h3]
    congr 1
    by_cases ha : fListHeadA c₀ = x₀
    · simp [ha, h1, h3]
    · by_cases hb : fListHeadA c₀ = u₀
      · simp [hb, h1.symm, h2.symm]
      · simp [ha, hb]

theorem substA_comm {x y u v φ : PAM M} (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) :
    substA u v (substA x y φ) = substA x y (substA u v φ) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ u₀ v₀ : PAM M,
      x₀ ≠ u₀ → x₀ ≠ v₀ → y₀ ≠ u₀ →
      substA u₀ v₀ (substA x₀ y₀ φ₀) = substA x₀ y₀ (substA u₀ v₀ φ₀)) := by
    have hbody : PADefN 5 (fun xs : Fin 5 → PAM M ↦
        xs 1 ≠ xs 3 → xs 1 ≠ xs 4 → xs 2 ≠ xs 3 →
        substA (xs 3) (xs 4) (substA (xs 1) (xs 2) (xs 0)) =
          substA (xs 1) (xs 2) (substA (xs 3) (xs 4) (xs 0))) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 3)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 4)))
          (paDef_imp (paDef_not (paDef_eq (paFun_proj 2) (paFun_proj 3)))
            (paDef_eq
              (paFun_substA (paFun_proj 3) (paFun_proj 4)
                (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))
              (paFun_substA (paFun_proj 1) (paFun_proj 2)
                (paFun_substA (paFun_proj 3) (paFun_proj 4) (paFun_proj 0))))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all (paDef_all hbody))))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ forall_congr' fun u₀ ↦
      forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 5) = ((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 5) = (((Fin.last 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 5) = ((Fin.last 2).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 5) = (Fin.last 3).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 5) = Fin.last 4 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ u₀ v₀ h1 h2 h3 ↦ ?_) φ x y u v hxu hxv hyu
  have key : ∀ w : PAM M,
      (if (if w = x₀ then y₀ else w) = u₀ then v₀ else (if w = x₀ then y₀ else w)) =
      (if (if w = u₀ then v₀ else w) = x₀ then y₀ else (if w = u₀ then v₀ else w)) := by
    intro w
    by_cases hwx : w = x₀
    · simp [hwx, h1, h3]
    · by_cases hwu : w = u₀
      · simp [hwu, h1.symm, h2.symm]
      · simp [hwx, hwu]
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz, substA_of_fTag_zero hz, substA_of_fTag_zero hz]
  · rw [h, substA_eq, substA_eq, substA_eq, substA_eq, key (fArg1A c), key (fArg2A c)]
  · rw [h, substA_mem, substA_mem, substA_mem, substA_mem, key (fArg1A c), key (fArg2A c)]
  · rw [h, substA_pred, substA_pred, substA_pred, substA_pred, fListSubstA_comm h1 h2 h3]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_imp, substA_imp]
    conv_rhs => rw [h, substA_imp, substA_imp]
    rw [ih _ hlt₁ x₀ y₀ u₀ v₀ h1 h2 h3, ih _ hlt₂ x₀ y₀ u₀ v₀ h1 h2 h3]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    by_cases hwx : fArg1A c = x₀
    · conv_lhs => rw [h, substA_all, ite_eq_left hwx, substA_all, ite_eq_right (hwx ▸ h1)]
      conv_rhs => rw [h, substA_all, ite_eq_right (hwx ▸ h1), substA_all, ite_eq_left hwx]
    · by_cases hwu : fArg1A c = u₀
      · conv_lhs => rw [h, substA_all, ite_eq_right hwx, substA_all, ite_eq_left hwu]
        conv_rhs => rw [h, substA_all, ite_eq_left hwu, substA_all, ite_eq_right hwx]
      · conv_lhs => rw [h, substA_all, ite_eq_right hwx, substA_all, ite_eq_right hwu]
        conv_rhs => rw [h, substA_all, ite_eq_right hwu, substA_all, ite_eq_right hwx]
        rw [ih _ hlt₂ x₀ y₀ u₀ v₀ h1 h2 h3]

/-! ## 2. Derived `NDProvA` Congruence, Instantiation, and `freshAlphaA` Equivalence -/

theorem ndProvA_iffRefl {Ax : PAM M → Prop} (Γ φ : PAM M) :
    NDProvA Ax Γ (fIffA φ φ) :=
  ndProvA_iffI (ndProvA_id Ax Γ φ) (ndProvA_id Ax Γ φ)

theorem ndProvA_iffSymm {Ax : PAM M → Prop} {Γ φ ψ : PAM M}
    (h : NDProvA Ax Γ (fIffA φ ψ)) : NDProvA Ax Γ (fIffA ψ φ) :=
  ndProvA_iffI (ndProvA_iffE2 h) (ndProvA_iffE1 h)

theorem ndProvA_impTrans {Ax : PAM M → Prop} {Γ φ ψ χ : PAM M}
    (h1 : NDProvA Ax Γ (fImpA φ ψ)) (h2 : NDProvA Ax Γ (fImpA ψ χ)) :
    NDProvA Ax Γ (fImpA φ χ) :=
  ndProvA_impI (ndProvA_impE
    (ndProvA_weaken (ctxSubsetA_cons_tail _ Γ) h2)
    (ndProvA_impE (ndProvA_weaken (ctxSubsetA_cons_tail _ Γ) h1)
      (ndProvA_hyp (ctxMemA_head φ Γ))))

theorem ndProvA_iffTrans {Ax : PAM M → Prop} {Γ φ ψ χ : PAM M}
    (h1 : NDProvA Ax Γ (fIffA φ ψ)) (h2 : NDProvA Ax Γ (fIffA ψ χ)) :
    NDProvA Ax Γ (fIffA φ χ) :=
  ndProvA_iffI
    (ndProvA_impTrans (ndProvA_iffE1 h1) (ndProvA_iffE1 h2))
    (ndProvA_impTrans (ndProvA_iffE2 h2) (ndProvA_iffE2 h1))

theorem ndProvA_impCongr {Ax : PAM M → Prop} {Γ φ₁ φ₂ ψ₁ ψ₂ : PAM M}
    (h1 : NDProvA Ax Γ (fIffA φ₁ φ₂)) (h2 : NDProvA Ax Γ (fIffA ψ₁ ψ₂)) :
    NDProvA Ax Γ (fIffA (fImpA φ₁ ψ₁) (fImpA φ₂ ψ₂)) := by
  refine ndProvA_iffI ?_ ?_
  · refine ndProvA_impI (ndProvA_impI ?_)
    have hsub : CtxSubsetA Γ (fConsA φ₂ (fConsA (fImpA φ₁ ψ₁) Γ)) :=
      ctxSubsetA_trans (ctxSubsetA_cons_tail _ Γ) (ctxSubsetA_cons_tail _ _)
    exact ndProvA_impE (ndProvA_weaken hsub (ndProvA_iffE1 h2))
      (ndProvA_impE (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ Γ)))
        (ndProvA_impE (ndProvA_weaken hsub (ndProvA_iffE2 h1))
          (ndProvA_hyp (ctxMemA_head φ₂ _))))
  · refine ndProvA_impI (ndProvA_impI ?_)
    have hsub : CtxSubsetA Γ (fConsA φ₁ (fConsA (fImpA φ₂ ψ₂) Γ)) :=
      ctxSubsetA_trans (ctxSubsetA_cons_tail _ Γ) (ctxSubsetA_cons_tail _ _)
    exact ndProvA_impE (ndProvA_weaken hsub (ndProvA_iffE2 h2))
      (ndProvA_impE (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ Γ)))
        (ndProvA_impE (ndProvA_weaken hsub (ndProvA_iffE1 h1))
          (ndProvA_hyp (ctxMemA_head φ₁ _))))

theorem ndProvA_negCongr {Ax : PAM M → Prop} {Γ φ ψ : PAM M}
    (h : NDProvA Ax Γ (fIffA φ ψ)) : NDProvA Ax Γ (fIffA (fNegA φ) (fNegA ψ)) :=
  ndProvA_impCongr h (ndProvA_iffRefl Γ (fBotA M))

theorem ndProvA_andCongr {Ax : PAM M → Prop} {Γ φ₁ φ₂ ψ₁ ψ₂ : PAM M}
    (h1 : NDProvA Ax Γ (fIffA φ₁ φ₂)) (h2 : NDProvA Ax Γ (fIffA ψ₁ ψ₂)) :
    NDProvA Ax Γ (fIffA (fAndA φ₁ ψ₁) (fAndA φ₂ ψ₂)) :=
  ndProvA_negCongr (ndProvA_impCongr h1 (ndProvA_negCongr h2))

theorem ndProvA_iffCongr {Ax : PAM M → Prop} {Γ φ₁ φ₂ ψ₁ ψ₂ : PAM M}
    (h1 : NDProvA Ax Γ (fIffA φ₁ φ₂)) (h2 : NDProvA Ax Γ (fIffA ψ₁ ψ₂)) :
    NDProvA Ax Γ (fIffA (fIffA φ₁ ψ₁) (fIffA φ₂ ψ₂)) :=
  ndProvA_andCongr (ndProvA_impCongr h1 h2) (ndProvA_impCongr h2 h1)

theorem ndProvA_allCongr_nil {Ax : PAM M → Prop} (x : PAM M) {φ ψ : PAM M}
    (h : NDProvA Ax 0 (fIffA φ ψ)) :
    NDProvA Ax 0 (fIffA (fAllA x φ) (fAllA x ψ)) :=
  ndProvA_iffI
    (ndProvA_impE (ndProvA_allDist Ax 0 x φ ψ)
      (ndProvA_allI (ctxFreshA_zero x) (ndProvA_iffE1 h)))
    (ndProvA_impE (ndProvA_allDist Ax 0 x ψ φ)
      (ndProvA_allI (ctxFreshA_zero x) (ndProvA_iffE2 h)))

theorem ndProvA_exCongr_nil {Ax : PAM M → Prop} (x : PAM M) {φ ψ : PAM M}
    (h : NDProvA Ax 0 (fIffA φ ψ)) :
    NDProvA Ax 0 (fIffA (fExA x φ) (fExA x ψ)) :=
  ndProvA_negCongr (ndProvA_allCongr_nil x (ndProvA_negCongr h))

theorem ndProvA_inst {Ax : PAM M → Prop} (Γ : PAM M) {x y φ : PAM M}
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0)
    (h : NDProvA Ax 0 φ) : NDProvA Ax Γ (substA x y φ) :=
  ndProvA_weaken_nil Γ (ndProvA_allE hbx hby (ndProvA_allI (ctxFreshA_zero x) h))

/-- `NDProvA Ax Γ (φ ↔ freshAlphaA B φ)` whenever `freshVarA φ ≤ B`. -/
theorem ndProvA_freshAlpha_iff {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    (Γ B φ : PAM M) (hB : freshVarA φ ≤ B) :
    NDProvA Ax Γ (fIffA φ (freshAlphaA B φ)) := by
  refine ndProvA_weaken_nil Γ ?_
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ B₀ : PAM M, freshVarA φ₀ ≤ B₀ →
      NDProvA Ax 0 (fIffA φ₀ (freshAlphaA B₀ φ₀))) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        freshVarA (xs 0) ≤ xs 1 →
        NDProvA Ax 0 (fIffA (xs 0) (freshAlphaA (xs 1) (xs 0)))) :=
      paDef_imp (paDef_le (paFun_freshVarA (paFun_proj 0)) (paFun_proj 1))
        (paDef_ndProvA hAx (paFun_const 0)
          (paFun_fIffA (paFun_proj 0) (paFun_freshAlphaA (paFun_proj 1) (paFun_proj 0))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih B₀ hle ↦ ?_) φ B hB
  rcases fCasesA c with hz | h | h | h | h | h
  · have hfa : freshAlphaA B₀ c = c := by
      simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inl hz), mUnpair_mPair]
    rw [hfa]; exact ndProvA_iffRefl 0 c
  · rw [h, freshAlphaA_eq]; exact ndProvA_iffRefl 0 _
  · rw [h, freshAlphaA_mem]; exact ndProvA_iffRefl 0 _
  · rw [h, freshAlphaA_pred]; exact ndProvA_iffRefl 0 _
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_imp, max_le_iff] at hle
    rw [h, freshAlphaA_imp]
    exact ndProvA_impCongr (ih _ hlt₁ B₀ hle.1)
      (ih _ hlt₂ _ (le_trans hle.2 (le_freshAlphaNextA B₀ _)))
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_all, max_le_iff] at hle
    have hltB : fArg1A c < B₀ := lt_of_lt_of_le (lt_succ_self_pam _) hle.1
    have ih0 := ih _ hlt₂ B₀ hle.2
    have hc : NDProvA Ax 0 (fIffA (fAllA (fArg1A c) (fArg2A c))
        (fAllA (fArg1A c) (freshAlphaA B₀ (fArg2A c)))) :=
      ndProvA_allCongr_nil (fArg1A c) ih0
    have ha := ndProvA_alphaRename (Ax := Ax) 0 (fArg1A c) (freshAlphaNextA B₀ (fArg2A c))
      (freshAlphaA B₀ (fArg2A c))
      (hasBoundA_freshAlphaA_lt hltB)
      (hasBoundA_freshAlphaA_ge le_rfl)
      (usesVarA_freshAlphaA_ge hle.2 le_rfl)
    rw [h, freshAlphaA_all]
    exact ndProvA_iffTrans hc ha

theorem ndProvA_vacQuant_free {Ax : PAM M → Prop} (Γ : PAM M) {x φ : PAM M}
    (hf : hasFreeA x φ = 0) : NDProvA Ax Γ (fImpA φ (fAllA x φ)) :=
  ndProvA_weaken_nil Γ (ndProvA_impI (ndProvA_allI
    ((ctxFreshA_cons_iff x φ 0).mpr ⟨hf, ctxFreshA_zero x⟩)
    (ndProvA_hyp (ctxMemA_head φ 0))))

theorem ndProvA_allE_same_any {Ax : PAM M → Prop} (hAx : PADef1 Ax) {Γ : PAM M}
    (x : PAM M) {φ : PAM M} (hd : NDProvA Ax Γ (fAllA x φ)) : NDProvA Ax Γ φ := by
  let B := freshVarA φ + x + 1
  have hB : freshVarA φ ≤ B := le_trans (le_add_right_pam _ x) (le_of_lt (lt_succ_self_pam _))
  have hxB : x < B := lt_of_le_of_lt (by simpa [add_comm] using le_add_right_pam x (freshVarA φ))
    (lt_succ_self_pam _)
  have hiff := ndProvA_freshAlpha_iff hAx Γ B φ hB
  have h1 : NDProvA Ax Γ (fAllA x (freshAlphaA B φ)) :=
    ndProvA_impE (ndProvA_weaken_nil Γ (ndProvA_iffE1
      (ndProvA_allCongr_nil x (ndProvA_freshAlpha_iff hAx 0 B φ hB)))) hd
  have hbx : hasBoundA x (freshAlphaA B φ) = 0 := hasBoundA_freshAlphaA_lt hxB
  have h2 := ndProvA_allE hbx hbx h1
  rw [substA_self] at h2
  exact ndProvA_impE (ndProvA_iffE2 hiff) h2

theorem ndProvA_allVacIff {Ax : PAM M → Prop} (hAx : PADef1 Ax) (Γ : PAM M) {x φ : PAM M}
    (hf : hasFreeA x φ = 0) : NDProvA Ax Γ (fIffA (fAllA x φ) φ) :=
  ndProvA_iffI
    (ndProvA_impI (ndProvA_allE_same_any hAx x (ndProvA_hyp (ctxMemA_head _ Γ))))
    (ndProvA_vacQuant_free Γ hf)

/-! ## 3. Concrete Shifted Axioms (`foAxExtA`, `foAxPowA`, `foAxUniA`, `foAxInfA`) -/

/-- Internal `extShape`: `(∀ z, z ∈ a ↔ z ∈ b) → a = b`. -/
noncomputable def extShapeA (a b z : PAM M) : PAM M :=
  fImpA (fAllA z (fIffA (fMemA z a) (fMemA z b))) (fEqA a b)

theorem extShapeA_raw : extShapeA (0 : PAM M) 1 2 = foAxExtA M := rfl

theorem extShapeA_hasBound (a b z v : PAM M) : hasBoundA v (extShapeA a b z) = bEqA v z := by
  simp only [extShapeA, fIffA, fAndA, fNegA, hasBoundA_imp, hasBoundA_all, hasBoundA_bot,
    hasBoundA_mem, hasBoundA_eq]
  rcases eq_or_ne v z with rfl | hne
  · simp [(bEqA_eq_one_iff v v).mpr rfl, bOrA, one_ne_zero_pam]
  · simp [(bEqA_zero_iff v z).mpr hne, bOrA]

theorem extShapeA_subst (a b z u v : PAM M) (hzu : z ≠ u) :
    substA u v (extShapeA a b z) =
      extShapeA (if a = u then v else a) (if b = u then v else b) z := by
  simp [extShapeA, hzu]

theorem extShapeA_alpha {Ax : PAM M → Prop} {a b z z' : PAM M}
    (hza : z ≠ a) (hzb : z ≠ b) (hz'a : z' ≠ a) (hz'b : z' ≠ b) :
    NDProvA Ax 0 (fIffA (extShapeA a b z) (extShapeA a b z')) := by
  by_cases hzz : z = z'
  · subst hzz; exact ndProvA_iffRefl 0 _
  · have hbx : hasBoundA z (fIffA (fMemA z a) (fMemA z b)) = 0 := by
      simp [hasBoundA_iff_zero]
    have hbz' : hasBoundA z' (fIffA (fMemA z a) (fMemA z b)) = 0 := by
      simp [hasBoundA_iff_zero]
    have hy : usesVarA z' (fIffA (fMemA z a) (fMemA z b)) = 0 := by
      simp [usesVarA_iff_zero, Ne.symm hzz, hz'a, hz'b]
    have ha := ndProvA_alphaRename (Ax := Ax) 0 z z' (fIffA (fMemA z a) (fMemA z b)) hbx hbz' hy
    have hs : substA z z' (fIffA (fMemA z a) (fMemA z b)) = fIffA (fMemA z' a) (fMemA z' b) := by
      simp [hza.symm, hzb.symm]
    rw [hs] at ha
    exact ndProvA_impCongr ha (ndProvA_iffRefl 0 _)

theorem ndProvA_rename_foAxExt (rArg : PAM M) :
    NDProvA (ZFAxA (M := M)) 0 (renameA rArg (foAxExtA M)) := by
  let a := rEval rArg 0
  let b := rEval rArg 1
  let z := rEval rArg 2
  have hza : z ≠ a := rEval_nat_ne rArg (j := 2) (k := 0) (by decide)
  have hzb : z ≠ b := rEval_ne_one rArg (j := 2) (by decide)
  have hrw : renameA rArg (foAxExtA M) = extShapeA a b z := by
    simp [foAxExtA, extShapeA, fIffA]; rfl
  rw [hrw]
  let T := max (max a b) (max z 2) + 1
  have hT2 : (2 : PAM M) < T :=
    lt_of_le_of_lt (le_trans (le_max_right z 2) (le_max_right _ _)) (lt_succ_self_pam _)
  have hTa : a < T :=
    lt_of_le_of_lt (le_trans (le_max_left a b) (le_max_left _ _)) (lt_succ_self_pam _)
  have hTb : b < T :=
    lt_of_le_of_lt (le_trans (le_max_right a b) (le_max_left _ _)) (lt_succ_self_pam _)
  have h01 : (0 : PAM M) < T := lt_trans (pam_nat_lt (by decide : 0 < 2)) hT2
  have h12 : (1 : PAM M) < T := lt_trans (pam_one_lt (by decide : 1 < 2)) hT2
  have h0 : NDProvA (ZFAxA (M := M)) 0 (extShapeA 0 1 2) :=
    extShapeA_raw (M := M) ▸ ndProvA_ax 0 (Or.inl rfl)
  have h1 : NDProvA (ZFAxA (M := M)) 0 (extShapeA 0 1 T) :=
    ndProvA_impE (ndProvA_iffE1 (extShapeA_alpha (pam_nat_ne (by decide : 2 ≠ 0))
      (pam_ne_one (by decide : 2 ≠ 1))
      (ne_of_gt h01) (ne_of_gt h12))) h0
  have h2 : NDProvA (ZFAxA (M := M)) 0 (extShapeA (T + 1) 1 T) := by
    have hi := ndProvA_inst 0 (x := 0) (y := T + 1)
      (by rw [extShapeA_hasBound, bEqA_zero_iff]; exact ne_of_lt h01)
      (by rw [extShapeA_hasBound, bEqA_zero_iff]; exact ne_of_gt (pam_lt_add_one T)) h1
    rw [extShapeA_subst _ _ _ _ _ (ne_of_gt h01)] at hi
    simpa [ite_eq_right (one_ne_zero_pam (M := M))] using hi
  have h3 : NDProvA (ZFAxA (M := M)) 0 (extShapeA (T + 1) (T + 2) T) := by
    have hi := ndProvA_inst 0 (x := 1) (y := T + 2)
      (by rw [extShapeA_hasBound, bEqA_zero_iff]; exact ne_of_lt h12)
      (by rw [extShapeA_hasBound, bEqA_zero_iff]; exact ne_of_gt (pam_lt_add_two T)) h2
    rw [extShapeA_subst _ _ _ _ _ (ne_of_gt h12)] at hi
    have e1 : (if T + 1 = (1 : PAM M) then T + 2 else T + 1) = T + 1 :=
      ite_eq_right (ne_of_gt (lt_trans h12 (pam_lt_add_one T)))
    rw [e1, ite_eq_left rfl] at hi
    exact hi
  have h4 : NDProvA (ZFAxA (M := M)) 0 (extShapeA a (T + 2) T) := by
    have hi := ndProvA_inst 0 (x := T + 1) (y := a)
      (by rw [extShapeA_hasBound, bEqA_zero_iff]; exact ne_of_gt (pam_lt_add_one T))
      (by rw [extShapeA_hasBound, bEqA_zero_iff]; exact ne_of_lt hTa) h3
    rw [extShapeA_subst _ _ _ _ _ (ne_of_lt (pam_lt_add_one T))] at hi
    have e2 : (if T + 2 = T + 1 then a else T + 2) = T + 2 :=
      ite_eq_right (ne_of_gt (pam_add_one_lt_add_two T))
    rw [ite_eq_left rfl, e2] at hi
    exact hi
  have h5 : NDProvA (ZFAxA (M := M)) 0 (extShapeA a b T) := by
    have hi := ndProvA_inst 0 (x := T + 2) (y := b)
      (by rw [extShapeA_hasBound, bEqA_zero_iff]; exact ne_of_gt (pam_lt_add_two T))
      (by rw [extShapeA_hasBound, bEqA_zero_iff]; exact ne_of_lt hTb) h4
    rw [extShapeA_subst _ _ _ _ _ (ne_of_lt (pam_lt_add_two T))] at hi
    have e3 : (if a = T + 2 then b else a) = a :=
      ite_eq_right (ne_of_lt (lt_trans hTa (pam_lt_add_two T)))
    rw [e3, ite_eq_left rfl] at hi
    exact hi
  exact ndProvA_impE (ndProvA_iffE1 (extShapeA_alpha (ne_of_gt hTa) (ne_of_gt hTb) hza hzb)) h5

/-- Internal `powShape`: `∃ p ∀ z ((∀ t, t ∈ z → t ∈ a) → z ∈ p)`. -/
noncomputable def powShapeA (a p z t : PAM M) : PAM M :=
  fExA p (fAllA z (fImpA (fAllA t (fImpA (fMemA t z) (fMemA t a))) (fMemA z p)))

theorem powShapeA_raw : powShapeA (0 : PAM M) 1 2 3 = foAxPowA M := rfl

theorem powShapeA_alpha {Ax : PAM M → Prop} (a p z t F : PAM M)
    (hap : a ≠ p) (haz : a ≠ z) (hat : a ≠ t) (hpz : p ≠ z) (hpt : p ≠ t) (hzt : z ≠ t)
    (ha : a < F) (hp : p < F) (hz : z < F) (ht : t < F) :
    NDProvA Ax 0 (fIffA (powShapeA a p z t) (powShapeA a F (F + 1) (F + 2))) := by
  have hpF : p ≠ F := ne_of_lt hp
  have hzF : z ≠ F + 1 := ne_of_lt (pam_lt_of_lt_of_add hz 1)
  have htF : t ≠ F + 2 := ne_of_lt (pam_lt_of_lt_of_add ht 2)
  have h1 := ndProvA_exAlpha (Ax := Ax) 0 p F
    (fAllA z (fImpA (fAllA t (fImpA (fMemA t z) (fMemA t a))) (fMemA z p)))
    (by simp [hpz, hpt])
    (by simp [ne_of_gt hz, ne_of_gt ht])
    (by simp [ne_of_gt hz, ne_of_gt ht, ne_of_gt ha, hpF.symm])
  have hs1 : substA p F (fAllA z (fImpA (fAllA t (fImpA (fMemA t z) (fMemA t a))) (fMemA z p))) =
      fAllA z (fImpA (fAllA t (fImpA (fMemA t z) (fMemA t a))) (fMemA z F)) := by
    simp [hpz.symm, hpt.symm, hap]
  rw [hs1] at h1
  have h2 := ndProvA_alphaRename (Ax := Ax) 0 z (F + 1)
    (fImpA (fAllA t (fImpA (fMemA t z) (fMemA t a))) (fMemA z F))
    (by simp [hzt])
    (by simp [ne_of_gt (pam_lt_of_lt_of_add ht 1)])
    (by
      have e1 : F + 1 ≠ t := ne_of_gt (pam_lt_of_lt_of_add ht 1)
      have e2 : F + 1 ≠ a := ne_of_gt (pam_lt_of_lt_of_add ha 1)
      have e3 : F + 1 ≠ F := ne_of_gt (pam_lt_add_one F)
      simp [hzF.symm, e1, e2, e3])
  have hs2 : substA z (F + 1) (fImpA (fAllA t (fImpA (fMemA t z) (fMemA t a))) (fMemA z F)) =
      fImpA (fAllA t (fImpA (fMemA t (F + 1)) (fMemA t a))) (fMemA (F + 1) F) := by
    simp [hzt.symm, haz, ne_of_gt hz]
  rw [hs2] at h2
  have h3 := ndProvA_alphaRename (Ax := Ax) 0 t (F + 2)
    (fImpA (fMemA t (F + 1)) (fMemA t a))
    (by simp) (by simp)
    (by
      have e1 : F + 2 ≠ F + 1 := ne_of_gt (pam_add_one_lt_add F (by decide : 1 < 2))
      have e2 : F + 2 ≠ a := ne_of_gt (pam_lt_of_lt_of_add ha 2)
      simp [htF.symm, e1, e2])
  have hs3 : substA t (F + 2) (fImpA (fMemA t (F + 1)) (fMemA t a)) =
      fImpA (fMemA (F + 2) (F + 1)) (fMemA (F + 2) a) := by
    simp [ne_of_gt (pam_lt_of_lt_of_add ht 1), hat]
  rw [hs3] at h3
  exact ndProvA_iffTrans h1 (ndProvA_exCongr_nil F
    (ndProvA_iffTrans h2 (ndProvA_allCongr_nil (F +
      1) (ndProvA_impCongr h3 (ndProvA_iffRefl 0 _)))))

theorem ndProvA_rename_foAxPow (rArg : PAM M) :
    NDProvA (ZFAxA (M := M)) 0 (renameA rArg (foAxPowA M)) := by
  let a := rEval rArg 0
  let p := rEval rArg 1
  let z := rEval rArg 2
  let t := rEval rArg 3
  have hap : a ≠ p := rEval_ne_one rArg (j := 0) (by decide)
  have haz : a ≠ z := rEval_nat_ne rArg (j := 0) (k := 2) (by decide)
  have hat : a ≠ t := rEval_nat_ne rArg (j := 0) (k := 3) (by decide)
  have hpz : p ≠ z := rEval_one_ne rArg (k := 2) (by decide)
  have hpt : p ≠ t := rEval_one_ne rArg (k := 3) (by decide)
  have hzt : z ≠ t := rEval_nat_ne rArg (j := 2) (k := 3) (by decide)
  have hrw : renameA rArg (foAxPowA M) = powShapeA a p z t := by
    simp [foAxPowA, powShapeA]; rfl
  rw [hrw]
  let F := max (max a p) (max z t) + 4
  have hF : (3 : PAM M) < F := lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 4)) (pam_nat_le_add 4 _)
  have haF : a < F :=
    lt_of_le_of_lt (le_trans (le_max_left a p) (le_max_left _ _)) (pam_lt_add_succ _ 3)
  have hpF : p < F :=
    lt_of_le_of_lt (le_trans (le_max_right a p) (le_max_left _ _)) (pam_lt_add_succ _ 3)
  have hzF : z < F :=
    lt_of_le_of_lt (le_trans (le_max_left z t) (le_max_right _ _)) (pam_lt_add_succ _ 3)
  have htF : t < F :=
    lt_of_le_of_lt (le_trans (le_max_right z t) (le_max_right _ _)) (pam_lt_add_succ _ 3)
  have h0F : (0 : PAM M) < F := lt_trans (pam_nat_lt (by decide : 0 < 3)) hF
  have h1F : (1 : PAM M) < F := lt_trans (pam_one_lt (by decide : 1 < 3)) hF
  have h2F : (2 : PAM M) < F := lt_trans (pam_nat_lt (by decide : 2 < 3)) hF
  have h0 : NDProvA (ZFAxA (M := M)) 0 (powShapeA 0 1 2 3) :=
    powShapeA_raw (M := M) ▸ ndProvA_ax 0 (Or.inr (Or.inr (Or.inl rfl)))
  have h1 := ndProvA_impE (ndProvA_iffE1 (powShapeA_alpha 0 1 2 3 F
    (pam_ne_one (by decide : 0 ≠ 1)) (pam_nat_ne (by decide : 0 ≠ 2)) (pam_nat_ne
      (by decide : 0 ≠ 3))
    (pam_one_ne (by decide : 1 ≠ 2)) (pam_one_ne (by decide : 1 ≠ 3)) (pam_nat_ne
      (by decide : 2 ≠ 3))
    h0F h1F h2F hF)) h0
  have h2 := ndProvA_inst 0 (x := 0) (y := a)
    (by
      have e1 : (0 : PAM M) ≠ F := ne_of_lt h0F
      have e2 : (0 : PAM M) ≠ F + 1 := ne_of_lt (pam_lt_of_lt_of_add h0F 1)
      have e3 : (0 : PAM M) ≠ F + 2 := ne_of_lt (pam_lt_of_lt_of_add h0F 2)
      simp [powShapeA, hasBoundA_ex_zero, e1, e2, e3])
    (by
      have e1 : a ≠ F := ne_of_lt haF
      have e2 : a ≠ F + 1 := ne_of_lt (pam_lt_of_lt_of_add haF 1)
      have e3 : a ≠ F + 2 := ne_of_lt (pam_lt_of_lt_of_add haF 2)
      simp [powShapeA, hasBoundA_ex_zero, e1, e2, e3]) h1
  have hs : substA 0 a (powShapeA 0 F (F + 1) (F + 2)) = powShapeA a F (F + 1) (F + 2) := by
    have e1 : F ≠ 0 := ne_of_gt h0F
    have e2 : F + 1 ≠ 0 := ne_of_gt (pam_lt_of_lt_of_add h0F 1)
    have e3 : F + 2 ≠ 0 := ne_of_gt (pam_lt_of_lt_of_add h0F 2)
    simp [powShapeA, e1, e2, e3]
  rw [hs] at h2
  exact ndProvA_impE (ndProvA_iffE2 (powShapeA_alpha a p z t F
    hap haz hat hpz hpt hzt haF hpF hzF htF)) h2

/-- Internal `uniShape`: `∃ u ∀ z ((∃ y, z ∈ y ∧ y ∈ a) → z ∈ u)`. -/
noncomputable def uniShapeA (a u z y : PAM M) : PAM M :=
  fExA u (fAllA z (fImpA (fExA y (fAndA (fMemA z y) (fMemA y a))) (fMemA z u)))

theorem uniShapeA_raw : uniShapeA (0 : PAM M) 1 2 3 = foAxUniA M := rfl

theorem uniShapeA_alpha {Ax : PAM M → Prop} (a u z y F : PAM M)
    (hau : a ≠ u) (haz : a ≠ z) (hay : a ≠ y) (huz : u ≠ z) (huy : u ≠ y) (hzy : z ≠ y)
    (ha : a < F) (hu : u < F) (hz : z < F) (hy : y < F) :
    NDProvA Ax 0 (fIffA (uniShapeA a u z y) (uniShapeA a F (F + 1) (F + 2))) := by
  have huF : u ≠ F := ne_of_lt hu
  have hzF : z ≠ F + 1 := ne_of_lt (pam_lt_of_lt_of_add hz 1)
  have hyF : y ≠ F + 2 := ne_of_lt (pam_lt_of_lt_of_add hy 2)
  have h1 := ndProvA_exAlpha (Ax := Ax) 0 u F
    (fAllA z (fImpA (fExA y (fAndA (fMemA z y) (fMemA y a))) (fMemA z u)))
    (by simp [hasBoundA_ex_zero, hasBoundA_and_zero, huz, huy])
    (by simp [hasBoundA_ex_zero, hasBoundA_and_zero, ne_of_gt hz, ne_of_gt hy])
    (by simp [usesVarA_ex_zero, usesVarA_and_zero, ne_of_gt hz, ne_of_gt hy, ne_of_gt ha, huF.symm])
  have hs1 : substA u F (fAllA z (fImpA (fExA y (fAndA (fMemA z y) (fMemA y a))) (fMemA z u))) =
      fAllA z (fImpA (fExA y (fAndA (fMemA z y) (fMemA y a))) (fMemA z F)) := by
    simp [huz.symm, huy.symm, hau]
  rw [hs1] at h1
  have h2 := ndProvA_alphaRename (Ax := Ax) 0 z (F + 1)
    (fImpA (fExA y (fAndA (fMemA z y) (fMemA y a))) (fMemA z F))
    (by simp [hasBoundA_ex_zero, hasBoundA_and_zero, hzy])
    (by simp [hasBoundA_ex_zero, hasBoundA_and_zero, ne_of_gt (pam_lt_of_lt_of_add hy 1)])
    (by
      have e1 : F + 1 ≠ y := ne_of_gt (pam_lt_of_lt_of_add hy 1)
      have e2 : F + 1 ≠ a := ne_of_gt (pam_lt_of_lt_of_add ha 1)
      have e3 : F + 1 ≠ F := ne_of_gt (pam_lt_add_one F)
      simp [usesVarA_ex_zero, usesVarA_and_zero, hzF.symm, e1, e2, e3])
  have hs2 : substA z (F + 1) (fImpA (fExA y (fAndA (fMemA z y) (fMemA y a))) (fMemA z F)) =
      fImpA (fExA y (fAndA (fMemA (F + 1) y) (fMemA y a))) (fMemA (F + 1) F) := by
    simp [hzy.symm, haz, ne_of_gt hz]
  rw [hs2] at h2
  have h3 := ndProvA_exAlpha (Ax := Ax) 0 y (F + 2)
    (fAndA (fMemA (F + 1) y) (fMemA y a))
    (by simp [hasBoundA_and_zero]) (by simp [hasBoundA_and_zero])
    (by
      have e1 : F + 2 ≠ F + 1 := ne_of_gt (pam_add_one_lt_add F (by decide : 1 < 2))
      have e2 : F + 2 ≠ a := ne_of_gt (pam_lt_of_lt_of_add ha 2)
      simp [usesVarA_and_zero, hyF.symm, e1, e2])
  have hs3 : substA y (F + 2) (fAndA (fMemA (F + 1) y) (fMemA y a)) =
      fAndA (fMemA (F + 1) (F + 2)) (fMemA (F + 2) a) := by
    simp [ne_of_gt (pam_lt_of_lt_of_add hy 1), hay]
  rw [hs3] at h3
  exact ndProvA_iffTrans h1 (ndProvA_exCongr_nil F
    (ndProvA_iffTrans h2 (ndProvA_allCongr_nil (F +
      1) (ndProvA_impCongr h3 (ndProvA_iffRefl 0 _)))))

theorem ndProvA_rename_foAxUni (rArg : PAM M) :
    NDProvA (ZFAxA (M := M)) 0 (renameA rArg (foAxUniA M)) := by
  let a := rEval rArg 0
  let u := rEval rArg 1
  let z := rEval rArg 2
  let y := rEval rArg 3
  have hau : a ≠ u := rEval_ne_one rArg (j := 0) (by decide)
  have haz : a ≠ z := rEval_nat_ne rArg (j := 0) (k := 2) (by decide)
  have hay : a ≠ y := rEval_nat_ne rArg (j := 0) (k := 3) (by decide)
  have huz : u ≠ z := rEval_one_ne rArg (k := 2) (by decide)
  have huy : u ≠ y := rEval_one_ne rArg (k := 3) (by decide)
  have hzy : z ≠ y := rEval_nat_ne rArg (j := 2) (k := 3) (by decide)
  have hrw : renameA rArg (foAxUniA M) = uniShapeA a u z y := by
    simp [foAxUniA, uniShapeA]; rfl
  rw [hrw]
  let F := max (max a u) (max z y) + 4
  have hF : (3 : PAM M) < F := lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 4)) (pam_nat_le_add 4 _)
  have haF : a < F :=
    lt_of_le_of_lt (le_trans (le_max_left a u) (le_max_left _ _)) (pam_lt_add_succ _ 3)
  have huF : u < F :=
    lt_of_le_of_lt (le_trans (le_max_right a u) (le_max_left _ _)) (pam_lt_add_succ _ 3)
  have hzF : z < F :=
    lt_of_le_of_lt (le_trans (le_max_left z y) (le_max_right _ _)) (pam_lt_add_succ _ 3)
  have hyF : y < F :=
    lt_of_le_of_lt (le_trans (le_max_right z y) (le_max_right _ _)) (pam_lt_add_succ _ 3)
  have h0F : (0 : PAM M) < F := lt_trans (pam_nat_lt (by decide : 0 < 3)) hF
  have h1F : (1 : PAM M) < F := lt_trans (pam_one_lt (by decide : 1 < 3)) hF
  have h2F : (2 : PAM M) < F := lt_trans (pam_nat_lt (by decide : 2 < 3)) hF
  have h0 : NDProvA (ZFAxA (M := M)) 0 (uniShapeA 0 1 2 3) :=
    uniShapeA_raw (M := M) ▸ ndProvA_ax 0 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h1 := ndProvA_impE (ndProvA_iffE1 (uniShapeA_alpha 0 1 2 3 F
    (pam_ne_one (by decide : 0 ≠ 1)) (pam_nat_ne (by decide : 0 ≠ 2)) (pam_nat_ne
      (by decide : 0 ≠ 3))
    (pam_one_ne (by decide : 1 ≠ 2)) (pam_one_ne (by decide : 1 ≠ 3)) (pam_nat_ne
      (by decide : 2 ≠ 3))
    h0F h1F h2F hF)) h0
  have h2 := ndProvA_inst 0 (x := 0) (y := a)
    (by
      have e1 : (0 : PAM M) ≠ F := ne_of_lt h0F
      have e2 : (0 : PAM M) ≠ F + 1 := ne_of_lt (pam_lt_of_lt_of_add h0F 1)
      have e3 : (0 : PAM M) ≠ F + 2 := ne_of_lt (pam_lt_of_lt_of_add h0F 2)
      simp [uniShapeA, hasBoundA_ex_zero, hasBoundA_and_zero, e1, e2, e3])
    (by
      have e1 : a ≠ F := ne_of_lt haF
      have e2 : a ≠ F + 1 := ne_of_lt (pam_lt_of_lt_of_add haF 1)
      have e3 : a ≠ F + 2 := ne_of_lt (pam_lt_of_lt_of_add haF 2)
      simp [uniShapeA, hasBoundA_ex_zero, hasBoundA_and_zero, e1, e2, e3]) h1
  have hs : substA 0 a (uniShapeA 0 F (F + 1) (F + 2)) = uniShapeA a F (F + 1) (F + 2) := by
    have e1 : F ≠ 0 := ne_of_gt h0F
    have e2 : F + 1 ≠ 0 := ne_of_gt (pam_lt_of_lt_of_add h0F 1)
    have e3 : F + 2 ≠ 0 := ne_of_gt (pam_lt_of_lt_of_add h0F 2)
    simp [uniShapeA, e1, e2, e3]
  rw [hs] at h2
  exact ndProvA_impE (ndProvA_iffE2 (uniShapeA_alpha a u z y F
    hau haz hay huz huy hzy haF huF hzF hyF)) h2

/-- Internal `infShape`: `∃ w (a ∈ w ∧ ∀ x (x ∈ w → ∃ s (s ∈ w ∧ ∀ z (z ∈ s ↔ z = x))))`. -/
noncomputable def infShapeA (a w x s z : PAM M) : PAM M :=
  fExA w (fAndA (fMemA a w)
    (fAllA x (fImpA (fMemA x w) (fExA s (fAndA (fMemA s w) (fAllA z (fIffA (fMemA z s)
      (fEqA z x))))))))

theorem infShapeA_raw : infShapeA (0 : PAM M) 1 0 2 1 = foAxInfA M := rfl

theorem ndProvA_rename_foAxInf (rArg : PAM M) :
    NDProvA (ZFAxA (M := M)) 0 (renameA rArg (foAxInfA M)) := by
  let a := rEval rArg 0
  let w := rEval rArg 1
  let s := rEval rArg 2
  have haw : a ≠ w := rEval_ne_one rArg (j := 0) (by decide)
  have has : a ≠ s := rEval_nat_ne rArg (j := 0) (k := 2) (by decide)
  have hws : w ≠ s := rEval_one_ne rArg (k := 2) (by decide)
  have hrw : renameA rArg (foAxInfA M) = infShapeA a w a s w := by
    simp [foAxInfA, foAxInfSingletonA, infShapeA, fIffA]; rfl
  rw [hrw]
  let F := max (max a w) (max s 3) + 4
  have hF : (3 : PAM M) < F :=
    lt_of_le_of_lt (le_trans (le_max_right s 3) (le_max_right _ _)) (pam_lt_add_succ _ 3)
  have haF : a < F :=
    lt_of_le_of_lt (le_trans (le_max_left a w) (le_max_left _ _)) (pam_lt_add_succ _ 3)
  have hwF : w < F :=
    lt_of_le_of_lt (le_trans (le_max_right a w) (le_max_left _ _)) (pam_lt_add_succ _ 3)
  have hsF : s < F :=
    lt_of_le_of_lt (le_trans (le_max_left s 3) (le_max_right _ _)) (pam_lt_add_succ _ 3)
  have h0F : (0 : PAM M) < F := lt_trans (pam_nat_lt (by decide : 0 < 3)) hF
  have h1F : (1 : PAM M) < F := lt_trans (pam_one_lt (by decide : 1 < 3)) hF
  have h2F : (2 : PAM M) < F := lt_trans (pam_nat_lt (by decide : 2 < 3)) hF
  have hF01 : F < F + 1 := pam_lt_add_one F
  have hF02 : F < F + 2 := pam_lt_add_two F
  have hF03 : F < F + 3 := pam_lt_add_three F
  have hF12 : F + 1 < F + 2 := pam_add_one_lt_add_two F
  have hF13 : F + 1 < F + 3 := pam_add_one_lt_add_three F
  have hF23 : F + 2 < F + 3 := pam_add_two_lt_add_three F
  have h0 : NDProvA (ZFAxA (M := M)) 0 (foAxInfA M) :=
    ndProvA_ax 0 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hi : NDProvA (ZFAxA (M := M)) 0 (fIffA (fAllA 1 (fIffA (fMemA 1 2) (fEqA 1 0)))
      (fAllA (F + 3) (fIffA (fMemA (F + 3) 2) (fEqA (F + 3) 0)))) := by
    have ha := ndProvA_alphaRename (Ax := ZFAxA (M := M)) 0 1 (F + 3)
      (fIffA (fMemA 1 2) (fEqA 1 0))
      (by simp [hasBoundA_iff_zero]) (by simp [hasBoundA_iff_zero])
      (by
        have e1 : F + 3 ≠ 1 := ne_of_gt (pam_lt_of_lt_of_add h1F 3)
        have e2 : F + 3 ≠ 2 := ne_of_gt (pam_lt_of_lt_of_add h2F 3)
        have e3 : F + 3 ≠ 0 := ne_of_gt (pam_lt_of_lt_of_add h0F 3)
        simp [usesVarA_iff_zero, e1, e2, e3])
    have hs : substA 1 (F + 3) (fIffA (fMemA 1 2) (fEqA 1 0)) =
        fIffA (fMemA (F + 3) 2) (fEqA (F + 3) 0) := by
      simp [pam_one_ne_two.symm, pam_zero_ne_one]
    rwa [hs] at ha
  have hii : NDProvA (ZFAxA (M := M)) 0 (fIffA
      (fExA 2 (fAndA (fMemA 2 1) (fAllA (F + 3) (fIffA (fMemA (F + 3) 2) (fEqA (F + 3) 0)))))
      (fExA (F + 2) (fAndA (fMemA (F + 2) 1) (fAllA (F + 3) (fIffA (fMemA (F + 3) (F +
        2)) (fEqA (F + 3) 0)))))) := by
    have ha := ndProvA_exAlpha (Ax := ZFAxA (M := M)) 0 2 (F + 2)
      (fAndA (fMemA 2 1) (fAllA (F + 3) (fIffA (fMemA (F + 3) 2) (fEqA (F + 3) 0))))
      (by simp [hasBoundA_and_zero, hasBoundA_iff_zero, ne_of_lt (pam_lt_of_lt_of_add h2F 3)])
      (by simp [hasBoundA_and_zero, hasBoundA_iff_zero, ne_of_lt hF23])
      (by
        have e1 : F + 2 ≠ 2 := ne_of_gt (pam_lt_of_lt_of_add h2F 2)
        have e2 : F + 2 ≠ 1 := ne_of_gt (pam_lt_of_lt_of_add h1F 2)
        have e3 : F + 2 ≠ F + 3 := ne_of_lt hF23
        have e4 : F + 2 ≠ 0 := ne_of_gt (pam_lt_of_lt_of_add h0F 2)
        simp [usesVarA_and_zero, usesVarA_iff_zero, e1, e2, e3, e4])
    have hs :
      substA 2 (F + 2) (fAndA (fMemA 2 1) (fAllA (F + 3) (fIffA (fMemA (F + 3) 2) (fEqA (F +
      3) 0)))) =
        fAndA (fMemA (F + 2) 1) (fAllA (F + 3) (fIffA (fMemA (F + 3) (F + 2)) (fEqA (F + 3) 0))) :=
          by
      simp [ne_of_gt (pam_lt_of_lt_of_add h2F 3), pam_one_ne_two, pam_zero_ne_two]
    rwa [hs] at ha
  have hiii : NDProvA (ZFAxA (M := M)) 0 (fIffA
      (fAllA 0 (fImpA (fMemA 0 1) (fExA (F + 2) (fAndA (fMemA (F + 2) 1)
        (fAllA (F + 3) (fIffA (fMemA (F + 3) (F + 2)) (fEqA (F + 3) 0)))))))
      (fAllA (F + 1) (fImpA (fMemA (F + 1) 1) (fExA (F + 2) (fAndA (fMemA (F + 2) 1)
        (fAllA (F + 3) (fIffA (fMemA (F + 3) (F + 2)) (fEqA (F + 3) (F + 1))))))))) := by
    have ha := ndProvA_alphaRename (Ax := ZFAxA (M := M)) 0 0 (F + 1)
      (fImpA (fMemA 0 1) (fExA (F + 2) (fAndA (fMemA (F + 2) 1)
        (fAllA (F + 3) (fIffA (fMemA (F + 3) (F + 2)) (fEqA (F + 3) 0))))))
      (by
        have e1 : (0 : PAM M) ≠ F + 2 := ne_of_lt (pam_lt_of_lt_of_add h0F 2)
        have e2 : (0 : PAM M) ≠ F + 3 := ne_of_lt (pam_lt_of_lt_of_add h0F 3)
        simp [hasBoundA_ex_zero, hasBoundA_and_zero, hasBoundA_iff_zero, e1, e2])
      (by
        simp [hasBoundA_ex_zero, hasBoundA_and_zero, hasBoundA_iff_zero, ne_of_lt hF12,
          ne_of_lt hF13])
      (by
        have e1 : F + 1 ≠ 0 := ne_of_gt (pam_lt_of_lt_of_add h0F 1)
        have e2 : F + 1 ≠ 1 := ne_of_gt (pam_lt_of_lt_of_add h1F 1)
        simp [usesVarA_ex_zero, usesVarA_and_zero, usesVarA_iff_zero, e1, e2, ne_of_lt hF12,
          ne_of_lt hF13])
    have hs : substA 0 (F + 1) (fImpA (fMemA 0 1) (fExA (F + 2) (fAndA (fMemA (F + 2) 1)
        (fAllA (F + 3) (fIffA (fMemA (F + 3) (F + 2)) (fEqA (F + 3) 0)))))) =
        fImpA (fMemA (F + 1) 1) (fExA (F + 2) (fAndA (fMemA (F + 2) 1)
          (fAllA (F + 3) (fIffA (fMemA (F + 3) (F + 2)) (fEqA (F + 3) (F + 1)))))) := by
      simp [ne_of_gt (pam_lt_of_lt_of_add h0F 2), ne_of_gt (pam_lt_of_lt_of_add h0F 3),
        pam_zero_ne_one.symm]
    rwa [hs] at ha
  have hiv : NDProvA (ZFAxA (M := M)) 0 (fIffA
      (fExA 1 (fAndA (fMemA 0 1) (fAllA (F + 1) (fImpA (fMemA (F + 1) 1)
        (fExA (F + 2) (fAndA (fMemA (F + 2) 1)
          (fAllA (F + 3) (fIffA (fMemA (F + 3) (F + 2)) (fEqA (F + 3) (F + 1))))))))))
      (infShapeA 0 F (F + 1) (F + 2) (F + 3))) := by
    have ha := ndProvA_exAlpha (Ax := ZFAxA (M := M)) 0 1 F
      (fAndA (fMemA 0 1) (fAllA (F + 1) (fImpA (fMemA (F + 1) 1)
        (fExA (F + 2) (fAndA (fMemA (F + 2) 1)
          (fAllA (F + 3) (fIffA (fMemA (F + 3) (F + 2)) (fEqA (F + 3) (F + 1)))))))))
      (by
        have e1 : (1 : PAM M) ≠ F + 1 := ne_of_lt (pam_lt_of_lt_of_add h1F 1)
        have e2 : (1 : PAM M) ≠ F + 2 := ne_of_lt (pam_lt_of_lt_of_add h1F 2)
        have e3 : (1 : PAM M) ≠ F + 3 := ne_of_lt (pam_lt_of_lt_of_add h1F 3)
        simp [hasBoundA_and_zero, hasBoundA_ex_zero, hasBoundA_iff_zero, e1, e2, e3])
      (by
        simp [hasBoundA_and_zero, hasBoundA_ex_zero, hasBoundA_iff_zero,
          ne_of_lt hF01, ne_of_lt hF02, ne_of_lt hF03])
      (by
        simp [usesVarA_and_zero, usesVarA_ex_zero, usesVarA_iff_zero,
          ne_of_gt h0F, ne_of_gt h1F, ne_of_lt hF01, ne_of_lt hF02, ne_of_lt hF03])
    have hs : substA 1 F (fAndA (fMemA 0 1) (fAllA (F + 1) (fImpA (fMemA (F + 1) 1)
        (fExA (F + 2) (fAndA (fMemA (F + 2) 1)
          (fAllA (F + 3) (fIffA (fMemA (F + 3) (F + 2)) (fEqA (F + 3) (F + 1))))))))) =
        fAndA (fMemA 0 F) (fAllA (F + 1) (fImpA (fMemA (F + 1) F)
          (fExA (F + 2) (fAndA (fMemA (F + 2) F)
            (fAllA (F + 3) (fIffA (fMemA (F + 3) (F + 2)) (fEqA (F + 3) (F + 1)))))))) := by
      simp [ne_of_gt (pam_lt_of_lt_of_add h1F 1), ne_of_gt (pam_lt_of_lt_of_add h1F 2),
        ne_of_gt (pam_lt_of_lt_of_add h1F 3), pam_zero_ne_one]
    rwa [hs] at ha
  have hraw : NDProvA (ZFAxA (M := M)) 0 (infShapeA 0 F (F + 1) (F + 2) (F + 3)) := by
    have h0' : NDProvA (ZFAxA (M := M)) 0
        (fExA 1 (fAndA (fMemA 0 1) (fAllA 0 (fImpA (fMemA 0 1)
          (fExA 2 (fAndA (fMemA 2 1) (fAllA 1 (fIffA (fMemA 1 2) (fEqA 1 0))))))))) := h0
    have hiff := ndProvA_iffTrans
      (ndProvA_exCongr_nil 1 (ndProvA_andCongr (ndProvA_iffRefl 0 _) (ndProvA_iffTrans
        (ndProvA_allCongr_nil 0 (ndProvA_impCongr (ndProvA_iffRefl 0 _)
          (ndProvA_iffTrans (ndProvA_exCongr_nil 2 (ndProvA_andCongr (ndProvA_iffRefl 0 _) hi))
            hii))) hiii)))
      hiv
    exact ndProvA_impE (ndProvA_iffE1 hiff) h0'
  have ha_inst : NDProvA (ZFAxA (M := M)) 0 (infShapeA a F (F + 1) (F + 2) (F + 3)) := by
    have hi_a := ndProvA_inst 0 (x := 0) (y := a)
      (by
        have e0 : (0 : PAM M) ≠ F := ne_of_lt h0F
        have e1 : (0 : PAM M) ≠ F + 1 := ne_of_lt (pam_lt_of_lt_of_add h0F 1)
        have e2 : (0 : PAM M) ≠ F + 2 := ne_of_lt (pam_lt_of_lt_of_add h0F 2)
        have e3 : (0 : PAM M) ≠ F + 3 := ne_of_lt (pam_lt_of_lt_of_add h0F 3)
        simp [infShapeA, hasBoundA_ex_zero, hasBoundA_and_zero, hasBoundA_iff_zero, e0, e1, e2, e3])
      (by
        have e0 : a ≠ F := ne_of_lt haF
        have e1 : a ≠ F + 1 := ne_of_lt (pam_lt_of_lt_of_add haF 1)
        have e2 : a ≠ F + 2 := ne_of_lt (pam_lt_of_lt_of_add haF 2)
        have e3 : a ≠ F + 3 := ne_of_lt (pam_lt_of_lt_of_add haF 3)
        simp [infShapeA, hasBoundA_ex_zero, hasBoundA_and_zero, hasBoundA_iff_zero, e0, e1, e2,
          e3]) hraw
    have hs : substA 0 a (infShapeA 0 F (F + 1) (F + 2) (F + 3)) = infShapeA a F (F + 1) (F +
      2) (F + 3) := by
      simp [infShapeA, ne_of_gt h0F, ne_of_gt (pam_lt_of_lt_of_add h0F 1),
        ne_of_gt (pam_lt_of_lt_of_add h0F 2), ne_of_gt (pam_lt_of_lt_of_add h0F 3)]
    rwa [hs] at hi_a
  have h_s := ndProvA_exAlpha (Ax := ZFAxA (M := M)) 0 (F + 2) s
    (fAndA (fMemA (F + 2) F) (fAllA (F + 3) (fIffA (fMemA (F + 3) (F + 2)) (fEqA (F + 3) (F + 1)))))
    (by simp [hasBoundA_and_zero, hasBoundA_iff_zero, ne_of_lt hF23])
    (by simp [hasBoundA_and_zero, hasBoundA_iff_zero, ne_of_lt (pam_lt_of_lt_of_add hsF 3)])
    (by
      have e1 : s ≠ F + 2 := ne_of_lt (pam_lt_of_lt_of_add hsF 2)
      have e2 : s ≠ F := ne_of_lt hsF
      have e3 : s ≠ F + 3 := ne_of_lt (pam_lt_of_lt_of_add hsF 3)
      have e4 : s ≠ F + 1 := ne_of_lt (pam_lt_of_lt_of_add hsF 1)
      simp [usesVarA_and_zero, usesVarA_iff_zero, e1, e2, e3, e4])
  have hss : substA (F + 2) s (fAndA (fMemA (F + 2) F)
      (fAllA (F + 3) (fIffA (fMemA (F + 3) (F + 2)) (fEqA (F + 3) (F + 1))))) =
      fAndA (fMemA s F) (fAllA (F + 3) (fIffA (fMemA (F + 3) s) (fEqA (F + 3) (F + 1)))) := by
    simp [ne_of_gt hF23, ne_of_lt hF02, ne_of_lt hF12]
  rw [hss] at h_s
  have h_a := ndProvA_alphaRename (Ax := ZFAxA (M := M)) 0 (F + 1) a
    (fImpA (fMemA (F + 1) F) (fExA s (fAndA (fMemA s F)
      (fAllA (F + 3) (fIffA (fMemA (F + 3) s) (fEqA (F + 3) (F + 1)))))))
    (by simp [hasBoundA_ex_zero, hasBoundA_and_zero, hasBoundA_iff_zero,
      ne_of_gt (pam_lt_of_lt_of_add hsF 1), ne_of_lt hF13])
    (by simp [hasBoundA_ex_zero, hasBoundA_and_zero, hasBoundA_iff_zero, has,
      ne_of_lt (pam_lt_of_lt_of_add haF 3)])
    (by
      have e1 : a ≠ F + 1 := ne_of_lt (pam_lt_of_lt_of_add haF 1)
      have e2 : a ≠ F := ne_of_lt haF
      have e3 : a ≠ F + 3 := ne_of_lt (pam_lt_of_lt_of_add haF 3)
      simp [usesVarA_ex_zero, usesVarA_and_zero, usesVarA_iff_zero, e1, e2, has, e3])
  have hsa : substA (F + 1) a (fImpA (fMemA (F + 1) F) (fExA s (fAndA (fMemA s F)
      (fAllA (F + 3) (fIffA (fMemA (F + 3) s) (fEqA (F + 3) (F + 1))))))) =
      fImpA (fMemA a F) (fExA s (fAndA (fMemA s F)
        (fAllA (F + 3) (fIffA (fMemA (F + 3) s) (fEqA (F + 3) a))))) := by
    simp [ne_of_lt (pam_lt_of_lt_of_add hsF 1), ne_of_lt hF01, ne_of_gt hF13]
  rw [hsa] at h_a
  have h_w := ndProvA_exAlpha (Ax := ZFAxA (M := M)) 0 F w
    (fAndA (fMemA a F) (fAllA a (fImpA (fMemA a F) (fExA s (fAndA (fMemA s F)
      (fAllA (F + 3) (fIffA (fMemA (F + 3) s) (fEqA (F + 3) a))))))))
    (by simp [hasBoundA_and_zero, hasBoundA_ex_zero, hasBoundA_iff_zero,
      ne_of_gt haF, ne_of_gt hsF, ne_of_lt hF03])
    (by simp [hasBoundA_and_zero, hasBoundA_ex_zero, hasBoundA_iff_zero,
      haw.symm, hws, ne_of_lt (pam_lt_of_lt_of_add hwF 3)])
    (by simp [usesVarA_and_zero, usesVarA_ex_zero, usesVarA_iff_zero,
      haw.symm, ne_of_lt hwF, hws, ne_of_lt (pam_lt_of_lt_of_add hwF 3)])
  have hsw : substA F w (fAndA (fMemA a F) (fAllA a (fImpA (fMemA a F) (fExA s (fAndA (fMemA s F)
      (fAllA (F + 3) (fIffA (fMemA (F + 3) s) (fEqA (F + 3) a)))))))) =
      fAndA (fMemA a w) (fAllA a (fImpA (fMemA a w) (fExA s (fAndA (fMemA s w)
        (fAllA (F + 3) (fIffA (fMemA (F + 3) s) (fEqA (F + 3) a))))))) := by
    simp [ne_of_lt haF, ne_of_lt hsF, ne_of_gt hF03]
  rw [hsw] at h_w
  have h_w2 := ndProvA_alphaRename (Ax := ZFAxA (M := M)) 0 (F + 3) w
    (fIffA (fMemA (F + 3) s) (fEqA (F + 3) a))
    (by simp [hasBoundA_iff_zero]) (by simp [hasBoundA_iff_zero])
    (by simp [usesVarA_iff_zero, ne_of_lt (pam_lt_of_lt_of_add hwF 3), hws, haw.symm])
  have hsw2 : substA (F + 3) w (fIffA (fMemA (F + 3) s) (fEqA (F + 3) a)) =
      fIffA (fMemA w s) (fEqA w a) := by
    simp [ne_of_lt (pam_lt_of_lt_of_add hsF 3), ne_of_lt (pam_lt_of_lt_of_add haF 3)]
  rw [hsw2] at h_w2
  have hiff1 := ndProvA_iffTrans
    (ndProvA_exCongr_nil F (ndProvA_andCongr (ndProvA_iffRefl 0 _)
      (ndProvA_iffTrans (ndProvA_allCongr_nil (F +
        1) (ndProvA_impCongr (ndProvA_iffRefl 0 _) h_s)) h_a)))
    h_w
  have hiff2 := ndProvA_exCongr_nil w (ndProvA_andCongr (ndProvA_iffRefl 0 (fMemA a w))
    (ndProvA_allCongr_nil a (ndProvA_impCongr (ndProvA_iffRefl 0 (fMemA a w))
      (ndProvA_exCongr_nil s (ndProvA_andCongr (ndProvA_iffRefl 0 (fMemA s w)) h_w2)))))
  exact ndProvA_impE (ndProvA_iffE1 (ndProvA_iffTrans hiff1 hiff2)) ha_inst

/-! ## 4. General-Position Replacement (`foAxRepA`) -/

/-- Internal `repShape`:
`(∀ x ∃ y ∀ z (R → z = y)) → ∃ b ∀ z (z ∈ b ↔ ∃ x (x ∈ a ∧ R))`. -/
noncomputable def repShapeA (a b x y z R : PAM M) : PAM M :=
  fImpA (fAllA x (fExA y (fAllA z (fImpA R (fEqA z y)))))
    (fExA b (fAllA z (fIffA (fMemA z b) (fExA x (fAndA (fMemA x a) R)))))

theorem repShapeA_subst (a b x y z u v R : PAM M)
    (hbu : b ≠ u) (hxu : x ≠ u) (hyu : y ≠ u) (hzu : z ≠ u) :
    substA u v (repShapeA a b x y z R) =
      repShapeA (if a = u then v else a) b x y z (substA u v R) := by
  simp [repShapeA, hbu, hxu, hyu, hzu]

theorem repShapeA_hasBound_zero (a b x y z v R : PAM M) :
    hasBoundA v (repShapeA a b x y z R) = 0 ↔
      v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ v ≠ b ∧ hasBoundA v R = 0 := by
  simp [repShapeA, hasBoundA_ex_zero, hasBoundA_iff_zero, hasBoundA_and_zero]; tauto

theorem repShapeA_usesVar_zero (a b x y z v R : PAM M)
    (ha : v ≠ a) (hb : v ≠ b) (hx : v ≠ x) (hy : v ≠ y) (hz : v ≠ z) (hR : usesVarA v R = 0) :
    usesVarA v (repShapeA a b x y z R) = 0 := by
  simp [repShapeA, usesVarA_ex_zero, usesVarA_iff_zero, usesVarA_and_zero,
    ha, hb, hx, hy, hz, hR]

theorem repShapeA_congr {Ax : PAM M → Prop} (a b x y z : PAM M) {R R' : PAM M}
    (h : NDProvA Ax 0 (fIffA R R')) :
    NDProvA Ax 0 (fIffA (repShapeA a b x y z R) (repShapeA a b x y z R')) :=
  ndProvA_impCongr
    (ndProvA_allCongr_nil x (ndProvA_exCongr_nil y (ndProvA_allCongr_nil z (ndProvA_impCongr h
      (ndProvA_iffRefl 0 _)))))
    (ndProvA_exCongr_nil b (ndProvA_allCongr_nil z (ndProvA_iffCongr (ndProvA_iffRefl 0 _)
      (ndProvA_exCongr_nil x (ndProvA_andCongr (ndProvA_iffRefl 0 _) h)))))

noncomputable def repPsiA (R : PAM M) (x z : PAM M) : PAM M :=
  substA z 2 (substA x 3 R)

theorem rep_coreA (a b x y z R : PAM M)
    (ha : (4 : PAM M) ≤ a) (hb : (4 : PAM M) ≤ b) (hx : (4 : PAM M) ≤ x)
    (hy : (4 : PAM M) ≤ y) (hz : (4 : PAM M) ≤ z)
    (hab : a ≠ b) (hax : a ≠ x) (_hay : a ≠ y) (haz : a ≠ z) (hbx : b ≠ x) (_hby : b ≠ y)
    (hbz : b ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hR0 : usesVarA 0 R = 0) (hR1 : usesVarA 1 R = 0) (hR2 : usesVarA 2 R = 0)
    (hR3 : usesVarA 3 R = 0) (hRb : usesVarA b R = 0) (hRy : usesVarA y R = 0)
    (hRbx : hasBoundA x R = 0) (hRbz : hasBoundA z R = 0) (hRba : hasBoundA a R = 0) :
    NDProvA (ZFAxA (M := M)) 0 (repShapeA a b x y z R) := by
  have ha0 : a ≠ 0 := ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 4)) ha)
  have ha1 : a ≠ 1 := ne_of_gt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 4)) ha)
  have ha2 : a ≠ 2 := ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 4)) ha)
  have ha3 : a ≠ 3 := ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 4)) ha)
  have hb1 : b ≠ 1 := ne_of_gt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 4)) hb)
  have hb2 : b ≠ 2 := ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 4)) hb)
  have hb3 : b ≠ 3 := ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 4)) hb)
  have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 4)) hx)
  have hx1 : x ≠ 1 := ne_of_gt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 4)) hx)
  have hx2 : x ≠ 2 := ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 4)) hx)
  have hx3 : x ≠ 3 := ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 4)) hx)
  have hy1 : y ≠ 1 := ne_of_gt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 4)) hy)
  have hy3 : y ≠ 3 := ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 4)) hy)
  have hz0 : z ≠ 0 := ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 4)) hz)
  have hz1 : z ≠ 1 := ne_of_gt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 4)) hz)
  have hz2 : z ≠ 2 := ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 4)) hz)
  have hz3 : z ≠ 3 := ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 4)) hz)
  have hR3_0 : usesVarA 0 (substA x 3 R) = 0 := by
    rw [usesVarA_substA_ne hx0.symm pam_zero_ne_three]; exact hR0
  have hR3_1 : usesVarA 1 (substA x 3 R) = 0 := by
    rw [usesVarA_substA_ne hx1.symm pam_one_ne_three]; exact hR1
  have hR3_2 : usesVarA 2 (substA x 3 R) = 0 := by
    rw [usesVarA_substA_ne hx2.symm pam_two_ne_three]; exact hR2
  have hR3_b : usesVarA b (substA x 3 R) = 0 := by rw [usesVarA_substA_ne hbx hb3]; exact hRb
  have hR3_y : usesVarA y (substA x 3 R) = 0 := by rw [usesVarA_substA_ne hxy.symm hy3]; exact hRy
  have hR3_x : usesVarA x (substA x 3 R) = 0 := usesVarA_substA_self hx3 hRbx
  have hRhb3 : hasBoundA 3 R = 0 := hasBoundA_eq_zero_of_usesVarA hR3
  have hRhb2 : hasBoundA 2 R = 0 := hasBoundA_eq_zero_of_usesVarA hR2
  have hRhb1 : hasBoundA 1 R = 0 := hasBoundA_eq_zero_of_usesVarA hR1
  have hRhb0 : hasBoundA 0 R = 0 := hasBoundA_eq_zero_of_usesVarA hR0
  have hRhby : hasBoundA y R = 0 := hasBoundA_eq_zero_of_usesVarA hRy
  have hRhbb : hasBoundA b R = 0 := hasBoundA_eq_zero_of_usesVarA hRb
  have hR3hb : ∀ v, hasBoundA v (substA x 3 R) = hasBoundA v R := fun v ↦ hasBoundA_substA v x 3 R
  have hψhb : ∀ v, hasBoundA v (repPsiA R x z) = hasBoundA v R := fun v ↦ by
    unfold repPsiA; rw [hasBoundA_substA, hasBoundA_substA]
  have hψ0 : usesVarA 0 (repPsiA R x z) = 0 := by
    unfold repPsiA; rw [usesVarA_substA_ne hz0.symm pam_zero_ne_two]; exact hR3_0
  have hψ1 : usesVarA 1 (repPsiA R x z) = 0 := by
    unfold repPsiA; rw [usesVarA_substA_ne hz1.symm pam_one_ne_two]; exact hR3_1
  have hψb : usesVarA b (repPsiA R x z) = 0 := by
    unfold repPsiA; rw [usesVarA_substA_ne hbz hb2]; exact hR3_b
  have hψz : usesVarA z (repPsiA R x z) = 0 := by
    unfold repPsiA; exact usesVarA_substA_self hz2 (by rw [hR3hb]; exact hRbz)
  have hψx : usesVarA x (repPsiA R x z) = 0 := by
    unfold repPsiA; rw [usesVarA_substA_ne hxz hx2]; exact hR3_x
  have hψf1 : hasFreeA 1 (repPsiA R x z) = 0 := hasFreeA_eq_zero_of_usesVarA hψ1
  have hraw : NDProvA (ZFAxA (M := M)) 0 (foAxRepA (repPsiA R x z)) :=
    ndProvA_ax 0 (Or.inr (Or.inl ⟨repPsiA R x z, rfl⟩))
  have hb0 : hasBoundA 0 (foAxRepA (repPsiA R x z)) = 0 := by
    simp [foAxRepA, foAxRepRhsA, hasBoundA_ex_zero, hasBoundA_and_zero, hψhb, hRhb0,
      pam_zero_ne_three, pam_zero_ne_one, pam_zero_ne_two]
  have hba : hasBoundA a (foAxRepA (repPsiA R x z)) = 0 := by
    simp [foAxRepA, foAxRepRhsA, hasBoundA_ex_zero, hasBoundA_and_zero, hψhb, hRba, ha1, ha2, ha3]
  have hrawA := ndProvA_inst 0 hb0 hba hraw
  have hrawA_eq : substA 0 a (foAxRepA (repPsiA R x z)) =
      fImpA (fAllA 3 (fExA 1 (fAllA 2 (fImpA (fAllA 1 (repPsiA R x z)) (fEqA 2 1)))))
        (fExA 1 (fAllA 2 (fIffA (fMemA 2 1)
          (fExA 3 (fAndA (fMemA 3 a) (fAllA 1 (repPsiA R x z))))))) := by
    simp [foAxRepA, foAxRepRhsA, fIffA,
      substA_noop (hasFreeA_eq_zero_of_usesVarA hψ0),
      pam_zero_ne_three.symm, pam_zero_ne_one.symm, pam_zero_ne_two.symm]
  rw [hrawA_eq] at hrawA
  let Hyp := fAllA x (fExA y (fAllA z (fImpA R (fEqA z y))))
  have hH1 : NDProvA (ZFAxA (M := M)) (fConsA Hyp 0)
      (fExA y (fAllA z (fImpA (substA x 3 R) (fEqA z y)))) := by
    have hbx1 : hasBoundA x (fExA y (fAllA z (fImpA R (fEqA z y)))) = 0 := by
      simp [hasBoundA_ex_zero, hxy, hxz, hRbx]
    have hbx2 : hasBoundA 3 (fExA y (fAllA z (fImpA R (fEqA z y)))) = 0 := by
      simp [hasBoundA_ex_zero, hy3.symm, hz3.symm, hRhb3]
    have h := ndProvA_allE (Ax := ZFAxA (M := M)) hbx1 hbx2 (ndProvA_hyp (ctxMemA_head Hyp 0))
    have heq : substA x 3 (fExA y (fAllA z (fImpA R (fEqA z y)))) =
        fExA y (fAllA z (fImpA (substA x 3 R) (fEqA z y))) := by
      simp [hxy.symm, hxz.symm]
    rwa [heq] at h
  have hiff1 : NDProvA (ZFAxA (M := M)) 0 (fIffA
      (fExA y (fAllA z (fImpA (substA x 3 R) (fEqA z y))))
      (fExA 1 (fAllA 2 (fImpA (fAllA 1 (repPsiA R x z)) (fEqA 2 1))))) := by
    have ha1 := ndProvA_exAlpha (Ax := ZFAxA (M := M)) 0 y 1
      (fAllA z (fImpA (substA x 3 R) (fEqA z y)))
      (by simp [hyz, hR3hb, hRhby])
      (by simp [hz1.symm, hR3hb, hRhb1])
      (by simp [hz1.symm, hy1.symm, hR3_1])
    have hs1 : substA y 1 (fAllA z (fImpA (substA x 3 R) (fEqA z y))) =
        fAllA z (fImpA (substA x 3 R) (fEqA z 1)) := by
      simp [hyz.symm, substA_noop (hasFreeA_eq_zero_of_usesVarA hR3_y)]
    rw [hs1] at ha1
    have hb1 := ndProvA_alphaRename (Ax := ZFAxA (M := M)) 0 z 2
      (fImpA (substA x 3 R) (fEqA z 1))
      (by simp [hR3hb, hRbz]) (by simp [hR3hb, hRhb2])
      (by simp [hz2.symm, hR3_2, pam_one_ne_two.symm])
    have hs2 : substA z 2 (fImpA (substA x 3 R) (fEqA z 1)) =
        fImpA (repPsiA R x z) (fEqA 2 1) := by
      simp [repPsiA, hz1.symm]
    rw [hs2] at hb1
    have hc := ndProvA_impCongr (ndProvA_iffSymm (ndProvA_allVacIff paDef_zfAxA 0 hψf1))
      (ndProvA_iffRefl 0 (fEqA 2 1))
    exact ndProvA_iffTrans ha1 (ndProvA_exCongr_nil 1
      (ndProvA_iffTrans hb1 (ndProvA_allCongr_nil 2 hc)))
  have hHf3 : hasFreeA 3 Hyp = 0 := by
    have hf : usesVarA 3 Hyp = 0 := by
      simp [Hyp, usesVarA_ex_zero, hx3.symm, hy3.symm, hz3.symm, hR3]
    exact hasFreeA_eq_zero_of_usesVarA hf
  have hRH : NDProvA (ZFAxA (M := M)) (fConsA Hyp 0)
      (fAllA 3 (fExA 1 (fAllA 2 (fImpA (fAllA 1 (repPsiA R x z)) (fEqA 2 1))))) :=
    ndProvA_allI ((ctxFreshA_cons_iff 3 Hyp 0).mpr ⟨hHf3, ctxFreshA_zero 3⟩)
      (ndProvA_impE (ndProvA_weaken_nil _ (ndProvA_iffE1 hiff1)) hH1)
  have hRC := ndProvA_impE (ndProvA_weaken_nil _ hrawA) hRH
  have hiff2 : NDProvA (ZFAxA (M := M)) 0 (fIffA
      (fExA 1 (fAllA 2 (fIffA (fMemA 2 1) (fExA 3 (fAndA (fMemA 3 a) (fAllA 1 (repPsiA R x z)))))))
      (fExA b (fAllA z (fIffA (fMemA z b) (fExA x (fAndA (fMemA x a) R)))))) := by
    have hd := ndProvA_exCongr_nil (Ax := ZFAxA (M := M)) 1 (ndProvA_allCongr_nil 2
      (ndProvA_iffCongr (ndProvA_iffRefl 0 (fMemA 2 1)) (ndProvA_exCongr_nil 3
        (ndProvA_andCongr (ndProvA_iffRefl 0 (fMemA 3 a)) (ndProvA_allVacIff paDef_zfAxA 0 hψf1)))))
    have he := ndProvA_exAlpha (Ax := ZFAxA (M := M)) 0 1 b
      (fAllA 2 (fIffA (fMemA 2 1) (fExA 3 (fAndA (fMemA 3 a) (repPsiA R x z)))))
      (by
        simp [hasBoundA_iff_zero, hasBoundA_ex_zero, hasBoundA_and_zero, pam_one_ne_two,
          pam_one_ne_three, hψhb, hRhb1])
      (by simp [hasBoundA_iff_zero, hasBoundA_ex_zero, hasBoundA_and_zero, hb2, hb3, hψhb, hRhbb])
      (by
        simp [usesVarA_iff_zero, usesVarA_ex_zero, usesVarA_and_zero, hb1, hb2, hb3, hab.symm, hψb])
    have hse :
      substA 1 b (fAllA 2 (fIffA (fMemA 2 1) (fExA 3 (fAndA (fMemA 3 a) (repPsiA R x z))))) =
        fAllA 2 (fIffA (fMemA 2 b) (fExA 3 (fAndA (fMemA 3 a) (repPsiA R x z)))) := by
      simp [ha1, pam_one_ne_two.symm, pam_one_ne_three.symm,
        substA_noop (hasFreeA_eq_zero_of_usesVarA hψ1)]
    rw [hse] at he
    have hf := ndProvA_alphaRename (Ax := ZFAxA (M := M)) 0 2 z
      (fIffA (fMemA 2 b) (fExA 3 (fAndA (fMemA 3 a) (repPsiA R x z))))
      (by
        simp [hasBoundA_iff_zero, hasBoundA_ex_zero, hasBoundA_and_zero, pam_two_ne_three, hψhb,
          hRhb2])
      (by simp [hasBoundA_iff_zero, hasBoundA_ex_zero, hasBoundA_and_zero, hz3, hψhb, hRbz])
      (by
        simp [usesVarA_iff_zero, usesVarA_ex_zero, usesVarA_and_zero, hz2, hz3, hbz.symm, haz.symm,
          hψz])
    have hsf : substA 2 z (fIffA (fMemA 2 b) (fExA 3 (fAndA (fMemA 3 a) (repPsiA R x z)))) =
        fIffA (fMemA z b) (fExA 3 (fAndA (fMemA 3 a) (substA x 3 R))) := by
      have hc : substA 2 z (repPsiA R x z) = substA x 3 R := by
        unfold repPsiA
        rw [substA_cancel hR3_2, substA_self]
      simp [hb2, ha2, pam_two_ne_three.symm, hc]
    rw [hsf] at hf
    have hg := ndProvA_exAlpha (Ax := ZFAxA (M := M)) 0 3 x
      (fAndA (fMemA 3 a) (substA x 3 R))
      (by simp [hasBoundA_and_zero, hR3hb, hRhb3])
      (by simp [hasBoundA_and_zero, hR3hb, hRbx])
      (by simp [usesVarA_and_zero, hx3, hax.symm, hR3_x])
    have hsg : substA 3 x (fAndA (fMemA 3 a) (substA x 3 R)) = fAndA (fMemA x a) R := by
      have hc : substA 3 x (substA x 3 R) = R := by
        rw [substA_cancel hR3, substA_self]
      simp [ha3, hc]
    rw [hsg] at hg
    exact ndProvA_iffTrans hd (ndProvA_iffTrans he
      (ndProvA_exCongr_nil b (ndProvA_iffTrans hf (ndProvA_allCongr_nil z
        (ndProvA_iffCongr (ndProvA_iffRefl 0 (fMemA z b)) hg)))))
  exact ndProvA_impI (ndProvA_impE (ndProvA_weaken_nil _ (ndProvA_iffE1 hiff2)) hRC)

/-- General-position Replacement (`repShapeA a b x y z R`), without `b ≠ y`. -/
theorem repStmtA (a b x y z R : PAM M)
    (hab : a ≠ b) (hax : a ≠ x) (haz : a ≠ z) (hbx : b ≠ x) (hbz : b ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hRb : usesVarA b R = 0) (hRy : usesVarA y R = 0)
    (_hRbx : hasBoundA x R = 0) (_hRbz : hasBoundA z R = 0) :
    NDProvA (ZFAxA (M := M)) 0 (repShapeA a b x y z R) := by
  let M₀ := max (max (max a b) (max x y)) (max z (freshVarA R)) + 1
  have haM : a < M₀ :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left a b) (le_max_left _ _)) (le_max_left _ _))
    (lt_succ_self_pam _)
  have hbM : b < M₀ :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right a b) (le_max_left _ _)) (le_max_left _ _))
    (lt_succ_self_pam _)
  have hxM : x < M₀ :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left x y) (le_max_right _ _)) (le_max_left _ _))
    (lt_succ_self_pam _)
  have hyM : y < M₀ :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right x y) (le_max_right _ _)) (le_max_left _ _))
    (lt_succ_self_pam _)
  have hzM : z < M₀ :=
    lt_of_le_of_lt (le_trans (le_max_left z _) (le_max_right _ _)) (lt_succ_self_pam _)
  have hRM : freshVarA R ≤ M₀ :=
    le_trans (le_trans (le_max_right z _) (le_max_right _ _)) (le_of_lt (lt_succ_self_pam _))
  have hRu : ∀ v, M₀ ≤ v → usesVarA v R = 0 := fun v hv ↦ usesVarA_eq_zero_of_ge (le_trans hRM hv)
  have hRf : ∀ v, M₀ ≤ v → hasFreeA v R = 0 := fun v hv ↦ hasFreeA_eq_zero_of_usesVarA (hRu v hv)
  -- W1: freshen all binders of `R` above `M₀ + 20`.
  let R1 := freshAlphaA (M₀ + 20) R
  have hR1iff : NDProvA (ZFAxA (M := M)) 0 (fIffA R R1) :=
    ndProvA_freshAlpha_iff paDef_zfAxA 0 (M₀ + 20) R (le_trans hRM (le_add_right_pam M₀ 20))
  have hR1hb : ∀ v, v < M₀ + 20 → hasBoundA v R1 = 0 :=
    fun v hv ↦ hasBoundA_freshAlphaA_lt hv
  have hR1u : ∀ v, v < M₀ + 20 → hasFreeA v R = 0 → usesVarA v R1 = 0 := fun v hv hf ↦ by
    rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, bOrA_zero_iff]
    refine ⟨?_, hR1hb v hv⟩
    rw [hasFreeA_freshAlphaA (le_trans hRM (le_add_right_pam M₀ 20))]
    exact hf
  have hR1_b : usesVarA b R1 = 0 :=
    hR1u b (pam_lt_of_lt_of_add hbM 20) (hasFreeA_eq_zero_of_usesVarA hRb)
  have hR1_y : usesVarA y R1 = 0 :=
    hR1u y (pam_lt_of_lt_of_add hyM 20) (hasFreeA_eq_zero_of_usesVarA hRy)
  have hR1_big : ∀ v, M₀ ≤ v → v < M₀ + 20 → usesVarA v R1 = 0 :=
    fun v h1 h2 ↦ hR1u v h2 (hRf v h1)
  have hW1 := repShapeA_congr (Ax := ZFAxA (M := M)) a b x y z hR1iff
  -- W2: rename binders `x, y, z, b` to `M₀+5, M₀+6, M₀+7, M₀+8`.
  have hA_x := ndProvA_alphaRename (Ax := ZFAxA (M := M)) 0 x (M₀ + 5)
    (fExA y (fAllA z (fImpA R1 (fEqA z y))))
    (by simp [hasBoundA_ex_zero, hxy, hxz, hR1hb x (pam_lt_of_lt_of_add hxM 20)])
    (by
      have h1 : M₀ + 5 ≠ y := ne_of_gt (pam_lt_of_lt_of_add hyM 5)
      have h2 : M₀ + 5 ≠ z := ne_of_gt (pam_lt_of_lt_of_add hzM 5)
      simp [hasBoundA_ex_zero, h1, h2, hR1hb (M₀ + 5) (pam_add_lt_add M₀ (by decide : 5 < 20))])
    (by
      have h1 : M₀ + 5 ≠ y := ne_of_gt (pam_lt_of_lt_of_add hyM 5)
      have h2 : M₀ + 5 ≠ z := ne_of_gt (pam_lt_of_lt_of_add hzM 5)
      simp [usesVarA_ex_zero, h1, h2,
        hR1_big (M₀ + 5) (le_add_right_pam M₀ 5) (pam_add_lt_add M₀ (by decide : 5 < 20))])
  have hsA1 : substA x (M₀ + 5) (fExA y (fAllA z (fImpA R1 (fEqA z y)))) =
      fExA y (fAllA z (fImpA (substA x (M₀ + 5) R1) (fEqA z y))) := by
    simp [hxy.symm, hxz.symm]
  rw [hsA1] at hA_x
  have hR1x_y : usesVarA y (substA x (M₀ + 5) R1) = 0 := by
    rw [usesVarA_substA_ne hxy.symm (ne_of_lt (pam_lt_of_lt_of_add hyM 5))]; exact hR1_y
  have hA_y := ndProvA_exAlpha (Ax := ZFAxA (M := M)) 0 y (M₀ + 6)
    (fAllA z (fImpA (substA x (M₀ + 5) R1) (fEqA z y)))
    (by simp [hyz, hasBoundA_substA, hR1hb y (pam_lt_of_lt_of_add hyM 20)])
    (by
      have h1 : M₀ + 6 ≠ z := ne_of_gt (pam_lt_of_lt_of_add hzM 6)
      simp [h1, hasBoundA_substA, hR1hb (M₀ + 6) (pam_add_lt_add M₀ (by decide : 6 < 20))])
    (by
      have h1 : M₀ + 6 ≠ y := ne_of_gt (pam_lt_of_lt_of_add hyM 6)
      have h2 : M₀ + 6 ≠ z := ne_of_gt (pam_lt_of_lt_of_add hzM 6)
      have h3 : M₀ + 6 ≠ x := ne_of_gt (pam_lt_of_lt_of_add hxM 6)
      have h4 : M₀ + 6 ≠ M₀ + 5 := ne_of_gt (pam_add_lt_add M₀ (by decide : 5 < 6))
      simp [h1, h2, usesVarA_substA_ne h3 h4,
        hR1_big (M₀ + 6) (le_add_right_pam M₀ 6) (pam_add_lt_add M₀ (by decide : 6 < 20))])
  have hsA2 : substA y (M₀ + 6) (fAllA z (fImpA (substA x (M₀ + 5) R1) (fEqA z y))) =
      fAllA z (fImpA (substA x (M₀ + 5) R1) (fEqA z (M₀ + 6))) := by
    simp [hyz.symm, substA_noop (hasFreeA_eq_zero_of_usesVarA hR1x_y)]
  rw [hsA2] at hA_y
  have hA_z := ndProvA_alphaRename (Ax := ZFAxA (M := M)) 0 z (M₀ + 7)
    (fImpA (substA x (M₀ + 5) R1) (fEqA z (M₀ + 6)))
    (by simp [hasBoundA_substA, hR1hb z (pam_lt_of_lt_of_add hzM 20)])
    (by simp [hasBoundA_substA, hR1hb (M₀ + 7) (pam_add_lt_add M₀ (by decide : 7 < 20))])
    (by
      have h1 : M₀ + 7 ≠ z := ne_of_gt (pam_lt_of_lt_of_add hzM 7)
      have h2 : M₀ + 7 ≠ M₀ + 6 := ne_of_gt (pam_add_lt_add M₀ (by decide : 6 < 7))
      have h3 : M₀ + 7 ≠ x := ne_of_gt (pam_lt_of_lt_of_add hxM 7)
      have h4 : M₀ + 7 ≠ M₀ + 5 := ne_of_gt (pam_add_lt_add M₀ (by decide : 5 < 7))
      simp [h1, h2, usesVarA_substA_ne h3 h4,
        hR1_big (M₀ + 7) (le_add_right_pam M₀ 7) (pam_add_lt_add M₀ (by decide : 7 < 20))])
  have hsA3 : substA z (M₀ + 7) (fImpA (substA x (M₀ + 5) R1) (fEqA z (M₀ + 6))) =
      fImpA (substA z (M₀ + 7) (substA x (M₀ + 5) R1)) (fEqA (M₀ + 7) (M₀ + 6)) := by
    simp [ne_of_gt (pam_lt_of_lt_of_add hzM 6)]
  rw [hsA3] at hA_z
  have hA :=
    ndProvA_iffTrans hA_x (ndProvA_allCongr_nil (M₀ +
    5) (ndProvA_iffTrans hA_y (ndProvA_exCongr_nil (M₀ + 6) hA_z)))
  have hC_b := ndProvA_exAlpha (Ax := ZFAxA (M := M)) 0 b (M₀ + 8)
    (fAllA z (fIffA (fMemA z b) (fExA x (fAndA (fMemA x a) R1))))
    (by
      simp [hasBoundA_iff_zero, hasBoundA_ex_zero, hasBoundA_and_zero, hbz, hbx,
        hR1hb b (pam_lt_of_lt_of_add hbM 20)])
    (by
      have h1 : M₀ + 8 ≠ z := ne_of_gt (pam_lt_of_lt_of_add hzM 8)
      have h2 : M₀ + 8 ≠ x := ne_of_gt (pam_lt_of_lt_of_add hxM 8)
      simp [hasBoundA_iff_zero, hasBoundA_ex_zero, hasBoundA_and_zero, h1, h2,
        hR1hb (M₀ + 8) (pam_add_lt_add M₀ (by decide : 8 < 20))])
    (by
      have h1 : M₀ + 8 ≠ z := ne_of_gt (pam_lt_of_lt_of_add hzM 8)
      have h2 : M₀ + 8 ≠ b := ne_of_gt (pam_lt_of_lt_of_add hbM 8)
      have h3 : M₀ + 8 ≠ x := ne_of_gt (pam_lt_of_lt_of_add hxM 8)
      have h4 : M₀ + 8 ≠ a := ne_of_gt (pam_lt_of_lt_of_add haM 8)
      simp [usesVarA_iff_zero, usesVarA_ex_zero, usesVarA_and_zero, h1, h2, h3, h4,
        hR1_big (M₀ + 8) (le_add_right_pam M₀ 8) (pam_add_lt_add M₀ (by decide : 8 < 20))])
  have hsC1 : substA b (M₀ + 8) (fAllA z (fIffA (fMemA z b) (fExA x (fAndA (fMemA x a) R1)))) =
      fAllA z (fIffA (fMemA z (M₀ + 8)) (fExA x (fAndA (fMemA x a) R1))) := by
    simp [hbz.symm, hbx.symm, hab, substA_noop (hasFreeA_eq_zero_of_usesVarA hR1_b)]
  rw [hsC1] at hC_b
  have hC_z := ndProvA_alphaRename (Ax := ZFAxA (M := M)) 0 z (M₀ + 7)
    (fIffA (fMemA z (M₀ + 8)) (fExA x (fAndA (fMemA x a) R1)))
    (by
      simp [hasBoundA_iff_zero, hasBoundA_ex_zero, hasBoundA_and_zero, hxz.symm,
        hR1hb z (pam_lt_of_lt_of_add hzM 20)])
    (by
      have h1 : M₀ + 7 ≠ x := ne_of_gt (pam_lt_of_lt_of_add hxM 7)
      simp [hasBoundA_iff_zero, hasBoundA_ex_zero, hasBoundA_and_zero, h1,
        hR1hb (M₀ + 7) (pam_add_lt_add M₀ (by decide : 7 < 20))])
    (by
      have h1 : M₀ + 7 ≠ z := ne_of_gt (pam_lt_of_lt_of_add hzM 7)
      have h2 : M₀ + 7 ≠ M₀ + 8 := ne_of_lt (pam_add_lt_add M₀ (by decide : 7 < 8))
      have h3 : M₀ + 7 ≠ x := ne_of_gt (pam_lt_of_lt_of_add hxM 7)
      have h4 : M₀ + 7 ≠ a := ne_of_gt (pam_lt_of_lt_of_add haM 7)
      simp [usesVarA_iff_zero, usesVarA_ex_zero, usesVarA_and_zero, h1, h2, h3, h4,
        hR1_big (M₀ + 7) (le_add_right_pam M₀ 7) (pam_add_lt_add M₀ (by decide : 7 < 20))])
  have hsC2 : substA z (M₀ + 7) (fIffA (fMemA z (M₀ + 8)) (fExA x (fAndA (fMemA x a) R1))) =
      fIffA (fMemA (M₀ + 7) (M₀ + 8)) (fExA x (fAndA (fMemA x a) (substA z (M₀ + 7) R1))) := by
    simp [ne_of_gt (pam_lt_of_lt_of_add hzM 8), hxz, haz]
  rw [hsC2] at hC_z
  have hC_x := ndProvA_exAlpha (Ax := ZFAxA (M := M)) 0 x (M₀ + 5)
    (fAndA (fMemA x a) (substA z (M₀ + 7) R1))
    (by simp [hasBoundA_and_zero, hasBoundA_substA, hR1hb x (pam_lt_of_lt_of_add hxM 20)])
    (by simp [hasBoundA_and_zero, hasBoundA_substA, hR1hb (M₀ + 5) (pam_add_lt_add M₀ (by
      decide : 5 < 20))])
    (by
      have h1 : M₀ + 5 ≠ x := ne_of_gt (pam_lt_of_lt_of_add hxM 5)
      have h2 : M₀ + 5 ≠ a := ne_of_gt (pam_lt_of_lt_of_add haM 5)
      have h3 : M₀ + 5 ≠ z := ne_of_gt (pam_lt_of_lt_of_add hzM 5)
      have h4 : M₀ + 5 ≠ M₀ + 7 := ne_of_lt (pam_add_lt_add M₀ (by decide : 5 < 7))
      simp [usesVarA_and_zero, h1, h2, usesVarA_substA_ne h3 h4,
        hR1_big (M₀ + 5) (le_add_right_pam M₀ 5) (pam_add_lt_add M₀ (by decide : 5 < 20))])
  have hsC3 : substA x (M₀ + 5) (fAndA (fMemA x a) (substA z (M₀ + 7) R1)) =
      fAndA (fMemA (M₀ + 5) a) (substA z (M₀ + 7) (substA x (M₀ + 5) R1)) := by
    have hcomm : substA x (M₀ + 5) (substA z (M₀ + 7) R1) = substA z (M₀ + 7) (substA x (M₀ +
      5) R1) :=
      substA_comm hxz.symm (ne_of_lt (pam_lt_of_lt_of_add hzM 5)) (ne_of_gt
        (pam_lt_of_lt_of_add hxM 7))
    simp [hax, hcomm]
  rw [hsC3] at hC_x
  have hC := ndProvA_iffTrans hC_b
    (ndProvA_exCongr_nil (M₀ + 8) (ndProvA_iffTrans hC_z (ndProvA_allCongr_nil (M₀ + 7)
      (ndProvA_iffCongr (ndProvA_iffRefl 0 _) hC_x))))
  have hW2 : NDProvA (ZFAxA (M := M)) 0 (fIffA (repShapeA a b x y z R1)
      (repShapeA a (M₀ + 8) (M₀ + 5) (M₀ + 6) (M₀ + 7) (substA z (M₀ + 7) (substA x (M₀ +
        5) R1)))) :=
    ndProvA_impCongr hA hC
  -- W3: move `a` and `{0..3}` away, apply `rep_coreA`, move back.
  let R2 := substA z (M₀ + 7) (substA x (M₀ + 5) R1)
  have hR2hb : ∀ v, v < M₀ + 20 → hasBoundA v R2 = 0 := by
    intro v hv; dsimp only [R2]; rw [hasBoundA_substA, hasBoundA_substA]; exact hR1hb v hv
  have hR2u : ∀ v, M₀ ≤ v → v < M₀ + 20 → v ≠ M₀ + 5 → v ≠ M₀ + 7 → usesVarA v R2 = 0 :=
    fun v h1 h2 h3 h4 ↦ by
      dsimp only [R2]
      rw [usesVarA_substA_ne (ne_of_gt (lt_of_lt_of_le hzM h1)) h4,
        usesVarA_substA_ne (ne_of_gt (lt_of_lt_of_le hxM h1)) h3]
      exact hR1_big v h1 h2
  have hS0u : ∀ v, M₀ ≤ v → v < M₀ + 20 → v ≠ M₀ + 5 → v ≠ M₀ + 6 → v ≠ M₀ + 7 → v ≠ M₀ + 8 →
      usesVarA v (repShapeA a (M₀ + 8) (M₀ + 5) (M₀ + 6) (M₀ + 7) R2) = 0 :=
    fun v h1 h2 h3 h4 h5 h6 ↦
      repShapeA_usesVar_zero _ _ _ _ _ _ _ (ne_of_gt (lt_of_lt_of_le haM h1)) h6 h3 h4 h5
        (hR2u v h1 h2 h3 h5)
  have hS0hb : ∀ v, v < M₀ + 20 → v ≠ M₀ + 5 → v ≠ M₀ + 6 → v ≠ M₀ + 7 → v ≠ M₀ + 8 →
      ∀ S : PAM M,
        (hasBoundA v S = 0 ↔ hasBoundA v (repShapeA a (M₀ + 8) (M₀ + 5) (M₀ + 6) (M₀ + 7) R2) = 0) →
      hasBoundA v S = 0 := by
    intro v hv h3 h4 h5 h6 S hS
    rw [hS, repShapeA_hasBound_zero]
    exact ⟨h3, h4, h5, h6, hR2hb v hv⟩
  let A := M₀ + 14
  let G := M₀ + 10
  have hG1 : G + 1 = M₀ + 11 := by dsimp only [G]; ring
  have hG2 : G + 2 = M₀ + 12 := by dsimp only [G]; ring
  have hG3 : G + 3 = M₀ + 13 := by dsimp only [G]; ring
  have hcore : NDProvA (ZFAxA (M := M)) 0 (repShapeA A (M₀ + 8) (M₀ + 5) (M₀ + 6) (M₀ + 7)
      (substA 3 (G + 3) (substA 2 (G + 2) (substA 1 (G + 1) (substA 0 G (substA a A R2)))))) := by
    have hRa_hb : ∀ v, v < M₀ + 20 →
        hasBoundA v (substA 3 (G + 3) (substA 2 (G + 2) (substA 1 (G +
          1) (substA 0 G (substA a A R2))))) = 0 := by
      intro v hv; simp only [hasBoundA_substA]; exact hR2hb v hv
    have hm5 : (4 : PAM M) ≤ M₀ + 5 :=
      le_trans (pam_nat_le_add 4 M₀) (le_of_lt (pam_add_lt_add M₀ (by decide : 4 < 5)))
    have hm6 : (4 : PAM M) ≤ M₀ + 6 :=
      le_trans (pam_nat_le_add 4 M₀) (le_of_lt (pam_add_lt_add M₀ (by decide : 4 < 6)))
    have hm7 : (4 : PAM M) ≤ M₀ + 7 :=
      le_trans (pam_nat_le_add 4 M₀) (le_of_lt (pam_add_lt_add M₀ (by decide : 4 < 7)))
    have hm8 : (4 : PAM M) ≤ M₀ + 8 :=
      le_trans (pam_nat_le_add 4 M₀) (le_of_lt (pam_add_lt_add M₀ (by decide : 4 < 8)))
    have hmA : (4 : PAM M) ≤ A :=
      le_trans (pam_nat_le_add 4 M₀) (le_of_lt (pam_add_lt_add M₀ (by decide : 4 < 14)))
    have hlt3_G3 : (3 : PAM M) < G + 3 := by
      rw [hG3]; exact lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 13)) (pam_nat_le_add 13 M₀)
    refine rep_coreA A (M₀ + 8) (M₀ + 5) (M₀ + 6) (M₀ + 7) _
      hmA hm8 hm5 hm6 hm7
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 8 < 14)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 5 < 14)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 6 < 14)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 7 < 14)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 5 < 8)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 6 < 8)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 7 < 8)))
      (ne_of_lt (pam_add_lt_add M₀ (by decide : 5 < 6)))
      (ne_of_lt (pam_add_lt_add M₀ (by decide : 5 < 7)))
      (ne_of_lt (pam_add_lt_add M₀ (by decide : 6 < 7)))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [usesVarA_substA_ne pam_zero_ne_three
        (by rw [hG3]; exact ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 13))
        (pam_nat_le_add 13 M₀))),
          usesVarA_substA_ne pam_zero_ne_two
            (by rw [hG2]; exact ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 12))
            (pam_nat_le_add 12 M₀))),
          usesVarA_substA_ne pam_zero_ne_one
            (by rw [hG1]; exact ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 11))
            (pam_nat_le_add 11 M₀)))]
      exact usesVarA_substA_self (ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 10))
        (pam_nat_le_add 10 M₀)))
        (by rw [hasBoundA_substA]; exact hR2hb 0 (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 20))
          (pam_nat_le_add 20 M₀)))
    · rw [usesVarA_substA_ne pam_one_ne_three
        (by rw [hG3]; exact ne_of_lt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 13))
        (pam_nat_le_add 13 M₀))),
          usesVarA_substA_ne pam_one_ne_two
            (by rw [hG2]; exact ne_of_lt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 12))
            (pam_nat_le_add 12 M₀)))]
      exact usesVarA_substA_self
        (by rw [hG1]; exact ne_of_lt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 11))
        (pam_nat_le_add 11 M₀)))
        (by simp only [hasBoundA_substA]; exact hR2hb 1 (lt_of_lt_of_le (pam_one_lt (by
          decide : 1 < 20)) (pam_nat_le_add 20 M₀)))
    · rw [usesVarA_substA_ne pam_two_ne_three
        (by rw [hG3]; exact ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 13))
        (pam_nat_le_add 13 M₀)))]
      exact usesVarA_substA_self
        (by rw [hG2]; exact ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 12))
        (pam_nat_le_add 12 M₀)))
        (by simp only [hasBoundA_substA]; exact hR2hb 2 (lt_of_lt_of_le (pam_nat_lt (by
          decide : 2 < 20)) (pam_nat_le_add 20 M₀)))
    · exact usesVarA_substA_self (ne_of_lt hlt3_G3)
        (by simp only [hasBoundA_substA]; exact hR2hb 3 (lt_of_lt_of_le (pam_nat_lt (by
          decide : 3 < 20)) (pam_nat_le_add 20 M₀)))
    · have h8_3 : M₀ + 8 ≠ (3 : PAM M) :=
        ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 8)) (pam_nat_le_add 8 M₀))
      have h8_2 : M₀ + 8 ≠ (2 : PAM M) :=
        ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 8)) (pam_nat_le_add 8 M₀))
      have h8_1 : M₀ + 8 ≠ (1 : PAM M) :=
        ne_of_gt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 8)) (pam_nat_le_add 8 M₀))
      have h8_0 : M₀ + 8 ≠ (0 : PAM M) :=
        ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 8)) (pam_nat_le_add 8 M₀))
      rw [usesVarA_substA_ne h8_3
        (by rw [hG3]; exact ne_of_lt (pam_add_lt_add M₀ (by decide : 8 < 13))),
          usesVarA_substA_ne h8_2
            (by rw [hG2]; exact ne_of_lt (pam_add_lt_add M₀ (by decide : 8 < 12))),
          usesVarA_substA_ne h8_1
            (by rw [hG1]; exact ne_of_lt (pam_add_lt_add M₀ (by decide : 8 < 11))),
          usesVarA_substA_ne h8_0 (by exact ne_of_lt (pam_add_lt_add M₀ (by decide : 8 < 10))),
          usesVarA_substA_ne (by exact ne_of_gt (pam_lt_of_lt_of_add haM 8))
            (by exact ne_of_lt (pam_add_lt_add M₀ (by decide : 8 < 14)))]
      exact hR2u (M₀ + 8) (le_add_right_pam M₀ 8) (pam_add_lt_add M₀ (by decide : 8 < 20))
        (ne_of_gt (pam_add_lt_add M₀ (by decide : 5 < 8))) (ne_of_gt (pam_add_lt_add M₀
          (by decide : 7 < 8)))
    · have h6_3 : M₀ + 6 ≠ (3 : PAM M) :=
        ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 6)) (pam_nat_le_add 6 M₀))
      have h6_2 : M₀ + 6 ≠ (2 : PAM M) :=
        ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 6)) (pam_nat_le_add 6 M₀))
      have h6_1 : M₀ + 6 ≠ (1 : PAM M) :=
        ne_of_gt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 6)) (pam_nat_le_add 6 M₀))
      have h6_0 : M₀ + 6 ≠ (0 : PAM M) :=
        ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 6)) (pam_nat_le_add 6 M₀))
      rw [usesVarA_substA_ne h6_3
        (by rw [hG3]; exact ne_of_lt (pam_add_lt_add M₀ (by decide : 6 < 13))),
          usesVarA_substA_ne h6_2
            (by rw [hG2]; exact ne_of_lt (pam_add_lt_add M₀ (by decide : 6 < 12))),
          usesVarA_substA_ne h6_1
            (by rw [hG1]; exact ne_of_lt (pam_add_lt_add M₀ (by decide : 6 < 11))),
          usesVarA_substA_ne h6_0 (by exact ne_of_lt (pam_add_lt_add M₀ (by decide : 6 < 10))),
          usesVarA_substA_ne (by exact ne_of_gt (pam_lt_of_lt_of_add haM 6))
            (by exact ne_of_lt (pam_add_lt_add M₀ (by decide : 6 < 14)))]
      exact hR2u (M₀ + 6) (le_add_right_pam M₀ 6) (pam_add_lt_add M₀ (by decide : 6 < 20))
        (ne_of_gt (pam_add_lt_add M₀ (by decide : 5 < 6))) (ne_of_lt (pam_add_lt_add M₀
          (by decide : 6 < 7)))
    · exact hRa_hb (M₀ + 5) (pam_add_lt_add M₀ (by decide : 5 < 20))
    · exact hRa_hb (M₀ + 7) (pam_add_lt_add M₀ (by decide : 7 < 20))
    · exact hRa_hb A (pam_add_lt_add M₀ (by decide : 14 < 20))
  let S0 := repShapeA a (M₀ + 8) (M₀ + 5) (M₀ + 6) (M₀ + 7) R2
  have e_a : substA a A S0 = repShapeA A (M₀ + 8) (M₀ + 5) (M₀ + 6) (M₀ + 7) (substA a A R2) := by
    dsimp only [S0]
    rw [repShapeA_subst _ _ _ _ _ _ _ _ (ne_of_gt (pam_lt_of_lt_of_add haM 8))
      (ne_of_gt (pam_lt_of_lt_of_add haM 5)) (ne_of_gt (pam_lt_of_lt_of_add haM 6))
      (ne_of_gt (pam_lt_of_lt_of_add haM 7)), ite_eq_left rfl]
  have e_0 : substA 0 G (substA a A S0) =
      repShapeA A (M₀ + 8) (M₀ + 5) (M₀ + 6) (M₀ + 7) (substA 0 G (substA a A R2)) := by
    rw [e_a, repShapeA_subst _ _ _ _ _ _ _ _
      (by exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 8)) (pam_nat_le_add 8 M₀)))
      (by exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 5)) (pam_nat_le_add 5 M₀)))
      (by exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 6)) (pam_nat_le_add 6 M₀)))
      (by exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 7)) (pam_nat_le_add 7 M₀))),
      ite_eq_right (by exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 14))
        (pam_nat_le_add 14 M₀)))]
  have e_1 : substA 1 (G + 1) (substA 0 G (substA a A S0)) =
      repShapeA A (M₀ + 8) (M₀ + 5) (M₀ + 6) (M₀ + 7) (substA 1 (G +
        1) (substA 0 G (substA a A R2))) := by
    rw [e_0, repShapeA_subst _ _ _ _ _ _ _ _
      (by exact ne_of_gt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 8)) (pam_nat_le_add 8 M₀)))
      (by exact ne_of_gt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 5)) (pam_nat_le_add 5 M₀)))
      (by exact ne_of_gt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 6)) (pam_nat_le_add 6 M₀)))
      (by exact ne_of_gt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 7)) (pam_nat_le_add 7 M₀))),
      ite_eq_right (by exact ne_of_gt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 14))
        (pam_nat_le_add 14 M₀)))]
  have e_2 : substA 2 (G + 2) (substA 1 (G + 1) (substA 0 G (substA a A S0))) =
      repShapeA A (M₀ + 8) (M₀ + 5) (M₀ + 6) (M₀ + 7)
        (substA 2 (G + 2) (substA 1 (G + 1) (substA 0 G (substA a A R2)))) := by
    rw [e_1, repShapeA_subst _ _ _ _ _ _ _ _
      (by exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 8)) (pam_nat_le_add 8 M₀)))
      (by exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 5)) (pam_nat_le_add 5 M₀)))
      (by exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 6)) (pam_nat_le_add 6 M₀)))
      (by exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 7)) (pam_nat_le_add 7 M₀))),
      ite_eq_right (by exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 14))
        (pam_nat_le_add 14 M₀)))]
  have e_3 : substA 3 (G + 3) (substA 2 (G + 2) (substA 1 (G + 1) (substA 0 G (substA a A S0)))) =
      repShapeA A (M₀ + 8) (M₀ + 5) (M₀ + 6) (M₀ + 7)
        (substA 3 (G + 3) (substA 2 (G + 2) (substA 1 (G + 1) (substA 0 G (substA a A R2))))) := by
    rw [e_2, repShapeA_subst _ _ _ _ _ _ _ _
      (by exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 8)) (pam_nat_le_add 8 M₀)))
      (by exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 5)) (pam_nat_le_add 5 M₀)))
      (by exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 6)) (pam_nat_le_add 6 M₀)))
      (by exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 7)) (pam_nat_le_add 7 M₀))),
      ite_eq_right (by exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 14))
        (pam_nat_le_add 14 M₀)))]
  rw [← e_3] at hcore
  have hS0A : usesVarA A S0 = 0 :=
    hS0u A (le_add_right_pam M₀ 14) (pam_add_lt_add M₀ (by decide : 14 < 20))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 5 < 14)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 6 < 14)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 7 < 14)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 8 < 14)))
  have hS0G0 : usesVarA G S0 = 0 :=
    hS0u G (le_add_right_pam M₀ 10) (pam_add_lt_add M₀ (by decide : 10 < 20))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 5 < 10)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 6 < 10)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 7 < 10)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 8 < 10)))
  have hS0G1 : usesVarA (G + 1) S0 = 0 := by
    rw [hG1]
    exact hS0u (M₀ + 11) (le_add_right_pam M₀ 11) (pam_add_lt_add M₀ (by decide : 11 < 20))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 5 < 11)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 6 < 11)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 7 < 11)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 8 < 11)))
  have hS0G2 : usesVarA (G + 2) S0 = 0 := by
    rw [hG2]
    exact hS0u (M₀ + 12) (le_add_right_pam M₀ 12) (pam_add_lt_add M₀ (by decide : 12 < 20))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 5 < 12)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 6 < 12)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 7 < 12)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 8 < 12)))
  have hS0G3 : usesVarA (G + 3) S0 = 0 := by
    rw [hG3]
    exact hS0u (M₀ + 13) (le_add_right_pam M₀ 13) (pam_add_lt_add M₀ (by decide : 13 < 20))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 5 < 13)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 6 < 13)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 7 < 13)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 8 < 13)))
  have hSaG0 : usesVarA G (substA a A S0) = 0 := by
    rw [usesVarA_substA_ne (by exact ne_of_gt (pam_lt_of_lt_of_add haM 10))
      (by exact ne_of_lt (pam_add_lt_add M₀ (by decide : 10 < 14)))]
    exact hS0G0
  have hSaG1 : usesVarA (G + 1) (substA a A S0) = 0 := by
    rw [usesVarA_substA_ne (by rw [hG1]; exact ne_of_gt (pam_lt_of_lt_of_add haM 11))
      (by rw [hG1]; exact ne_of_lt (pam_add_lt_add M₀ (by decide : 11 < 14)))]
    exact hS0G1
  have hSaG2 : usesVarA (G + 2) (substA a A S0) = 0 := by
    rw [usesVarA_substA_ne (by rw [hG2]; exact ne_of_gt (pam_lt_of_lt_of_add haM 12))
      (by rw [hG2]; exact ne_of_lt (pam_add_lt_add M₀ (by decide : 12 < 14)))]
    exact hS0G2
  have hSaG3 : usesVarA (G + 3) (substA a A S0) = 0 := by
    rw [usesVarA_substA_ne (by rw [hG3]; exact ne_of_gt (pam_lt_of_lt_of_add haM 13))
      (by rw [hG3]; exact ne_of_lt (pam_add_lt_add M₀ (by decide : 13 < 14)))]
    exact hS0G3
  have hS1G1 : usesVarA (G + 1) (substA 0 G (substA a A S0)) = 0 := by
    rw [usesVarA_substA_ne
      (by rw [hG1]; exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 11))
      (pam_nat_le_add 11 M₀)))
      (ne_of_gt (pam_lt_add_one G))]
    exact hSaG1
  have hS1G2 : usesVarA (G + 2) (substA 0 G (substA a A S0)) = 0 := by
    rw [usesVarA_substA_ne
      (by rw [hG2]; exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 12))
      (pam_nat_le_add 12 M₀)))
      (ne_of_gt (pam_lt_add_two G))]
    exact hSaG2
  have hS1G3 : usesVarA (G + 3) (substA 0 G (substA a A S0)) = 0 := by
    rw [usesVarA_substA_ne
      (by rw [hG3]; exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 13))
      (pam_nat_le_add 13 M₀)))
      (ne_of_gt (pam_lt_add_three G))]
    exact hSaG3
  have hS2G2 : usesVarA (G + 2) (substA 1 (G + 1) (substA 0 G (substA a A S0))) = 0 := by
    rw [usesVarA_substA_ne
      (by rw [hG2]; exact ne_of_gt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 12))
      (pam_nat_le_add 12 M₀)))
      (ne_of_gt (pam_add_one_lt_add_two G))]
    exact hS1G2
  have hS2G3 : usesVarA (G + 3) (substA 1 (G + 1) (substA 0 G (substA a A S0))) = 0 := by
    rw [usesVarA_substA_ne
      (by rw [hG3]; exact ne_of_gt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 13))
      (pam_nat_le_add 13 M₀)))
      (ne_of_gt (pam_add_one_lt_add_three G))]
    exact hS1G3
  have hS3G3 : usesVarA (G + 3) (substA 2 (G + 2) (substA 1 (G + 1) (substA 0 G (substA a A S0)))) =
    0 := by
    rw [usesVarA_substA_ne
      (by rw [hG3]; exact ne_of_gt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 13))
      (pam_nat_le_add 13 M₀)))
      (ne_of_gt (pam_add_two_lt_add_three G))]
    exact hS2G3
  have hbS : ∀ v, v < M₀ + 20 → v ≠ M₀ + 5 → v ≠ M₀ + 6 → v ≠ M₀ + 7 → v ≠ M₀ + 8 →
      hasBoundA v (substA 3 (G + 3) (substA 2 (G + 2) (substA 1 (G +
        1) (substA 0 G (substA a A S0))))) = 0 ∧
      hasBoundA v (substA 2 (G + 2) (substA 1 (G + 1) (substA 0 G (substA a A S0)))) = 0 ∧
      hasBoundA v (substA 1 (G + 1) (substA 0 G (substA a A S0))) = 0 ∧
      hasBoundA v (substA 0 G (substA a A S0)) = 0 ∧
      hasBoundA v (substA a A S0) = 0 := by
    intro v hv h3 h4 h5 h6
    have hb0 := hS0hb v hv h3 h4 h5 h6 S0 Iff.rfl
    simp only [hasBoundA_substA]
    exact ⟨hb0, hb0, hb0, hb0, hb0⟩
  have b3 := ndProvA_inst 0 (x := G + 3) (y := 3)
    (hbS (G + 3) (by rw [hG3]; exact pam_add_lt_add M₀ (by decide : 13 < 20))
      (by rw [hG3]; exact ne_of_gt (pam_add_lt_add M₀ (by decide : 5 < 13)))
      (by rw [hG3]; exact ne_of_gt (pam_add_lt_add M₀ (by decide : 6 < 13)))
      (by rw [hG3]; exact ne_of_gt (pam_add_lt_add M₀ (by decide : 7 < 13)))
      (by rw [hG3]; exact ne_of_gt (pam_add_lt_add M₀ (by decide : 8 < 13)))).1
    (hbS 3 (lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 20)) (pam_nat_le_add 20 M₀))
      (ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 5)) (pam_nat_le_add 5 M₀)))
      (ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 6)) (pam_nat_le_add 6 M₀)))
      (ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 7)) (pam_nat_le_add 7 M₀)))
      (ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 3 < 8)) (pam_nat_le_add 8 M₀)))).1 hcore
  rw [substA_cancel hS3G3, substA_self] at b3
  have b2 := ndProvA_inst 0 (x := G + 2) (y := 2)
    (hbS (G + 2) (by rw [hG2]; exact pam_add_lt_add M₀ (by decide : 12 < 20))
      (by rw [hG2]; exact ne_of_gt (pam_add_lt_add M₀ (by decide : 5 < 12)))
      (by rw [hG2]; exact ne_of_gt (pam_add_lt_add M₀ (by decide : 6 < 12)))
      (by rw [hG2]; exact ne_of_gt (pam_add_lt_add M₀ (by decide : 7 < 12)))
      (by rw [hG2]; exact ne_of_gt (pam_add_lt_add M₀ (by decide : 8 < 12)))).2.1
    (hbS 2 (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 20)) (pam_nat_le_add 20 M₀))
      (ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 5)) (pam_nat_le_add 5 M₀)))
      (ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 6)) (pam_nat_le_add 6 M₀)))
      (ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 7)) (pam_nat_le_add 7 M₀)))
      (ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 2 < 8)) (pam_nat_le_add 8 M₀)))).2.1 b3
  rw [substA_cancel hS2G2, substA_self] at b2
  have b1 := ndProvA_inst 0 (x := G + 1) (y := 1)
    (hbS (G + 1) (by rw [hG1]; exact pam_add_lt_add M₀ (by decide : 11 < 20))
      (by rw [hG1]; exact ne_of_gt (pam_add_lt_add M₀ (by decide : 5 < 11)))
      (by rw [hG1]; exact ne_of_gt (pam_add_lt_add M₀ (by decide : 6 < 11)))
      (by rw [hG1]; exact ne_of_gt (pam_add_lt_add M₀ (by decide : 7 < 11)))
      (by rw [hG1]; exact ne_of_gt (pam_add_lt_add M₀ (by decide : 8 < 11)))).2.2.1
    (hbS 1 (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 20)) (pam_nat_le_add 20 M₀))
      (ne_of_lt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 5)) (pam_nat_le_add 5 M₀)))
      (ne_of_lt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 6)) (pam_nat_le_add 6 M₀)))
      (ne_of_lt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 7)) (pam_nat_le_add 7 M₀)))
      (ne_of_lt (lt_of_lt_of_le (pam_one_lt (by decide : 1 < 8)) (pam_nat_le_add 8 M₀)))).2.2.1 b2
  rw [substA_cancel hS1G1, substA_self] at b1
  have b0 := ndProvA_inst 0 (x := G) (y := 0)
    (hbS G (pam_add_lt_add M₀ (by decide : 10 < 20))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 5 < 10)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 6 < 10)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 7 < 10)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 8 < 10)))).2.2.2.1
    (hbS 0 (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 20)) (pam_nat_le_add 20 M₀))
      (ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 5)) (pam_nat_le_add 5 M₀)))
      (ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 6)) (pam_nat_le_add 6 M₀)))
      (ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 7)) (pam_nat_le_add 7 M₀)))
      (ne_of_lt (lt_of_lt_of_le (pam_nat_lt (by decide : 0 < 8)) (pam_nat_le_add 8 M₀)))).2.2.2.1 b1
  rw [substA_cancel hSaG0, substA_self] at b0
  have ba := ndProvA_inst 0 (x := A) (y := a)
    (hbS A (pam_add_lt_add M₀ (by decide : 14 < 20))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 5 < 14)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 6 < 14)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 7 < 14)))
      (ne_of_gt (pam_add_lt_add M₀ (by decide : 8 < 14)))).2.2.2.2
    (hbS a (pam_lt_of_lt_of_add haM 20)
      (ne_of_lt (pam_lt_of_lt_of_add haM 5))
      (ne_of_lt (pam_lt_of_lt_of_add haM 6))
      (ne_of_lt (pam_lt_of_lt_of_add haM 7))
      (ne_of_lt (pam_lt_of_lt_of_add haM 8))).2.2.2.2 b0
  rw [substA_cancel hS0A, substA_self] at ba
  exact ndProvA_impE (ndProvA_iffE2 hW1) (ndProvA_impE (ndProvA_iffE2 hW2) ba)

theorem ndProvA_rename_foAxRep (rArg φ : PAM M) :
    NDProvA (ZFAxA (M := M)) 0 (renameA rArg (foAxRepA φ)) := by
  let x₀ := rEval rArg 0
  let x₁ := rEval rArg 1
  let x₂ := rEval rArg 2
  let x₃ := rEval rArg 3
  let ψ := renameA rArg φ
  have h01 : x₀ ≠ x₁ := rEval_ne_one rArg (j := 0) (by decide)
  have h02 : x₀ ≠ x₂ := rEval_nat_ne rArg (j := 0) (k := 2) (by decide)
  have h03 : x₀ ≠ x₃ := rEval_nat_ne rArg (j := 0) (k := 3) (by decide)
  have h12 : x₁ ≠ x₂ := rEval_one_ne rArg (k := 2) (by decide)
  have h13 : x₁ ≠ x₃ := rEval_one_ne rArg (k := 3) (by decide)
  have h23 : x₂ ≠ x₃ := rEval_nat_ne rArg (j := 2) (k := 3) (by decide)
  have hrw : renameA rArg (foAxRepA φ) = repShapeA x₀ x₁ x₃ x₁ x₂ (fAllA x₁ ψ) := by
    simp [foAxRepA, foAxRepRhsA, repShapeA, fIffA]; rfl
  rw [hrw]
  let B := max (max x₁ x₂) (max x₃ (freshVarA ψ)) + 1
  let ψ1 := freshAlphaA B ψ
  have hB : freshVarA ψ ≤ B :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt (lt_succ_self_pam _))
  have hx1B : x₁ < B :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_succ_self_pam _)
  have hx2B : x₂ < B :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_succ_self_pam _)
  have hx3B : x₃ < B :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _)
  let z := freshAlphaNextA B ψ
  let R' := fAllA z (substA x₁ z ψ1)
  have hzB : B ≤ z := le_freshAlphaNextA B ψ
  have hiff_ψ : NDProvA (ZFAxA (M := M)) 0 (fIffA (fAllA x₁ ψ) R') := by
    have hc :=
      ndProvA_allCongr_nil (Ax := ZFAxA (M := M)) x₁ (ndProvA_freshAlpha_iff paDef_zfAxA 0 B ψ hB)
    have ha := ndProvA_alphaRename (Ax := ZFAxA (M := M)) 0 x₁ z ψ1
      (hasBoundA_freshAlphaA_lt hx1B)
      (hasBoundA_freshAlphaA_ge le_rfl)
      (usesVarA_freshAlphaA_ge hB le_rfl)
    exact ndProvA_iffTrans hc ha
  have huR' : usesVarA x₁ R' = 0 := by
    rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, bOrA_zero_iff]
    refine ⟨?_, ?_⟩
    · simp only [R', hasFreeA_all, bAndA_zero_iff]
      exact Or.inr (hasFreeA_substA_self (ne_of_lt (lt_of_lt_of_le hx1B hzB))
        (hasBoundA_freshAlphaA_ge le_rfl))
    · simp only [R', hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff, hasBoundA_substA]
      exact ⟨ne_of_lt (lt_of_lt_of_le hx1B hzB), hasBoundA_freshAlphaA_lt hx1B⟩
  have hbxR' : hasBoundA x₃ R' = 0 := by
    simp only [R', hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff, hasBoundA_substA]
    exact ⟨ne_of_lt (lt_of_lt_of_le hx3B hzB), hasBoundA_freshAlphaA_lt hx3B⟩
  have hbzR' : hasBoundA x₂ R' = 0 := by
    simp only [R', hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff, hasBoundA_substA]
    exact ⟨ne_of_lt (lt_of_lt_of_le hx2B hzB), hasBoundA_freshAlphaA_lt hx2B⟩
  have hrep := repStmtA x₀ x₁ x₃ x₁ x₂ R' h01 h03 h02 h13 h12 h13.symm h23.symm h12
    huR' huR' hbxR' hbzR'
  exact ndProvA_impE (ndProvA_iffE2 (repShapeA_congr x₀ x₁ x₃ x₁ x₂ hiff_ψ)) hrep

/-! ## 5. Main Theorem: Non-Circular `ndProvA_rename_zfAx` -/

/-- Any injective variable renaming preserves `ZFAxA`-derivability inside `PAM M`. -/
theorem ndProvA_rename_zfAx (rArg ψ : PAM M) (h : ZFAxA ψ) :
    NDProvA (ZFAxA (M := M)) 0 (renameA rArg ψ) := by
  rcases h with rfl | ⟨φ, rfl⟩ | rfl | rfl | rfl
  · exact ndProvA_rename_foAxExt rArg
  · exact ndProvA_rename_foAxRep rArg φ
  · exact ndProvA_rename_foAxPow rArg
  · exact ndProvA_rename_foAxUni rArg
  · exact ndProvA_rename_foAxInf rArg

end Helpers

end ConjectureMachines.Semantics.PA.Zf173
