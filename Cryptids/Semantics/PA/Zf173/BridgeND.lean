/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.InternalPredSubst
public import Cryptids.Semantics.PA.Zf173.HullP.FOFormulaP

/-!
# `BridgeND` (`C1`): Lifting `ND` & `NDP` Proofs to `NDProvA` with `(P)` Instantiation

Provides:
1. `foFormulaToA`, `foFormulaPToA`, `ctxToA`, `ctxInstPredPToA`.
2. `nd_to_ndProvA`: embeds any pure `ND Ax Γ₀ φ₀` derivation into `NDProvA AxA`.
3. `ndp_to_ndProvA_instPred`: embeds any bounded `NDP Ax Γ φ` derivation with `.pred` atoms into
   `NDProvA AxA` under predicate instantiation `instPredA pIdx d₀ h₀ tmpl`.
-/


@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic
open ConjectureMachines.Semantics.Zf173
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173.HullP

section Bridge
variable {M : Type} [PAStructure M] [PAModel M]

/-! ## 1. Formula & List Embeddings into `PAM M` -/

private theorem natCast_ne_pam {a b : ℕ} (h : a ≠ b) : (a : PAM M) ≠ (b : PAM M) :=
  fun heq => h (natCast_inj_pam.mp heq)

private theorem natCast_ne_zero_pam {a : ℕ} (h : a ≠ 0) : (a : PAM M) ≠ 0 :=
  fun hz => h (natCast_inj_pam.mp (hz.trans Nat.cast_zero.symm))

private theorem natCast_lt_pam {a b : ℕ} (h : a < b) : (a : PAM M) < (b : PAM M) :=
  natCast_lt_iff.mpr h

private theorem natCast_le_pam {a b : ℕ} (h : a ≤ b) : (a : PAM M) ≤ (b : PAM M) :=
  natCast_le_iff.mpr h

private theorem max_natCast_le_pam {a b : ℕ} {w : PAM M} (h : ((max a b : ℕ) : PAM M) ≤ w) :
    (a : PAM M) ≤ w ∧ (b : PAM M) ≤ w :=
  ⟨le_trans (natCast_le_pam (le_max_left _ _)) h,
   le_trans (natCast_le_pam (le_max_right _ _)) h⟩

private theorem bOr_ite_one_zero (b1 b2 : Bool) :
    bOrA (if b1 then (1 : PAM M) else 0) (if b2 then 1 else 0) = if (b1 || b2) then 1 else 0 := by
  cases b1 <;> cases b2
  · exact (bOrA_zero_iff (0 : PAM M) 0).mpr ⟨rfl, rfl⟩
  · exact (bOrA_eq_one_iff (0 : PAM M) 1).mpr (Or.inr one_ne_zero_pam)
  · exact (bOrA_eq_one_iff (1 : PAM M) 0).mpr (Or.inl one_ne_zero_pam)
  · exact (bOrA_eq_one_iff (1 : PAM M) 1).mpr (Or.inl one_ne_zero_pam)

private theorem bAnd_bNot_ite (b1 b2 : Bool) :
    bAndA (bNotA (if b1 then (1 : PAM M) else 0)) (if b2 then 1 else 0) =
      if (!b1 && b2) then 1 else 0 := by
  cases b1 <;> cases b2
  · exact (bAndA_zero_iff _ _).mpr (Or.inr rfl)
  · refine (bAndA_eq_one_iff _ _).mpr ⟨?_, one_ne_zero_pam⟩
    rw [ite_eq_right Bool.false_ne_true]
    exact fun h => (bNotA_zero_iff (0 : PAM M)).mp h rfl
  · exact (bAndA_zero_iff _ _).mpr (Or.inr rfl)
  · refine (bAndA_zero_iff _ _).mpr (Or.inl ?_)
    rw [ite_eq_left rfl, bNotA_zero_iff]
    exact one_ne_zero_pam

private theorem bEq_natEq (v a : ℕ) :
    bEqA (v : PAM M) (a : PAM M) = if natEq v a then 1 else 0 := by
  unfold natEq
  by_cases h : v = a
  · subst h; simp [(bEqA_eq_one_iff (v : PAM M) (v : PAM M)).mpr rfl]
  · simp [h, (bEqA_zero_iff _ _).mpr (natCast_ne_pam h)]

noncomputable def listNatToA : List ℕ → PAM M
  | [] => 0
  | v :: vs => fConsA (v : PAM M) (listNatToA vs)

@[simp] theorem listNatToA_nil : (listNatToA [] : PAM M) = 0 := rfl
@[simp] theorem listNatToA_cons (v : ℕ) (vs : List ℕ) :
    (listNatToA (v :: vs) : PAM M) = fConsA (v : PAM M) (listNatToA vs) := rfl

theorem fListLenA_listNatToA :
    ∀ xs : List ℕ, fListLenA (listNatToA xs : PAM M) = (xs.length : PAM M)
  | [] => fListLenA_zero
  | v :: vs => by
    have ih := fListLenA_listNatToA vs
    simp only [listNatToA_cons, fListLenA_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]

theorem fListGetA_listNatToA :
    ∀ (xs : List ℕ) (idx : ℕ) (hidx : idx < xs.length),
      fListGetA (listNatToA xs : PAM M) (idx : PAM M) = ((xs[idx]'hidx : ℕ) : PAM M)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | v :: vs, 0, _ => fListGetA_cons_zero _ _
  | v :: vs, idx + 1, hidx => by
    have hlt : idx < vs.length := Nat.lt_of_succ_lt_succ hidx
    have ih := fListGetA_listNatToA vs idx hlt
    have hne : ((idx + 1 : ℕ) : PAM M) ≠ 0 := natCast_ne_zero_pam (Nat.succ_ne_zero idx)
    have hp1 : ((idx + 1 : ℕ) : PAM M) - 1 = (idx : PAM M) := by
      simp only [Nat.cast_add, Nat.cast_one]; exact add_sub_cancel_right_pam _ _
    simp only [listNatToA_cons, List.getElem_cons_succ]
    rw [fListGetA_cons, ite_eq_right hne, hp1]
    exact ih

theorem fListSetA_listNatToA (y : ℕ) :
    ∀ (xs : List ℕ) (idx : ℕ),
      fListSetA (listNatToA xs : PAM M) (idx : PAM M) (y : PAM M) = listNatToA (xs.set idx y)
  | [], _ => fListSetA_zero _ _
  | v :: vs, 0 => by
    simp only [listNatToA_cons, Nat.cast_zero, List.set_cons_zero]
    rw [fListSetA_cons, ite_eq_left rfl]
  | v :: vs, idx + 1 => by
    have hne : ((idx + 1 : ℕ) : PAM M) ≠ 0 := natCast_ne_zero_pam (Nat.succ_ne_zero idx)
    have hp1 : ((idx + 1 : ℕ) : PAM M) - 1 = (idx : PAM M) := by
      simp only [Nat.cast_add, Nat.cast_one]; exact add_sub_cancel_right_pam _ _
    simp only [listNatToA_cons, List.set_cons_succ]
    rw [fListSetA_cons, ite_eq_right hne, hp1, fListSetA_listNatToA y vs idx]

theorem fListHasA_listNatToA (v : ℕ) :
    ∀ xs : List ℕ,
      fListHasA (v : PAM M) (listNatToA xs : PAM M) =
        if FOFormulaP.listUsesVar v xs then 1 else 0
  | [] => fListHasA_zero _
  | a :: xs => by
    have ih := fListHasA_listNatToA v xs
    simp only [listNatToA_cons, fListHasA_cons, FOFormulaP.listUsesVar_cons, ih,
      bEq_natEq, bOr_ite_one_zero]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem fListSubstA_listNatToA (x y : ℕ) :
    ∀ xs : List ℕ,
      fListSubstA (x : PAM M) (y : PAM M) (listNatToA xs : PAM M) =
        listNatToA (FOFormulaP.listSubst x y xs)
  | [] => fListSubstA_zero _ _
  | a :: xs => by
    have ih := fListSubstA_listNatToA x y xs
    simp only [listNatToA_cons, fListSubstA_cons, FOFormulaP.listSubst_cons, ih]
    by_cases hax : a = x
    · subst hax; simp
    · simp [hax, natCast_ne_pam hax]

noncomputable def foFormulaToA : FOFormula → PAM M
  | .bot => fBotA M
  | .eq x y => fEqA (x : PAM M) (y : PAM M)
  | .mem x y => fMemA (x : PAM M) (y : PAM M)
  | .imp φ ψ => fImpA (foFormulaToA φ) (foFormulaToA ψ)
  | .all x φ => fAllA (x : PAM M) (foFormulaToA φ)

noncomputable def foFormulaPToA : FOFormulaP → PAM M
  | .bot => fBotA M
  | .eq x y => fEqA (x : PAM M) (y : PAM M)
  | .mem x y => fMemA (x : PAM M) (y : PAM M)
  | .pred p xs _ => fPredA (p : PAM M) (listNatToA xs)
  | .imp φ ψ => fImpA (foFormulaPToA φ) (foFormulaPToA ψ)
  | .all x φ => fAllA (x : PAM M) (foFormulaPToA φ)

@[simp] theorem foFormulaPToA_toFormulaP :
    ∀ φ : FOFormula, foFormulaPToA (toFormulaP φ) = (foFormulaToA φ : PAM M)
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .imp φ ψ => by simp [toFormulaP, foFormulaPToA, foFormulaToA,
      foFormulaPToA_toFormulaP φ, foFormulaPToA_toFormulaP ψ]
  | .all _ φ => by simp [toFormulaP, foFormulaPToA, foFormulaToA, foFormulaPToA_toFormulaP φ]

theorem usesVarA_foFormulaPToA (v : ℕ) :
    ∀ φ : FOFormulaP,
      usesVarA (v : PAM M) (foFormulaPToA φ) = if φ.usesVar v then 1 else 0
  | .bot => by simp [foFormulaPToA, FOFormulaP.usesVar]
  | .eq a b => by
    simp only [foFormulaPToA, FOFormulaP.usesVar, usesVarA_eq, bEq_natEq, bOr_ite_one_zero]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  | .mem a b => by
    simp only [foFormulaPToA, FOFormulaP.usesVar, usesVarA_mem, bEq_natEq, bOr_ite_one_zero]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  | .pred p xs _ => by
    simp only [foFormulaPToA, FOFormulaP.usesVar, usesVarA_pred, fListHasA_listNatToA]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  | .imp φ ψ => by
    simp only [foFormulaPToA, FOFormulaP.usesVar, usesVarA_imp,
      usesVarA_foFormulaPToA v φ, usesVarA_foFormulaPToA v ψ, bOr_ite_one_zero]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  | .all x φ => by
    simp only [foFormulaPToA, FOFormulaP.usesVar, usesVarA_all, bEq_natEq,
      usesVarA_foFormulaPToA v φ, bOr_ite_one_zero]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem hasFreeA_foFormulaPToA (v : ℕ) :
    ∀ φ : FOFormulaP,
      hasFreeA (v : PAM M) (foFormulaPToA φ) = if φ.hasFree v then 1 else 0
  | .bot => by simp [foFormulaPToA, FOFormulaP.hasFree]
  | .eq a b => by
    simp only [foFormulaPToA, FOFormulaP.hasFree, hasFreeA_eq, bEq_natEq, bOr_ite_one_zero]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  | .mem a b => by
    simp only [foFormulaPToA, FOFormulaP.hasFree, hasFreeA_mem, bEq_natEq, bOr_ite_one_zero]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  | .pred p xs _ => by
    simp only [foFormulaPToA, FOFormulaP.hasFree, hasFreeA_pred, fListHasA_listNatToA]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  | .imp φ ψ => by
    simp only [foFormulaPToA, FOFormulaP.hasFree, hasFreeA_imp,
      hasFreeA_foFormulaPToA v φ, hasFreeA_foFormulaPToA v ψ, bOr_ite_one_zero]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  | .all x φ => by
    simp only [foFormulaPToA, FOFormulaP.hasFree, hasFreeA_all,
      hasFreeA_foFormulaPToA v φ, bEq_natEq, bAnd_bNot_ite]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem hasBoundA_foFormulaPToA (v : ℕ) :
    ∀ φ : FOFormulaP,
      hasBoundA (v : PAM M) (foFormulaPToA φ) = if φ.hasBound v then 1 else 0
  | .bot => by simp [foFormulaPToA, FOFormulaP.hasBound]
  | .eq _ _ => by simp [foFormulaPToA, FOFormulaP.hasBound]
  | .mem _ _ => by simp [foFormulaPToA, FOFormulaP.hasBound]
  | .pred _ _ _ => by simp [foFormulaPToA, FOFormulaP.hasBound]
  | .imp φ ψ => by
    simp only [foFormulaPToA, FOFormulaP.hasBound, hasBoundA_imp,
      hasBoundA_foFormulaPToA v φ, hasBoundA_foFormulaPToA v ψ, bOr_ite_one_zero]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  | .all x φ => by
    simp only [foFormulaPToA, FOFormulaP.hasBound, hasBoundA_all, bEq_natEq,
      hasBoundA_foFormulaPToA v φ, bOr_ite_one_zero]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem substA_foFormulaPToA (x y : ℕ) :
    ∀ φ : FOFormulaP,
      substA (x : PAM M) (y : PAM M) (foFormulaPToA φ) = foFormulaPToA (φ.subst x y)
  | .bot => by
    simp only [foFormulaPToA, FOFormulaP.subst]
    exact substA_of_fTag_zero (by simp [fBotA])
  | .eq a b => by
    simp only [foFormulaPToA, FOFormulaP.subst, substA_eq]
    by_cases ha : a = x <;> by_cases hb : b = x
    · subst ha hb; simp
    · subst ha; simp [hb, natCast_ne_pam hb]
    · subst hb; simp [ha, natCast_ne_pam ha]
    · simp [ha, hb, natCast_ne_pam ha, natCast_ne_pam hb]
  | .mem a b => by
    simp only [foFormulaPToA, FOFormulaP.subst, substA_mem]
    by_cases ha : a = x <;> by_cases hb : b = x
    · subst ha hb; simp
    · subst ha; simp [hb, natCast_ne_pam hb]
    · subst hb; simp [ha, natCast_ne_pam ha]
    · simp [ha, hb, natCast_ne_pam ha, natCast_ne_pam hb]
  | .pred p xs _ => by
    simp only [foFormulaPToA, FOFormulaP.subst, substA_pred, fListSubstA_listNatToA]
  | .imp φ ψ => by
    simp only [foFormulaPToA, FOFormulaP.subst, substA_imp,
      substA_foFormulaPToA x y φ, substA_foFormulaPToA x y ψ]
  | .all w φ => by
    simp only [foFormulaPToA, FOFormulaP.subst, substA_all]
    by_cases hwx : w = x
    · subst hwx; simp [foFormulaPToA]
    · simp [hwx, natCast_ne_pam hwx, foFormulaPToA, substA_foFormulaPToA x y φ]

theorem predLenBadA_foFormulaPToA (pIdx : PAM M) :
    ∀ φ : FOFormulaP, φ.predLenOK = true → predLenBadA pIdx (foFormulaPToA φ) = 0
  | .bot, _ => predLenBadA_bot pIdx
  | .eq _ _, _ => predLenBadA_eq _ _ _
  | .mem _ _, _ => predLenBadA_mem _ _ _
  | .pred p xs hok, _ => by
    rcases xs with _ | ⟨a, _ | ⟨b, tl⟩⟩
    · simp at hok
    · simp at hok
    · simp only [foFormulaPToA, predLenBadA_pred]
      by_cases hp : (p : PAM M) = pIdx
      · simp [hp, listNatToA, fConsA_ne_zero, fListTailA_cons]
      · simp [hp]
  | .imp φ ψ, h => by
    simp only [FOFormulaP.predLenOK, Bool.and_eq_true] at h
    simp [foFormulaPToA, predLenBadA_imp,
      predLenBadA_foFormulaPToA pIdx φ h.1, predLenBadA_foFormulaPToA pIdx ψ h.2]
  | .all x φ, h => by
    simp [foFormulaPToA, predLenBadA_all, predLenBadA_foFormulaPToA pIdx φ h]

theorem usesVarA_ge_foFormulaPToA :
    ∀ (φ : FOFormulaP) (w : PAM M), (φ.freshVar : PAM M) ≤ w → usesVarA w (foFormulaPToA φ) = 0
  | .bot, w, _ => by simp [foFormulaPToA]
  | .eq a b, w, hw => by
    simp only [FOFormulaP.freshVar] at hw
    obtain ⟨ha', hb'⟩ := max_natCast_le_pam hw
    have ha : w ≠ (a : PAM M) :=
      ne_of_gt (lt_of_lt_of_le (natCast_lt_pam (by omega : a < a + 1)) ha')
    have hb : w ≠ (b : PAM M) :=
      ne_of_gt (lt_of_lt_of_le (natCast_lt_pam (by omega : b < b + 1)) hb')
    rw [foFormulaPToA, usesVarA_eq]
    exact (bOrA_zero_iff _ _).mpr ⟨(bEqA_zero_iff _ _).mpr ha, (bEqA_zero_iff _ _).mpr hb⟩
  | .mem a b, w, hw => by
    simp only [FOFormulaP.freshVar] at hw
    obtain ⟨ha', hb'⟩ := max_natCast_le_pam hw
    have ha : w ≠ (a : PAM M) :=
      ne_of_gt (lt_of_lt_of_le (natCast_lt_pam (by omega : a < a + 1)) ha')
    have hb : w ≠ (b : PAM M) :=
      ne_of_gt (lt_of_lt_of_le (natCast_lt_pam (by omega : b < b + 1)) hb')
    rw [foFormulaPToA, usesVarA_mem]
    exact (bOrA_zero_iff _ _).mpr ⟨(bEqA_zero_iff _ _).mpr ha, (bEqA_zero_iff _ _).mpr hb⟩
  | .pred p xs _, w, hw => by
    simp only [foFormulaPToA, usesVarA_pred]
    suffices h : ∀ ys : List ℕ, ((FOFormulaP.listFreshVar ys : ℕ) : PAM M) ≤ w →
        fListHasA w (listNatToA ys : PAM M) = 0 from h xs hw
    intro ys hys
    induction ys with
    | nil => simp [listNatToA, fListHasA_zero]
    | cons a ys ih =>
      simp only [FOFormulaP.listFreshVar] at hys
      obtain ⟨ha', hys'⟩ := max_natCast_le_pam hys
      have ha : w ≠ (a : PAM M) :=
        ne_of_gt (lt_of_lt_of_le (natCast_lt_pam (by omega : a < a + 1)) ha')
      rw [listNatToA_cons, fListHasA_cons]
      exact (bOrA_zero_iff _ _).mpr ⟨(bEqA_zero_iff _ _).mpr ha, ih hys'⟩
  | .imp φ ψ, w, hw => by
    simp only [FOFormulaP.freshVar] at hw
    obtain ⟨h1, h2⟩ := max_natCast_le_pam hw
    rw [foFormulaPToA, usesVarA_imp]
    exact (bOrA_zero_iff _ _).mpr ⟨usesVarA_ge_foFormulaPToA φ w h1,
      usesVarA_ge_foFormulaPToA ψ w h2⟩
  | .all x φ, w, hw => by
    simp only [FOFormulaP.freshVar] at hw
    obtain ⟨hx', hφ'⟩ := max_natCast_le_pam hw
    have hx : w ≠ (x : PAM M) :=
      ne_of_gt (lt_of_lt_of_le (natCast_lt_pam (by omega : x < x + 1)) hx')
    rw [foFormulaPToA, usesVarA_all]
    exact (bOrA_zero_iff _ _).mpr ⟨(bEqA_zero_iff _ _).mpr hx, usesVarA_ge_foFormulaPToA φ w hφ'⟩

theorem instPredA_foFormulaToA (pIdx d₀ h₀ tmpl : PAM M) :
    ∀ φ : FOFormula, instPredA pIdx d₀ h₀ tmpl (foFormulaToA φ) = foFormulaToA φ
  | .bot => instPredA_of_fTag_zero (by simp [foFormulaToA, fBotA])
  | .eq a b => by simp [foFormulaToA, instPredA_eq]
  | .mem a b => by simp [foFormulaToA, instPredA_mem]
  | .imp φ ψ => by
    simp [foFormulaToA, instPredA_imp,
      instPredA_foFormulaToA pIdx d₀ h₀ tmpl φ, instPredA_foFormulaToA pIdx d₀ h₀ tmpl ψ]
  | .all x φ => by
    simp [foFormulaToA, instPredA_all, instPredA_foFormulaToA pIdx d₀ h₀ tmpl φ]

/-! ## 2. Context Maps & Pure `nd_to_ndProvA` -/

noncomputable def ctxToA : List FOFormula → PAM M
  | [] => 0
  | φ :: Γ => fConsA (foFormulaToA φ) (ctxToA Γ)

noncomputable def ctxInstPredPToA (pIdx d₀ h₀ tmpl : PAM M) : List FOFormulaP → PAM M
  | [] => 0
  | φ :: Γ =>
    fConsA (instPredA pIdx d₀ h₀ tmpl (foFormulaPToA φ)) (ctxInstPredPToA pIdx d₀ h₀ tmpl Γ)

@[simp] theorem ctxInstPredPToA_map_toFormulaP (pIdx d₀ h₀ tmpl : PAM M) :
    ∀ Γ₀ : List FOFormula,
      ctxInstPredPToA pIdx d₀ h₀ tmpl (Γ₀.map toFormulaP) = ctxToA Γ₀
  | [] => rfl
  | φ :: Γ₀ => by
    simp [ctxInstPredPToA, ctxToA, foFormulaPToA_toFormulaP,
      instPredA_foFormulaToA, ctxInstPredPToA_map_toFormulaP pIdx d₀ h₀ tmpl Γ₀]

private theorem ctxMemA_ctxToA {Γ₀ : List FOFormula} {φ₀ : FOFormula} (h : φ₀ ∈ Γ₀) :
    ctxMemA (foFormulaToA φ₀ : PAM M) (ctxToA Γ₀) := by
  induction Γ₀ with
  | nil => nomatch h
  | cons a Γ₀ ih =>
    cases h with
    | head => exact ctxMemA_head _ _
    | tail _ ht => exact ctxMemA_tail (ih ht)

private theorem ctxSubsetA_ctxToA {Γ₁ Γ₂ : List FOFormula}
    (hsub : ∀ ψ, ψ ∈ Γ₁ → ψ ∈ Γ₂) :
    CtxSubsetA (ctxToA Γ₁ : PAM M) (ctxToA Γ₂) := by
  induction Γ₁ with
  | nil => exact ctxSubsetA_nil _
  | cons a Γ₁ ih =>
    intro χ hc
    rw [ctxToA, ctxMemA_cons_iff] at hc
    rcases hc with rfl | htl
    · exact ctxMemA_ctxToA (hsub a (List.Mem.head _))
    · exact ih (fun ψ h => hsub ψ (List.Mem.tail _ h)) _ htl

private theorem ctxMemA_ctxInstPredPToA (pIdx d₀ h₀ tmpl : PAM M)
    {Γ : List FOFormulaP} {φ : FOFormulaP} (h : φ ∈ Γ) :
    ctxMemA (instPredA pIdx d₀ h₀ tmpl (foFormulaPToA φ)) (ctxInstPredPToA pIdx d₀ h₀ tmpl Γ) := by
  induction Γ with
  | nil => nomatch h
  | cons a Γ ih =>
    cases h with
    | head => exact ctxMemA_head _ _
    | tail _ ht => exact ctxMemA_tail (ih ht)

private theorem ctxFreshA_ctxToA {x : ℕ} {Γ₀ : List FOFormula}
    (hfr : ∀ ψ ∈ Γ₀, ψ.usesVar x = false) :
    CtxFreshA (x : PAM M) (ctxToA Γ₀) := by
  induction Γ₀ with
  | nil => exact ctxFreshA_zero _
  | cons a Γ₀ ih =>
    have ha : hasFreeA (x : PAM M) (foFormulaToA a) = 0 := by
      rw [← foFormulaPToA_toFormulaP, hasFreeA_foFormulaPToA, toFormulaP_hasFree,
        FOFormula.hasFree_eq_false_of_usesVar (hfr a (List.Mem.head _))]
      rfl
    exact (ctxFreshA_cons_iff _ _ _).mpr ⟨ha, ih fun χ hc => hfr χ (List.Mem.tail _ hc)⟩

/-- Embed any constructive `ND Ax Γ₀ φ₀` derivation into `NDProvA AxA`. -/
theorem nd_to_ndProvA {Ax : FOFormula → Prop} {AxA : PAM M → Prop}
    (hAx : ∀ ψ : FOFormula, Ax ψ → AxA (foFormulaToA ψ))
    {Γ₀ : List FOFormula} {φ₀ : FOFormula} (d : ND Ax Γ₀ φ₀) :
    NDProvA AxA (ctxToA Γ₀) (foFormulaToA φ₀) := by
  induction d with
  | ax h => exact ndProvA_ax _ (hAx _ h)
  | hyp hm => exact ndProvA_hyp (ctxMemA_ctxToA hm)
  | weaken hsub _ ih => exact ndProvA_weaken (ctxSubsetA_ctxToA hsub) ih
  | impI _ ih => exact ndProvA_impI ih
  | impE _ _ ih1 ih2 => exact ndProvA_impE ih1 ih2
  | efq => exact ndProvA_efq AxA _ _
  | dne => exact ndProvA_dne AxA _ _
  | allI hfr _ ih => exact ndProvA_allI (ctxFreshA_ctxToA hfr) ih
  | @allE _ x y φ hbx hby _ ih =>
    have hbxA : hasBoundA (x : PAM M) (foFormulaToA φ) = 0 := by
      rw [← foFormulaPToA_toFormulaP, hasBoundA_foFormulaPToA, toFormulaP_hasBound, hbx]; rfl
    have hbyA : hasBoundA (y : PAM M) (foFormulaToA φ) = 0 := by
      rw [← foFormulaPToA_toFormulaP, hasBoundA_foFormulaPToA, toFormulaP_hasBound, hby]; rfl
    have hsub : foFormulaToA (FOFormula.subst x y φ) =
        substA (x : PAM M) (y : PAM M) (foFormulaToA φ) := by
      rw [← foFormulaPToA_toFormulaP, ← toFormulaP_subst, ← substA_foFormulaPToA,
        foFormulaPToA_toFormulaP]
    rw [hsub]
    exact ndProvA_allE hbxA hbyA ih
  | allDist => exact ndProvA_allDist AxA _ _ _ _
  | eqRefl x => exact ndProvA_eqRefl AxA _ (x : PAM M)
  | eqTrans x y z => exact ndProvA_eqTrans AxA _ (x : PAM M) (y : PAM M) (z : PAM M)
  | eqMemL x y z => exact ndProvA_eqMemL AxA _ (x : PAM M) (y : PAM M) (z : PAM M)
  | eqMemR x y z => exact ndProvA_eqMemR AxA _ (x : PAM M) (y : PAM M) (z : PAM M)

theorem zfax_to_zfaxA : ∀ ψ : FOFormula, ZFAx ψ → ZFAxA (M := M) (foFormulaToA ψ)
  | _, .ext => by
    refine Or.inl ?_
    simp only [foAxExt, foFormulaToA, FOFormula.and, FOFormula.not,
      foAxExtA, fAndA, fNegA, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  | _, .rep φ => by
    refine Or.inr (Or.inl ⟨foFormulaToA φ, ?_⟩)
    simp only [foAxRep, foAxRepRhs, foFormulaToA, FOFormula.ex, FOFormula.and, FOFormula.not,
      foAxRepA, foAxRepRhsA, fExA, fAndA, fNegA,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  | _, .pow => by
    refine Or.inr (Or.inr (Or.inl ?_))
    simp only [foAxPow, foFormulaToA, FOFormula.ex, FOFormula.not,
      foAxPowA, fExA, fNegA, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  | _, .uni => by
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    simp only [foAxUni, foFormulaToA, FOFormula.ex, FOFormula.and, FOFormula.not,
      foAxUniA, fExA, fAndA, fNegA, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  | _, .inf => by
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    simp only [foAxInf, foAxInfSingleton, foFormulaToA, FOFormula.ex, FOFormula.and, FOFormula.not,
      fExA, fAndA, fNegA, foAxInfA, foAxInfSingletonA, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]

theorem nd_to_ndProvA_zfAx {Γ₀ : List FOFormula} {φ₀ : FOFormula} (d : ND ZFAx Γ₀ φ₀) :
    NDProvA (ZFAxA (M := M)) (ctxToA Γ₀) (foFormulaToA φ₀) :=
  nd_to_ndProvA zfax_to_zfaxA d

/-! ## 3. Predicate-Instantiated `ndp_to_ndProvA_instPred` `(P)` -/

private theorem ctxFreshA_ctxInstPredPToA
    {pIdx d₀ h₀ tmpl : PAM M} {B x : ℕ} {Γ : List FOFormulaP}
    (hxB : x < B) (hΓB : FOFormulaP.ctxFreshVar Γ ≤ B)
    (hΓP : FOFormulaP.ctxPredLenOK Γ = true)
    (hfr : FOFormulaP.freshCtx x Γ = true)
    (hdh : d₀ ≠ h₀) (hbd : hasBoundA d₀ tmpl = 0) (hbh : hasBoundA h₀ tmpl = 0)
    (hTmpl : ∀ w : PAM M, w < (B : PAM M) → w ≠ d₀ → w ≠ h₀ → usesVarA w tmpl = 0) :
    CtxFreshA (x : PAM M) (ctxInstPredPToA pIdx d₀ h₀ tmpl Γ) := by
  induction Γ with
  | nil => exact ctxFreshA_zero _
  | cons ψ Γ ih =>
    simp only [FOFormulaP.ctxFreshVar, max_le_iff] at hΓB
    simp only [FOFormulaP.ctxPredLenOK, Bool.and_eq_true] at hΓP
    simp only [FOFormulaP.freshCtx, Bool.and_eq_true, Bool.not_eq_true'] at hfr
    have hψ : hasFreeA (x : PAM M) (instPredA pIdx d₀ h₀ tmpl (foFormulaPToA ψ)) = 0 := by
      refine hasFreeA_instPredA_eq_zero hdh (natCast_lt_pam hxB) hbd hbh hTmpl
        (predLenBadA_foFormulaPToA pIdx ψ hΓP.1) ?_ ?_
      · intro w hw
        exact usesVarA_ge_foFormulaPToA ψ w (le_trans (natCast_le_pam hΓB.1) hw)
      · rw [hasFreeA_foFormulaPToA, hfr.1]; rfl
    exact (ctxFreshA_cons_iff _ _ _).mpr ⟨hψ, ih hΓB.2 hΓP.2 hfr.2⟩

private theorem hasBoundA_tmpl_of_lt {d₀ h₀ tmpl : PAM M} {B x : ℕ}
    (hxB : x < B) (hbd : hasBoundA d₀ tmpl = 0) (hbh : hasBoundA h₀ tmpl = 0)
    (hTmpl : ∀ w : PAM M, w < (B : PAM M) → w ≠ d₀ → w ≠ h₀ → usesVarA w tmpl = 0) :
    hasBoundA (x : PAM M) tmpl = 0 := by
  by_cases hxd : (x : PAM M) = d₀
  · rw [hxd]; exact hbd
  · by_cases hxh : (x : PAM M) = h₀
    · rw [hxh]; exact hbh
    · exact hasBoundA_eq_zero_of_usesVarA (hTmpl (x : PAM M) (natCast_lt_pam hxB) hxd hxh)

private theorem list_getElem_lt_listFreshVar :
    ∀ (xs : List ℕ) (i : ℕ) (hi : i < xs.length), xs[i]'hi < FOFormulaP.listFreshVar xs
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: _, 0, _ => lt_of_lt_of_le (Nat.lt_succ_self a) (le_max_left _ _)
  | _ :: tl, i + 1, hi =>
    lt_of_lt_of_le (list_getElem_lt_listFreshVar tl i (Nat.lt_of_succ_lt_succ hi))
      (le_max_right _ _)

/-- Lift a bounded `NDP` derivation with predicate atoms into `NDProvA` via `(P)`. -/
theorem ndp_to_ndProvA_instPred
    {Ax : FOFormulaP → Prop} {AxA : PAM M → Prop}
    (hAxDef : PADef1 AxA)
    {pIdx d₀ h₀ tmpl : PAM M}
    (hAx : ∀ ψ : FOFormulaP, Ax ψ → AxA (instPredA pIdx d₀ h₀ tmpl (foFormulaPToA ψ)))
    {Γ : List FOFormulaP} {φ : FOFormulaP} (d : NDP Ax Γ φ)
    (B : ℕ) (hB : d.varBound ≤ B) (hP : d.predLenOK = true := NDP.predLenOK_always d)
    (hdh : d₀ ≠ h₀) (hbd : hasBoundA d₀ tmpl = 0) (hbh : hasBoundA h₀ tmpl = 0)
    (hTmpl : ∀ w : PAM M, w < (B : PAM M) → w ≠ d₀ → w ≠ h₀ → usesVarA w tmpl = 0) :
    NDProvA AxA (ctxInstPredPToA pIdx d₀ h₀ tmpl Γ)
      (instPredA pIdx d₀ h₀ tmpl (foFormulaPToA φ)) := by
  induction d with
  | ax h => exact ndProvA_ax _ (hAx _ h)
  | hyp hm => exact ndProvA_hyp (ctxMemA_ctxInstPredPToA pIdx d₀ h₀ tmpl hm)
  | weaken ψ _ ih =>
    simp only [NDP.varBound, max_le_iff] at hB
    simp only [NDP.predLenOK, Bool.and_eq_true] at hP
    exact ndProvA_weaken (ctxSubsetA_cons_tail _ _) (ih hB.2 hP.2)
  | impI _ ih =>
    simp only [NDP.varBound] at hB
    simp only [NDP.predLenOK] at hP
    simpa only [foFormulaPToA, instPredA_imp] using ndProvA_impI (ih hB hP)
  | impE _ _ ih₁ ih₂ =>
    simp only [NDP.varBound, max_le_iff] at hB
    simp only [NDP.predLenOK, Bool.and_eq_true] at hP
    have h1 := ih₁ hB.1 hP.1
    simp only [foFormulaPToA, instPredA_imp] at h1
    exact ndProvA_impE h1 (ih₂ hB.2 hP.2)
  | efq φ _ ih =>
    simp only [NDP.varBound, max_le_iff] at hB
    simp only [NDP.predLenOK, Bool.and_eq_true] at hP
    have hbot : instPredA pIdx d₀ h₀ tmpl (fBotA M) = fBotA M :=
      instPredA_of_fTag_zero (by simp [fBotA])
    have hd' := ih hB.2 hP.2
    rw [foFormulaPToA, hbot] at hd'
    exact ndProvA_impE (ndProvA_efq AxA _ _) hd'
  | dne _ ih =>
    simp only [NDP.varBound] at hB
    simp only [NDP.predLenOK] at hP
    have hbot : instPredA pIdx d₀ h₀ tmpl (fBotA M) = fBotA M :=
      instPredA_of_fTag_zero (by simp [fBotA])
    have hd' := ih hB hP
    simp only [foFormulaPToA, instPredA_imp, hbot] at hd'
    exact ndProvA_impE (ndProvA_dne AxA _ _) hd'
  | @allI x _ _ hfr d₁ ih =>
    have hbnd := d₁.freshVar_le_varBound
    have hlen := d₁.predLenOK_spec hP
    simp only [NDP.varBound, max_le_iff] at hB
    have hfrA := ctxFreshA_ctxInstPredPToA (pIdx := pIdx) (d₀ := d₀) (h₀ := h₀) (tmpl := tmpl)
      (x := x) (B := B) hB.1 (le_trans hbnd.2 hB.2) hlen.2 hfr hdh hbd hbh hTmpl
    simpa only [foFormulaPToA, instPredA_all] using ndProvA_allI hfrA (ih hB.2 hP)
  | @allE x y _ ψ hbx hby d₁ ih =>
    have hbnd := d₁.freshVar_le_varBound
    have hlen := d₁.predLenOK_spec hP
    simp only [FOFormulaP.predLenOK] at hlen
    simp only [FOFormulaP.freshVar, max_le_iff] at hbnd
    simp only [NDP.varBound, max_le_iff] at hB
    have hd₁' := ih hB.2.2 hP
    simp only [foFormulaPToA, instPredA_all] at hd₁'
    have hxt := hasBoundA_tmpl_of_lt hB.1 hbd hbh hTmpl
    have hyt := hasBoundA_tmpl_of_lt hB.2.1 hbd hbh hTmpl
    have hbxA : hasBoundA (x : PAM M) (instPredA pIdx d₀ h₀ tmpl (foFormulaPToA ψ)) = 0 := by
      rw [hasBoundA_instPredA hxt, hasBoundA_foFormulaPToA, hbx]; rfl
    have hbyA : hasBoundA (y : PAM M) (instPredA pIdx d₀ h₀ tmpl (foFormulaPToA ψ)) = 0 := by
      rw [hasBoundA_instPredA hyt, hasBoundA_foFormulaPToA, hby]; rfl
    have hres := ndProvA_allE hbxA hbyA hd₁'
    have hsub := substA_instPredA (u := (x : PAM M)) (v := (y : PAM M))
      (pIdx := pIdx) (d := d₀) (h := h₀) (tmpl := tmpl) (B := (B : PAM M))
      (φ := foFormulaPToA ψ) hdh
      (natCast_lt_pam hB.1) (natCast_lt_pam hB.2.1)
      hbd hbh hTmpl (predLenBadA_foFormulaPToA pIdx ψ hlen.1)
      (fun w hw => usesVarA_ge_foFormulaPToA ψ w (le_trans (natCast_le_pam
        (le_trans hbnd.1.2 hB.2.2)) hw))
    rw [hsub, substA_foFormulaPToA] at hres
    exact hres
  | @allDist x _ φ₁ φ₂ _ ih =>
    simp only [NDP.varBound, max_le_iff] at hB
    simp only [NDP.predLenOK] at hP
    have hd' := ih hB.2 hP
    simp only [foFormulaPToA, instPredA_all, instPredA_imp] at hd' ⊢
    exact ndProvA_impE (ndProvA_allDist AxA _ _ _ _) hd'
  | eqRefl x =>
    simpa only [foFormulaPToA, instPredA_eq] using ndProvA_eqRefl AxA _ (x : PAM M)
  | eqTrans x y z =>
    simpa only [foFormulaPToA, instPredA_imp, instPredA_eq] using
      ndProvA_eqTrans AxA _ (x : PAM M) (y : PAM M) (z : PAM M)
  | eqMemL x y z =>
    simpa only [foFormulaPToA, instPredA_imp, instPredA_eq, instPredA_mem] using
      ndProvA_eqMemL AxA _ (x : PAM M) (y : PAM M) (z : PAM M)
  | eqMemR x y z =>
    simpa only [foFormulaPToA, instPredA_imp, instPredA_eq, instPredA_mem] using
      ndProvA_eqMemR AxA _ (x : PAM M) (y : PAM M) (z : PAM M)
  | @eqPred Γ' p xs idx y hidx hok =>
    simp only [NDP.varBound, max_le_iff] at hB
    simp only [NDP.predLenOK, Bool.and_eq_true, decide_eq_true_eq] at hP
    have hidxA : (idx : PAM M) < fListLenA (listNatToA xs : PAM M) := by
      rw [fListLenA_listNatToA]; exact natCast_lt_pam hidx
    have hgetA : fListGetA (listNatToA xs : PAM M) (idx : PAM M) =
        ((xs[idx]'hidx : ℕ) : PAM M) := fListGetA_listNatToA xs idx hidx
    have hxB_nat : xs[idx]'hidx < B :=
      lt_of_lt_of_le (list_getElem_lt_listFreshVar xs idx hidx) hB.2.1
    have h0len : 0 < xs.length := by omega
    have h1len : 1 < xs.length := by omega
    have h0B_nat : xs[0]'h0len < B :=
      lt_of_lt_of_le (list_getElem_lt_listFreshVar xs 0 h0len) hB.2.1
    have h1B_nat : xs[1]'h1len < B :=
      lt_of_lt_of_le (list_getElem_lt_listFreshVar xs 1 h1len) hB.2.1
    have hbx := hasBoundA_tmpl_of_lt hxB_nat hbd hbh hTmpl
    have hby := hasBoundA_tmpl_of_lt hB.1 hbd hbh hTmpl
    have hb0 : hasBoundA (fListGetA (listNatToA xs : PAM M) 0) tmpl = 0 := by
      rw [show (0 : PAM M) = ((0 : ℕ) : PAM M) from Nat.cast_zero.symm,
        fListGetA_listNatToA xs 0 h0len]
      exact hasBoundA_tmpl_of_lt h0B_nat hbd hbh hTmpl
    have hb1 : hasBoundA (fListGetA (listNatToA xs : PAM M) 1) tmpl = 0 := by
      rw [show (1 : PAM M) = ((1 : ℕ) : PAM M) from Nat.cast_one.symm,
        fListGetA_listNatToA xs 1 h1len]
      exact hasBoundA_tmpl_of_lt h1B_nat hbd hbh hTmpl
    have hle := ndProvA_instPred_eqPred hAxDef (ctxInstPredPToA pIdx d₀ h₀ tmpl Γ')
      (pIdx := pIdx) (d := d₀) (h := h₀) (tmpl := tmpl)
      (p := (p : PAM M)) (xs := (listNatToA xs : PAM M)) (idx := (idx : PAM M))
      (x := ((xs[idx]'hidx : ℕ) : PAM M)) (y := (y : PAM M))
      hdh hidxA hgetA hbd hbh hbx hby hb0 hb1
    simpa only [foFormulaPToA, instPredA_imp, instPredA_eq, fListSetA_listNatToA] using hle
  | @ofPure Γ₀ φ₀ hpure d₀ =>
    have hd := nd_to_ndProvA (fun ψ hψ => by
      have hp := hAx (toFormulaP ψ) (hpure ψ hψ)
      simpa only [foFormulaPToA_toFormulaP, instPredA_foFormulaToA] using hp) d₀
    simpa only [ctxInstPredPToA_map_toFormulaP, foFormulaPToA_toFormulaP,
      instPredA_foFormulaToA] using hd

theorem zfaxP_instPred_sound (pIdx d₀ h₀ tmpl : PAM M) :
    ∀ ψ : FOFormulaP, ZFAxP ψ →
      ZFAxA (M := M) (instPredA pIdx d₀ h₀ tmpl (foFormulaPToA ψ))
  | _, .ext => by
    rw [foFormulaPToA_toFormulaP, instPredA_foFormulaToA]
    exact zfax_to_zfaxA _ .ext
  | _, .rep φ => by
    have hrep : foFormulaPToA (foAxRepP φ) = foAxRepA (foFormulaPToA φ : PAM M) := by
      simp only [foAxRepP, foAxRepRhsP, foAxRepA, foAxRepRhsA, foFormulaPToA,
        FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
        fAndA, fNegA, fExA, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    have hbot : instPredA pIdx d₀ h₀ tmpl (fBotA M) = fBotA M :=
      instPredA_of_fTag_zero (by simp [fBotA])
    have hinst : instPredA pIdx d₀ h₀ tmpl (foAxRepA (foFormulaPToA φ : PAM M)) =
        foAxRepA (instPredA pIdx d₀ h₀ tmpl (foFormulaPToA φ)) := by
      simp only [foAxRepA, foAxRepRhsA, fExA, fAndA, fNegA,
        instPredA_imp, instPredA_all, instPredA_mem, instPredA_eq, hbot]
    rw [hrep, hinst]
    exact Or.inr (Or.inl ⟨_, rfl⟩)
  | _, .pow => by
    rw [foFormulaPToA_toFormulaP, instPredA_foFormulaToA]
    exact zfax_to_zfaxA _ .pow
  | _, .uni => by
    rw [foFormulaPToA_toFormulaP, instPredA_foFormulaToA]
    exact zfax_to_zfaxA _ .uni
  | _, .inf => by
    rw [foFormulaPToA_toFormulaP, instPredA_foFormulaToA]
    exact zfax_to_zfaxA _ .inf

theorem ndp_to_ndProvA_zfAx_instPred
    {pIdx d₀ h₀ tmpl : PAM M}
    {Γ : List FOFormulaP} {φ : FOFormulaP} (d : NDP ZFAxP Γ φ)
    (B : ℕ) (hB : d.varBound ≤ B) (hP : d.predLenOK = true := NDP.predLenOK_always d)
    (hdh : d₀ ≠ h₀) (hbd : hasBoundA d₀ tmpl = 0) (hbh : hasBoundA h₀ tmpl = 0)
    (hTmpl : ∀ w : PAM M, w < (B : PAM M) → w ≠ d₀ → w ≠ h₀ → usesVarA w tmpl = 0) :
    NDProvA (ZFAxA (M := M)) (ctxInstPredPToA pIdx d₀ h₀ tmpl Γ)
      (instPredA pIdx d₀ h₀ tmpl (foFormulaPToA φ)) :=
  ndp_to_ndProvA_instPred paDef_zfAxA (zfaxP_instPred_sound pIdx d₀ h₀ tmpl)
    d B hB hP hdh hbd hbh hTmpl

end Bridge
end ConjectureMachines.Semantics.PA.Zf173
