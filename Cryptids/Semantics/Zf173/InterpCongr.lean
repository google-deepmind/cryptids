/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.FOLCore

/-!
# Congruence of syntactic interpretations (`Cryptids.Semantics.Zf173.InterpCongr`)

For any interpretation `(E, M)` of `=`/`∈` and any relation `R` (Leibniz `=` or a congruence such
as bisimilarity) such that the atoms `E`, `M` respect `R`:
`R x y ⊢ φ.interp E M ↔ (φ.subst x y).interp E M` whenever `y` is free for `x` in `φ`.
Pure `Init` + `FOLCore`; `permitted_axioms ⊆ ["propext", "Quot.sound"]`.
-/

@[expose] public section

namespace ConjectureMachines.Zf173.Logic

namespace FOFormula

/-- `y` is free for `x` in `φ`: substituting `y` for the free occurrences of `x` captures nothing.
-/
def freeFor (x y : Nat) : FOFormula → Bool
  | .bot => true
  | .eq _ _ => true
  | .mem _ _ => true
  | .imp φ ψ => freeFor x y φ && freeFor x y ψ
  | .all z φ => if z = x then true else ((!natEq z y) || !φ.hasFree x) && freeFor x y φ

theorem subst_of_hasFree_false {x y : Nat} :
    ∀ (φ : FOFormula), φ.hasFree x = false → φ.subst x y = φ
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [hasFree, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp [subst, Ne.symm h.1, Ne.symm h.2]
  | .mem a b, h => by
    simp only [hasFree, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp [subst, Ne.symm h.1, Ne.symm h.2]
  | .imp φ ψ, h => by
    simp only [hasFree, Bool.or_eq_false_iff] at h
    simp only [subst, subst_of_hasFree_false φ h.1, subst_of_hasFree_false ψ h.2]
  | .all z φ, h => by
    simp only [subst]
    if hz : z = x then
      simp [hz]
    else
      have hφ : φ.hasFree x = false := by
        simp only [hasFree, natEq_false_of_ne (Ne.symm hz), Bool.not_false, Bool.true_and] at h
        exact h
      simp [hz, subst_of_hasFree_false φ hφ]

theorem freeFor_of_usesVar_left {x y : Nat} :
    ∀ (φ : FOFormula), φ.usesVar x = false → φ.freeFor x y = true
  | .bot, _ => rfl
  | .eq _ _, _ => rfl
  | .mem _ _, _ => rfl
  | .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [freeFor, freeFor_of_usesVar_left φ h.1, freeFor_of_usesVar_left ψ h.2]
  | .all z φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    have hzx : z ≠ x := fun hzx => by subst hzx; simp at h
    have hf : φ.hasFree x = false := hasFree_eq_false_of_usesVar h.2
    simp [freeFor, hzx, hf, freeFor_of_usesVar_left φ h.2]

theorem freeFor_of_usesVar_right {x y : Nat} :
    ∀ (φ : FOFormula), φ.usesVar y = false → φ.freeFor x y = true
  | .bot, _ => rfl
  | .eq _ _, _ => rfl
  | .mem _ _, _ => rfl
  | .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [freeFor, freeFor_of_usesVar_right φ h.1, freeFor_of_usesVar_right ψ h.2]
  | .all z φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    have hzy : natEq z y = false := by
      rw [natEq_eq_false]; intro hzy; subst hzy; simp at h
    if hzx : z = x then
      simp [freeFor, hzx]
    else
      simp [freeFor, hzx, hzy, freeFor_of_usesVar_right φ h.2]

/-- Substituting back a fresh variable is capture-free. -/
theorem freeFor_subst_back {x z : Nat} : ∀ (φ : FOFormula), φ.usesVar z = false →
    (φ.subst x z).freeFor z x = true
  | .bot, _ => rfl
  | .eq _ _, _ => by simp [subst, freeFor]
  | .mem _ _, _ => by simp [subst, freeFor]
  | .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [subst, freeFor, freeFor_subst_back φ h.1, freeFor_subst_back ψ h.2]
  | .all w φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    have hwz : w ≠ z := fun hwz => by subst hwz; simp at h
    if hwx : w = x then
      subst hwx
      have hf : φ.hasFree z = false := hasFree_eq_false_of_usesVar h.2
      simp [subst, freeFor, hwz, hf, freeFor_of_usesVar_left φ h.2]
    else
      simp [subst, freeFor, hwx, hwz, natEq_false_of_ne hwx, freeFor_subst_back φ h.2]

/-- Free variables are preserved by interpretations whose atoms have exactly their arguments free.
-/
theorem hasFree_interp (E M : Nat → Nat → FOFormula)
    (hE : ∀ v a b, (E a b).hasFree v = (natEq v a || natEq v b))
    (hM : ∀ v a b, (M a b).hasFree v = (natEq v a || natEq v b)) (v : Nat) :
    ∀ (φ : FOFormula), (φ.interp E M).hasFree v = φ.hasFree v
  | .bot => rfl
  | .eq a b => by simp only [interp, hasFree, hE]
  | .mem a b => by simp only [interp, hasFree, hM]
  | .imp φ ψ =>
    by simp only [interp, hasFree, hasFree_interp E M hE hM v φ, hasFree_interp E M hE hM v ψ]
  | .all z φ => by simp only [interp, hasFree, hasFree_interp E M hE hM v φ]

end FOFormula

open FOFormula

namespace ND

variable {Ax : FOFormula → Prop}

/-- Generic congruence of interpreted formulas under a relation `R` respected by the atoms. -/
theorem interp_congr (R E M : Nat → Nat → FOFormula)
    (hR_free : ∀ v a b, v ≠ a → v ≠ b → (R a b).hasFree v = false)
    (hR_refl : ∀ a, ND Ax [] (R a a))
    (hE : ∀ a a' b b', ND Ax [] (.imp (R a a') (.imp (R b b') (.iff (E a b) (E a' b')))))
    (hM : ∀ a a' b b', ND Ax [] (.imp (R a a') (.imp (R b b') (.iff (M a b) (M a' b')))))
    (x y : Nat) : ∀ (φ : FOFormula), φ.freeFor x y = true →
      ND Ax [R x y] (.iff (φ.interp E M) ((φ.subst x y).interp E M))
  | .bot, _ => iffRefl _
  | .eq a b, _ => by
    have ha : ND Ax [R x y] (R a (if a = x then y else a)) := by
      if h : a = x then
        simp only [h, ite_eq_left]; exact hyp0
      else
        simp only [h, ite_eq_right, not_false_eq_true]; exact weakenNil (hR_refl a)
    have hb : ND Ax [R x y] (R b (if b = x then y else b)) := by
      if h : b = x then
        simp only [h, ite_eq_left]; exact hyp0
      else
        simp only [h, ite_eq_right, not_false_eq_true]; exact weakenNil (hR_refl b)
    exact .impE (.impE (weakenNil (hE _ _ _ _)) ha) hb
  | .mem a b, _ => by
    have ha : ND Ax [R x y] (R a (if a = x then y else a)) := by
      if h : a = x then
        simp only [h, ite_eq_left]; exact hyp0
      else
        simp only [h, ite_eq_right, not_false_eq_true]; exact weakenNil (hR_refl a)
    have hb : ND Ax [R x y] (R b (if b = x then y else b)) := by
      if h : b = x then
        simp only [h, ite_eq_left]; exact hyp0
      else
        simp only [h, ite_eq_right, not_false_eq_true]; exact weakenNil (hR_refl b)
    exact .impE (.impE (weakenNil (hM _ _ _ _)) ha) hb
  | .imp φ ψ, h => by
    simp only [freeFor, Bool.and_eq_true] at h
    exact impCongr (interp_congr R E M hR_free hR_refl hE hM x y φ h.1)
      (interp_congr R E M hR_free hR_refl hE hM x y ψ h.2)
  | .all z φ, h => by
    if hz : z = x then
      have he : (FOFormula.all z φ).subst x y = .all z φ := by simp [subst, hz]
      rw [he]; exact iffRefl _
    else
      simp only [freeFor, hz, ite_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      if hzy : z = y then
        have hf : φ.hasFree x = false := by
          rcases h.1 with h1 | h1
          · simp [hzy] at h1
          · exact h1
        have he : (FOFormula.all z φ).subst x y = .all z φ := by
          simp [subst, hz, subst_of_hasFree_false φ hf]
        rw [he]; exact iffRefl _
      else
        have he : (FOFormula.all z φ).subst x y = .all z (φ.subst x y) := by simp [subst, hz]
        rw [he]
        exact allCongr (allI_free (fun χ hχ => by
            cases hχ with
            | head => exact hR_free z x y hz hzy
            | tail _ ht => cases ht)
          (interp_congr R E M hR_free hR_refl hE hM x y φ h.2))

end ND

end ConjectureMachines.Zf173.Logic
