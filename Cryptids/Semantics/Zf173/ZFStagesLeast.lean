/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFStagesSucc

/-!
# Least stages (Scott's trick) (`Cryptids.Semantics.Zf173.ZFStagesLeast`)

For a formula `θ(s)`: if some stage satisfies `θ`, there is a least one (`ls_exists`); least
stages are unique (`ls_unique`); hence Replacement collects `{least θ(p,·)-stage : p ∈ X}`
(`ls_coll`).
-/


@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace ZFStages

theorem usesVar_subst_self' {x y : Nat} {φ : FOFormula} (hxy : x ≠ y)
    (h : φ.hasBound x = false) : (φ.subst x y).usesVar x = false :=
  FOFormula.usesVar_subst_self hxy φ h

theorem subst_noop' {x y : Nat} {φ : FOFormula} (h : φ.usesVar x = false) : φ.subst x y = φ :=
  FOFormula.subst_noop φ h

/-- `a` is a least stage satisfying `θ(s)` (binder `t` for the minimality clause). -/
abbrev lsAt (K : Nat) (θ : FOFormula) (s t a : Nat) : FOFormula :=
  .and (fStg K a) (.and (θ.subst s a)
    (.all t (.imp (fStg K t) (.imp (.mem t a) (.not (θ.subst s t))))))

/-- Discharger: arithmetic, hypotheses, and `usesVar`/`hasBound` through substitutions. -/
scoped syntax "fo_disch" : tactic
scoped macro_rules
  | `(tactic| fo_disch) => `(tactic| first
      | omega
      | assumption
      | (apply usesVar_subst_ne' <;> fo_disch)
      | (apply usesVar_subst_self' <;> fo_disch)
      | (rw [FOFormula.hasBound_subst]; fo_disch))

/-- Extended side-condition solver: also uses all local hypotheses (tried first). -/
scoped macro_rules
  | `(tactic| fo_simp) => `(tactic| ((simp (disch := fo_disch) only [
      lsAt, FOFormula.subst_self, subst_noop', usesVar_subst_self', ↓reduceIte,
      FOFormula.subst, FOFormula.usesVar, FOFormula.hasBound, freshIn, natEq_false_of_ne,
      natEq_self, ite_eq_left, ite_eq_right, Bool.or_false, Bool.false_or, Bool.not_false,
        Bool.not_true,
      Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_true, Bool.true_or,
      Bool.or_self, subst_fSub, subst_fRegOn, subst_fIsHier, subst_fWF, subst_fStg,
      usesVar_fSub, usesVar_fRegOn, usesVar_fIsHier, usesVar_fWF, usesVar_fStg,
      hasBound_fSub, hasBound_fRegOn, hasBound_fIsHier, hasBound_fWF, hasBound_fStg,
      FOFormula.hasBound_subst, usesVar_subst_ne', subst_subst_same, subst_subst_fresh, *])
      <;> try rfl))

theorem ls_exists_core (kB : BasicSetsKit) (K M s t s₀ : Nat) (θ : FOFormula)
    (hs : K + 5 ≤ s) (ht : K + 5 ≤ t) (hs₀ : K + 5 ≤ s₀) (hM : K + 5 ≤ M) (hsM : s < M)
    (htM : t < M) (hs₀M : s₀ < M) (hst : s ≠ t)
    (hθM : θ.freshVar ≤ M) (hθs : θ.hasBound s = false) (hθs₀ : θ.hasBound s₀ = false)
    (hθt : θ.usesVar t = false) :
    ND ZFAx [] (.imp (fStg K s₀) (.imp (θ.subst s s₀) (.ex s (lsAt K θ s t s)))) := by
  have u0 : θ.usesVar M = false := FOFormula.usesVar_of_ge_freshVar θ (by omega)
  have u1 : θ.usesVar (M + 1) = false := FOFormula.usesVar_of_ge_freshVar θ (by omega)
  have u2 : θ.usesVar (M + 2) = false := FOFormula.usesVar_of_ge_freshVar θ (by omega)
  have u3 : θ.usesVar (M + 3) = false := FOFormula.usesVar_of_ge_freshVar θ (by omega)
  have u4 : θ.usesVar (M + 4) = false := FOFormula.usesVar_of_ge_freshVar θ (by omega)
  have b2 : θ.hasBound (M + 2) = false := FOFormula.hasBound_eq_false_of_usesVar u2
  have b3 : θ.hasBound (M + 3) = false := FOFormula.hasBound_eq_false_of_usesVar u3
  have b4 : θ.hasBound (M + 4) = false := FOFormula.hasBound_eq_false_of_usesVar u4
  have bt : θ.hasBound t = false := FOFormula.hasBound_eq_false_of_usesVar hθt
  refine .impI (.impI ?_)
  refine stg_elim K s₀ M (by nhyp) ?_
  refine exE_self (kB.sep _ M (M + 1) s θ (by omega) (by omega) (by omega) u1 hθs) ?_
  refine ND.cut (φ := .mem s₀ (M + 1)) (sep_intro (M + 1) M s s₀ θ (θ.subst s s₀) (by nhyp)
    (ND.andER (by nhyp)) (by nhyp) hθs hθs₀ rfl) ?_
  refine ND.cut (φ := fSub (K + 2) (M + 1) M) (sep_sub (K + 2) (M + 1) M s (M + 2) θ (by nhyp)) ?_
  refine exE_at (M + 3) (.and (.mem (M + 3) (M + 1))
      (.all (K + 3) (.imp (.mem (K + 3) (M + 1)) (.not (.mem (K + 3) (M + 3))))))
    (hier_reg (K + 1) M (M + 1) s₀ (ND.andEL (by nhyp)) (by nhyp) (by nhyp)) ?_
  refine ND.cut (φ := .and (.mem (M + 3) M) (θ.subst s (M + 3))) (sep_in (M + 1) M s (M + 3) θ
    (θ.subst s (M + 3)) (by nhyp) (ND.andEL (by nhyp)) hθs b3 rfl) ?_
  refine exI_at (M + 3) (lsAt K θ s t (M + 3)) ?_
  refine ND.andI (stg_intro K M (M + 3) (ND.andEL (by nhyp)) (ND.andEL (by nhyp)))
    (ND.andI (ND.andER (by nhyp)) ?_)
  refine allI_at (M + 4) (.imp (fStg K (M + 4)) (.imp (.mem (M + 4) (M + 3))
    (.not (θ.subst s (M + 4))))) (.impI (.impI (.impI ?_)))
  refine ND.notE (.impE (allE_at (M + 4) (.imp (.mem (M + 4) (M + 1)) (.not (.mem (M + 4) (M + 3))))
    (x := K + 3) (φ := .imp (.mem (K + 3) (M + 1)) (.not (.mem (K + 3) (M + 3))))
    (ND.andER (by nhyp))) ?_) (by nhyp)
  exact sep_intro (M + 1) M s (M + 4) θ (θ.subst s (M + 4)) (by nhyp)
    (stg_dc kB K M (M + 3) (M + 4) (ND.andEL (by nhyp)) (ND.andEL (by nhyp)) (by nhyp) (by nhyp))
    (by nhyp) hθs b4 rfl

theorem ls_exists (kB : BasicSetsKit) (K s t s₀ : Nat) (θ θs₀ : FOFormula) {Γ : List FOFormula}
    (d1 : ND ZFAx Γ (fStg K s₀)) (d2 : ND ZFAx Γ θs₀)
    (hθs : θ.hasBound s = false := by fo_simp) (hθs₀ : θ.hasBound s₀ = false := by fo_simp)
    (hθt : θ.usesVar t = false := by fo_simp) (heq : θ.subst s s₀ = θs₀ := by fo_simp)
    (hs : K + 5 ≤ s := by omega) (ht : K + 5 ≤ t := by omega) (hs₀ : K + 5 ≤ s₀ := by omega)
    (hst : s ≠ t := by omega) :
    ND ZFAx Γ (.ex s (lsAt K θ s t s)) :=
  app2 (ls_exists_core kB K (K + 5 + s + t + s₀ + θ.freshVar) s t s₀ θ hs ht hs₀ (by omega)
    (by omega) (by omega) (by omega) hst (by omega) hθs hθs₀ hθt) d1 (by rw [heq]; exact d2)

theorem ls_unique_core (kB : BasicSetsKit) (K s t a b : Nat) (θ : FOFormula)
    (ha : K + 5 ≤ a) (hb : K + 5 ≤ b) (ht : K + 5 ≤ t) (hat : a ≠ t) (hbt : b ≠ t)
    (hθt : θ.usesVar t = false) (hθa : θ.hasBound a = false) (hθb : θ.hasBound b = false) :
    ND ZFAx [] (.imp (lsAt K θ s t a) (.imp (lsAt K θ s t b) (.eq a b))) := by
  have bt : θ.hasBound t = false := FOFormula.hasBound_eq_false_of_usesVar hθt
  refine .impI (.impI ?_)
  refine ND.orE (stg_tri kB K a b (ND.andEL ND.hyp1) (ND.andEL ND.hyp0)) ?_ (ND.orE ND.hyp0 ?_ ?_)
  · exact ND.efqE (ND.notE (.impE (.impE (allE_at a (.imp (fStg K a) (.imp (.mem a b)
      (.not (θ.subst s a)))) (x := t) (φ := .imp (fStg K t) (.imp (.mem t b) (.not (θ.subst s t))))
      (ND.andER (ND.andER (by nhyp)))) (ND.andEL (by nhyp))) (by nhyp))
      (ND.andEL (ND.andER (by nhyp))))
  · exact ND.hyp0
  · exact ND.efqE (ND.notE (.impE (.impE (allE_at b (.imp (fStg K b) (.imp (.mem b a)
      (.not (θ.subst s b)))) (x := t) (φ := .imp (fStg K t) (.imp (.mem t a) (.not (θ.subst s t))))
      (ND.andER (ND.andER (by nhyp)))) (ND.andEL (by nhyp))) (by nhyp))
      (ND.andEL (ND.andER (by nhyp))))

theorem ls_unique (kB : BasicSetsKit) (K s t a b : Nat) (θ : FOFormula) {Γ : List FOFormula}
    (da : ND ZFAx Γ (lsAt K θ s t a)) (db : ND ZFAx Γ (lsAt K θ s t b))
    (hθt : θ.usesVar t = false) (hθa : θ.hasBound a = false) (hθb : θ.hasBound b = false)
    (ha : K + 5 ≤ a := by omega) (hb : K + 5 ≤ b := by omega) (ht : K + 5 ≤ t := by omega)
    (hat : a ≠ t := by omega) (hbt : b ≠ t := by omega) :
    ND ZFAx Γ (.eq a b) :=
  app2 (ls_unique_core kB K s t a b θ ha hb ht hat hbt hθt hθa hθb) da db

/-- Collection of least stages: `∃ b, ∀ s, s ∈ b ↔ ∃ p ∈ X, s is a least θ(p, ·)-stage`. -/
theorem ls_coll_core (kB : BasicSetsKit) (K M X Bv p s t : Nat) (θ : FOFormula)
    (_hX : X < K ∨ K + 5 ≤ X) (hBv : K + 5 ≤ Bv) (hp : p < K ∨ K + 5 ≤ p) (hs : K + 5 ≤ s)
    (ht : K + 5 ≤ t) (hM : K + 5 ≤ M) (hXM : X < M) (hBvM : Bv < M) (hpM : p < M) (hsM : s <
      M) (htM : t < M)
    (hXBv : X ≠ Bv) (hXp : X ≠ p) (hXs : X ≠ s) (hBvp : Bv ≠ p) (hBvs : Bv ≠ s) (hps : p ≠ s)
    (hst : s ≠ t) (hpt : p ≠ t) (hBvt : Bv ≠ t)
    (hθM : θ.freshVar ≤ M) (hθs : θ.hasBound s = false) (hθp : θ.hasBound p = false)
    (hθt : θ.usesVar t = false) (hθBv : θ.usesVar Bv = false) :
    ND ZFAx [] (.ex Bv (.all s (.iff (.mem s Bv) (.ex p (.and (.mem p X) (lsAt K θ s t s)))))) := by
  have u0 : θ.usesVar M = false := FOFormula.usesVar_of_ge_freshVar θ (by omega)
  have u1 : θ.usesVar (M + 1) = false := FOFormula.usesVar_of_ge_freshVar θ (by omega)
  have u2 : θ.usesVar (M + 2) = false := FOFormula.usesVar_of_ge_freshVar θ (by omega)
  have b0 : θ.hasBound M = false := FOFormula.hasBound_eq_false_of_usesVar u0
  have b1 : θ.hasBound (M + 1) = false := FOFormula.hasBound_eq_false_of_usesVar u1
  have b2 : θ.hasBound (M + 2) = false := FOFormula.hasBound_eq_false_of_usesVar u2
  have bt : θ.hasBound t = false := FOFormula.hasBound_eq_false_of_usesVar hθt
  refine .impE (kB.rep [] X Bv p M s (lsAt K θ s t s) hXBv hXp (by omega) hXs hBvp (by omega)
    hBvs (by omega) hps (by omega) (by fo_simp) (by fo_simp) (by fo_simp) (by fo_simp)) ?_
  refine allI_self ?_
  refine ND.byCases (φ := .ex s (lsAt K θ s t s)) ?_ ?_
  · refine exE_at (M + 1) (lsAt K θ s t (M + 1)) ND.hyp0 ?_
    refine exI_at (M + 1) (.all s (.imp (lsAt K θ s t s) (.eq s (M + 1)))) ?_
    refine allI_at (M + 2) (.imp (lsAt K θ s t (M + 2)) (.eq (M + 2) (M + 1))) (.impI ?_)
    exact ls_unique kB K s t (M + 2) (M + 1) θ ND.hyp0 ND.hyp1 hθt b2 b1
  · refine ND.exI_same ?_
    refine allI_at (M + 1) (.imp (lsAt K θ s t (M + 1)) (.eq (M + 1) M)) (.impI ?_)
    exact ND.efqE (ND.notE ND.hyp1 (exI_at (M + 1) (lsAt K θ s t (M + 1)) ND.hyp0))

end ZFStages

end ConjectureMachines.Semantics.Zf173
