/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFBasicSets1

/-!
# Foundation-Free Basic Set Theory in `ND ZFAx`, Part 2 (`ZFBasicSets2`)

Separation, Empty set, exact Power set, and exact Union in Foundation-free `ND ZFAx`
(unordered pairs, Zermelo Infinity, and `basicSetsKit` follow in `ZFBasicSets3`).
Constructive: `#print axioms` ⊆ `[propext, Quot.sound]`.
-/

@[expose] public section

attribute [-simp] Nat.add_eq_left Nat.left_eq_add Nat.add_eq_right Nat.right_eq_add

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-! ## 0. Context-aware existential monotonicity -/

theorem exMonoG {Ax : FOFormula → Prop} {Γ : List FOFormula} {x : Nat} {A B : FOFormula}
    (hΓ : ∀ ψ ∈ Γ, ψ.hasFree x = false)
    (himp : ND Ax Γ (.all x (.imp A B))) (hex : ND Ax Γ (.ex x A)) : ND Ax Γ (.ex x B) := by
  refine ND.notI (ND.notE (ND.weaken1 hex) (ND.allI_free (fun ψ hψ => ?_) (ND.notI ?_)))
  · cases hψ with
    | head => simp [FOFormula.hasFree, natEq_self]
    | tail _ ht => exact hΓ ψ ht
  · exact ND.notE (ND.allE_same_any ND.hyp1)
      (.impE (ND.allE_same_any (ND.weaken1 (ND.weaken1 himp))) ND.hyp0)

/-! ## 1. Separation -/

theorem sepStmt : SepStmt := by
  intro Γ a b z φ hab haz hbz hφb hφz
  obtain ⟨x, hxdef⟩ : ∃ x, x = a + b + z + φ.freshVar + 1 := ⟨_, rfl⟩
  have hφx : φ.usesVar x = false := FOFormula.usesVar_of_ge_freshVar φ (by omega)
  have hφy : φ.usesVar (x + 1) = false := FOFormula.usesVar_of_ge_freshVar φ (by omega)
  have hxa : x ≠ a := by omega
  have hxb : x ≠ b := by omega
  have hxz : x ≠ z := by omega
  have hya : x + 1 ≠ a := by omega
  have hyb : x + 1 ≠ b := by omega
  have hyz : x + 1 ≠ z := by omega
  have hφxhb : (φ.subst z x).hasBound x = false := by
    rw [FOFormula.hasBound_subst]; exact FOFormula.hasBound_eq_false_of_usesVar hφx
  have hφxhbz : (φ.subst z x).hasBound z = false := by
    rw [FOFormula.hasBound_subst]; exact hφz
  have hφx_b : (φ.subst z x).usesVar b = false := FOFormula.usesVar_subst_ne (Ne.symm hxb) φ hφb
  have hφx_y : (φ.subst z x).usesVar (x + 1) = false := FOFormula.usesVar_subst_ne (by omega) φ hφy
  have hrep := repStmt [] a b x (x + 1) z (.and (.eq x z) (φ.subst z x))
    hab (Ne.symm hxa) (Ne.symm hya) haz (Ne.symm hxb) (Ne.symm hyb) hbz
    (by omega) hxz (by omega)
    (by simp [FOFormula.usesVar, natEq, Ne.symm hxb, hbz, hφx_b])
    (by simp [FOFormula.usesVar, natEq, hyz, hφx_y])
    (by simp [FOFormula.hasBound, hφxhb])
    (by simp [FOFormula.hasBound, hφxhbz])
  -- antecedent `∀ x ∃ y ∀ z (R → z = y)` with witness `y := x`
  have hant :
    ND ZFAx [] (.all x (.ex (x + 1) (.all z (.imp (.and (.eq x z) (φ.subst z x)) (.eq z (x +
    1)))))) := by
    refine .allI (fun _ hm => nomatch hm) ?_
    have hb1 : (FOFormula.all z (.imp (.and (.eq x z) (φ.subst z x)) (.eq z (x + 1)))).hasBound (x +
      1) = false := by
      simp [FOFormula.hasBound, natEq, hyz,
        FOFormula.hasBound_subst, FOFormula.hasBound_eq_false_of_usesVar hφy]
    have hb2 : (FOFormula.all z (.imp (.and (.eq x z) (φ.subst z x)) (.eq z (x + 1)))).hasBound x =
      false := by
      simp [FOFormula.hasBound, natEq, hxz, hφxhb]
    refine ND.exI hb1 hb2 ?_
    have hs : (FOFormula.all z (.imp (.and (.eq x z) (φ.subst z x)) (.eq z (x + 1)))).subst (x +
      1) x =
        .all z (.imp (.and (.eq x z) (φ.subst z x)) (.eq z x)) := by
      simp [FOFormula.subst, FOFormula.and, FOFormula.not, Ne.symm hyz, show x ≠ x + 1 by omega,
        FOFormula.subst_noop (y := x) _ hφx_y]
    rw [hs]
    exact .allI (fun _ hm => nomatch hm) (.impI (ND.eqSymm (ND.andEL ND.hyp0)))
  have hcon := ND.impE hrep hant
  -- `∃ x (x ∈ a ∧ (x = z ∧ φ[z:=x])) ↔ (z ∈ a ∧ φ)`
  have hkey : ND ZFAx [] (.iff (.ex x (.and (.mem x a) (.and (.eq x z) (φ.subst z x))))
      (.and (.mem z a) φ)) := by
    refine ND.iffI (.impI ?_) (.impI ?_)
    · refine ND.exE_free (fun ψ hψ => ?_) ?_ ND.hyp0 ?_
      · cases hψ with
        | head => simp [FOFormula.hasFree, natEq_self]
        | tail _ ht => cases ht
      · simp [FOFormula.hasFree, natEq, hxz, hxa,
          FOFormula.hasFree_eq_false_of_usesVar hφx]
      · have heq : ND ZFAx [FOFormula.and (.mem x a) (.and (.eq x z) (φ.subst z x)),
            .ex x (.and (.mem x a) (.and (.eq x z) (φ.subst z x)))] (.eq x z) :=
          ND.andEL (ND.andER ND.hyp0)
        have hmem : ND ZFAx [FOFormula.and (.mem x a) (.and (.eq x z) (φ.subst z x)),
            .ex x (.and (.mem x a) (.and (.eq x z) (φ.subst z x)))] (.mem x a) := ND.andEL ND.hyp0
        have hφ' : ND ZFAx [FOFormula.and (.mem x a) (.and (.eq x z) (φ.subst z x)),
            .ex x (.and (.mem x a) (.and (.eq x z) (φ.subst z x)))] (φ.subst z x) :=
          ND.andER (ND.andER ND.hyp0)
        have hφ'' := ND.eqSubst (x := x) (y := z) hφxhb hφxhbz heq hφ'
        rw [FOFormula.subst_subst_cancel φ hφx] at hφ''
        exact ND.andI (ND.eqMemLE heq hmem) hφ''
    · have hb1 : (FOFormula.and (.mem x a) (.and (.eq x z) (φ.subst z x))).hasBound x = false := by
        simp [FOFormula.hasBound, hφxhb]
      have hb2 : (FOFormula.and (.mem x a) (.and (.eq x z) (φ.subst z x))).hasBound z = false := by
        simp [FOFormula.hasBound, hφxhbz]
      refine ND.exI hb1 hb2 ?_
      have hs : (FOFormula.and (.mem x a) (.and (.eq x z) (φ.subst z x))).subst x z =
          .and (.mem z a) (.and (.eq z z) φ) := by
        simp [FOFormula.subst, FOFormula.and, FOFormula.not, Ne.symm hxa,
          FOFormula.subst_subst_cancel φ hφx]
      rw [hs]
      exact ND.andI (ND.andEL ND.hyp0) (ND.andI (.eqRefl z) (ND.andER ND.hyp0))
  have hfin := ndIffMP (exCongrNil (ND.allCongr_nil (iffCongrG (ND.iffRefl _) hkey))) hcon
  exact ND.weakenNil hfin

/-! ## 2. Empty Set -/

theorem emptyStmt : EmptyStmt := by
  intro Γ e z hez
  have hsep := sepStmt [] (e + z + 1) e z .bot (by omega) (by omega) hez rfl rfl
  have himp : ND ZFAx [] (.imp (.all z (.iff (.mem z e) (.and (.mem z (e + z + 1)) .bot)))
      (.all z (.not (.mem z e)))) :=
    allMonoNil (.impI (ND.notI (ND.andER (.impE (ND.iffEL ND.hyp1) ND.hyp0))))
  exact ND.weakenNil (.impE (exMonoNil himp) hsep)

/-! ## 3. Power Set -/

/-- `∃ p ∀ z (∀ t (t ∈ z → t ∈ a) → z ∈ p)`. -/
def powShape (a p z t : Nat) : FOFormula :=
  .ex p (.all z (.imp (.all t (.imp (.mem t z) (.mem t a))) (.mem z p)))

theorem powShape_raw : powShape 0 1 2 3 = foAxPow := rfl

theorem powShape_alphaFresh {Ax : FOFormula → Prop} (a p z t F : Nat)
    (hap : a ≠ p) (haz : a ≠ z) (hat : a ≠ t) (hpz : p ≠ z) (hpt : p ≠ t) (hzt : z ≠ t)
    (ha : a < F) (hp : p < F) (hz : z < F) (ht : t < F) :
    ND Ax [] (.iff (powShape a p z t) (powShape a F (F + 1) (F + 2))) := by
  have h1 := exAlphaNil (Ax := Ax) (x := p) (y := F)
    (φ := .all z (.imp (.all t (.imp (.mem t z) (.mem t a))) (.mem z p)))
    (by simp [FOFormula.hasBound, natEq, hpz, hpt])
    (by
      have e1 : F ≠ z := by omega
      have e2 : F ≠ t := by omega
      have e3 : F ≠ a := by omega
      have e4 : F ≠ p := by omega
      simp [FOFormula.usesVar, natEq, e1, e2, e3, e4])
  have hs1 : (FOFormula.all z (.imp (.all t (.imp (.mem t z) (.mem t a))) (.mem z p))).subst p F =
      .all z (.imp (.all t (.imp (.mem t z) (.mem t a))) (.mem z F)) := by
    simp [FOFormula.subst, Ne.symm hpz, Ne.symm hpt, hap]
  rw [hs1] at h1
  have h2 := ND.alphaRename_nil (Ax := Ax) (x := z) (y := F + 1)
    (φ := .imp (.all t (.imp (.mem t z) (.mem t a))) (.mem z F))
    (by simp [FOFormula.hasBound, natEq, hzt])
    (by
      have e1 : F + 1 ≠ z := by omega
      have e2 : F + 1 ≠ t := by omega
      have e3 : F + 1 ≠ a := by omega
      have e4 : F + 1 ≠ F := by omega
      simp [FOFormula.usesVar, natEq, e1, e2, e3])
  have hs2 : (FOFormula.imp (.all t (.imp (.mem t z) (.mem t a))) (.mem z F)).subst z (F + 1) =
      .imp (.all t (.imp (.mem t (F + 1)) (.mem t a))) (.mem (F + 1) F) := by
    have e1 : F ≠ z := by omega
    simp [FOFormula.subst, Ne.symm hzt, haz, e1]
  rw [hs2] at h2
  have h3 := ND.alphaRename_nil (Ax := Ax) (x := t) (y := F + 2)
    (φ := .imp (.mem t (F + 1)) (.mem t a))
    (by simp [FOFormula.hasBound])
    (by
      have e1 : F + 2 ≠ t := by omega
      have e2 : F + 2 ≠ F + 1 := by omega
      have e3 : F + 2 ≠ a := by omega
      simp [FOFormula.usesVar, natEq, e1, e3])
  have hs3 : (FOFormula.imp (.mem t (F + 1)) (.mem t a)).subst t (F + 2) =
      .imp (.mem (F + 2) (F + 1)) (.mem (F + 2) a) := by
    have e1 : F + 1 ≠ t := by omega
    simp [FOFormula.subst, e1, hat]
  rw [hs3] at h3
  exact ND.iffTrans h1 (exCongrNil (ND.iffTrans h2 (ND.allCongr_nil (ND.impCongr h3
    (ND.iffRefl _)))))

theorem powWeak (a p z t : Nat) (hap : a ≠ p) (haz : a ≠ z) (hat : a ≠ t) (hpz : p ≠ z)
    (hpt : p ≠ t) (hzt : z ≠ t) : ND ZFAx [] (powShape a p z t) := by
  obtain ⟨F, hF⟩ : ∃ F, F = a + p + z + t + 4 := ⟨_, rfl⟩
  have h0 : ND ZFAx [] (powShape 0 1 2 3) := powShape_raw ▸ ND.ax ZFAx.pow
  have h1 := ndIffMP (powShape_alphaFresh 0 1 2 3 F (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)) h0
  have h2 := ndInst (Γ := []) (x := 0) (y := a)
    (by
      have e1 : (0 : Nat) ≠ F := by omega
      have e2 : (0 : Nat) ≠ F + 1 := by omega
      have e3 : (0 : Nat) ≠ F + 2 := by omega
      simp [powShape, FOFormula.hasBound, FOFormula.ex, FOFormula.not, natEq, e1, e2, e3])
    (by
      have e1 : a ≠ F := by omega
      have e2 : a ≠ F + 1 := by omega
      have e3 : a ≠ F + 2 := by omega
      simp [powShape, FOFormula.hasBound, FOFormula.ex, FOFormula.not, natEq, e1, e2, e3]) h1
  have hs : (powShape 0 F (F + 1) (F + 2)).subst 0 a = powShape a F (F + 1) (F + 2) := by
    have e1 : F ≠ 0 := by omega
    have e2 : F + 1 ≠ 0 := by omega
    have e3 : F + 2 ≠ 0 := by omega
    simp [powShape, FOFormula.subst, FOFormula.ex, FOFormula.not, e1]
  rw [hs] at h2
  exact ndIffMPR (powShape_alphaFresh a p z t F hap haz hat hpz hpt hzt (by omega) (by omega)
    (by omega) (by omega)) h2

theorem powStmt : PowStmt := by
  intro Γ a p z t hap haz hat hpz hpt hzt
  obtain ⟨P, hP⟩ : ∃ P, P = a + p + z + t + 1 := ⟨_, rfl⟩
  have hw := powWeak a P z t (by omega) haz hat (by omega) (by omega) hzt
  -- `S(z) := ∀ t (t ∈ z → t ∈ a)`
  let S : FOFormula := .all t (.imp (.mem t z) (.mem t a))
  have hSP : S.usesVar P = false := by
    have e1 : P ≠ t := by omega
    have e2 : P ≠ z := by omega
    have e3 : P ≠ a := by omega
    simp [S, FOFormula.usesVar, natEq, e1, e2, e3]
  have hSp : S.usesVar p = false := by
    simp [S, FOFormula.usesVar, natEq, hpt, hpz, Ne.symm hap]
  have hShbz : S.hasBound z = false := by simp [S, FOFormula.hasBound, natEq, hzt]
  refine ND.weakenNil (ND.exE_free (Γ := []) (θ := .ex p (.all z (.iff (.mem z p) S)))
    (fun _ hm => nomatch hm) ?_ hw ?_)
  · have e1 : P ≠ p := by omega
    have e2 : P ≠ z := by omega
    have e3 : P ≠ t := by omega
    have e4 : P ≠ a := by omega
    simp [S, FOFormula.hasFree, natEq,
      e1, e2, e3, e4]
  · -- context: `∀ z (S → z ∈ P)`
    have hsep :=
      sepStmt [FOFormula.all z (.imp S (.mem z P))] P p z S (by omega) (by omega) hpz hSp hShbz
    refine exMonoG (fun ψ hψ => ?_) ?_ hsep
    · cases hψ with
      | head =>
        have e1 : p ≠ P := by omega
        simp [FOFormula.hasFree, natEq, hpz, hpt, Ne.symm hap, e1]
      | tail _ ht => cases ht
    · refine ND.allI_free (fun ψ hψ => ?_) (.impI (ND.allI_free (fun ψ hψ => ?_) ?_))
      · cases hψ with
        | head =>
          have e1 : p ≠ P := by omega
          simp [FOFormula.hasFree, natEq, hpz, hpt, Ne.symm hap, e1]
        | tail _ ht => cases ht
      · cases hψ with
        | head => simp [FOFormula.hasFree, natEq_self]
        | tail _ ht =>
          cases ht with
          | head => simp [FOFormula.hasFree, natEq_self]
          | tail _ ht2 => cases ht2
      · have hz := ND.allE_same_any (ND.hyp0 (Ax := ZFAx)
          (Γ := [FOFormula.all z (.imp S (.mem z P))])
          (φ := .all z (.iff (.mem z p) (.and (.mem z P) S))))
        refine ND.iffI (.impI (ND.andER (.impE (ND.iffEL (ND.weaken1 hz)) ND.hyp0))) (.impI ?_)
        exact .impE (ND.iffER (ND.weaken1 hz))
          (ND.andI (.impE (ND.allE_same_any ND.hyp2) ND.hyp0) ND.hyp0)

/-! ## 4. Union -/

/-- `∃ u ∀ z ((∃ y (z ∈ y ∧ y ∈ a)) → z ∈ u)`. -/
def uniShape (a u z y : Nat) : FOFormula :=
  .ex u (.all z (.imp (.ex y (.and (.mem z y) (.mem y a))) (.mem z u)))

theorem uniShape_raw : uniShape 0 1 2 3 = foAxUni := rfl

theorem uniShape_alphaFresh {Ax : FOFormula → Prop} (a u z y F : Nat)
    (hau : a ≠ u) (haz : a ≠ z) (hay : a ≠ y) (huz : u ≠ z) (huy : u ≠ y) (hzy : z ≠ y)
    (ha : a < F) (hu : u < F) (hz : z < F) (hy : y < F) :
    ND Ax [] (.iff (uniShape a u z y) (uniShape a F (F + 1) (F + 2))) := by
  have h1 := exAlphaNil (Ax := Ax) (x := u) (y := F)
    (φ := .all z (.imp (.ex y (.and (.mem z y) (.mem y a))) (.mem z u)))
    (by simp [FOFormula.hasBound, natEq, huz, huy])
    (by
      have e1 : F ≠ z := by omega
      have e2 : F ≠ y := by omega
      have e3 : F ≠ a := by omega
      have e4 : F ≠ u := by omega
      simp [FOFormula.usesVar, natEq, e1, e2, e3, e4])
  have hs1 : (FOFormula.all z (.imp (.ex y (.and (.mem z y) (.mem y a))) (.mem z u))).subst u F =
      .all z (.imp (.ex y (.and (.mem z y) (.mem y a))) (.mem z F)) := by
    simp [FOFormula.subst, FOFormula.ex, FOFormula.and, FOFormula.not, Ne.symm huz,
      Ne.symm huy, hau]
  rw [hs1] at h1
  have h2 := ND.alphaRename_nil (Ax := Ax) (x := z) (y := F + 1)
    (φ := .imp (.ex y (.and (.mem z y) (.mem y a))) (.mem z F))
    (by simp [FOFormula.hasBound, natEq, hzy])
    (by
      have e1 : F + 1 ≠ z := by omega
      have e2 : F + 1 ≠ y := by omega
      have e3 : F + 1 ≠ a := by omega
      have e4 : F + 1 ≠ F := by omega
      simp [FOFormula.usesVar, natEq, e1, e2, e3])
  have hs2 : (FOFormula.imp (.ex y (.and (.mem z y) (.mem y a))) (.mem z F)).subst z (F + 1) =
      .imp (.ex y (.and (.mem (F + 1) y) (.mem y a))) (.mem (F + 1) F) := by
    have e1 : F ≠ z := by omega
    simp [FOFormula.subst, FOFormula.ex, FOFormula.and, FOFormula.not, Ne.symm hzy, haz,
      e1]
  rw [hs2] at h2
  have h3 := exAlphaNil (Ax := Ax) (x := y) (y := F + 2)
    (φ := .and (.mem (F + 1) y) (.mem y a))
    (by simp [FOFormula.hasBound])
    (by
      have e1 : F + 2 ≠ y := by omega
      have e2 : F + 2 ≠ F + 1 := by omega
      have e3 : F + 2 ≠ a := by omega
      simp [FOFormula.usesVar, natEq, e1, e3])
  have hs3 : (FOFormula.and (.mem (F + 1) y) (.mem y a)).subst y (F + 2) =
      .and (.mem (F + 1) (F + 2)) (.mem (F + 2) a) := by
    have e1 : F + 1 ≠ y := by omega
    simp [FOFormula.subst, FOFormula.and, FOFormula.not, e1, hay]
  rw [hs3] at h3
  exact ND.iffTrans h1 (exCongrNil (ND.iffTrans h2 (ND.allCongr_nil (ND.impCongr h3
    (ND.iffRefl _)))))

theorem uniWeak (a u z y : Nat) (hau : a ≠ u) (haz : a ≠ z) (hay : a ≠ y) (huz : u ≠ z)
    (huy : u ≠ y) (hzy : z ≠ y) : ND ZFAx [] (uniShape a u z y) := by
  obtain ⟨F, hF⟩ : ∃ F, F = a + u + z + y + 4 := ⟨_, rfl⟩
  have h0 : ND ZFAx [] (uniShape 0 1 2 3) := uniShape_raw ▸ ND.ax ZFAx.uni
  have h1 := ndIffMP (uniShape_alphaFresh 0 1 2 3 F (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)) h0
  have h2 := ndInst (Γ := []) (x := 0) (y := a)
    (by
      have e1 : (0 : Nat) ≠ F := by omega
      have e2 : (0 : Nat) ≠ F + 1 := by omega
      have e3 : (0 : Nat) ≠ F + 2 := by omega
      simp [uniShape, FOFormula.hasBound, FOFormula.ex, FOFormula.and, FOFormula.not, natEq, e1, e2,
        e3])
    (by
      have e1 : a ≠ F := by omega
      have e2 : a ≠ F + 1 := by omega
      have e3 : a ≠ F + 2 := by omega
      simp [uniShape, FOFormula.hasBound, FOFormula.ex, FOFormula.and, FOFormula.not, natEq, e1, e2,
        e3]) h1
  have hs : (uniShape 0 F (F + 1) (F + 2)).subst 0 a = uniShape a F (F + 1) (F + 2) := by
    have e1 : F ≠ 0 := by omega
    have e2 : F + 1 ≠ 0 := by omega
    have e3 : F + 2 ≠ 0 := by omega
    simp [uniShape, FOFormula.subst, FOFormula.ex, FOFormula.and, FOFormula.not, e1]
  rw [hs] at h2
  exact ndIffMPR (uniShape_alphaFresh a u z y F hau haz hay huz huy hzy (by omega) (by omega)
    (by omega) (by omega)) h2

theorem unionStmt : UnionStmt := by
  intro Γ a u z y hau haz hay huz huy hzy
  obtain ⟨U, hU⟩ : ∃ U, U = a + u + z + y + 1 := ⟨_, rfl⟩
  have hw := uniWeak a U z y (by omega) haz hay (by omega) (by omega) hzy
  let S : FOFormula := .ex y (.and (.mem z y) (.mem y a))
  have hSU : S.usesVar U = false := by
    have e1 : U ≠ y := by omega
    have e2 : U ≠ z := by omega
    have e3 : U ≠ a := by omega
    simp [S, FOFormula.usesVar, natEq, e1, e2, e3]
  have hSu : S.usesVar u = false := by
    simp [S, FOFormula.usesVar, natEq, huy, huz,
      Ne.symm hau]
  have hShbz : S.hasBound z = false := by
    simp [S, FOFormula.hasBound, natEq, hzy]
  refine ND.weakenNil (ND.exE_free (Γ := []) (θ := .ex u (.all z (.iff (.mem z u) S)))
    (fun _ hm => nomatch hm) ?_ hw ?_)
  · have e1 : U ≠ u := by omega
    have e2 : U ≠ z := by omega
    have e3 : U ≠ y := by omega
    have e4 : U ≠ a := by omega
    simp [S, FOFormula.hasFree, natEq,
      e1, e2, e3, e4]
  · have hsep :=
      sepStmt [FOFormula.all z (.imp S (.mem z U))] U u z S (by omega) (by omega) huz hSu hShbz
    refine exMonoG (fun ψ hψ => ?_) ?_ hsep
    · cases hψ with
      | head =>
        have e1 : u ≠ U := by omega
        simp [FOFormula.hasFree, natEq, huz, huy,
          Ne.symm hau, e1]
      | tail _ ht => cases ht
    · refine ND.allI_free (fun ψ hψ => ?_) (.impI (ND.allI_free (fun ψ hψ => ?_) ?_))
      · cases hψ with
        | head =>
          have e1 : u ≠ U := by omega
          simp [FOFormula.hasFree, natEq, huz, huy,
            Ne.symm hau, e1]
        | tail _ ht => cases ht
      · cases hψ with
        | head => simp [FOFormula.hasFree, natEq_self]
        | tail _ ht =>
          cases ht with
          | head => simp [FOFormula.hasFree, natEq_self]
          | tail _ ht2 => cases ht2
      · have hz := ND.allE_same_any (ND.hyp0 (Ax := ZFAx)
          (Γ := [FOFormula.all z (.imp S (.mem z U))])
          (φ := .all z (.iff (.mem z u) (.and (.mem z U) S))))
        refine ND.iffI (.impI (ND.andER (.impE (ND.iffEL (ND.weaken1 hz)) ND.hyp0))) (.impI ?_)
        exact .impE (ND.iffER (ND.weaken1 hz))
          (ND.andI (.impE (ND.allE_same_any ND.hyp2) ND.hyp0) ND.hyp0)

end ConjectureMachines.Semantics.Zf173
