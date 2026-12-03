/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFKits

/-!
# Foundation-Free Basic Set Theory in `ND ZFAx`, Part 1 (`ZFBasicSets1`)

Generic `ND` helpers (instantiation, `∃`-congruence, alpha-renaming, vacuous quantifiers,
substitution commutation) and general-position Extensionality (`extStmt : ExtStmt`) and
Replacement (`repStmt : RepStmt`) derived from O'Rear's raw `ZFAx.ext` / `ZFAx.rep`.
Constructive: `#print axioms` ⊆ `[propext, Quot.sound]`.
-/

@[expose] public section


namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-! ## 0. Generic Helpers -/

section Helpers

variable {Ax : FOFormula → Prop}

theorem ndInst {Γ : List FOFormula} {x y : Nat} {φ : FOFormula}
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false) (h : ND Ax [] φ) :
    ND Ax Γ (φ.subst x y) :=
  ND.weakenNil (.allE hbx hby (.allI (fun _ hm => nomatch hm) h))

theorem ndIffMP {Γ : List FOFormula} {φ ψ : FOFormula}
    (h : ND Ax Γ (.iff φ ψ)) (d : ND Ax Γ φ) : ND Ax Γ ψ :=
  .impE (ND.iffEL h) d

theorem ndIffMPR {Γ : List FOFormula} {φ ψ : FOFormula}
    (h : ND Ax Γ (.iff φ ψ)) (d : ND Ax Γ ψ) : ND Ax Γ φ :=
  .impE (ND.iffER h) d

theorem exCongrNil {x : Nat} {φ ψ : FOFormula} (h : ND Ax [] (.iff φ ψ)) :
    ND Ax [] (.iff (.ex x φ) (.ex x ψ)) :=
  ND.notCongr (ND.allCongr_nil (ND.notCongr h))

theorem andCongrG {Γ : List FOFormula} {φ₁ φ₂ ψ₁ ψ₂ : FOFormula}
    (h1 : ND Ax Γ (.iff φ₁ φ₂)) (h2 : ND Ax Γ (.iff ψ₁ ψ₂)) :
    ND Ax Γ (.iff (.and φ₁ ψ₁) (.and φ₂ ψ₂)) :=
  ND.notCongr (ND.impCongr h1 (ND.notCongr h2))

theorem iffCongrG {Γ : List FOFormula} {φ₁ φ₂ ψ₁ ψ₂ : FOFormula}
    (h1 : ND Ax Γ (.iff φ₁ φ₂)) (h2 : ND Ax Γ (.iff ψ₁ ψ₂)) :
    ND Ax Γ (.iff (.iff φ₁ ψ₁) (.iff φ₂ ψ₂)) :=
  andCongrG (ND.impCongr h1 h2) (ND.impCongr h2 h1)

theorem orCongrG {Γ : List FOFormula} {φ₁ φ₂ ψ₁ ψ₂ : FOFormula}
    (h1 : ND Ax Γ (.iff φ₁ φ₂)) (h2 : ND Ax Γ (.iff ψ₁ ψ₂)) :
    ND Ax Γ (.iff (.or φ₁ ψ₁) (.or φ₂ ψ₂)) :=
  ND.impCongr (ND.notCongr h1) h2

theorem exAlphaNil {x y : Nat} {φ : FOFormula}
    (hbx : φ.hasBound x = false) (hy : φ.usesVar y = false) :
    ND Ax [] (.iff (.ex x φ) (.ex y (φ.subst x y))) := by
  have hbx' : (FOFormula.not φ).hasBound x = false := by
    simp only [FOFormula.hasBound, hbx, Bool.or_false]
  have hy' : (FOFormula.not φ).usesVar y = false := by
    simp only [FOFormula.usesVar, hy, Bool.or_false]
  exact ND.notCongr (ND.alphaRename_nil (Ax := Ax) hbx' hy')

theorem allVacIff {Γ : List FOFormula} {x : Nat} {φ : FOFormula} (hf : φ.hasFree x = false) :
    ND Ax Γ (.iff (.all x φ) φ) :=
  ND.iffI (.impI (ND.allE_same_any ND.hyp0)) (ND.vacQuant_free hf)

theorem allMonoNil {x : Nat} {φ ψ : FOFormula} (h : ND Ax [] (.imp φ ψ)) :
    ND Ax [] (.imp (.all x φ) (.all x ψ)) :=
  .impE .allDist (.allI (fun _ hm => nomatch hm) h)

theorem exMonoNil {x : Nat} {φ ψ : FOFormula} (h : ND Ax [] (.imp φ ψ)) :
    ND Ax [] (.imp (.ex x φ) (.ex x ψ)) :=
  ND.impI (ND.notI (ND.notE (ND.weaken1 ND.hyp0)
    (.impE (ND.weakenNil (allMonoNil (x := x) (ND.impI (ND.notI
      (ND.notE (ND.weaken1 ND.hyp0) (.impE (ND.weakenNil h) ND.hyp0)))))) ND.hyp0)))

end Helpers

/-! ## 1. Substitution Commutation -/

theorem subst_comm {x y u v : Nat} (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) :
    ∀ φ : FOFormula, (φ.subst x y).subst u v = (φ.subst u v).subst x y
  | .bot => rfl
  | .eq a b => by
    simp only [FOFormula.subst]
    have key : ∀ c : Nat, (if (if c = x then y else c) = u then v else (if c = x then y else c)) =
        (if (if c = u then v else c) = x then y else (if c = u then v else c)) := by
      intro c
      by_cases hcx : c = x
      · rw [hcx]; simp [hyu, hxu]
      · by_cases hcu : c = u
        · have hux : u ≠ x := fun h => hcx (hcu.trans h)
          rw [hcu]; simp [hux, Ne.symm hxv]
        · simp [hcx, hcu]
    rw [key a, key b]
  | .mem a b => by
    simp only [FOFormula.subst]
    have key : ∀ c : Nat, (if (if c = x then y else c) = u then v else (if c = x then y else c)) =
        (if (if c = u then v else c) = x then y else (if c = u then v else c)) := by
      intro c
      by_cases hcx : c = x
      · rw [hcx]; simp [hyu, hxu]
      · by_cases hcu : c = u
        · have hux : u ≠ x := fun h => hcx (hcu.trans h)
          rw [hcu]; simp [hux, Ne.symm hxv]
        · simp [hcx, hcu]
    rw [key a, key b]
  | .imp φ ψ => by
    simp only [FOFormula.subst]
    rw [subst_comm hxu hxv hyu φ, subst_comm hxu hxv hyu ψ]
  | .all w φ => by
    by_cases hwx : w = x
    · rw [hwx]; simp [FOFormula.subst, hxu]
    · by_cases hwu : w = u
      · rw [hwu]
        have hux : u ≠ x := fun h => hwx (hwu.trans h)
        simp [FOFormula.subst, hux]
      · simp only [FOFormula.subst, ite_eq_right hwx, ite_eq_right hwu]
        rw [subst_comm hxu hxv hyu φ]

/-! ## 2. General-Position Extensionality -/

/-- `(∀ z, z ∈ a ↔ z ∈ b) → a = b`. -/
def extShape (a b z : Nat) : FOFormula := .imp (.all z (.iff (.mem z a) (.mem z b))) (.eq a b)

theorem extShape_raw : extShape 0 1 2 = foAxExt := rfl

theorem extShape_hasBound (a b z v : Nat) : (extShape a b z).hasBound v = natEq v z := by
  simp [extShape, FOFormula.hasBound, FOFormula.iff, FOFormula.and, FOFormula.not]

theorem extShape_subst (a b z u v : Nat) (hzu : z ≠ u) :
    (extShape a b z).subst u v =
      extShape (if a = u then v else a) (if b = u then v else b) z := by
  simp [extShape, FOFormula.subst, FOFormula.iff, FOFormula.and, FOFormula.not, hzu]

theorem extShape_alpha {Ax : FOFormula → Prop} {a b z z' : Nat}
    (hza : z ≠ a) (hzb : z ≠ b) (hz'a : z' ≠ a) (hz'b : z' ≠ b) :
    ND Ax [] (.iff (extShape a b z) (extShape a b z')) := by
  by_cases hzz : z = z'
  · subst hzz; exact ND.iffRefl _
  · have hbx : (FOFormula.iff (.mem z a) (.mem z b)).hasBound z = false := by
      simp [FOFormula.hasBound]
    have hy : (FOFormula.iff (.mem z a) (.mem z b)).usesVar z' = false := by
      simp [FOFormula.usesVar, natEq,
        Ne.symm hzz, hz'a, hz'b]
    have h := ND.alphaRename_nil (Ax := Ax) hbx hy
    have hs : (FOFormula.iff (.mem z a) (.mem z b)).subst z z' =
        FOFormula.iff (.mem z' a) (.mem z' b) := by
      simp [FOFormula.subst, FOFormula.iff, FOFormula.and, FOFormula.not, Ne.symm hza, Ne.symm hzb]
    rw [hs] at h
    exact ND.impCongr h (ND.iffRefl _)

theorem extStmt : ExtStmt := by
  intro Γ a b z hza hzb
  let T := max (max a b) (max z 2) + 1
  have hT2 : 2 < T := by omega
  have hTa : a < T := by omega
  have hTb : b < T := by omega
  have hTz : z < T := by omega
  have h0 : ND ZFAx [] (extShape 0 1 2) := extShape_raw ▸ ND.ax ZFAx.ext
  have h1 : ND ZFAx [] (extShape 0 1 T) :=
    ndIffMP (extShape_alpha (by decide) (by decide) (by omega) (by omega)) h0
  have h2 : ND ZFAx [] (extShape (T + 1) 1 T) := by
    have h := ndInst (Γ := []) (x := 0) (y := T + 1)
      (by rw [extShape_hasBound]; exact natEq_false_of_ne (by omega))
      (by rw [extShape_hasBound]; exact natEq_false_of_ne (by omega)) h1
    rw [extShape_subst _ _ _ _ _ (by omega)] at h
    simpa using h
  have h3 : ND ZFAx [] (extShape (T + 1) (T + 2) T) := by
    have h := ndInst (Γ := []) (x := 1) (y := T + 2)
      (by rw [extShape_hasBound]; exact natEq_false_of_ne (by omega))
      (by rw [extShape_hasBound]; exact natEq_false_of_ne (by omega)) h2
    rw [extShape_subst _ _ _ _ _ (by omega)] at h
    have e1 : (if T + 1 = 1 then T + 2 else T + 1) = T + 1 := ite_eq_right (by omega)
    rw [e1] at h
    simpa using h
  have h4 : ND ZFAx [] (extShape a (T + 2) T) := by
    have h := ndInst (Γ := []) (x := T + 1) (y := a)
      (by rw [extShape_hasBound]; exact natEq_false_of_ne (by omega))
      (by rw [extShape_hasBound]; exact natEq_false_of_ne (by omega)) h3
    rw [extShape_subst _ _ _ _ _ (by omega)] at h
    have e2 : (if T + 2 = T + 1 then a else T + 2) = T + 2 := ite_eq_right (by omega)
    rw [ite_eq_left rfl, e2] at h
    exact h
  have h5 : ND ZFAx [] (extShape a b T) := by
    have h := ndInst (Γ := []) (x := T + 2) (y := b)
      (by rw [extShape_hasBound]; exact natEq_false_of_ne (by omega))
      (by rw [extShape_hasBound]; exact natEq_false_of_ne (by omega)) h4
    rw [extShape_subst _ _ _ _ _ (by omega)] at h
    have e3 : (if a = T + 2 then b else a) = a := ite_eq_right (by omega)
    rw [e3, ite_eq_left rfl] at h
    exact h
  have h6 : ND ZFAx [] (extShape a b z) :=
    ndIffMP (extShape_alpha (by omega) (by omega) hza hzb) h5
  exact ND.weakenNil h6

/-! ## 3. General-Position Replacement -/

/-- `(∀ x ∃ y ∀ z (R → z = y)) → ∃ b ∀ z (z ∈ b ↔ ∃ x (x ∈ a ∧ R))`. -/
def repShape (a b x y z : Nat) (R : FOFormula) : FOFormula :=
  .imp (.all x (.ex y (.all z (.imp R (.eq z y)))))
    (.ex b (.all z (.iff (.mem z b) (.ex x (.and (.mem x a) R)))))

theorem repShape_subst (a b x y z u v : Nat) (R : FOFormula)
    (hbu : b ≠ u) (hxu : x ≠ u) (hyu : y ≠ u) (hzu : z ≠ u) :
    (repShape a b x y z R).subst u v =
      repShape (if a = u then v else a) b x y z (R.subst u v) := by
  simp [repShape, FOFormula.subst, FOFormula.iff, FOFormula.and, FOFormula.not, FOFormula.ex,
    hbu, hxu, hyu, hzu]

theorem repShape_hasBound (a b x y z v : Nat) (R : FOFormula) :
    (repShape a b x y z R).hasBound v =
      (natEq v x || natEq v y || natEq v z || natEq v b || R.hasBound v) := by
  simp only [repShape, FOFormula.hasBound, FOFormula.iff, FOFormula.and, FOFormula.not,
    FOFormula.ex, Bool.or_false]
  cases natEq v x <;> cases natEq v y <;> cases natEq v z <;> cases natEq v b <;>
    cases R.hasBound v <;> rfl

theorem repShape_usesVar_false (a b x y z v : Nat) (R : FOFormula)
    (ha : v ≠ a) (hb : v ≠ b) (hx : v ≠ x) (hy : v ≠ y) (hz : v ≠ z) (hR : R.usesVar v = false) :
    (repShape a b x y z R).usesVar v = false := by
  simp [repShape, FOFormula.usesVar, FOFormula.iff, FOFormula.and, FOFormula.not, FOFormula.ex,
    natEq, ha, hb, hx, hy, hz, hR]

theorem repShape_congr {Ax : FOFormula → Prop} (a b x y z : Nat) {R R' : FOFormula}
    (h : ND Ax [] (.iff R R')) :
    ND Ax [] (.iff (repShape a b x y z R) (repShape a b x y z R')) :=
  ND.impCongr
    (ND.allCongr_nil (exCongrNil (ND.allCongr_nil (ND.impCongr h (ND.iffRefl _)))))
    (exCongrNil (ND.allCongr_nil (iffCongrG (ND.iffRefl _)
      (exCongrNil (andCongrG (ND.iffRefl _) h)))))

/-- The raw axiom formula in the `ψ`-slot used by `rep_core`. -/
def repPsi (R : FOFormula) (x z : Nat) : FOFormula := (R.subst x 3).subst z 2

theorem rep_core (a b x y z : Nat) (R : FOFormula)
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hx : 4 ≤ x) (hy : 4 ≤ y) (hz : 4 ≤ z)
    (hab : a ≠ b) (hax : a ≠ x) (_hay : a ≠ y) (haz : a ≠ z) (_hbx : b ≠ x) (_hby : b ≠ y)
    (hbz : b ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hR0 : R.usesVar 0 = false) (hR1 : R.usesVar 1 = false) (hR2 : R.usesVar 2 = false)
    (hR3 : R.usesVar 3 = false) (hRb : R.usesVar b = false) (hRy : R.usesVar y = false)
    (hRbx : R.hasBound x = false) (hRbz : R.hasBound z = false) (hRba : R.hasBound a = false) :
    ND ZFAx [] (repShape a b x y z R) := by
  -- Facts about `R3 := R[x:=3]` and `ψ := R3[z:=2]`.
  have hR3_0 : (R.subst x 3).usesVar 0 = false := FOFormula.usesVar_subst_ne (by omega) R hR0
  have hR3_1 : (R.subst x 3).usesVar 1 = false := FOFormula.usesVar_subst_ne (by omega) R hR1
  have hR3_2 : (R.subst x 3).usesVar 2 = false := FOFormula.usesVar_subst_ne (by omega) R hR2
  have hR3_b : (R.subst x 3).usesVar b = false := FOFormula.usesVar_subst_ne (by omega) R hRb
  have hR3_y : (R.subst x 3).usesVar y = false := FOFormula.usesVar_subst_ne (by omega) R hRy
  have hR3_x : (R.subst x 3).usesVar x = false := FOFormula.usesVar_subst_self (by omega) R hRbx
  have hRhb3 : R.hasBound 3 = false := FOFormula.hasBound_eq_false_of_usesVar hR3
  have hRhb1 : R.hasBound 1 = false := FOFormula.hasBound_eq_false_of_usesVar hR1
  have hRhb2 : R.hasBound 2 = false := FOFormula.hasBound_eq_false_of_usesVar hR2
  have hRhb0 : R.hasBound 0 = false := FOFormula.hasBound_eq_false_of_usesVar hR0
  have hRhby : R.hasBound y = false := FOFormula.hasBound_eq_false_of_usesVar hRy
  have hRhbb : R.hasBound b = false := FOFormula.hasBound_eq_false_of_usesVar hRb
  have hR3hb : ∀ v, (R.subst x 3).hasBound v = R.hasBound v :=
    fun v => FOFormula.hasBound_subst v x 3 R
  have hψhb : ∀ v, (repPsi R x z).hasBound v = R.hasBound v := fun v => by
    unfold repPsi; rw [FOFormula.hasBound_subst, FOFormula.hasBound_subst]
  have hψ0 : (repPsi R x z).usesVar 0 = false :=
    FOFormula.usesVar_subst_ne (by omega) _ hR3_0
  have hψ1 : (repPsi R x z).usesVar 1 = false :=
    FOFormula.usesVar_subst_ne (by omega) _ hR3_1
  have hψb : (repPsi R x z).usesVar b = false :=
    FOFormula.usesVar_subst_ne (by omega) _ hR3_b
  have hψz : (repPsi R x z).usesVar z = false :=
    FOFormula.usesVar_subst_self (by omega) _ (by rw [hR3hb]; exact hRbz)
  have hψx : (repPsi R x z).usesVar x = false :=
    FOFormula.usesVar_subst_ne (by omega) _ hR3_x
  have hψf1 : (repPsi R x z).hasFree 1 = false := FOFormula.hasFree_eq_false_of_usesVar hψ1
  -- Raw axiom instance with `0 := a`.
  have hraw : ND ZFAx [] (foAxRep (repPsi R x z)) := .ax (ZFAx.rep _)
  have hb0 : (foAxRep (repPsi R x z)).hasBound 0 = false := by
    simp [foAxRep, foAxRepRhs, FOFormula.hasBound, FOFormula.and, FOFormula.not,
      FOFormula.ex, natEq, hψhb, hRhb0]
  have hba : (foAxRep (repPsi R x z)).hasBound a = false := by
    have ha1 : a ≠ 1 := by omega
    have ha2 : a ≠ 2 := by omega
    have ha3 : a ≠ 3 := by omega
    simp [foAxRep, foAxRepRhs, FOFormula.hasBound, FOFormula.and, FOFormula.not,
      FOFormula.ex, natEq, hψhb, hRba, ha1, ha2, ha3]
  have hrawA := ndInst (Γ := []) (x := 0) (y := a) hb0 hba hraw
  have hrawA_eq : (foAxRep (repPsi R x z)).subst 0 a =
      .imp (.all 3 (.ex 1 (.all 2 (.imp (.all 1 (repPsi R x z)) (.eq 2 1)))))
        (.ex 1 (.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (.all 1 (repPsi R x z))))))) := by
    simp [foAxRep, foAxRepRhs, FOFormula.subst, FOFormula.iff, FOFormula.and, FOFormula.not,
      FOFormula.ex, FOFormula.subst_noop (y := a) _ hψ0]
  rw [hrawA_eq] at hrawA
  -- Hypothesis `H` and its instance at `x := 3`.
  have hH1 : ND ZFAx [FOFormula.all x (.ex y (.all z (.imp R (.eq z y))))]
      (.ex y (.all z (.imp (R.subst x 3) (.eq z y)))) := by
    have hbx1 : (FOFormula.ex y (.all z (.imp R (.eq z y)))).hasBound x = false := by
      simp [FOFormula.hasBound, natEq, hxy, hxz, hRbx]
    have hbx2 : (FOFormula.ex y (.all z (.imp R (.eq z y)))).hasBound 3 = false := by
      have hy3 : (3 : Nat) ≠ y := by omega
      have hz3 : (3 : Nat) ≠ z := by omega
      simp [FOFormula.hasBound, natEq, hy3, hz3, hRhb3]
    have h :=
      ND.allE (Ax := ZFAx) (Γ := [FOFormula.all x (.ex y (.all z (.imp R (.eq z y))))])
      hbx1 hbx2 ND.hyp0
    have heq : (FOFormula.ex y (.all z (.imp R (.eq z y)))).subst x 3 =
        .ex y (.all z (.imp (R.subst x 3) (.eq z y))) := by
      simp [FOFormula.subst, FOFormula.ex, FOFormula.not, Ne.symm hxy, Ne.symm hxz]
    rwa [heq] at h
  have hiff1 : ND ZFAx [] (.iff (.ex y (.all z (.imp (R.subst x 3) (.eq z y))))
      (.ex 1 (.all 2 (.imp (.all 1 (repPsi R x z)) (.eq 2 1))))) := by
    have hba1 : (FOFormula.all z (.imp (R.subst x 3) (.eq z y))).hasBound y = false := by
      simp [FOFormula.hasBound, natEq, hyz, hR3hb, hRhby]
    have hya1 : (FOFormula.all z (.imp (R.subst x 3) (.eq z y))).usesVar 1 = false := by
      have h1z : (1 : Nat) ≠ z := by omega
      have h1y : (1 : Nat) ≠ y := by omega
      simp [FOFormula.usesVar, natEq, h1z, h1y, hR3_1]
    have ha1 := exAlphaNil (Ax := ZFAx) hba1 hya1
    have hs1 : (FOFormula.all z (.imp (R.subst x 3) (.eq z y))).subst y 1 =
        .all z (.imp (R.subst x 3) (.eq z 1)) := by
      simp [FOFormula.subst, Ne.symm hyz, FOFormula.subst_noop (y := 1) _ hR3_y]
    rw [hs1] at ha1
    have hbb1 : (FOFormula.imp (R.subst x 3) (.eq z 1)).hasBound z = false := by
      simp [FOFormula.hasBound, hR3hb, hRbz]
    have hyb1 : (FOFormula.imp (R.subst x 3) (.eq z 1)).usesVar 2 = false := by
      have h2z : (2 : Nat) ≠ z := by omega
      simp [FOFormula.usesVar, natEq, h2z, hR3_2]
    have hb1 := ND.alphaRename_nil (Ax := ZFAx) hbb1 hyb1
    have hs2 : (FOFormula.imp (R.subst x 3) (.eq z 1)).subst z 2 =
        .imp (repPsi R x z) (.eq 2 1) := by
      have hz1 : z ≠ 1 := by omega
      simp [FOFormula.subst, repPsi, Ne.symm hz1]
    rw [hs2] at hb1
    have hc :
      ND ZFAx [] (.iff (.imp (repPsi R x z) (.eq 2 1)) (.imp (.all 1 (repPsi R x z)) (.eq 2 1))) :=
      ND.impCongr (ND.iffSymm (allVacIff hψf1)) (ND.iffRefl _)
    exact ND.iffTrans ha1 (exCongrNil (ND.iffTrans hb1 (ND.allCongr_nil hc)))
  have hHf3 : (FOFormula.all x (.ex y (.all z (.imp R (.eq z y))))).hasFree 3 = false := by
    apply FOFormula.hasFree_eq_false_of_usesVar
    have h3x : (3 : Nat) ≠ x := by omega
    have h3y : (3 : Nat) ≠ y := by omega
    have h3z : (3 : Nat) ≠ z := by omega
    simp [FOFormula.usesVar, natEq, h3x, h3y, h3z, hR3]
  have hRH : ND ZFAx [FOFormula.all x (.ex y (.all z (.imp R (.eq z y))))]
      (.all 3 (.ex 1 (.all 2 (.imp (.all 1 (repPsi R x z)) (.eq 2 1))))) :=
    ND.allI_free (fun χ hχ => by
      cases hχ with
      | head => exact hHf3
      | tail _ ht => cases ht) (ndIffMP (ND.weakenNil hiff1) hH1)
  have hRC :=
    ND.impE (ND.weakenNil (Γ := [FOFormula.all x (.ex y (.all z (.imp R (.eq z y))))]) hrawA) hRH
  -- Convert the raw conclusion to the target conclusion.
  have hiff2 : ND ZFAx [] (.iff
      (.ex 1 (.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (.all 1 (repPsi R x z)))))))
      (.ex b (.all z (.iff (.mem z b) (.ex x (.and (.mem x a) R)))))) := by
    have hd : ND ZFAx [] (.iff
        (.ex 1 (.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (.all 1 (repPsi R x z)))))))
        (.ex 1 (.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (repPsi R x z))))))) :=
      exCongrNil (ND.allCongr_nil (iffCongrG (ND.iffRefl _)
        (exCongrNil (andCongrG (ND.iffRefl _) (allVacIff hψf1)))))
    have hbe :
      (FOFormula.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (repPsi R x z))))).hasBound 1
        = false := by
      simp [FOFormula.hasBound, natEq,
        hψhb, hRhb1]
    have hye :
      (FOFormula.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (repPsi R x z))))).usesVar b
        = false := by
      have hb1 : b ≠ 1 := by omega
      have hb2 : b ≠ 2 := by omega
      have hb3 : b ≠ 3 := by omega
      simp [FOFormula.usesVar, natEq,
        hb1, hb2, hb3, Ne.symm hab, hψb]
    have he := exAlphaNil (Ax := ZFAx) hbe hye
    have hse :
      (FOFormula.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (repPsi R x z))))).subst 1 b
        = .all 2 (.iff (.mem 2 b) (.ex 3 (.and (.mem 3 a) (repPsi R x z)))) := by
      have ha1 : a ≠ 1 := by omega
      simp [FOFormula.subst, FOFormula.iff, FOFormula.and, FOFormula.not, FOFormula.ex, ha1,
        FOFormula.subst_noop (y := b) _ hψ1]
    rw [hse] at he
    have hbf : (FOFormula.iff (.mem 2 b) (.ex 3 (.and (.mem 3 a) (repPsi R x z)))).hasBound 2
        = false := by
      simp [FOFormula.hasBound, natEq,
        hψhb, hRhb2]
    have hyf : (FOFormula.iff (.mem 2 b) (.ex 3 (.and (.mem 3 a) (repPsi R x z)))).usesVar z
        = false := by
      have hz2 : z ≠ 2 := by omega
      have hz3 : z ≠ 3 := by omega
      simp [FOFormula.usesVar, natEq,
        hz2, hz3, Ne.symm hbz, Ne.symm haz, hψz]
    have hf := ND.alphaRename_nil (Ax := ZFAx) hbf hyf
    have hsf : (FOFormula.iff (.mem 2 b) (.ex 3 (.and (.mem 3 a) (repPsi R x z)))).subst 2 z
        = .iff (.mem z b) (.ex 3 (.and (.mem 3 a) (R.subst x 3))) := by
      have hb2 : b ≠ 2 := by omega
      have ha2 : a ≠ 2 := by omega
      have hc : (repPsi R x z).subst 2 z = R.subst x 3 := by
        unfold repPsi; exact FOFormula.subst_subst_cancel _ hR3_2
      simp [FOFormula.subst, FOFormula.iff, FOFormula.and, FOFormula.not, FOFormula.ex, hb2, ha2,
        hc]
    rw [hsf] at hf
    have hbg : (FOFormula.and (.mem 3 a) (R.subst x 3)).hasBound 3 = false := by
      simp [FOFormula.hasBound, hR3hb, hRhb3]
    have hyg : (FOFormula.and (.mem 3 a) (R.subst x 3)).usesVar x = false := by
      have hx3 : x ≠ 3 := by omega
      simp [FOFormula.usesVar, natEq, hx3, Ne.symm hax, hR3_x]
    have hg := exAlphaNil (Ax := ZFAx) hbg hyg
    have hsg : (FOFormula.and (.mem 3 a) (R.subst x 3)).subst 3 x = .and (.mem x a) R := by
      have ha3 : a ≠ 3 := by omega
      simp [FOFormula.subst, FOFormula.and, FOFormula.not, ha3, FOFormula.subst_subst_cancel R hR3]
    rw [hsg] at hg
    exact ND.iffTrans hd (ND.iffTrans he
      (exCongrNil (ND.iffTrans hf (ND.allCongr_nil (iffCongrG (ND.iffRefl _) hg)))))
  exact ND.impI (ndIffMP (ND.weakenNil hiff2) hRC)

/-- General-position Replacement (`RepStmt`). -/
theorem repStmt : RepStmt := by
  intro Γ a b x y z R hab hax hay haz hbx hby hbz hxy hxz hyz hRb hRy hRbx hRbz
  obtain ⟨M, hM⟩ : ∃ M, M = a + b + x + y + z + R.freshVar := ⟨_, rfl⟩
  have hRu : ∀ v, M < v → R.usesVar v = false := fun v hv =>
    FOFormula.usesVar_of_ge_freshVar R (by omega)
  have hRf : ∀ v, M < v → R.hasFree v = false := fun v hv =>
    FOFormula.hasFree_eq_false_of_usesVar (hRu v hv)
  -- W1: freshen the binders of `R` above `M + 20`.
  have hR1iff : ND ZFAx [] (.iff R (FOFormula.freshAlpha (M + 20) R)) :=
    ND.freshAlpha_iff (M + 20) R
  have hR1hb : ∀ v, v < M + 20 → (FOFormula.freshAlpha (M + 20) R).hasBound v = false :=
    fun v hv => FOFormula.freshAlpha_hasBound_false (M + 20) v R hv
  have hR1u : ∀ v, v < M + 20 → R.hasFree v = false →
      (FOFormula.freshAlpha (M + 20) R).usesVar v = false :=
    fun v hv hf => FOFormula.freshAlpha_usesVar_false (M + 20) v R hv hf
  generalize FOFormula.freshAlpha (M + 20) R = R1 at hR1iff hR1hb hR1u
  have hR1_b : R1.usesVar b = false := hR1u b (by omega) (FOFormula.hasFree_eq_false_of_usesVar hRb)
  have hR1_y : R1.usesVar y = false := hR1u y (by omega) (FOFormula.hasFree_eq_false_of_usesVar hRy)
  have hR1_big : ∀ v, M < v → v < M + 20 → R1.usesVar v = false :=
    fun v h1 h2 => hR1u v h2 (hRf v h1)
  have hW1 := repShape_congr (Ax := ZFAx) a b x y z hR1iff
  -- W2: rename the binders `x, y, z, b` to `M+5, M+6, M+7, M+8`.
  have hA_x := ND.alphaRename_nil (Ax := ZFAx) (x := x) (y := M + 5)
    (φ := .ex y (.all z (.imp R1 (.eq z y))))
    (by simp [FOFormula.hasBound, natEq, hxy, hxz,
          hR1hb x (by omega)])
    (by
      have h1 : M + 5 ≠ y := by omega
      have h2 : M + 5 ≠ z := by omega
      simp [FOFormula.usesVar, natEq, h1, h2, hR1_big (M + 5) (by omega) (by omega)])
  have hsA1 : (FOFormula.ex y (.all z (.imp R1 (.eq z y)))).subst x (M + 5) =
      .ex y (.all z (.imp (R1.subst x (M + 5)) (.eq z y))) := by
    simp [FOFormula.subst, FOFormula.ex, FOFormula.not, Ne.symm hxy, Ne.symm hxz]
  rw [hsA1] at hA_x
  have hR1x_y : (R1.subst x (M + 5)).usesVar y = false :=
    FOFormula.usesVar_subst_ne (by omega) R1 hR1_y
  have hA_y := exAlphaNil (Ax := ZFAx) (x := y) (y := M + 6)
    (φ := .all z (.imp (R1.subst x (M + 5)) (.eq z y)))
    (by simp [FOFormula.hasBound, natEq, hyz, FOFormula.hasBound_subst, hR1hb y (by omega)])
    (by
      have h1 : M + 6 ≠ y := by omega
      have h2 : M + 6 ≠ z := by omega
      simp [FOFormula.usesVar, natEq, h1, h2,
        FOFormula.usesVar_subst_ne (show M + 6 ≠ M + 5 by omega) R1 (hR1_big (M +
          6) (by omega) (by omega))])
  have hsA2 : (FOFormula.all z (.imp (R1.subst x (M + 5)) (.eq z y))).subst y (M + 6) =
      .all z (.imp (R1.subst x (M + 5)) (.eq z (M + 6))) := by
    simp [FOFormula.subst, Ne.symm hyz, FOFormula.subst_noop (y := M + 6) _ hR1x_y]
  rw [hsA2] at hA_y
  have hA_z := ND.alphaRename_nil (Ax := ZFAx) (x := z) (y := M + 7)
    (φ := .imp (R1.subst x (M + 5)) (.eq z (M + 6)))
    (by simp [FOFormula.hasBound, FOFormula.hasBound_subst, hR1hb z (by omega)])
    (by
      have h1 : M + 7 ≠ z := by omega
      have h2 : M + 7 ≠ M + 6 := by omega
      simp [FOFormula.usesVar, natEq, h1,
        FOFormula.usesVar_subst_ne (show M + 7 ≠ M + 5 by omega) R1 (hR1_big (M +
          7) (by omega) (by omega))])
  have hsA3 : (FOFormula.imp (R1.subst x (M + 5)) (.eq z (M + 6))).subst z (M + 7) =
      .imp ((R1.subst x (M + 5)).subst z (M + 7)) (.eq (M + 7) (M + 6)) := by
    have h1 : M + 6 ≠ z := by omega
    simp [FOFormula.subst, h1]
  rw [hsA3] at hA_z
  have hA := ND.iffTrans hA_x (ND.allCongr_nil (ND.iffTrans hA_y (exCongrNil hA_z)))
  have hC_b := exAlphaNil (Ax := ZFAx) (x := b) (y := M + 8)
    (φ := .all z (.iff (.mem z b) (.ex x (.and (.mem x a) R1))))
    (by simp [FOFormula.hasBound, natEq,
          hbz, hbx, hR1hb b (by omega)])
    (by
      have h1 : M + 8 ≠ z := by omega
      have h2 : M + 8 ≠ b := by omega
      have h3 : M + 8 ≠ x := by omega
      have h4 : M + 8 ≠ a := by omega
      simp [FOFormula.usesVar, natEq,
        h1, h2, h3, h4, hR1_big (M + 8) (by omega) (by omega)])
  have hsC1 : (FOFormula.all z (.iff (.mem z b) (.ex x (.and (.mem x a) R1)))).subst b (M + 8) =
      .all z (.iff (.mem z (M + 8)) (.ex x (.and (.mem x a) R1))) := by
    simp [FOFormula.subst, FOFormula.iff, FOFormula.and, FOFormula.not, FOFormula.ex,
      Ne.symm hbz, Ne.symm hbx, hab, FOFormula.subst_noop (y := M + 8) _ hR1_b]
  rw [hsC1] at hC_b
  have hC_z := ND.alphaRename_nil (Ax := ZFAx) (x := z) (y := M + 7)
    (φ := .iff (.mem z (M + 8)) (.ex x (.and (.mem x a) R1)))
    (by simp [FOFormula.hasBound, natEq,
          Ne.symm hxz, hR1hb z (by omega)])
    (by
      have h1 : M + 7 ≠ z := by omega
      have h2 : M + 7 ≠ M + 8 := by omega
      have h3 : M + 7 ≠ x := by omega
      have h4 : M + 7 ≠ a := by omega
      simp [FOFormula.usesVar, natEq,
        h1, h3, h4, hR1_big (M + 7) (by omega) (by omega)])
  have hsC2 : (FOFormula.iff (.mem z (M + 8)) (.ex x (.and (.mem x a) R1))).subst z (M + 7) =
      .iff (.mem (M + 7) (M + 8)) (.ex x (.and (.mem x a) (R1.subst z (M + 7)))) := by
    have h1 : M + 8 ≠ z := by omega
    simp [FOFormula.subst, FOFormula.iff, FOFormula.and, FOFormula.not, FOFormula.ex, h1,
      hxz, haz]
  rw [hsC2] at hC_z
  have hC_x := exAlphaNil (Ax := ZFAx) (x := x) (y := M + 5)
    (φ := .and (.mem x a) (R1.subst z (M + 7)))
    (by simp [FOFormula.hasBound, FOFormula.hasBound_subst,
          hR1hb x (by omega)])
    (by
      have h1 : M + 5 ≠ x := by omega
      have h2 : M + 5 ≠ a := by omega
      simp [FOFormula.usesVar, natEq, h1, h2,
        FOFormula.usesVar_subst_ne (show M + 5 ≠ M + 7 by omega) R1 (hR1_big (M +
          5) (by omega) (by omega))])
  have hsC3 : (FOFormula.and (.mem x a) (R1.subst z (M + 7))).subst x (M + 5) =
      .and (.mem (M + 5) a) ((R1.subst x (M + 5)).subst z (M + 7)) := by
    have hcomm : (R1.subst z (M + 7)).subst x (M + 5) = (R1.subst x (M + 5)).subst z (M + 7) :=
      subst_comm (Ne.symm hxz) (show z ≠ M + 5 by omega) (show M + 7 ≠ x by omega) R1
    simp [FOFormula.subst, FOFormula.and, FOFormula.not, hax, hcomm]
  rw [hsC3] at hC_x
  have hC := ND.iffTrans hC_b
    (exCongrNil (ND.iffTrans hC_z (ND.allCongr_nil (iffCongrG (ND.iffRefl _) hC_x))))
  have hW2 : ND ZFAx [] (.iff (repShape a b x y z R1)
      (repShape a (M + 8) (M + 5) (M + 6) (M + 7) ((R1.subst x (M + 5)).subst z (M + 7)))) :=
    ND.impCongr hA hC
  -- W3: move `a` and the reserved variables `0..3` away, apply `rep_core`, move back.
  have hR2hb : ∀ v, v < M + 20 → ((R1.subst x (M + 5)).subst z (M + 7)).hasBound v = false := by
    intro v hv; rw [FOFormula.hasBound_subst, FOFormula.hasBound_subst]; exact hR1hb v hv
  have hR2u : ∀ v, M < v → v < M + 20 → v ≠ M + 5 → v ≠ M + 7 →
      ((R1.subst x (M + 5)).subst z (M + 7)).usesVar v = false := fun v h1 h2 h3 h4 =>
    FOFormula.usesVar_subst_ne h4 _ (FOFormula.usesVar_subst_ne h3 _ (hR1_big v h1 h2))
  generalize (R1.subst x (M + 5)).subst z (M + 7) = R2 at hW2 hR2hb hR2u
  have hS0u : ∀ v, M < v → v < M + 20 → v ≠ M + 5 → v ≠ M + 6 → v ≠ M + 7 → v ≠ M + 8 →
      (repShape a (M + 8) (M + 5) (M + 6) (M + 7) R2).usesVar v = false :=
        fun v h1 h2 h3 h4 h5 h6 =>
    repShape_usesVar_false _ _ _ _ _ _ _ (by omega) h6 h3 h4 h5 (hR2u v h1 h2 h3 h5)
  have hS0hb : ∀ v, v < M + 20 → v ≠ M + 5 → v ≠ M + 6 → v ≠ M + 7 → v ≠ M + 8 →
      ∀ (S : FOFormula), S.hasBound v = (repShape a (M + 8) (M + 5) (M + 6) (M + 7) R2).hasBound v →
      S.hasBound v = false := by
    intro v hv h3 h4 h5 h6 S hS
    rw [hS, repShape_hasBound]
    simp [natEq, h3, h4, h5, h6, hR2hb v hv]
  -- the moved formula
  let A := M + 14
  let G := M + 10
  have hcore : ND ZFAx [] (repShape A (M + 8) (M + 5) (M + 6) (M + 7)
      (((((R2.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).subst 3 (G + 3))) := by
    have hRa_hb : ∀ v, v < M + 20 →
        (((((R2.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).subst 3 (G + 3)).hasBound v
          = false := by
      intro v hv
      simp only [FOFormula.hasBound_subst]; exact hR2hb v hv
    apply rep_core A (M + 8) (M + 5) (M + 6) (M + 7) _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    · -- usesVar 0
      refine FOFormula.usesVar_subst_ne (by omega) _ (FOFormula.usesVar_subst_ne (by omega) _
        (FOFormula.usesVar_subst_ne (by omega) _ (FOFormula.usesVar_subst_self (by omega) _ ?_)))
      rw [FOFormula.hasBound_subst]; exact hR2hb 0 (by omega)
    · refine FOFormula.usesVar_subst_ne (by omega) _ (FOFormula.usesVar_subst_ne (by omega) _
        (FOFormula.usesVar_subst_self (by omega) _ ?_))
      simp only [FOFormula.hasBound_subst]; exact hR2hb 1 (by omega)
    · refine FOFormula.usesVar_subst_ne (by omega) _ (FOFormula.usesVar_subst_self (by omega) _ ?_)
      simp only [FOFormula.hasBound_subst]; exact hR2hb 2 (by omega)
    · refine FOFormula.usesVar_subst_self (by omega) _ ?_
      simp only [FOFormula.hasBound_subst]; exact hR2hb 3 (by omega)
    · -- usesVar (M + 8)
      refine FOFormula.usesVar_subst_ne (by omega) _ (FOFormula.usesVar_subst_ne (by omega) _
        (FOFormula.usesVar_subst_ne (by omega) _ (FOFormula.usesVar_subst_ne (by omega) _
          (FOFormula.usesVar_subst_ne (by omega) _ (hR2u (M +
            8) (by omega) (by omega) (by omega) (by omega))))))
    · refine FOFormula.usesVar_subst_ne (by omega) _ (FOFormula.usesVar_subst_ne (by omega) _
        (FOFormula.usesVar_subst_ne (by omega) _ (FOFormula.usesVar_subst_ne (by omega) _
          (FOFormula.usesVar_subst_ne (by omega) _ (hR2u (M +
            6) (by omega) (by omega) (by omega) (by omega))))))
    · exact hRa_hb (M + 5) (by omega)
    · exact hRa_hb (M + 7) (by omega)
    · exact hRa_hb A (by omega)
  -- rewrite `hcore` as successive substitutions of `S0`
  have e_a : (repShape a (M + 8) (M + 5) (M + 6) (M + 7) R2).subst a A =
      repShape A (M + 8) (M + 5) (M + 6) (M + 7) (R2.subst a A) := by
    rw [repShape_subst _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega), ite_eq_left rfl]
  have e_0 : (repShape A (M + 8) (M + 5) (M + 6) (M + 7) (R2.subst a A)).subst 0 G =
      repShape A (M + 8) (M + 5) (M + 6) (M + 7) ((R2.subst a A).subst 0 G) := by
    rw [repShape_subst _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      ite_eq_right (show A ≠ 0 by omega)]
  have e_1 : (repShape A (M + 8) (M + 5) (M + 6) (M + 7) ((R2.subst a A).subst 0 G)).subst 1 (G +
    1) =
      repShape A (M + 8) (M + 5) (M + 6) (M + 7) (((R2.subst a A).subst 0 G).subst 1 (G + 1)) := by
    rw [repShape_subst _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      ite_eq_right (show A ≠ 1 by omega)]
  have e_2 : (repShape A (M + 8) (M + 5) (M + 6) (M + 7)
      (((R2.subst a A).subst 0 G).subst 1 (G + 1))).subst 2 (G + 2) =
      repShape A (M + 8) (M + 5) (M + 6) (M + 7)
        ((((R2.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)) := by
    rw [repShape_subst _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      ite_eq_right (show A ≠ 2 by omega)]
  have e_3 : (repShape A (M + 8) (M + 5) (M + 6) (M + 7)
      ((((R2.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2))).subst 3 (G + 3) =
      repShape A (M + 8) (M + 5) (M + 6) (M + 7)
        (((((R2.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).subst 3 (G + 3)) := by
    rw [repShape_subst _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      ite_eq_right (show A ≠ 3 by omega)]
  rw [← e_3, ← e_2, ← e_1, ← e_0, ← e_a] at hcore
  generalize hS0 : repShape a (M + 8) (M + 5) (M + 6) (M + 7) R2 = S0 at hcore hS0u hS0hb
  -- usesVar facts on the intermediate formulas
  have hS0A : S0.usesVar A = false := by
    exact hS0u A (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hu : ∀ k, k < 4 → S0.usesVar (G + k) = false := fun k hk => by
    exact hS0u (G + k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hSa_u : ∀ k, k < 4 → (S0.subst a A).usesVar (G + k) = false := fun k hk =>
    FOFormula.usesVar_subst_ne (by omega) _ (hu k hk)
  have hS1_u : ∀ k, 1 ≤ k → k < 4 → ((S0.subst a A).subst 0 G).usesVar (G + k) = false :=
    fun k h1 h2 =>
    FOFormula.usesVar_subst_ne (by omega) _ (hSa_u k h2)
  have hS2_u : ∀ k, 2 ≤ k → k < 4 →
      (((S0.subst a A).subst 0 G).subst 1 (G + 1)).usesVar (G + k) = false := fun k h1 h2 =>
    FOFormula.usesVar_subst_ne (by omega) _ (hS1_u k (by omega) h2)
  have hS3_u : ((((S0.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).usesVar (G + 3) =
    false :=
    FOFormula.usesVar_subst_ne (by omega) _ (hS2_u 3 (by omega) (by omega))
  have hbS : ∀ v, v < M + 20 → v ≠ M + 5 → v ≠ M + 6 → v ≠ M + 7 → v ≠ M + 8 →
      (((((S0.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).subst 3 (G + 3)).hasBound v =
        false ∧
      ((((S0.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).hasBound v = false ∧
      (((S0.subst a A).subst 0 G).subst 1 (G + 1)).hasBound v = false ∧
      ((S0.subst a A).subst 0 G).hasBound v = false ∧
      (S0.subst a A).hasBound v = false := by
    intro v hv h3 h4 h5 h6
    have h0 := hS0hb v hv h3 h4 h5 h6 S0 rfl
    simp only [FOFormula.hasBound_subst]
    exact ⟨h0, h0, h0, h0, h0⟩
  -- back-substitution
  have b3 :=
    ndInst (Γ := []) (x := G + 3) (y := 3) (hbS (G +
    3) (by omega) (by omega) (by omega) (by omega) (by omega)).1
    (hbS 3 (by omega) (by omega) (by omega) (by omega) (by omega)).1 hcore
  rw [FOFormula.subst_subst_cancel _ hS3_u] at b3
  have b2 :=
    ndInst (Γ := []) (x := G + 2) (y := 2) (hbS (G +
    2) (by omega) (by omega) (by omega) (by omega) (by omega)).2.1
    (hbS 2 (by omega) (by omega) (by omega) (by omega) (by omega)).2.1 b3
  rw [FOFormula.subst_subst_cancel _ (hS2_u 2 (by omega) (by omega))] at b2
  have b1 :=
    ndInst (Γ := []) (x := G + 1) (y := 1) (hbS (G +
    1) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.1
    (hbS 1 (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.1 b2
  rw [FOFormula.subst_subst_cancel _ (hS1_u 1 (by omega) (by omega))] at b1
  have b0 :=
    ndInst (Γ := []) (x := G) (y := 0) (by simpa using (hbS G (by omega) (by omega) (by omega)
    (by omega) (by omega)).2.2.2.1)
    (hbS 0 (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.1 b1
  rw [FOFormula.subst_subst_cancel _ (by simpa using hSa_u 0 (by omega))] at b0
  have ba :=
    ndInst (Γ := []) (x := A) (y := a) (hbS A (by omega) (by omega) (by omega) (by omega)
    (by omega)).2.2.2.2
    (hbS a (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2 b0
  rw [FOFormula.subst_subst_cancel _ hS0A] at ba
  rw [← hS0] at ba
  exact ND.weakenNil (ndIffMPR hW1 (ndIffMPR hW2 ba))

end ConjectureMachines.Semantics.Zf173
