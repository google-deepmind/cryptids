/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.CGB2Core

/-!
# Constructive Set Operations in `ND CGB2Ax` (`Cryptids.Semantics.Zf173.CGB2SetOps`)

Pure `Init` + `FOLCore` + `CGB2Core` (no `Mathlib`, `Classical.choice`, or `sorry`;
`permitted_axioms ⊆ ["propext", "Quot.sound"]`) derivations inside `ND CGB2Ax` of:
- substitution-free quantifier rules (`allE_via_eq`, `exI_via_eq`),
- named pure-`{∈, =}` set predicates (`isSing`, `isPair`, `MemS`, etc.) with `hasFree`,
  intro, elim, and congruence lemmas,
- `G_B2` unpacking helpers (`hullB_elim`, `hullP_upper`, `hullP_closure`), and
- `M`-level set existence theorems (empty, singleton, pair, power, union superset).
-/

@[expose] public section

namespace ConjectureMachines.Zf173.Logic

/-! ## 1. Substitution-Free Equality-Driven Quantifier Rules -/

namespace ND

variable {Ax : FOFormula → Prop}

/-- Unrestricted universal instantiation via equality (`x` need not be non-bound in `φ`!). -/
theorem allE_via_eq {Γ : List FOFormula} {x y : Nat} {φ ψ : FOFormula}
    (heq : ND Ax [] (.imp (.eq x y) (.iff φ ψ)))
    (hψ : ψ.hasFree x = false)
    (h : ND Ax Γ (.all x φ)) : ND Ax Γ ψ := by
  have h1 : ND Ax [.all x φ] ψ :=
    exE_free
      (fun χ hχ => by
        cases hχ with
        | head => simp [FOFormula.hasFree]
        | tail _ ht => cases ht)
      hψ
      (b7 x y)
      (.impE (iffEL (.impE (weakenNil heq) hyp0)) (allE_same_any hyp1))
  exact .impE (weakenNil (.impI h1)) h

/-- Unrestricted existential introduction via equality (`x` need not be non-bound in `φ`!). -/
theorem exI_via_eq {Γ : List FOFormula} {x y : Nat} {φ ψ : FOFormula}
    (heq : ND Ax [] (.imp (.eq x y) (.iff φ ψ)))
    (hψ : ψ.hasFree x = false)
    (h : ND Ax Γ ψ) : ND Ax Γ (.ex x φ) := by
  refine notI (notE ?_ (weaken1 h))
  exact allE_via_eq (.impI (notCongr (.impE (weaken1 heq) hyp0)))
    (by simp [FOFormula.hasFree, hψ]) hyp0

/-- General `allE` when `x` may equal `y` (dispatches to `allE_same_any` or `allE_via_eq`). -/
theorem allE_any {Γ : List FOFormula} {x y : Nat} {φ ψ : FOFormula}
    (heq : ND Ax [] (.imp (.eq x y) (.iff φ ψ)))
    (hψ : x = y → φ = ψ)
    (hψ_ne : x ≠ y → ψ.hasFree x = false)
    (h : ND Ax Γ (.all x φ)) : ND Ax Γ ψ := by
  if hxy : x = y then
    rw [← hψ hxy]; exact allE_same_any h
  else
    exact allE_via_eq heq (hψ_ne hxy) h

theorem exI_any {Γ : List FOFormula} {x y : Nat} {φ ψ : FOFormula}
    (heq : ND Ax [] (.imp (.eq x y) (.iff φ ψ)))
    (hψ : x = y → φ = ψ)
    (hψ_ne : x ≠ y → ψ.hasFree x = false)
    (h : ND Ax Γ ψ) : ND Ax Γ (.ex x φ) := by
  if hxy : x = y then
    rw [← hψ hxy] at h; exact exI_same h
  else
    exact exI_via_eq heq (hψ_ne hxy) h

theorem hyp4 {Γ : List FOFormula} {a b c d φ : FOFormula} : ND Ax (a :: b :: c :: d :: φ :: Γ) φ :=
  weaken1 hyp3

theorem allCongr_free {Γ : List FOFormula} {x : Nat} {φ ψ : FOFormula}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree x = false) (h : ND Ax Γ (.iff φ ψ)) :
    ND Ax Γ (.iff (.all x φ) (.all x ψ)) :=
  allCongr (allI_free hΓ h)

theorem exCongr_free {Γ : List FOFormula} {x : Nat} {φ ψ : FOFormula}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree x = false) (h : ND Ax Γ (.iff φ ψ)) :
    ND Ax Γ (.iff (.ex x φ) (.ex x ψ)) :=
  exCongr (allI_free hΓ h)

theorem andCongr {Γ : List FOFormula} {φ₁ φ₂ ψ₁ ψ₂ : FOFormula}
    (h1 : ND Ax Γ (.iff φ₁ φ₂)) (h2 : ND Ax Γ (.iff ψ₁ ψ₂)) :
    ND Ax Γ (.iff (.and φ₁ ψ₁) (.and φ₂ ψ₂)) :=
  notCongr (impCongr h1 (notCongr h2))

theorem orCongr {Γ : List FOFormula} {φ₁ φ₂ ψ₁ ψ₂ : FOFormula}
    (h1 : ND Ax Γ (.iff φ₁ φ₂)) (h2 : ND Ax Γ (.iff ψ₁ ψ₂)) :
    ND Ax Γ (.iff (.or φ₁ ψ₁) (.or φ₂ ψ₂)) :=
  impCongr (notCongr h1) h2

theorem iffCongr {Γ : List FOFormula} {φ₁ φ₂ ψ₁ ψ₂ : FOFormula}
    (h1 : ND Ax Γ (.iff φ₁ φ₂)) (h2 : ND Ax Γ (.iff ψ₁ ψ₂)) :
    ND Ax Γ (.iff (.iff φ₁ ψ₁) (.iff φ₂ ψ₂)) :=
  andCongr (impCongr h1 h2) (impCongr h2 h1)

theorem eq_congr_iff {Γ : List FOFormula} {a₁ a₂ b₁ b₂ : Nat}
    (ha : ND Ax Γ (.eq a₁ a₂)) (hb : ND Ax Γ (.eq b₁ b₂)) :
    ND Ax Γ (.iff (.eq a₁ b₁) (.eq a₂ b₂)) :=
  iffI (.impI (eqTrans' (eqSymm (weaken1 ha)) (eqTrans' hyp0 (weaken1 hb))))
       (.impI (eqTrans' (weaken1 ha) (eqTrans' hyp0 (eqSymm (weaken1 hb)))))

theorem mem_congr_iff {Γ : List FOFormula} {a₁ a₂ b₁ b₂ : Nat}
    (ha : ND Ax Γ (.eq a₁ a₂)) (hb : ND Ax Γ (.eq b₁ b₂)) :
    ND Ax Γ (.iff (.mem a₁ b₁) (.mem a₂ b₂)) :=
  iffI (.impI (eqMemRE (weaken1 hb) (eqMemLE (weaken1 ha) hyp0)))
       (.impI (eqMemRE (eqSymm (weaken1 hb)) (eqMemLE (eqSymm (weaken1 ha)) hyp0)))

end ND

/-! ## 2. Named Pure-`{∈, =}` Set Predicates & Congruence/Intro/Elim API -/

/-- `e` is empty in `M`: `∀ z, ¬(z ∈ e)`. -/
def foEmpty (e : Nat) : FOFormula :=
  let z := e + 1
  .all z (.not (.mem z e))

/-- `a ⊆ b` in `M`: `∀ z, z ∈ a → z ∈ b`. -/
def foSubM (a b : Nat) : FOFormula :=
  let z := max a b + 1
  .all z (.imp (.mem z a) (.mem z b))

/-- `w = {x}` in `M`: `∀ z, z ∈ w ↔ z = x`. -/
def foSingM (w x : Nat) : FOFormula :=
  let z := max w x + 1
  .all z (.iff (.mem z w) (.eq z x))

/-- `p = {x, y}` in `M`: `∀ z, z ∈ p ↔ z = x ∨ z = y`. -/
def foPairM (p x y : Nat) : FOFormula :=
  let z := max p (max x y) + 1
  .all z (.iff (.mem z p) (.or (.eq z x) (.eq z y)))

/-- Kuratowski pair `p = {{x}, {x, y}}` in `M`. -/
def foKPairM (p x y : Nat) : FOFormula :=
  let a := max p (max x y) + 1
  let b := a + 1
  .ex a (.ex b (.and (foSingM a x) (.and (foPairM b x y) (foPairM p a b))))

/-- Singleton-encoded membership `x ∈_S y := ∃ w, isSing(w, x) ∧ w ∈ y`. -/
def foMemS (x y : Nat) : FOFormula :=
  let w := max x y + 1
  .ex w (.and (foSingM w x) (.mem w y))

/-! ### `hasFree` Lemmas for Set Predicates -/

@[simp] theorem hasFree_foEmpty (v e : Nat) : (foEmpty e).hasFree v = natEq v e := by
  simp only [foEmpty, FOFormula.hasFree, Bool.or_false]
  if h : v = e + 1 then
    subst h; simp [natEq_false_of_ne (show e + 1 ≠ e by omega)]
  else
    simp [natEq_false_of_ne h]

@[simp] theorem hasFree_foSubM (v a b : Nat) : (foSubM a b).hasFree v = (natEq v a || natEq v b) :=
  by
  simp only [foSubM, FOFormula.hasFree]
  if h : v = max a b + 1 then
    subst h; simp [natEq_false_of_ne (show max a b + 1 ≠ a by omega),
      natEq_false_of_ne (show max a b + 1 ≠ b by omega)]
  else
    simp [natEq_false_of_ne h]

@[simp] theorem hasFree_foSingM (v w x : Nat) :
    (foSingM w x).hasFree v = (natEq v w || natEq v x) := by
  simp only [foSingM, FOFormula.hasFree, Bool.or_false]
  if h : v = max w x + 1 then
    subst h; simp [natEq_false_of_ne (show max w x + 1 ≠ w by omega),
      natEq_false_of_ne (show max w x + 1 ≠ x by omega)]
  else
    simp only [natEq_false_of_ne h, Bool.not_false, Bool.true_and, Bool.false_or]
    cases natEq v w <;> cases natEq v x <;> rfl

@[simp] theorem hasFree_foPairM (v p x y : Nat) :
    (foPairM p x y).hasFree v = (natEq v p || (natEq v x || natEq v y)) := by
  simp only [foPairM, FOFormula.hasFree, Bool.or_false]
  if h : v = max p (max x y) + 1 then
    subst h
    simp [natEq_false_of_ne (show max p (max x y) + 1 ≠ p by omega),
      natEq_false_of_ne (show max p (max x y) + 1 ≠ x by omega),
      natEq_false_of_ne (show max p (max x y) + 1 ≠ y by omega)]
  else
    simp only [natEq_false_of_ne h, Bool.not_false, Bool.true_and, Bool.false_or]
    cases natEq v p <;> cases natEq v x <;> cases natEq v y <;> rfl

@[simp] theorem hasFree_foKPairM (v p x y : Nat) :
    (foKPairM p x y).hasFree v = (natEq v p || (natEq v x || natEq v y)) := by
  simp only [foKPairM, FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM, Bool.or_false]
  let a := max p (max x y) + 1
  let b := a + 1
  if hva : v = a then
    subst hva
    simp [a, natEq_false_of_ne (show max p (max x y) + 1 ≠ p by omega),
      natEq_false_of_ne (show max p (max x y) + 1 ≠ x by omega),
      natEq_false_of_ne (show max p (max x y) + 1 ≠ y by omega)]
  else if hvb : v = b then
    subst hvb
    simp [b, a, natEq_false_of_ne (show max p (max x y) + 1 + 1 ≠ p by omega),
      natEq_false_of_ne (show max p (max x y) + 1 + 1 ≠ x by omega),
      natEq_false_of_ne (show max p (max x y) + 1 + 1 ≠ y by omega)]
  else
    simp only [natEq_false_of_ne (show v ≠ max p (max x y) + 1 from hva),
      natEq_false_of_ne (show v ≠ max p (max x y) + 1 + 1 from hvb),
      Bool.not_false, Bool.true_and, Bool.false_or, Bool.or_false]
    cases natEq v p <;> cases natEq v x <;> cases natEq v y <;> rfl

@[simp] theorem hasFree_foMemS (v x y : Nat) : (foMemS x y).hasFree v = (natEq v x || natEq v y) :=
  by
  simp only [foMemS, FOFormula.hasFree, hasFree_foSingM, Bool.or_false]
  if hvw : v = max x y + 1 then
    subst hvw
    simp [natEq_false_of_ne (show max x y + 1 ≠ x by omega),
      natEq_false_of_ne (show max x y + 1 ≠ y by omega)]
  else
    simp only [natEq_false_of_ne hvw, Bool.not_false, Bool.true_and, Bool.false_or]

/-! ### Intro, Elim, and Congruence Rules for Set Predicates -/

section SetPredRules
variable {Ax : FOFormula → Prop}

theorem foEmpty_elim {Γ : List FOFormula} {e x : Nat}
    (he : ND Ax Γ (foEmpty e)) (hm : ND Ax Γ (.mem x e)) : ND Ax Γ .bot :=
  ND.notE
    (ND.allE_any (x := e + 1) (y := x) (φ := .not (.mem (e + 1) e)) (ψ := .not (.mem x e))
      (.impI (ND.notCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl e))))
      (fun h => by subst h; rfl)
      (fun hne => by simp [FOFormula.hasFree, natEq_false_of_ne hne,
        natEq_false_of_ne (show e + 1 ≠ e by omega)])
      he) hm

theorem foEmpty_intro {Γ : List FOFormula} {e z : Nat}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree z = false) (hze : z ≠ e)
    (h : ND Ax ((.mem z e) :: Γ) .bot) : ND Ax Γ (foEmpty e) := by
  have h1 : ND Ax Γ (.all z (.not (.mem z e))) := ND.allI_free hΓ (ND.notI h)
  if hz : z = e + 1 then
    subst hz; exact h1
  else
    have hren' := ND.alphaRename_nil (Ax := Ax) (x := z) (y := e + 1) (φ := .not (.mem z e)) rfl (by
      simp [FOFormula.usesVar, natEq_false_of_ne (Ne.symm hz),
        natEq_false_of_ne (show e + 1 ≠ e by omega)])
    have hsub : (FOFormula.not (.mem z e)).subst z (e + 1) = .not (.mem (e + 1) e) := by
      simp [FOFormula.subst, ite_eq_right (Ne.symm hze)]
    rw [hsub] at hren'
    exact .impE (ND.weakenNil (ND.iffEL hren')) h1

theorem foEmpty_congr {Γ : List FOFormula} {e₁ e₂ : Nat}
    (heq : ND Ax Γ (.eq e₁ e₂)) : ND Ax Γ (.iff (foEmpty e₁) (foEmpty e₂)) := by
  let z := max (max e₁ e₂) (FOFormula.freshVarList Γ) + 1
  have hzΓ : ∀ χ ∈ Γ, χ.hasFree z = false := fun χ hχ =>
    FOFormula.hasFree_eq_false_of_usesVar (FOFormula.usesVar_mem_of_ge_freshVarList (by omega) χ hχ)
  refine ND.iffI (.impI (foEmpty_intro (z := z) (fun χ hχ => ?_) (by omega) ?_))
                 (.impI (foEmpty_intro (z := z) (fun χ hχ => ?_) (by omega) ?_))
  · cases hχ with
    | head => simp [hasFree_foEmpty, natEq_false_of_ne (show z ≠ e₁ by omega)]
    | tail _ ht => exact hzΓ χ ht
  · exact foEmpty_elim ND.hyp1 (ND.eqMemRE (ND.eqSymm (ND.weaken1 (ND.weaken1 heq))) ND.hyp0)
  · cases hχ with
    | head => simp [hasFree_foEmpty, natEq_false_of_ne (show z ≠ e₂ by omega)]
    | tail _ ht => exact hzΓ χ ht
  · exact foEmpty_elim ND.hyp1 (ND.eqMemRE (ND.weaken1 (ND.weaken1 heq)) ND.hyp0)

theorem foSubM_elim {Γ : List FOFormula} {a b x : Nat}
    (hs : ND Ax Γ (foSubM a b)) (hm : ND Ax Γ (.mem x a)) : ND Ax Γ (.mem x b) := by
  let z := max a b + 1
  have h1 : ND Ax Γ ((FOFormula.imp (.mem z a) (.mem z b)).subst z x) :=
    ND.allE (x := z) (y := x) rfl rfl hs
  have hsub : (FOFormula.imp (.mem z a) (.mem z b)).subst z x = .imp (.mem x a) (.mem x b) := by
    simp [FOFormula.subst, ite_eq_right (show a ≠ z by omega), ite_eq_right (show b ≠ z by omega)]
  rw [hsub] at h1
  exact .impE h1 hm

theorem foSubM_intro {Γ : List FOFormula} {a b z : Nat}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree z = false) (hza : z ≠ a) (hzb : z ≠ b)
    (h : ND Ax ((.mem z a) :: Γ) (.mem z b)) : ND Ax Γ (foSubM a b) := by
  let w := max a b + 1
  have h1 : ND Ax Γ (.all z (.imp (.mem z a) (.mem z b))) := ND.allI_free hΓ (.impI h)
  if hzw : z = w then
    subst hzw; exact h1
  else
    have hren := ND.alphaRename_nil (Ax := Ax) (x := z) (y := w)
      (φ := .imp (.mem z a) (.mem z b)) rfl (by
        simp [FOFormula.usesVar, natEq_false_of_ne (Ne.symm hzw),
          natEq_false_of_ne (show w ≠ a by omega), natEq_false_of_ne (show w ≠ b by omega)])
    have hsub : (FOFormula.imp (.mem z a) (.mem z b)).subst z w = .imp (.mem w a) (.mem w b) := by
      simp [FOFormula.subst, ite_eq_right (Ne.symm hza), ite_eq_right (Ne.symm hzb)]
    rw [hsub] at hren
    exact .impE (ND.weakenNil (ND.iffEL hren)) h1

theorem foSubM_refl {Γ : List FOFormula} (a : Nat) : ND Ax Γ (foSubM a a) :=
  ND.weakenNil (foSubM_intro (z := a + 1) (fun _ h => by cases h) (by omega) (by omega) ND.hyp0)

theorem foSubM_of_empty {Γ : List FOFormula} {e a : Nat} (he : ND Ax Γ (foEmpty e)) :
    ND Ax Γ (foSubM e a) := by
  let z := max (max e a) (FOFormula.freshVarList Γ) + 1
  refine foSubM_intro (z := z) (fun χ hχ => FOFormula.hasFree_eq_false_of_usesVar
    (FOFormula.usesVar_mem_of_ge_freshVarList (by omega) χ hχ)) (by omega) (by omega) ?_
  exact ND.efqE (foEmpty_elim (ND.weaken1 he) ND.hyp0)

theorem foSubM_congr {Γ : List FOFormula} {a₁ a₂ b₁ b₂ : Nat}
    (ha : ND Ax Γ (.eq a₁ a₂)) (hb : ND Ax Γ (.eq b₁ b₂)) :
    ND Ax Γ (.iff (foSubM a₁ b₁) (foSubM a₂ b₂)) := by
  let z := max (max (max a₁ a₂) (max b₁ b₂)) (FOFormula.freshVarList Γ) + 1
  have hzΓ : ∀ χ ∈ Γ, χ.hasFree z = false := fun χ hχ =>
    FOFormula.hasFree_eq_false_of_usesVar (FOFormula.usesVar_mem_of_ge_freshVarList (by omega) χ hχ)
  refine ND.iffI (.impI (foSubM_intro (z := z) (fun χ hχ => ?_) (by omega) (by omega) ?_))
                 (.impI (foSubM_intro (z := z) (fun χ hχ => ?_) (by omega) (by omega) ?_))
  · cases hχ with
    | head =>
      simp [hasFree_foSubM, natEq_false_of_ne (show z ≠ a₁ by omega),
        natEq_false_of_ne (show z ≠ b₁ by omega)]
    | tail _ ht => exact hzΓ χ ht
  · exact ND.eqMemRE (ND.weaken1 (ND.weaken1 hb))
      (foSubM_elim ND.hyp1 (ND.eqMemRE (ND.eqSymm (ND.weaken1 (ND.weaken1 ha))) ND.hyp0))
  · cases hχ with
    | head =>
      simp [hasFree_foSubM, natEq_false_of_ne (show z ≠ a₂ by omega),
        natEq_false_of_ne (show z ≠ b₂ by omega)]
    | tail _ ht => exact hzΓ χ ht
  · exact ND.eqMemRE (ND.eqSymm (ND.weaken1 (ND.weaken1 hb)))
      (foSubM_elim ND.hyp1 (ND.eqMemRE (ND.weaken1 (ND.weaken1 ha)) ND.hyp0))

theorem foSingM_elim {Γ : List FOFormula} {w x z : Nat} (hs : ND Ax Γ (foSingM w x)) :
    ND Ax Γ (.iff (.mem z w) (.eq z x)) := by
  let u := max w x + 1
  have h1 : ND Ax Γ ((FOFormula.iff (.mem u w) (.eq u x)).subst u z) :=
    ND.allE (x := u) (y := z) rfl rfl hs
  have hsub : (FOFormula.iff (.mem u w) (.eq u x)).subst u z = .iff (.mem z w) (.eq z x) := by
    simp [FOFormula.subst,
      ite_eq_right (show w ≠ u by omega), ite_eq_right (show x ≠ u by omega)]
  rw [hsub] at h1
  exact h1

theorem foSingM_intro {Γ : List FOFormula} {w x z : Nat}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree z = false) (hzw : z ≠ w) (hzx : z ≠ x)
    (h : ND Ax Γ (.iff (.mem z w) (.eq z x))) : ND Ax Γ (foSingM w x) := by
  let u := max w x + 1
  have h1 : ND Ax Γ (.all z (.iff (.mem z w) (.eq z x))) := ND.allI_free hΓ h
  if hzu : z = u then
    subst hzu; exact h1
  else
    have hren := ND.alphaRename_nil (Ax := Ax) (x := z) (y := u)
      (φ := .iff (.mem z w) (.eq z x)) rfl (by
        simp [FOFormula.usesVar,
          natEq_false_of_ne (Ne.symm hzu), natEq_false_of_ne (show u ≠ w by omega),
          natEq_false_of_ne (show u ≠ x by omega)])
    have hsub : (FOFormula.iff (.mem z w) (.eq z x)).subst z u = .iff (.mem u w) (.eq u x) := by
      simp [FOFormula.subst,
        ite_eq_right (Ne.symm hzw), ite_eq_right (Ne.symm hzx)]
    rw [hsub] at hren
    exact .impE (ND.weakenNil (ND.iffEL hren)) h1

theorem foSingM_mem_self {Γ : List FOFormula} {w x : Nat} (hs : ND Ax Γ (foSingM w x)) :
    ND Ax Γ (.mem x w) :=
  .impE (ND.iffER (foSingM_elim hs)) (.eqRefl x)

theorem foSingM_eq_of_mem {Γ : List FOFormula} {w x z : Nat}
    (hs : ND Ax Γ (foSingM w x)) (hm : ND Ax Γ (.mem z w)) : ND Ax Γ (.eq z x) :=
  .impE (ND.iffEL (foSingM_elim hs)) hm

theorem foSingM_mem_of_eq {Γ : List FOFormula} {w x z : Nat}
    (hs : ND Ax Γ (foSingM w x)) (he : ND Ax Γ (.eq z x)) : ND Ax Γ (.mem z w) :=
  .impE (ND.iffER (foSingM_elim hs)) he

theorem foSingM_uniq_elem {Γ : List FOFormula} {w x y : Nat}
    (h1 : ND Ax Γ (foSingM w x)) (h2 : ND Ax Γ (foSingM w y)) : ND Ax Γ (.eq x y) :=
  foSingM_eq_of_mem h2 (foSingM_mem_self h1)

theorem foSingM_ne_empty {Γ : List FOFormula} {w x e : Nat}
    (hs : ND Ax Γ (foSingM w x)) (he : ND Ax Γ (foEmpty e)) (heq : ND Ax Γ (.eq w e)) :
    ND Ax Γ .bot :=
  foEmpty_elim he (ND.eqMemRE heq (foSingM_mem_self hs))

theorem foSubM_of_sing {Γ : List FOFormula} {w x a : Nat}
    (hs : ND Ax Γ (foSingM w x)) (hm : ND Ax Γ (.mem x a)) : ND Ax Γ (foSubM w a) := by
  let z := max (max (max w x) a) (FOFormula.freshVarList Γ) + 1
  refine foSubM_intro (z := z) (fun χ hχ => FOFormula.hasFree_eq_false_of_usesVar
    (FOFormula.usesVar_mem_of_ge_freshVarList (by omega) χ hχ)) (by omega) (by omega) ?_
  have hzx : ND Ax ((.mem z w) :: Γ) (.eq z x) := foSingM_eq_of_mem (ND.weaken1 hs) ND.hyp0
  exact ND.eqMemLE (ND.eqSymm hzx) (ND.weaken1 hm)

theorem foSingM_congr {Γ : List FOFormula} {w₁ w₂ x₁ x₂ : Nat}
    (hw : ND Ax Γ (.eq w₁ w₂)) (hx : ND Ax Γ (.eq x₁ x₂)) :
    ND Ax Γ (.iff (foSingM w₁ x₁) (foSingM w₂ x₂)) := by
  let z := max (max (max w₁ w₂) (max x₁ x₂)) (FOFormula.freshVarList Γ) + 1
  have hzΓ : ∀ χ ∈ Γ, χ.hasFree z = false := fun χ hχ =>
    FOFormula.hasFree_eq_false_of_usesVar (FOFormula.usesVar_mem_of_ge_freshVarList (by omega) χ hχ)
  refine ND.iffI (.impI (foSingM_intro (z := z) (fun χ hχ => ?_) (by omega) (by omega) ?_))
                 (.impI (foSingM_intro (z := z) (fun χ hχ => ?_) (by omega) (by omega) ?_))
  · cases hχ with
    | head =>
      simp [hasFree_foSingM, natEq_false_of_ne (show z ≠ w₁ by omega),
        natEq_false_of_ne (show z ≠ x₁ by omega)]
    | tail _ ht => exact hzΓ χ ht
  · exact ND.iffTrans (ND.mem_congr_iff (.eqRefl z) (ND.eqSymm (ND.weaken1 hw)))
      (ND.iffTrans (foSingM_elim ND.hyp0) (ND.eq_congr_iff (.eqRefl z) (ND.weaken1 hx)))
  · cases hχ with
    | head =>
      simp [hasFree_foSingM, natEq_false_of_ne (show z ≠ w₂ by omega),
        natEq_false_of_ne (show z ≠ x₂ by omega)]
    | tail _ ht => exact hzΓ χ ht
  · exact ND.iffTrans (ND.mem_congr_iff (.eqRefl z) (ND.weaken1 hw))
      (ND.iffTrans (foSingM_elim ND.hyp0) (ND.eq_congr_iff (.eqRefl z) (ND.eqSymm (ND.weaken1 hx))))

theorem foPairM_elim {Γ : List FOFormula} {p x y z : Nat} (hp : ND Ax Γ (foPairM p x y)) :
    ND Ax Γ (.iff (.mem z p) (.or (.eq z x) (.eq z y))) := by
  let u := max p (max x y) + 1
  have h1 : ND Ax Γ ((FOFormula.iff (.mem u p) (.or (.eq u x) (.eq u y))).subst u z) :=
    ND.allE (x := u) (y := z) rfl rfl hp
  have hsub : (FOFormula.iff (.mem u p) (.or (.eq u x) (.eq u y))).subst u z =
      .iff (.mem z p) (.or (.eq z x) (.eq z y)) := by
    simp [FOFormula.subst,
      ite_eq_right (show p ≠ u by omega), ite_eq_right (show x ≠ u by omega),
        ite_eq_right (show y ≠ u by omega)]
  rw [hsub] at h1
  exact h1

theorem foPairM_intro {Γ : List FOFormula} {p x y z : Nat}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree z = false) (hzp : z ≠ p) (hzx : z ≠ x) (hzy : z ≠ y)
    (h : ND Ax Γ (.iff (.mem z p) (.or (.eq z x) (.eq z y)))) : ND Ax Γ (foPairM p x y) := by
  let u := max p (max x y) + 1
  have h1 : ND Ax Γ (.all z (.iff (.mem z p) (.or (.eq z x) (.eq z y)))) := ND.allI_free hΓ h
  if hzu : z = u then
    subst hzu; exact h1
  else
    have hren := ND.alphaRename_nil (Ax := Ax) (x := z) (y := u)
      (φ := .iff (.mem z p) (.or (.eq z x) (.eq z y))) rfl (by
        simp [FOFormula.usesVar,
          natEq_false_of_ne (Ne.symm hzu), natEq_false_of_ne (show u ≠ p by omega),
          natEq_false_of_ne (show u ≠ x by omega), natEq_false_of_ne (show u ≠ y by omega)])
    have hsub : (FOFormula.iff (.mem z p) (.or (.eq z x) (.eq z y))).subst z u =
        .iff (.mem u p) (.or (.eq u x) (.eq u y)) := by
      simp [FOFormula.subst,
        ite_eq_right (Ne.symm hzp), ite_eq_right (Ne.symm hzx), ite_eq_right (Ne.symm hzy)]
    rw [hsub] at hren
    exact .impE (ND.weakenNil (ND.iffEL hren)) h1

theorem foPairM_mem_left {Γ : List FOFormula} {p x y : Nat} (hp : ND Ax Γ (foPairM p x y)) :
    ND Ax Γ (.mem x p) :=
  .impE (ND.iffER (foPairM_elim hp)) (ND.orIL (.eqRefl x))

theorem foPairM_mem_right {Γ : List FOFormula} {p x y : Nat} (hp : ND Ax Γ (foPairM p x y)) :
    ND Ax Γ (.mem y p) :=
  .impE (ND.iffER (foPairM_elim hp)) (ND.orIR (.eqRefl y))

theorem foPairM_congr {Γ : List FOFormula} {p₁ p₂ x₁ x₂ y₁ y₂ : Nat}
    (hp : ND Ax Γ (.eq p₁ p₂)) (hx : ND Ax Γ (.eq x₁ x₂)) (hy : ND Ax Γ (.eq y₁ y₂)) :
    ND Ax Γ (.iff (foPairM p₁ x₁ y₁) (foPairM p₂ x₂ y₂)) := by
  let z := max (max (max p₁ p₂) (max x₁ x₂)) (max (max y₁ y₂) (FOFormula.freshVarList Γ)) + 1
  have hzΓ : ∀ χ ∈ Γ, χ.hasFree z = false := fun χ hχ =>
    FOFormula.hasFree_eq_false_of_usesVar (FOFormula.usesVar_mem_of_ge_freshVarList (by omega) χ hχ)
  refine ND.iffI (.impI (foPairM_intro (z := z) (fun χ hχ => ?_) (by omega) (by omega)
    (by omega) ?_))
                 (.impI (foPairM_intro (z := z) (fun χ hχ => ?_) (by omega) (by omega)
                   (by omega) ?_))
  · cases hχ with
    | head => simp [hasFree_foPairM, natEq_false_of_ne (show z ≠ p₁ by omega),
        natEq_false_of_ne (show z ≠ x₁ by omega), natEq_false_of_ne (show z ≠ y₁ by omega)]
    | tail _ ht => exact hzΓ χ ht
  · exact ND.iffTrans (ND.mem_congr_iff (.eqRefl z) (ND.eqSymm (ND.weaken1 hp)))
      (ND.iffTrans (foPairM_elim ND.hyp0)
        (ND.orCongr (ND.eq_congr_iff (.eqRefl z) (ND.weaken1 hx))
                    (ND.eq_congr_iff (.eqRefl z) (ND.weaken1 hy))))
  · cases hχ with
    | head => simp [hasFree_foPairM, natEq_false_of_ne (show z ≠ p₂ by omega),
        natEq_false_of_ne (show z ≠ x₂ by omega), natEq_false_of_ne (show z ≠ y₂ by omega)]
    | tail _ ht => exact hzΓ χ ht
  · exact ND.iffTrans (ND.mem_congr_iff (.eqRefl z) (ND.weaken1 hp))
      (ND.iffTrans (foPairM_elim ND.hyp0)
        (ND.orCongr (ND.eq_congr_iff (.eqRefl z) (ND.eqSymm (ND.weaken1 hx)))
                    (ND.eq_congr_iff (.eqRefl z) (ND.eqSymm (ND.weaken1 hy)))))

theorem foKPairM_intro {Γ : List FOFormula} {p x y a b : Nat}
    (ha : ND Ax Γ (foSingM a x)) (hb : ND Ax Γ (foPairM b x y)) (hp : ND Ax Γ (foPairM p a b)) :
    ND Ax Γ (foKPairM p x y) := by
  let a' := max p (max x y) + 1
  let b' := a' + 1
  let u := max (max a' b') (max a b) + 1
  let v := u + 1
  have h1 : ND Ax [.and (foSingM a x) (.and (foPairM b x y) (foPairM p a b))]
      (.ex u (.ex v (.and (foSingM u x) (.and (foPairM v x y) (foPairM p u v))))) := by
    have hv : ND Ax [.and (foSingM a x) (.and (foPairM b x y) (foPairM p a b))]
        (.ex v (.and (foSingM a x) (.and (foPairM v x y) (foPairM p a v)))) :=
      ND.exI_via_eq (x := v) (y := b)
        (.impI (ND.andCongr (ND.iffRefl _) (ND.andCongr (foPairM_congr ND.hyp0 (.eqRefl x)
          (.eqRefl y))
          (foPairM_congr (.eqRefl p) (.eqRefl a) ND.hyp0))))
        (by simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
              natEq_false_of_ne (show v ≠ a by omega), natEq_false_of_ne (show v ≠ b by omega),
              natEq_false_of_ne (show v ≠ p by omega), natEq_false_of_ne (show v ≠ x by omega),
              natEq_false_of_ne (show v ≠ y by omega)])
        ND.hyp0
    refine ND.exI_via_eq (x := u) (y := a) (.impI (ND.exCongr_free (fun χ hχ => ?_) ?_)) ?_ hv
    · cases hχ with
      | head => simp [FOFormula.hasFree, natEq_false_of_ne (show v ≠ u by omega),
          natEq_false_of_ne (show v ≠ a by omega)]
      | tail _ ht => cases ht
    · exact ND.andCongr (foSingM_congr ND.hyp0 (.eqRefl x))
        (ND.andCongr (ND.iffRefl _) (foPairM_congr (.eqRefl p) ND.hyp0 (.eqRefl v)))
    · simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
        natEq_false_of_ne (show u ≠ a by omega), natEq_false_of_ne (show u ≠ v by omega),
        natEq_false_of_ne (show u ≠ p by omega), natEq_false_of_ne (show u ≠ x by omega),
        natEq_false_of_ne (show u ≠ y by omega)]
  have h2 : ND Ax [.and (foSingM a x) (.and (foPairM b x y) (foPairM p a b))] (foKPairM p x y) := by
    refine ND.exE_free (fun χ hχ => ?_) ?_ h1 ?_
    · cases hχ with
      | head => simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
          natEq_false_of_ne (show u ≠ a by omega), natEq_false_of_ne (show u ≠ b by omega),
          natEq_false_of_ne (show u ≠ p by omega), natEq_false_of_ne (show u ≠ x by omega),
          natEq_false_of_ne (show u ≠ y by omega)]
      | tail _ ht => cases ht
    · simp [hasFree_foKPairM, natEq_false_of_ne (show u ≠ p by omega),
        natEq_false_of_ne (show u ≠ x by omega), natEq_false_of_ne (show u ≠ y by omega)]
    · refine ND.exE_free (fun χ hχ => ?_) ?_ ND.hyp0 ?_
      · cases hχ with
        | head => simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
            natEq_false_of_ne (show v ≠ u by omega), natEq_false_of_ne (show v ≠ p by omega),
            natEq_false_of_ne (show v ≠ x by omega), natEq_false_of_ne (show v ≠ y by omega)]
        | tail _ ht =>
          cases ht with
          | head => simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
              natEq_false_of_ne (show v ≠ a by omega), natEq_false_of_ne (show v ≠ b by omega),
              natEq_false_of_ne (show v ≠ p by omega), natEq_false_of_ne (show v ≠ x by omega),
              natEq_false_of_ne (show v ≠ y by omega)]
          | tail _ ht2 => cases ht2
      · simp [hasFree_foKPairM, natEq_false_of_ne (show v ≠ p by omega),
          natEq_false_of_ne (show v ≠ x by omega), natEq_false_of_ne (show v ≠ y by omega)]
      · have hb' : ND Ax [.and (foSingM u x) (.and (foPairM v x y) (foPairM p u v)),
            .ex v (.and (foSingM u x) (.and (foPairM v x y) (foPairM p u v))),
            .and (foSingM a x) (.and (foPairM b x y) (foPairM p a b))]
            (.ex b' (.and (foSingM u x) (.and (foPairM b' x y) (foPairM p u b')))) :=
          ND.exI_via_eq (x := b') (y := v)
            (.impI (ND.andCongr (ND.iffRefl _) (ND.andCongr (foPairM_congr ND.hyp0 (.eqRefl x)
              (.eqRefl y))
              (foPairM_congr (.eqRefl p) (.eqRefl u) ND.hyp0))))
            (by simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
                  natEq_false_of_ne (show b' ≠ u by omega),
                    natEq_false_of_ne (show b' ≠ v by omega),
                  natEq_false_of_ne (show b' ≠ p by omega),
                    natEq_false_of_ne (show b' ≠ x by omega),
                  natEq_false_of_ne (show b' ≠ y by omega)])
            ND.hyp0
        change ND Ax _ (.ex a' (.ex b' (.and (foSingM a' x) (.and (foPairM b' x y)
          (foPairM p a' b')))))
        refine ND.exI_via_eq (x := a') (y := u) (.impI (ND.exCongr_free (fun χ hχ => ?_) ?_)) ?_ hb'
        · cases hχ with
          | head => simp [FOFormula.hasFree, natEq_false_of_ne (show b' ≠ a' by omega),
              natEq_false_of_ne (show b' ≠ u by omega)]
          | tail _ ht => cases ht
        · exact ND.andCongr (foSingM_congr ND.hyp0 (.eqRefl x))
            (ND.andCongr (ND.iffRefl _) (foPairM_congr (.eqRefl p) ND.hyp0 (.eqRefl b')))
        · simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
            natEq_false_of_ne (show a' ≠ u by omega), natEq_false_of_ne (show a' ≠ b' by omega),
            natEq_false_of_ne (show a' ≠ p by omega), natEq_false_of_ne (show a' ≠ x by omega),
            natEq_false_of_ne (show a' ≠ y by omega)]
  exact .impE (ND.weakenNil (.impI h2)) (ND.andI ha (ND.andI hb hp))

theorem foKPairM_elim {Γ : List FOFormula} {p x y a b : Nat} {θ : FOFormula}
    (hΓa : ∀ χ ∈ Γ, χ.hasFree a = false) (hΓb : ∀ χ ∈ Γ, χ.hasFree b = false)
    (hθa : θ.hasFree a = false) (hθb : θ.hasFree b = false)
    (hab : a ≠ b) (hap : a ≠ p) (hax : a ≠ x) (hay : a ≠ y)
    (hbp : b ≠ p) (hbx : b ≠ x) (hby : b ≠ y)
    (hkp : ND Ax Γ (foKPairM p x y))
    (hbody : ND Ax ((.and (foSingM a x) (.and (foPairM b x y) (foPairM p a b))) :: Γ) θ) :
    ND Ax Γ θ := by
  let a' := max p (max x y) + 1
  let b' := a' + 1
  have h1 :
    ND Ax [foKPairM p x y] (.ex a (.ex b (.and (foSingM a x) (.and (foPairM b x y)
    (foPairM p a b))))) := by
    let u := max (max a' b') (max a b) + 1
    let v := u + 1
    have huv :
      ND Ax [foKPairM p x y] (.ex u (.ex v (.and (foSingM u x) (.and (foPairM v x y)
      (foPairM p u v))))) := by
      have ha'f : (foKPairM p x y).hasFree a' = false := by
        simp [hasFree_foKPairM, natEq_false_of_ne (show a' ≠ p by omega),
          natEq_false_of_ne (show a' ≠ x by omega), natEq_false_of_ne (show a' ≠ y by omega)]
      have hkp0 :
        ND Ax [foKPairM p x y] (.ex a' (.ex b' (.and (foSingM a' x) (.and (foPairM b' x y)
        (foPairM p a' b'))))) :=
        ND.hyp0
      refine ND.exE_free (fun χ hχ => by cases hχ with | head => exact ha'f | tail _ ht => cases ht)
        (by simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
              natEq_false_of_ne (show a' ≠ u by omega), natEq_false_of_ne (show a' ≠ v by omega),
              natEq_false_of_ne (show a' ≠ p by omega), natEq_false_of_ne (show a' ≠ x by omega),
              natEq_false_of_ne (show a' ≠ y by omega)]) hkp0 ?_
      refine ND.exE_free (fun χ hχ => ?_)
        (by simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
              natEq_false_of_ne (show b' ≠ u by omega), natEq_false_of_ne (show b' ≠ v by omega),
              natEq_false_of_ne (show b' ≠ p by omega), natEq_false_of_ne (show b' ≠ x by omega),
              natEq_false_of_ne (show b' ≠ y by omega)]) ND.hyp0 ?_
      · cases hχ with
        | head => simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
            natEq_false_of_ne (show b' ≠ a' by omega), natEq_false_of_ne (show b' ≠ p by omega),
            natEq_false_of_ne (show b' ≠ x by omega), natEq_false_of_ne (show b' ≠ y by omega)]
        | tail _ ht => cases ht with
          | head => simp [hasFree_foKPairM, natEq_false_of_ne (show b' ≠ p by omega),
              natEq_false_of_ne (show b' ≠ x by omega), natEq_false_of_ne (show b' ≠ y by omega)]
          | tail _ ht2 => cases ht2
      · have hv : ND Ax [.and (foSingM a' x) (.and (foPairM b' x y) (foPairM p a' b')),
            .ex b' (.and (foSingM a' x) (.and (foPairM b' x y) (foPairM p a' b'))),
            foKPairM p x y]
            (.ex v (.and (foSingM a' x) (.and (foPairM v x y) (foPairM p a' v)))) :=
          ND.exI_via_eq (x := v) (y := b')
            (.impI (ND.andCongr (ND.iffRefl _) (ND.andCongr (foPairM_congr ND.hyp0 (.eqRefl x)
              (.eqRefl y))
              (foPairM_congr (.eqRefl p) (.eqRefl a') ND.hyp0))))
            (by simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
                  natEq_false_of_ne (show v ≠ a' by omega),
                    natEq_false_of_ne (show v ≠ b' by omega),
                  natEq_false_of_ne (show v ≠ p by omega), natEq_false_of_ne (show v ≠ x by omega),
                  natEq_false_of_ne (show v ≠ y by omega)])
            ND.hyp0
        refine ND.exI_via_eq (x := u) (y := a') (.impI (ND.exCongr_free (fun χ hχ => ?_) ?_)) ?_ hv
        · cases hχ with
          | head => simp [FOFormula.hasFree, natEq_false_of_ne (show v ≠ u by omega),
              natEq_false_of_ne (show v ≠ a' by omega)]
          | tail _ ht => cases ht
        · exact ND.andCongr (foSingM_congr ND.hyp0 (.eqRefl x))
            (ND.andCongr (ND.iffRefl _) (foPairM_congr (.eqRefl p) ND.hyp0 (.eqRefl v)))
        · simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
            natEq_false_of_ne (show u ≠ a' by omega), natEq_false_of_ne (show u ≠ v by omega),
            natEq_false_of_ne (show u ≠ p by omega), natEq_false_of_ne (show u ≠ x by omega),
            natEq_false_of_ne (show u ≠ y by omega)]
    refine ND.exE_free (fun χ hχ => ?_) ?_ huv ?_
    · cases hχ with
      | head => simp [hasFree_foKPairM, natEq_false_of_ne (show u ≠ p by omega),
          natEq_false_of_ne (show u ≠ x by omega), natEq_false_of_ne (show u ≠ y by omega)]
      | tail _ ht => cases ht
    · simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
        natEq_false_of_ne (show u ≠ a by omega), natEq_false_of_ne (show u ≠ b by omega),
        natEq_false_of_ne (show u ≠ p by omega), natEq_false_of_ne (show u ≠ x by omega),
        natEq_false_of_ne (show u ≠ y by omega)]
    · refine ND.exE_free (fun χ hχ => ?_) ?_ ND.hyp0 ?_
      · cases hχ with
        | head => simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
            natEq_false_of_ne (show v ≠ u by omega), natEq_false_of_ne (show v ≠ p by omega),
            natEq_false_of_ne (show v ≠ x by omega), natEq_false_of_ne (show v ≠ y by omega)]
        | tail _ ht => cases ht with
          | head => simp [hasFree_foKPairM, natEq_false_of_ne (show v ≠ p by omega),
              natEq_false_of_ne (show v ≠ x by omega), natEq_false_of_ne (show v ≠ y by omega)]
          | tail _ ht2 => cases ht2
      · simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
          natEq_false_of_ne (show v ≠ a by omega), natEq_false_of_ne (show v ≠ b by omega),
          natEq_false_of_ne (show v ≠ p by omega), natEq_false_of_ne (show v ≠ x by omega),
          natEq_false_of_ne (show v ≠ y by omega)]
      · have hb : ND Ax [.and (foSingM u x) (.and (foPairM v x y) (foPairM p u v)),
            .ex v (.and (foSingM u x) (.and (foPairM v x y) (foPairM p u v))),
            foKPairM p x y]
            (.ex b (.and (foSingM u x) (.and (foPairM b x y) (foPairM p u b)))) :=
          ND.exI_via_eq (x := b) (y := v)
            (.impI (ND.andCongr (ND.iffRefl _) (ND.andCongr (foPairM_congr ND.hyp0 (.eqRefl x)
              (.eqRefl y))
              (foPairM_congr (.eqRefl p) (.eqRefl u) ND.hyp0))))
            (by simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
                  natEq_false_of_ne (show b ≠ u by omega), natEq_false_of_ne (show b ≠ v by omega),
                  natEq_false_of_ne hbp, natEq_false_of_ne hbx, natEq_false_of_ne hby])
            ND.hyp0
        refine ND.exI_via_eq (x := a) (y := u) (.impI (ND.exCongr_free (fun χ hχ => ?_) ?_)) ?_ hb
        · cases hχ with
          | head => simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hab),
              natEq_false_of_ne (show b ≠ u by omega)]
          | tail _ ht => cases ht
        · exact ND.andCongr (foSingM_congr ND.hyp0 (.eqRefl x))
            (ND.andCongr (ND.iffRefl _) (foPairM_congr (.eqRefl p) ND.hyp0 (.eqRefl b)))
        · simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
            natEq_false_of_ne (show a ≠ u by omega), natEq_false_of_ne hab,
            natEq_false_of_ne hap, natEq_false_of_ne hax, natEq_false_of_ne hay]
  have hexab :
    ND Ax Γ (.ex a (.ex b (.and (foSingM a x) (.and (foPairM b x y) (foPairM p a b))))) :=
    .impE (ND.weakenNil (.impI h1)) hkp
  refine ND.exE_free hΓa hθa hexab ?_
  refine ND.exE_free (fun χ hχ => ?_) hθb ND.hyp0 ?_
  · cases hχ with
    | head => simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
        natEq_false_of_ne (Ne.symm hab), natEq_false_of_ne hbp, natEq_false_of_ne hbx,
          natEq_false_of_ne hby]
    | tail _ ht => exact hΓb χ ht
  · exact ND.weaken (fun χ hχ => by
      cases hχ with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (List.Mem.tail _ ht)) hbody

theorem foKPairM_congr {Γ : List FOFormula} {p₁ p₂ x₁ x₂ y₁ y₂ : Nat}
    (hp : ND Ax Γ (.eq p₁ p₂)) (hx : ND Ax Γ (.eq x₁ x₂)) (hy : ND Ax Γ (.eq y₁ y₂)) :
    ND Ax Γ (.iff (foKPairM p₁ x₁ y₁) (foKPairM p₂ x₂ y₂)) := by
  let a := max (max (max p₁ p₂) (max x₁ x₂)) (max (max y₁ y₂) (FOFormula.freshVarList Γ)) + 1
  let b := a + 1
  have haΓ : ∀ χ ∈ Γ, χ.hasFree a = false := fun χ hχ =>
    FOFormula.hasFree_eq_false_of_usesVar (FOFormula.usesVar_mem_of_ge_freshVarList (by omega) χ hχ)
  have hbΓ : ∀ χ ∈ Γ, χ.hasFree b = false := fun χ hχ =>
    FOFormula.hasFree_eq_false_of_usesVar (FOFormula.usesVar_mem_of_ge_freshVarList (by omega) χ hχ)
  refine ND.iffI (.impI ?_) (.impI ?_)
  · refine foKPairM_elim (a := a) (b := b)
      (fun χ hχ => by cases hχ with
        | head => simp [hasFree_foKPairM, natEq_false_of_ne (show a ≠ p₁ by omega),
            natEq_false_of_ne (show a ≠ x₁ by omega), natEq_false_of_ne (show a ≠ y₁ by omega)]
        | tail _ ht => exact haΓ χ ht)
      (fun χ hχ => by cases hχ with
        | head => simp [hasFree_foKPairM, natEq_false_of_ne (show b ≠ p₁ by omega),
            natEq_false_of_ne (show b ≠ x₁ by omega), natEq_false_of_ne (show b ≠ y₁ by omega)]
        | tail _ ht => exact hbΓ χ ht)
      (by simp [hasFree_foKPairM, natEq_false_of_ne (show a ≠ p₂ by omega),
            natEq_false_of_ne (show a ≠ x₂ by omega), natEq_false_of_ne (show a ≠ y₂ by omega)])
      (by simp [hasFree_foKPairM, natEq_false_of_ne (show b ≠ p₂ by omega),
            natEq_false_of_ne (show b ≠ x₂ by omega), natEq_false_of_ne (show b ≠ y₂ by omega)])
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ND.hyp0 ?_
    exact foKPairM_intro
      (.impE (ND.iffEL (foSingM_congr (.eqRefl a) (ND.weaken1 (ND.weaken1 hx)))) (ND.andEL ND.hyp0))
      (.impE (ND.iffEL (foPairM_congr (.eqRefl b) (ND.weaken1 (ND.weaken1 hx)) (ND.weaken1
        (ND.weaken1 hy))))
        (ND.andEL (ND.andER ND.hyp0)))
      (.impE (ND.iffEL (foPairM_congr (ND.weaken1 (ND.weaken1 hp)) (.eqRefl a) (.eqRefl b)))
        (ND.andER (ND.andER ND.hyp0)))
  · refine foKPairM_elim (a := a) (b := b)
      (fun χ hχ => by cases hχ with
        | head => simp [hasFree_foKPairM, natEq_false_of_ne (show a ≠ p₂ by omega),
            natEq_false_of_ne (show a ≠ x₂ by omega), natEq_false_of_ne (show a ≠ y₂ by omega)]
        | tail _ ht => exact haΓ χ ht)
      (fun χ hχ => by cases hχ with
        | head => simp [hasFree_foKPairM, natEq_false_of_ne (show b ≠ p₂ by omega),
            natEq_false_of_ne (show b ≠ x₂ by omega), natEq_false_of_ne (show b ≠ y₂ by omega)]
        | tail _ ht => exact hbΓ χ ht)
      (by simp [hasFree_foKPairM, natEq_false_of_ne (show a ≠ p₁ by omega),
            natEq_false_of_ne (show a ≠ x₁ by omega), natEq_false_of_ne (show a ≠ y₁ by omega)])
      (by simp [hasFree_foKPairM, natEq_false_of_ne (show b ≠ p₁ by omega),
            natEq_false_of_ne (show b ≠ x₁ by omega), natEq_false_of_ne (show b ≠ y₁ by omega)])
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ND.hyp0 ?_
    exact foKPairM_intro
      (.impE (ND.iffER (foSingM_congr (.eqRefl a) (ND.weaken1 (ND.weaken1 hx)))) (ND.andEL ND.hyp0))
      (.impE (ND.iffER (foPairM_congr (.eqRefl b) (ND.weaken1 (ND.weaken1 hx)) (ND.weaken1
        (ND.weaken1 hy))))
        (ND.andEL (ND.andER ND.hyp0)))
      (.impE (ND.iffER (foPairM_congr (ND.weaken1 (ND.weaken1 hp)) (.eqRefl a) (.eqRefl b)))
        (ND.andER (ND.andER ND.hyp0)))

/-- Kuratowski pair injectivity in pure first-order `ND`: `foKPairM p x₁ y₁ ∧ foKPairM p x₂ y₂ → x₁
= x₂ ∧ y₁ = y₂`. -/
theorem foKPairM_inj {Γ : List FOFormula} {p x₁ y₁ x₂ y₂ : Nat}
    (h1 : ND Ax Γ (foKPairM p x₁ y₁)) (h2 : ND Ax Γ (foKPairM p x₂ y₂)) :
    ND Ax Γ (.and (.eq x₁ x₂) (.eq y₁ y₂)) := by
  let base := max (max p (max x₁ y₁)) (max (max x₂ y₂) (FOFormula.freshVarList Γ)) + 1
  let a₁ := base; let b₁ := base + 1; let a₂ := base + 2; let b₂ := base + 3
  have hfΓ : ∀ v ≥ base, ∀ χ ∈ Γ, χ.hasFree v = false := fun v hv χ hχ =>
    FOFormula.hasFree_eq_false_of_usesVar (FOFormula.usesVar_mem_of_ge_freshVarList (by omega) χ hχ)
  refine foKPairM_elim (a := a₁) (b := b₁) (hfΓ a₁ (by omega)) (hfΓ b₁ (by omega))
    (by simp [FOFormula.hasFree, natEq_false_of_ne (show a₁ ≠ x₁ by omega),
          natEq_false_of_ne (show a₁ ≠ x₂ by omega), natEq_false_of_ne (show a₁ ≠ y₁ by omega),
          natEq_false_of_ne (show a₁ ≠ y₂ by omega)])
    (by simp [FOFormula.hasFree, natEq_false_of_ne (show b₁ ≠ x₁ by omega),
          natEq_false_of_ne (show b₁ ≠ x₂ by omega), natEq_false_of_ne (show b₁ ≠ y₁ by omega),
          natEq_false_of_ne (show b₁ ≠ y₂ by omega)])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 ?_
  refine foKPairM_elim (a := a₂) (b := b₂)
    (fun χ hχ => by cases hχ with
      | head => simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
          natEq_false_of_ne (show a₂ ≠ a₁ by omega), natEq_false_of_ne (show a₂ ≠ b₁ by omega),
          natEq_false_of_ne (show a₂ ≠ p by omega), natEq_false_of_ne (show a₂ ≠ x₁ by omega),
          natEq_false_of_ne (show a₂ ≠ y₁ by omega)]
      | tail _ ht => exact hfΓ a₂ (by omega) χ ht)
    (fun χ hχ => by cases hχ with
      | head => simp [FOFormula.hasFree, hasFree_foSingM, hasFree_foPairM,
          natEq_false_of_ne (show b₂ ≠ a₁ by omega), natEq_false_of_ne (show b₂ ≠ b₁ by omega),
          natEq_false_of_ne (show b₂ ≠ p by omega), natEq_false_of_ne (show b₂ ≠ x₁ by omega),
          natEq_false_of_ne (show b₂ ≠ y₁ by omega)]
      | tail _ ht => exact hfΓ b₂ (by omega) χ ht)
    (by simp [FOFormula.hasFree, natEq_false_of_ne (show a₂ ≠ x₁ by omega),
          natEq_false_of_ne (show a₂ ≠ x₂ by omega), natEq_false_of_ne (show a₂ ≠ y₁ by omega),
          natEq_false_of_ne (show a₂ ≠ y₂ by omega)])
    (by simp [FOFormula.hasFree, natEq_false_of_ne (show b₂ ≠ x₁ by omega),
          natEq_false_of_ne (show b₂ ≠ x₂ by omega), natEq_false_of_ne (show b₂ ≠ y₁ by omega),
          natEq_false_of_ne (show b₂ ≠ y₂ by omega)])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ND.weaken1 h2) ?_
  -- Context: `[a₂={x₂} ∧ b₂={x₂,y₂} ∧ p={a₂,b₂}, a₁={x₁} ∧ b₁={x₁,y₁} ∧ p={a₁,b₁}, ...]`
  let Γ' := (.and (foSingM a₂ x₂) (.and (foPairM b₂ x₂ y₂) (foPairM p a₂ b₂))) ::
            (.and (foSingM a₁ x₁) (.and (foPairM b₁ x₁ y₁) (foPairM p a₁ b₁))) :: Γ
  have ha₁ : ND Ax Γ' (foSingM a₁ x₁) := ND.andEL ND.hyp1
  have hb₁ : ND Ax Γ' (foPairM b₁ x₁ y₁) := ND.andEL (ND.andER ND.hyp1)
  have hp₁ : ND Ax Γ' (foPairM p a₁ b₁) := ND.andER (ND.andER ND.hyp1)
  have ha₂ : ND Ax Γ' (foSingM a₂ x₂) := ND.andEL ND.hyp0
  have hb₂ : ND Ax Γ' (foPairM b₂ x₂ y₂) := ND.andEL (ND.andER ND.hyp0)
  have hp₂ : ND Ax Γ' (foPairM p a₂ b₂) := ND.andER (ND.andER ND.hyp0)
  -- Helper: `a₁ ∈ p`, so `a₁ = a₂ ∨ a₁ = b₂`; and `a₂ ∈ p`, so `a₂ = a₁ ∨ a₂ = b₁`.
  have ha1_in : ND Ax Γ' (.or (.eq a₁ a₂) (.eq a₁ b₂)) :=
    .impE (ND.iffEL (foPairM_elim hp₂)) (foPairM_mem_left hp₁)
  have hx12 : ND Ax Γ' (.eq x₁ x₂) :=
    ND.orE ha1_in
      -- case a₁ = a₂: x₁ ∈ a₁ = a₂ -> x₁ = x₂
      (foSingM_eq_of_mem (ND.weaken1 ha₂) (ND.eqMemRE ND.hyp0 (foSingM_mem_self (ND.weaken1 ha₁))))
      -- case a₁ = b₂: x₂ ∈ b₂ = a₁ -> x₂ = x₁
      (ND.eqSymm (foSingM_eq_of_mem (ND.weaken1 ha₁) (ND.eqMemRE (ND.eqSymm ND.hyp0)
        (foPairM_mem_left (ND.weaken1 hb₂)))))
  have hb1_in : ND Ax Γ' (.or (.eq b₁ a₂) (.eq b₁ b₂)) :=
    .impE (ND.iffEL (foPairM_elim hp₂)) (foPairM_mem_right hp₁)
  have hb2_in : ND Ax Γ' (.or (.eq b₂ a₁) (.eq b₂ b₁)) :=
    .impE (ND.iffEL (foPairM_elim hp₁)) (foPairM_mem_right hp₂)
  have hy12 : ND Ax Γ' (.eq y₁ y₂) := by
    refine ND.orE hb1_in ?_ ?_
    · -- case b₁ = a₂: y₁ ∈ b₁ = a₂ -> y₁ = x₂; also test b₂ = a₁ ∨ b₂ = b₁
      have hy1_x2 : ND Ax ((.eq b₁ a₂) :: Γ') (.eq y₁ x₂) :=
        foSingM_eq_of_mem (ND.weaken1 ha₂) (ND.eqMemRE ND.hyp0 (foPairM_mem_right (ND.weaken1 hb₁)))
      refine ND.orE (ND.weaken1 hb2_in) ?_ ?_
      · -- b₂ = a₁ -> y₂ ∈ b₂ = a₁ -> y₂ = x₁ = x₂ = y₁
        have hy2_x1 : ND Ax ((.eq b₂ a₁) :: (.eq b₁ a₂) :: Γ') (.eq y₂ x₁) :=
          foSingM_eq_of_mem (ND.weaken1 (ND.weaken1 ha₁))
            (ND.eqMemRE ND.hyp0 (foPairM_mem_right (ND.weaken1 (ND.weaken1 hb₂))))
        exact ND.eqTrans' (ND.weaken1 hy1_x2) (ND.eqSymm (ND.eqTrans' hy2_x1 (ND.weaken1
          (ND.weaken1 hx12))))
      · -- b₂ = b₁ = a₂ -> y₂ ∈ b₂ = a₂ -> y₂ = x₂ = y₁
        have hy2_x2 : ND Ax ((.eq b₂ b₁) :: (.eq b₁ a₂) :: Γ') (.eq y₂ x₂) :=
          foSingM_eq_of_mem (ND.weaken1 (ND.weaken1 ha₂))
            (ND.eqMemRE (ND.eqTrans' ND.hyp0 ND.hyp1) (foPairM_mem_right (ND.weaken1
              (ND.weaken1 hb₂))))
        exact ND.eqTrans' (ND.weaken1 hy1_x2) (ND.eqSymm hy2_x2)
    · -- case b₁ = b₂: y₁ ∈ b₁ = b₂ -> y₁ = x₂ ∨ y₁ = y₂
      have hy1_or : ND Ax ((.eq b₁ b₂) :: Γ') (.or (.eq y₁ x₂) (.eq y₁ y₂)) :=
        .impE (ND.iffEL (foPairM_elim (ND.weaken1 hb₂)))
          (ND.eqMemRE ND.hyp0 (foPairM_mem_right (ND.weaken1 hb₁)))
      refine ND.orE hy1_or ?_ ND.hyp0
      -- subcase y₁ = x₂ (so y₁ = x₁): check y₂ ∈ b₂ = b₁ -> y₂ = x₁ ∨ y₂ = y₁
      have hy2_or : ND Ax ((.eq y₁ x₂) :: (.eq b₁ b₂) :: Γ') (.or (.eq y₂ x₁) (.eq y₂ y₁)) :=
        .impE (ND.iffEL (foPairM_elim (ND.weaken1 (ND.weaken1 hb₁))))
          (ND.eqMemRE (ND.eqSymm ND.hyp1) (foPairM_mem_right (ND.weaken1 (ND.weaken1 hb₂))))
      exact ND.orE hy2_or
        (ND.eqTrans' (ND.weaken1 ND.hyp0) (ND.eqSymm (ND.eqTrans' ND.hyp0 (ND.weaken1 (ND.weaken1
          (ND.weaken1 hx12))))))
        (ND.eqSymm ND.hyp0)
  exact ND.andI hx12 hy12

theorem foMemS_intro {Γ : List FOFormula} {x y w : Nat}
    (hs : ND Ax Γ (foSingM w x)) (hm : ND Ax Γ (.mem w y)) : ND Ax Γ (foMemS x y) := by
  let w' := max x y + 1
  dsimp only [foMemS]
  exact ND.exI_any (x := w') (y := w)
    (.impI (ND.andCongr (foSingM_congr ND.hyp0 (.eqRefl x)) (ND.mem_congr_iff ND.hyp0 (.eqRefl y))))
    (fun h => by subst h; rfl)
    (fun hne => by simp [FOFormula.hasFree, hasFree_foSingM,
      natEq_false_of_ne hne, natEq_false_of_ne (show w' ≠ x by omega),
      natEq_false_of_ne (show w' ≠ y by omega)])
    (ND.andI hs hm)

theorem foMemS_elim {Γ : List FOFormula} {x y w : Nat} {θ : FOFormula}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree w = false) (hθ : θ.hasFree w = false)
    (hwx : w ≠ x) (hwy : w ≠ y)
    (hm : ND Ax Γ (foMemS x y))
    (hbody : ND Ax ((.and (foSingM w x) (.mem w y)) :: Γ) θ) : ND Ax Γ θ := by
  let w' := max x y + 1
  have h1 : ND Ax [foMemS x y] (.ex w (.and (foSingM w x) (.mem w y))) := by
    if hww : w' = w then
      subst hww; exact ND.hyp0
    else
      have hm0 : ND Ax [foMemS x y] (.ex w' (.and (foSingM w' x) (.mem w' y))) := ND.hyp0
      refine ND.exE_free (fun χ hχ => by cases hχ with
        | head => simp [hasFree_foMemS, natEq_false_of_ne (show w' ≠ x by omega),
            natEq_false_of_ne (show w' ≠ y by omega)]
        | tail _ ht => cases ht)
        (by simp [FOFormula.hasFree, hasFree_foSingM,
              natEq_false_of_ne hww, natEq_false_of_ne (show w' ≠ x by omega),
              natEq_false_of_ne (show w' ≠ y by omega)]) hm0 ?_
      exact ND.exI_via_eq (x := w) (y := w')
        (.impI (ND.andCongr (foSingM_congr ND.hyp0 (.eqRefl x)) (ND.mem_congr_iff ND.hyp0
          (.eqRefl y))))
        (by simp [FOFormula.hasFree, hasFree_foSingM,
              natEq_false_of_ne (Ne.symm hww), natEq_false_of_ne hwx, natEq_false_of_ne hwy])
        ND.hyp0
  exact ND.exE_free hΓ hθ (.impE (ND.weakenNil (.impI h1)) hm) hbody

theorem foMemS_congr {Γ : List FOFormula} {x₁ x₂ y₁ y₂ : Nat}
    (hx : ND Ax Γ (.eq x₁ x₂)) (hy : ND Ax Γ (.eq y₁ y₂)) :
    ND Ax Γ (.iff (foMemS x₁ y₁) (foMemS x₂ y₂)) := by
  let w := max (max (max x₁ x₂) (max y₁ y₂)) (FOFormula.freshVarList Γ) + 1
  have hwΓ : ∀ χ ∈ Γ, χ.hasFree w = false := fun χ hχ =>
    FOFormula.hasFree_eq_false_of_usesVar (FOFormula.usesVar_mem_of_ge_freshVarList (by omega) χ hχ)
  refine ND.iffI (.impI ?_) (.impI ?_)
  · refine foMemS_elim (w := w)
      (fun χ hχ => by cases hχ with
        | head => simp [hasFree_foMemS, natEq_false_of_ne (show w ≠ x₁ by omega),
            natEq_false_of_ne (show w ≠ y₁ by omega)]
        | tail _ ht => exact hwΓ χ ht)
      (by simp [hasFree_foMemS, natEq_false_of_ne (show w ≠ x₂ by omega),
            natEq_false_of_ne (show w ≠ y₂ by omega)])
      (by omega) (by omega) ND.hyp0 ?_
    exact foMemS_intro
      (.impE (ND.iffEL (foSingM_congr (.eqRefl w) (ND.weaken1 (ND.weaken1 hx)))) (ND.andEL ND.hyp0))
      (ND.eqMemRE (ND.weaken1 (ND.weaken1 hy)) (ND.andER ND.hyp0))
  · refine foMemS_elim (w := w)
      (fun χ hχ => by cases hχ with
        | head => simp [hasFree_foMemS, natEq_false_of_ne (show w ≠ x₂ by omega),
            natEq_false_of_ne (show w ≠ y₂ by omega)]
        | tail _ ht => exact hwΓ χ ht)
      (by simp [hasFree_foMemS, natEq_false_of_ne (show w ≠ x₁ by omega),
            natEq_false_of_ne (show w ≠ y₁ by omega)])
      (by omega) (by omega) ND.hyp0 ?_
    exact foMemS_intro
      (.impE (ND.iffER (foSingM_congr (.eqRefl w) (ND.weaken1 (ND.weaken1 hx)))) (ND.andEL ND.hyp0))
      (ND.eqMemRE (ND.eqSymm (ND.weaken1 (ND.weaken1 hy))) (ND.andER ND.hyp0))

/-! ## 3. Clean `G_B2` Unpacking Helpers (`hullB_elim`, `hullP_upper`, `hullP_closure`) -/

/-- From `foHullB φ c d` and `∃ d, φ`, deduce `∃ d, φ ∧ d ∈ c`. -/
theorem hullB_elim {Γ : List FOFormula} {φ : FOFormula} {c d : Nat}
    (hB : ND Ax Γ (foHullB φ c d)) (hex : ND Ax Γ (.ex d φ)) :
    ND Ax Γ (.ex d (.and φ (.mem d c))) := by
  have h1 : ND Ax [foHullB φ c d, .ex d φ] (.ex d (.and φ (.mem d c))) := by
    refine ND.notI (ND.notE ND.hyp2 ?_)
    -- Context: `[∀ d, ¬(φ ∧ d ∈ c), foHullB φ c d, ∃ d, φ]`
    have hall_imp : ND Ax [.all d (.not (.and φ (.mem d c))), foHullB φ c d, .ex d φ]
        (.all d (.imp φ (.not (.mem d c)))) := by
      refine ND.allI_free (fun χ hχ => ?_) (.impI (ND.notI ?_))
      · cases hχ with
        | head => simp [FOFormula.hasFree]
        | tail _ ht => cases ht with
          | head => simp [foHullB, FOFormula.hasFree]
          | tail _ ht2 => cases ht2 with
            | head => simp [FOFormula.hasFree]
            | tail _ ht3 => cases ht3
      · exact ND.notE (ND.allE_same_any ND.hyp2) (ND.andI ND.hyp1 ND.hyp0)
    refine ND.allI_free (fun χ hχ => ?_) (ND.notI ?_)
    · cases hχ with
      | head => simp [FOFormula.hasFree]
      | tail _ ht => cases ht with
        | head => simp [foHullB, FOFormula.hasFree]
        | tail _ ht2 => cases ht2 with
          | head => simp [FOFormula.hasFree]
          | tail _ ht3 => cases ht3
    · exact ND.notE (.impE (ND.allE_same_any ND.hyp2) ND.hyp0) (ND.weaken1 hall_imp)
  exact .impE (.impE (ND.weakenNil (.impI (.impI h1))) hex) hB

/-- From `foHullP φ c d h` and `d ∈ c`, deduce `∃ h, φ`. -/
theorem hullP_upper {Γ : List FOFormula} {φ : FOFormula} {c d h : Nat}
    (hP : ND Ax Γ (foHullP φ c d h)) (hm : ND Ax Γ (.mem d c)) :
    ND Ax Γ (.ex h φ) := by
  have h1 : ND Ax [foHullP φ c d h, .mem d c] (.ex h φ) := by
    refine ND.notI (ND.notE (.impE (ND.allE_same_any ND.hyp1) ?_) ND.hyp2)
    have h2 : ND Ax [.all h (.not φ)] (.all h (.imp (foHullS φ c d h) (.not φ))) :=
      ND.allI_free (fun χ hχ => by
        cases hχ with | head => simp [FOFormula.hasFree] | tail _ ht => cases ht)
        (.impI (ND.allE_same_any ND.hyp1))
    exact ND.weaken (fun χ hχ => by
      cases hχ with | head => exact List.Mem.head _ | tail _ ht => cases ht) h2
  exact .impE (.impE (ND.weakenNil (.impI (.impI h1))) hm) hP

/-- From `foHullP φ c d h` and `d ∈ c`, deduce `foHullS φ c d h` (`∀ h, h ⊆ d → foHullB φ c d`). -/
theorem hullP_hullS {Γ : List FOFormula} {φ : FOFormula} {c d h : Nat}
    (hP : ND Ax Γ (foHullP φ c d h)) (hm : ND Ax Γ (.mem d c)) :
    ND Ax Γ (foHullS φ c d h) := by
  have h1 : ND Ax [foHullP φ c d h, .mem d c] (foHullS φ c d h) := by
    refine ND.byContra (ND.notE (.impE (ND.allE_same_any ND.hyp1) ?_) ND.hyp2)
    have h2 : ND Ax [.not (foHullS φ c d h)] (.all h (.imp (foHullS φ c d h) (.not φ))) :=
      ND.allI_free (fun χ hχ => by cases hχ with
        | head => simp [foHullS, FOFormula.hasFree]
        | tail _ ht => cases ht)
        (.impI (ND.absurd ND.hyp0 ND.hyp1))
    exact ND.weaken (fun χ hχ => by
      cases hχ with | head => exact List.Mem.head _ | tail _ ht => cases ht) h2
  exact .impE (.impE (ND.weakenNil (.impI (.impI h1))) hm) hP

/-- Equivalence `foSub c d h ↔ foSubM h d` whenever `c ≠ d` and `c ≠ h`. -/
theorem foSub_iff_foSubM {Γ : List FOFormula} {c d h : Nat} (hcd : c ≠ d) (hch : c ≠ h) :
    ND Ax Γ (.iff (foSub c d h) (foSubM h d)) := by
  let w := max h d + 1
  if hcw : c = w then
    subst hcw; exact ND.iffRefl _
  else
    have hren := ND.alphaRename_nil (Ax := Ax) (x := c) (y := w)
      (φ := .imp (.mem c h) (.mem c d)) rfl (by
        simp [FOFormula.usesVar, natEq_false_of_ne (Ne.symm hcw),
          natEq_false_of_ne (show w ≠ h by omega), natEq_false_of_ne (show w ≠ d by omega)])
    have hsub : (FOFormula.imp (.mem c h) (.mem c d)).subst c w = .imp (.mem w h) (.mem w d) := by
      simp [FOFormula.subst, ite_eq_right (Ne.symm hch), ite_eq_right (Ne.symm hcd)]
    rw [hsub] at hren
    exact ND.weakenNil hren

/-- From `foHullS φ c d h` (`c ≠ d, c ≠ h`) and `foSubM h d`, deduce `foHullB φ c d`. -/
theorem hullS_elim {Γ : List FOFormula} {φ : FOFormula} {c d h : Nat}
    (hcd : c ≠ d) (hch : c ≠ h)
    (hS : ND Ax Γ (foHullS φ c d h)) (hsub : ND Ax Γ (foSubM h d)) :
    ND Ax Γ (foHullB φ c d) :=
  .impE (ND.allE_same_any hS) (.impE (ND.iffER (foSub_iff_foSubM hcd hch)) hsub)

/-- Instantiate `nd_gb2_hull` at an arbitrary seed variable `a` (`h` replaced by `a` in `foHullB`,
while `h` remains bound in `foHullP`)! Requires only fresh `c, d, h` (`h ≠ a`, `c ≠ d`, `c ≠ h`, `c
≠ a`). -/
theorem nd_gb2_hull_at {Γ : List FOFormula} (φ : Nat → Nat → FOFormula) (c d h a : Nat)
    (hφ_congr : ∀ d₁ d₂ h₁ h₂,
      ND CGB2Ax [] (.imp (.eq d₁ d₂) (.imp (.eq h₁ h₂) (.iff (φ d₁ h₁) (φ d₂ h₂)))))
    (hφ_c : (φ d h).usesVar c = false)
    (hφa_h : (φ d a).hasFree h = false)
    (hcd : c ≠ d) (hch : c ≠ h) (hca : c ≠ a) (hdh : d ≠ h) (hda : d ≠ a) (_hha : h ≠ a) :
    ND CGB2Ax Γ (.ex c (.and (foHullP (φ d h) c d h) (foHullB (φ d a) c d))) := by
  have hraw : ND CGB2Ax [] (.all h (.ex c (.and (foHullP (φ d h) c d h) (foHullB (φ d h) c d)))) :=
    ND.allI (fun _ hm => by cases hm) (nd_gb2_hull (φ d h) c d h hφ_c hcd hch)
  have heq : ND CGB2Ax [] (.imp (.eq h a)
      (.iff (.ex c (.and (foHullP (φ d h) c d h) (foHullB (φ d h) c d)))
            (.ex c (.and (foHullP (φ d h) c d h) (foHullB (φ d a) c d))))) := by
    refine .impI (ND.exCongr_free (fun χ hχ => by cases hχ with
      | head => simp [FOFormula.hasFree, natEq_false_of_ne hch, natEq_false_of_ne hca]
      | tail _ ht => cases ht) ?_)
    refine ND.andCongr (ND.iffRefl _) ?_
    refine ND.allCongr_free (fun χ hχ => by cases hχ with
      | head => simp [FOFormula.hasFree, natEq_false_of_ne hdh, natEq_false_of_ne hda]
      | tail _ ht => cases ht) ?_
    have hφiff : ND CGB2Ax [.eq h a] (.iff (φ d h) (φ d a)) :=
      .impE (.impE (ND.weakenNil (hφ_congr d d h a)) (.eqRefl d)) ND.hyp0
    refine ND.impCongr hφiff (ND.notCongr (ND.allCongr_free (fun χ hχ => by cases hχ with
      | head => simp [FOFormula.hasFree, natEq_false_of_ne hdh, natEq_false_of_ne hda]
      | tail _ ht => cases ht) (ND.impCongr hφiff (ND.iffRefl _))))
  have hfree : (FOFormula.ex c (.and (foHullP (φ d h) c d h) (foHullB (φ d a) c d))).hasFree h =
    false := by
    simp [foHullP, foHullB, FOFormula.hasFree,
      natEq_false_of_ne (Ne.symm hch), hφa_h]
  exact ND.weakenNil (ND.allE_via_eq heq hfree hraw)

/-- From `foHullB (φ d) c d`, `φ x`, and uniqueness `φ d → d = x`, deduce `x ∈ c`. -/
theorem hullB_elim_uniq {Γ : List FOFormula} {φ : Nat → FOFormula} {c d x : Nat}
    (hφ_congr : ∀ d₁ d₂, ND Ax [] (.imp (.eq d₁ d₂) (.iff (φ d₁) (φ d₂))))
    (hΓd : ∀ χ ∈ Γ, χ.hasFree d = false) (hφx_d : (φ x).hasFree d = false)
    (hdc : d ≠ c) (hdx : d ≠ x)
    (hB : ND Ax Γ (foHullB (φ d) c d))
    (hx : ND Ax Γ (φ x))
    (huniq : ND Ax ((φ d) :: Γ) (.eq d x)) : ND Ax Γ (.mem x c) := by
  have hex : ND Ax Γ (.ex d (φ d)) :=
    ND.exI_via_eq (x := d) (y := x) (hφ_congr d x) hφx_d hx
  have hexC : ND Ax Γ (.ex d (.and (φ d) (.mem d c))) := hullB_elim hB hex
  refine ND.exE_free hΓd (by simp [FOFormula.hasFree, natEq_false_of_ne hdx, natEq_false_of_ne hdc])
    hexC ?_
  have huniq' : ND Ax ((φ d) :: (.and (φ d) (.mem d c)) :: Γ) (.eq d x) :=
    ND.weaken (fun χ hχ => by
      cases hχ with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (List.Mem.tail _ ht)) huniq
  have hdeq : ND Ax ((.and (φ d) (.mem d c)) :: Γ) (.eq d x) :=
    ND.cut (ND.andEL ND.hyp0) huniq'
  exact ND.eqMemLE hdeq (ND.andER ND.hyp0)

/-- From `foHullP (φ d h) c d h` and `u ∈ c` (with `d, h` fresh from `u`), deduce `∃ h, φ u h`. -/
theorem hullP_upper_at {Γ : List FOFormula} {φ : Nat → Nat → FOFormula} {c d h u : Nat}
    (hφ_congr : ∀ d₁ d₂ h₁ h₂,
      ND Ax [] (.imp (.eq d₁ d₂) (.imp (.eq h₁ h₂) (.iff (φ d₁ h₁) (φ d₂ h₂)))))
    (hφu_d : (φ u h).hasFree d = false)
    (hdc : d ≠ c) (hdh : d ≠ h) (hdu : d ≠ u) (hhu : h ≠ u)
    (hP : ND Ax Γ (foHullP (φ d h) c d h)) (hm : ND Ax Γ (.mem u c)) :
    ND Ax Γ (.ex h (φ u h)) := by
  have hall : ND Ax [foHullP (φ d h) c d h] (.all d (.imp (.mem d c) (.ex h (φ d h)))) :=
    ND.allI_free
      (fun χ hχ => by
        cases hχ with
        | head => simp [foHullP, FOFormula.hasFree]
        | tail _ ht => cases ht)
      (.impI (hullP_upper ND.hyp1 ND.hyp0))
  have h1 : ND Ax Γ (.all d (.imp (.mem d c) (.ex h (φ d h)))) :=
    .impE (ND.weakenNil (.impI hall)) hP
  have himp : ND Ax Γ (.imp (.mem u c) (.ex h (φ u h))) :=
    ND.allE_via_eq (x := d) (y := u)
      (.impI (ND.impCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl c))
        (ND.exCongr_free (fun χ hχ => by cases hχ with
          | head => simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hdh), natEq_false_of_ne hhu]
          | tail _ ht =>
            cases ht) (.impE (.impE (ND.weakenNil (hφ_congr d u h h)) ND.hyp0) (.eqRefl h)))))
      (by simp [FOFormula.hasFree, natEq_false_of_ne hdu,
            natEq_false_of_ne hdc, hφu_d])
      h1
  exact .impE himp hm

/-- From `foHullP (φ d h) c d h`, `u ∈ c`, `foSubM p u` (with `d, h` fresh from `u, p`),
deduce `foHullB (φ d p) c d`! -/
theorem hullP_hullB_at {Γ : List FOFormula} {φ : Nat → Nat → FOFormula} {c d h u p : Nat}
    (hφ_congr : ∀ d₁ d₂ h₁ h₂,
      ND Ax [] (.imp (.eq d₁ d₂) (.imp (.eq h₁ h₂) (.iff (φ d₁ h₁) (φ d₂ h₂)))))
    (hφp_h : (φ d p).hasFree h = false)
    (hcd : c ≠ d) (hch : c ≠ h) (hdu : d ≠ u) (hdp : d ≠ p) (hdh : d ≠ h) (hhu : h ≠ u) (hhp : h ≠
      p)
    (hP : ND Ax Γ (foHullP (φ d h) c d h)) (hm : ND Ax Γ (.mem u c)) (hsub : ND Ax Γ (foSubM p u)) :
    ND Ax Γ (foHullB (φ d p) c d) := by
  -- Step 1: `∀ d, d ∈ c → ∀ h, foSubM h d → foHullB (φ d h) c d`
  have hall1 :
    ND Ax [foHullP (φ d h) c d h] (.all d (.imp (.mem d c) (.all h (.imp (foSubM h d) (foHullB
    (φ d h) c d))))) := by
    refine ND.allI_free
      (fun χ hχ => by
        cases hχ with
        | head => simp [foHullP, FOFormula.hasFree]
        | tail _ ht => cases ht)
      (.impI (ND.allI_free (fun χ hχ => ?_) (.impI ?_)))
    · cases hχ with
      | head =>
        simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hdh), natEq_false_of_ne (Ne.symm hch)]
      | tail _ ht => cases ht with
        | head =>
          simp [foHullP, FOFormula.hasFree, natEq_false_of_ne (Ne.symm hdh),
            natEq_false_of_ne (Ne.symm hch)]
        | tail _ ht2 => cases ht2
    · exact hullS_elim hcd hch (hullP_hullS ND.hyp2 ND.hyp1) ND.hyp0
  -- Step 2: Instantiate `d := u`!
  have hall2 : ND Ax Γ (.all h (.imp (foSubM h u) (foHullB (φ d h) c d))) := by
    have hstep := ND.allE_via_eq (x := d) (y := u)
      (.impI (ND.impCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl c))
        (ND.allCongr_free (fun χ hχ => by cases hχ with
          | head => simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hdh), natEq_false_of_ne hhu]
          | tail _ ht =>
            cases ht) (ND.impCongr (foSubM_congr (.eqRefl h) ND.hyp0) (ND.iffRefl _)))))
      (by simp [FOFormula.hasFree, hasFree_foSubM, foHullB, natEq_false_of_ne hdu,
            natEq_false_of_ne (Ne.symm hcd)])
      (.impE (ND.weakenNil (.impI hall1)) hP)
    exact .impE hstep hm
  -- Step 3: Instantiate `h := p`!
  have himp : ND Ax Γ (.imp (foSubM p u) (foHullB (φ d p) c d)) :=
    ND.allE_via_eq (x := h) (y := p)
      (.impI (ND.impCongr (foSubM_congr ND.hyp0 (.eqRefl u))
        (ND.allCongr_free (fun χ hχ => by cases hχ with
          | head => simp [FOFormula.hasFree, natEq_false_of_ne hdh, natEq_false_of_ne hdp]
          | tail _ ht => cases ht) (by
            have hφiff : ND Ax [.eq h p] (.iff (φ d h) (φ d p)) :=
              .impE (.impE (ND.weakenNil (hφ_congr d d h p)) (.eqRefl d)) ND.hyp0
            exact ND.impCongr hφiff (ND.notCongr (ND.allCongr_free (fun χ hχ => by cases hχ with
              | head => simp [FOFormula.hasFree, natEq_false_of_ne hdh, natEq_false_of_ne hdp]
              | tail _ ht => cases ht) (ND.impCongr hφiff (ND.iffRefl _))))))))
      (by simp [FOFormula.hasFree, hasFree_foSubM, foHullB, natEq_false_of_ne hhp,
            natEq_false_of_ne hhu, natEq_false_of_ne (Ne.symm hch), hφp_h])
      hall2
  exact .impE himp hsub

/-! ## 4. Core `M`-Set Existence Theorems in `ND CGB2Ax` -/

/-- Existence of an `M`-empty set: `∃ e, foEmpty e`. -/
theorem nd_empty_ex {Γ : List FOFormula} (e : Nat) : ND CGB2Ax Γ (.ex e (foEmpty e)) := by
  let d := e + 1
  let h := e + 2
  have hraw : ND CGB2Ax [] (.ex e (.and (foHullP .bot e d h) (foHullB .bot e d))) :=
    nd_gb2_hull .bot e d h rfl (by omega) (by omega)
  refine ND.weakenNil (ND.exE_free (fun _ hm => by cases hm)
    (by simp [FOFormula.hasFree]) hraw ?_)
  refine ND.exI_same (foEmpty_intro (z := d) (fun χ hχ => ?_) (by omega) ?_)
  · cases hχ with
    | head => simp [foHullP, foHullB, FOFormula.hasFree]
    | tail _ ht => cases ht
  · have hex : ND CGB2Ax [.mem d e, .and (foHullP .bot e d h) (foHullB .bot e d)] (.ex h .bot) :=
      hullP_upper (ND.andEL ND.hyp1) ND.hyp0
    exact ND.exE_free (fun χ hχ => by cases hχ with
      | head =>
        simp [FOFormula.hasFree, natEq_false_of_ne (show h ≠ d by omega),
          natEq_false_of_ne (show h ≠ e by omega)]
      | tail _ ht => cases ht with
        | head =>
          simp [foHullP, foHullB, FOFormula.hasFree, natEq_false_of_ne (show h ≠ d by omega),
            natEq_false_of_ne (show h ≠ e by omega)]
        | tail _ ht2 => cases ht2) rfl hex ND.hyp0

/-- Existence of an `M`-singleton: `∃ w, foSingM w x` (for any `w ≠ x`). -/
theorem nd_sing_ex {Γ : List FOFormula} {w x : Nat} (hwx : w ≠ x) :
    ND CGB2Ax Γ (.ex w (foSingM w x)) := by
  let base := max w x + 1
  let c := base; let d := base + 1; let h := base + 2
  let φ : Nat → Nat → FOFormula := fun u p => .and (.eq u x) (.eq p x)
  have hcongr : ∀ d₁ d₂ h₁ h₂,
    ND CGB2Ax [] (.imp (.eq d₁ d₂) (.imp (.eq h₁ h₂) (.iff (φ d₁ h₁) (φ d₂ h₂)))) :=
    fun _ _ _ _ =>
      .impI (.impI (ND.andCongr (ND.eq_congr_iff ND.hyp1 (.eqRefl x)) (ND.eq_congr_iff ND.hyp0
      (.eqRefl x))))
  have hhull := nd_gb2_hull_at (Γ := []) φ c d h x hcongr
    (by simp [φ, FOFormula.usesVar, natEq_false_of_ne (show c ≠ d by omega),
          natEq_false_of_ne (show c ≠ x by omega), natEq_false_of_ne (show c ≠ h by omega)])
    (by simp [φ, FOFormula.hasFree, natEq_false_of_ne (show h ≠ d by omega),
          natEq_false_of_ne (show h ≠ x by omega)])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ND.weakenNil (ND.exE_free (fun _ hm => by cases hm)
    (by simp [FOFormula.hasFree, hasFree_foSingM,
          natEq_false_of_ne (show c ≠ w by omega),
            natEq_false_of_ne (show c ≠ x by omega)]) hhull ?_)
  -- `x ∈ c`
  have hxc : ND CGB2Ax ([.and (foHullP (φ d h) c d h) (foHullB (φ d x) c d)]) (.mem x c) :=
    hullB_elim_uniq (Γ := ([.and (foHullP (φ d h) c d h) (foHullB (φ d x) c d)]))
      (φ := fun u => φ u x) (fun d₁ d₂ => .impI
      (.impE (.impE (ND.weakenNil (hcongr d₁ d₂ x x)) ND.hyp0) (.eqRefl x)))
      (fun χ hχ => by cases hχ with
        | head => simp [foHullP, foHullB, FOFormula.hasFree]
        | tail _ ht => cases ht)
      (by simp [φ, FOFormula.hasFree, natEq_false_of_ne (show d ≠ x by omega)])
      (by omega) (by omega) (ND.andER ND.hyp0) (ND.andI (.eqRefl x) (.eqRefl x)) (ND.andEL ND.hyp0)
  -- `foSingM c x`
  have hsc : ND CGB2Ax ([.and (foHullP (φ d h) c d h) (foHullB (φ d x) c d)]) (foSingM c x) := by
    refine foSingM_intro (Γ := ([.and (foHullP (φ d h) c d h) (foHullB (φ d x) c d)])) (z := d)
      (fun χ hχ => by cases hχ with
      | head => simp [foHullP, foHullB, FOFormula.hasFree]
      | tail _ ht => cases ht) (by omega) (by omega) (ND.iffI (.impI ?_) (.impI ?_))
    · have hex :
        ND CGB2Ax (.mem d c :: [.and (foHullP (φ d h) c d h) (foHullB (φ d x) c d)])
        (.ex h (φ d h)) := hullP_upper (ND.andEL ND.hyp1) ND.hyp0
      exact ND.exE_free (fun χ hχ => by cases hχ with
        | head =>
          simp [FOFormula.hasFree, natEq_false_of_ne (show h ≠ d by omega),
            natEq_false_of_ne (show h ≠ c by omega)]
        | tail _ ht => cases ht with
          | head =>
            simp [φ, foHullP, foHullB, FOFormula.hasFree, natEq_false_of_ne (show h ≠ d by omega),
              natEq_false_of_ne (show h ≠ c by omega), natEq_false_of_ne (show h ≠ x by omega)]
          | tail _ ht2 => cases ht2)
        (by
          simp [FOFormula.hasFree, natEq_false_of_ne (show h ≠ d by omega),
            natEq_false_of_ne (show h ≠ x by omega)])
        hex (ND.andEL ND.hyp0)
    · exact ND.eqMemLE (ND.eqSymm ND.hyp0) (ND.weaken1 hxc)
  exact ND.exI_via_eq (x := w) (y := c) (.impI (foSingM_congr ND.hyp0 (.eqRefl x)))
    (by simp [hasFree_foSingM, natEq_false_of_ne (show w ≠ c by omega), natEq_false_of_ne hwx]) hsc

/-- Existence of an `M`-unordered pair: `∃ p, foPairM p x y` (`p ≠ x`, `p ≠ y`). -/
theorem nd_pair_ex {Γ : List FOFormula} {p x y : Nat} (hpx : p ≠ x) (hpy : p ≠ y) :
    ND CGB2Ax Γ (.ex p (foPairM p x y)) := by
  let base := max p (max x y) + 1
  let e₀ := base; let sx := base + 1; let c := base + 2; let d := base + 3; let h := base + 4
  refine ND.weakenNil (ND.exE_free (fun _ hm => by cases hm)
    (by simp [FOFormula.hasFree, hasFree_foPairM,
          natEq_false_of_ne (show e₀ ≠ p by omega), natEq_false_of_ne (show e₀ ≠ x by omega),
          natEq_false_of_ne (show e₀ ≠ y by omega)]) (nd_empty_ex e₀) ?_)
  refine ND.exE_free (fun χ hχ => by cases hχ with
      | head => simp [hasFree_foEmpty, natEq_false_of_ne (show sx ≠ e₀ by omega)]
      | tail _ ht => cases ht)
    (by simp [FOFormula.hasFree, hasFree_foPairM,
          natEq_false_of_ne (show sx ≠ p by omega), natEq_false_of_ne (show sx ≠ x by omega),
          natEq_false_of_ne (show sx ≠ y by omega)]) (nd_sing_ex (w := sx) (x := x) (by omega)) ?_
  -- Context: `[foSingM sx x, foEmpty e₀]`
  let φ : Nat → Nat → FOFormula := fun u q =>
    .or (.and (.eq u x) (.eq q sx)) (.and (.eq u y) (.eq q e₀))
  have hcongr : ∀ d₁ d₂ h₁ h₂,
    ND CGB2Ax [] (.imp (.eq d₁ d₂) (.imp (.eq h₁ h₂) (.iff (φ d₁ h₁) (φ d₂ h₂)))) :=
    fun _ _ _ _ => .impI (.impI (ND.orCongr
      (ND.andCongr (ND.eq_congr_iff ND.hyp1 (.eqRefl x)) (ND.eq_congr_iff ND.hyp0 (.eqRefl sx)))
      (ND.andCongr (ND.eq_congr_iff ND.hyp1 (.eqRefl y)) (ND.eq_congr_iff ND.hyp0 (.eqRefl e₀)))))
  have hhull := nd_gb2_hull_at (Γ := [foSingM sx x, foEmpty e₀]) φ c d h sx hcongr
    (by simp [φ, FOFormula.usesVar,
          natEq_false_of_ne (show c ≠ d by omega), natEq_false_of_ne (show c ≠ x by omega),
          natEq_false_of_ne (show c ≠ y by omega), natEq_false_of_ne (show c ≠ h by omega),
          natEq_false_of_ne (show c ≠ sx by omega), natEq_false_of_ne (show c ≠ e₀ by omega)])
    (by simp [φ, FOFormula.hasFree,
          natEq_false_of_ne (show h ≠ d by omega), natEq_false_of_ne (show h ≠ x by omega),
          natEq_false_of_ne (show h ≠ y by omega), natEq_false_of_ne (show h ≠ sx by omega),
          natEq_false_of_ne (show h ≠ e₀ by omega)])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ND.exE_free (fun χ hχ => by cases hχ with
      | head =>
        simp [hasFree_foSingM, natEq_false_of_ne (show c ≠ sx by omega),
          natEq_false_of_ne (show c ≠ x by omega)]
      | tail _ ht => cases ht with
        | head => simp [hasFree_foEmpty, natEq_false_of_ne (show c ≠ e₀ by omega)]
        | tail _ ht2 => cases ht2)
    (by simp [FOFormula.hasFree, hasFree_foPairM,
          natEq_false_of_ne (show c ≠ p by omega), natEq_false_of_ne (show c ≠ x by omega),
          natEq_false_of_ne (show c ≠ y by omega)]) hhull ?_
  -- 1. `x ∈ c` (unique witness at `h = sx`)
  have hxc : ND CGB2Ax ([.and (foHullP (φ d h) c d h) (foHullB (φ d sx) c d), foSingM sx x,
    foEmpty e₀]) (.mem x c) := by
    refine hullB_elim_uniq (Γ := ([.and (foHullP (φ d h) c d h) (foHullB (φ d sx) c d),
      foSingM sx x, foEmpty e₀])) (φ := fun u => φ u sx)
      (fun d₁ d₂ => .impI (.impE (.impE (ND.weakenNil (hcongr d₁ d₂ sx sx)) ND.hyp0) (.eqRefl sx)))
      (fun χ hχ => by cases hχ with
        | head => simp [foHullP, foHullB, FOFormula.hasFree]
        | tail _ ht => cases ht with
          | head =>
            simp [hasFree_foSingM, natEq_false_of_ne (show d ≠ sx by omega),
              natEq_false_of_ne (show d ≠ x by omega)]
          | tail _ ht2 => cases ht2 with
            | head => simp [hasFree_foEmpty, natEq_false_of_ne (show d ≠ e₀ by omega)]
            | tail _ ht3 => cases ht3)
      (by simp [φ, FOFormula.hasFree,
            natEq_false_of_ne (show d ≠ x by omega), natEq_false_of_ne (show d ≠ y by omega),
            natEq_false_of_ne (show d ≠ sx by omega), natEq_false_of_ne (show d ≠ e₀ by omega)])
      (by omega) (by omega) (ND.andER ND.hyp0) (ND.orIL (ND.andI (.eqRefl x) (.eqRefl sx))) ?_
    exact ND.orE ND.hyp0 (ND.andEL ND.hyp0) (ND.efqE (foSingM_ne_empty ND.hyp3 ND.hyp4
      (ND.andER ND.hyp0)))
  -- 2. `y ∈ c` (via closure at `u = x ∈ c` and `e₀ ⊆ x`)
  have hyc : ND CGB2Ax ([.and (foHullP (φ d h) c d h) (foHullB (φ d sx) c d), foSingM sx x,
    foEmpty e₀]) (.mem y c) := by
    have hBe0 : ND CGB2Ax ([.and (foHullP (φ d h) c d h) (foHullB (φ d sx) c d), foSingM sx x,
      foEmpty e₀]) (foHullB (φ d e₀) c d) :=
      hullP_hullB_at hcongr
        (by simp [φ, FOFormula.hasFree,
              natEq_false_of_ne (show h ≠ d by omega), natEq_false_of_ne (show h ≠ x by omega),
              natEq_false_of_ne (show h ≠ y by omega), natEq_false_of_ne (show h ≠ sx by omega),
              natEq_false_of_ne (show h ≠ e₀ by omega)])
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (ND.andEL ND.hyp0) hxc (foSubM_of_empty ND.hyp2)
    refine hullB_elim_uniq (Γ := ([.and (foHullP (φ d h) c d h) (foHullB (φ d sx) c d),
      foSingM sx x, foEmpty e₀])) (φ := fun u => φ u e₀)
      (fun d₁ d₂ => .impI (.impE (.impE (ND.weakenNil (hcongr d₁ d₂ e₀ e₀)) ND.hyp0) (.eqRefl e₀)))
      (fun χ hχ => by cases hχ with
        | head => simp [foHullP, foHullB, FOFormula.hasFree]
        | tail _ ht => cases ht with
          | head =>
            simp [hasFree_foSingM, natEq_false_of_ne (show d ≠ sx by omega),
              natEq_false_of_ne (show d ≠ x by omega)]
          | tail _ ht2 => cases ht2 with
            | head => simp [hasFree_foEmpty, natEq_false_of_ne (show d ≠ e₀ by omega)]
            | tail _ ht3 => cases ht3)
      (by simp [φ, FOFormula.hasFree,
            natEq_false_of_ne (show d ≠ x by omega), natEq_false_of_ne (show d ≠ y by omega),
            natEq_false_of_ne (show d ≠ sx by omega), natEq_false_of_ne (show d ≠ e₀ by omega)])
      (by omega) (by omega) hBe0 (ND.orIR (ND.andI (.eqRefl y) (.eqRefl e₀))) ?_
    exact ND.orE ND.hyp0 (ND.efqE (foSingM_ne_empty ND.hyp3 ND.hyp4 (ND.eqSymm (ND.andER ND.hyp0))))
      (ND.andEL ND.hyp0)
  -- 3. `foPairM c x y`
  have hpc : ND CGB2Ax ([.and (foHullP (φ d h) c d h) (foHullB (φ d sx) c d), foSingM sx x,
    foEmpty e₀]) (foPairM c x y) := by
    refine foPairM_intro (Γ := ([.and (foHullP (φ d h) c d h) (foHullB (φ d sx) c d), foSingM sx x,
      foEmpty e₀])) (z := d) (fun χ hχ => by cases hχ with
      | head => simp [foHullP, foHullB, FOFormula.hasFree]
      | tail _ ht => cases ht with
        | head =>
          simp [hasFree_foSingM, natEq_false_of_ne (show d ≠ sx by omega),
            natEq_false_of_ne (show d ≠ x by omega)]
        | tail _ ht2 => cases ht2 with
          | head => simp [hasFree_foEmpty, natEq_false_of_ne (show d ≠ e₀ by omega)]
          | tail _ ht3 =>
            cases ht3) (by omega) (by omega) (by omega) (ND.iffI (.impI ?_) (.impI ?_))
    · have hex : ND CGB2Ax (.mem d c :: [.and (foHullP (φ d h) c d h) (foHullB (φ d sx) c d),
        foSingM sx x, foEmpty e₀]) (.ex h (φ d h)) := hullP_upper (ND.andEL ND.hyp1) ND.hyp0
      refine ND.exE_free (fun χ hχ => by cases hχ with
        | head =>
          simp [FOFormula.hasFree, natEq_false_of_ne (show h ≠ d by omega),
            natEq_false_of_ne (show h ≠ c by omega)]
        | tail _ ht => cases ht with
          | head =>
            simp [φ, foHullP, foHullB, FOFormula.hasFree, natEq_false_of_ne (show h ≠ d by omega),
              natEq_false_of_ne (show h ≠ c by omega), natEq_false_of_ne (show h ≠ x by omega),
              natEq_false_of_ne (show h ≠ y by omega), natEq_false_of_ne (show h ≠ sx by omega),
              natEq_false_of_ne (show h ≠ e₀ by omega)]
          | tail _ ht2 => cases ht2 with
            | head =>
              simp [hasFree_foSingM, natEq_false_of_ne (show h ≠ sx by omega),
                natEq_false_of_ne (show h ≠ x by omega)]
            | tail _ ht3 => cases ht3 with
              | head => simp [hasFree_foEmpty, natEq_false_of_ne (show h ≠ e₀ by omega)]
              | tail _ ht4 => cases ht4)
        (by simp [FOFormula.hasFree, natEq_false_of_ne (show h ≠ d by omega),
              natEq_false_of_ne (show h ≠ x by omega),
                natEq_false_of_ne (show h ≠ y by omega)]) hex ?_
      exact ND.orE ND.hyp0 (ND.orIL (ND.andEL ND.hyp0)) (ND.orIR (ND.andEL ND.hyp0))
    · exact ND.orE ND.hyp0 (ND.eqMemLE (ND.eqSymm ND.hyp0) (ND.weaken1 (ND.weaken1 hxc)))
        (ND.eqMemLE (ND.eqSymm ND.hyp0) (ND.weaken1 (ND.weaken1 hyc)))
  exact ND.exI_via_eq (x := p) (y := c) (.impI (foPairM_congr ND.hyp0 (.eqRefl x) (.eqRefl y)))
    (by simp [hasFree_foPairM, natEq_false_of_ne (show p ≠ c by omega),
          natEq_false_of_ne hpx, natEq_false_of_ne hpy]) hpc

/-- Existence of a Kuratowski pair: `∃ p, foKPairM p x y` (`p ≠ x`, `p ≠ y`). -/
theorem nd_kpair_ex {Γ : List FOFormula} {p x y : Nat} (hpx : p ≠ x) (hpy : p ≠ y) :
    ND CGB2Ax Γ (.ex p (foKPairM p x y)) := by
  let a := max p (max x y) + 1
  let b := a + 1
  refine ND.weakenNil (ND.exE_free (fun _ hm => by cases hm)
    (by simp [FOFormula.hasFree, hasFree_foKPairM,
          natEq_false_of_ne (show a ≠ p by omega), natEq_false_of_ne (show a ≠ x by omega),
          natEq_false_of_ne (show a ≠ y by omega)]) (nd_sing_ex (w := a) (x := x) (by omega)) ?_)
  refine ND.exE_free (fun χ hχ => by cases hχ with
      | head =>
        simp [hasFree_foSingM, natEq_false_of_ne (show b ≠ a by omega),
          natEq_false_of_ne (show b ≠ x by omega)]
      | tail _ ht => cases ht)
    (by simp [FOFormula.hasFree, hasFree_foKPairM,
          natEq_false_of_ne (show b ≠ p by omega), natEq_false_of_ne (show b ≠ x by omega),
          natEq_false_of_ne (show b ≠
            y by omega)]) (nd_pair_ex (p := b) (x := x) (y := y) (by omega) (by omega)) ?_
  let q := b + 1
  refine ND.exE_free (fun χ hχ => by cases hχ with
      | head => simp [hasFree_foPairM, natEq_false_of_ne (show q ≠ b by omega),
          natEq_false_of_ne (show q ≠ x by omega), natEq_false_of_ne (show q ≠ y by omega)]
      | tail _ ht => cases ht with
        | head =>
          simp [hasFree_foSingM, natEq_false_of_ne (show q ≠ a by omega),
            natEq_false_of_ne (show q ≠ x by omega)]
        | tail _ ht2 => cases ht2)
    (by simp [FOFormula.hasFree, hasFree_foKPairM,
          natEq_false_of_ne (show q ≠ p by omega), natEq_false_of_ne (show q ≠ x by omega),
          natEq_false_of_ne (show q ≠
            y by omega)]) (nd_pair_ex (p := q) (x := a) (y := b) (by omega) (by omega)) ?_
  exact ND.exI_via_eq (x := p) (y := q) (.impI (foKPairM_congr ND.hyp0 (.eqRefl x) (.eqRefl y)))
    (by simp [hasFree_foKPairM, natEq_false_of_ne (show p ≠ q by omega),
          natEq_false_of_ne hpx, natEq_false_of_ne hpy])
    (foKPairM_intro ND.hyp2 ND.hyp1 ND.hyp0)

/-- Existence of an `M`-powerset: `∃ P, ∀ z, z ∈ P ↔ foSubM z X` (`P ≠ X`, `z ≠ P`, `z ≠ X`). -/
theorem nd_pow_ex {Γ : List FOFormula} {P z X : Nat} (hPX : P ≠ X) (hzP : z ≠ P) (hzX : z ≠ X) :
    ND CGB2Ax Γ (.ex P (.all z (.iff (.mem z P) (foSubM z X)))) := by
  let base := max P (max z X) + 1
  let c := base; let d := base + 1; let h := base + 2
  let φ : Nat → Nat → FOFormula := fun u q => .and (foSubM u X) (.eq q u)
  have hcongr : ∀ d₁ d₂ h₁ h₂,
    ND CGB2Ax [] (.imp (.eq d₁ d₂) (.imp (.eq h₁ h₂) (.iff (φ d₁ h₁) (φ d₂ h₂)))) :=
    fun _ _ _ _ =>
      .impI (.impI (ND.andCongr (foSubM_congr ND.hyp1 (.eqRefl X))
      (ND.eq_congr_iff ND.hyp0 ND.hyp1)))
  have hhull := nd_gb2_hull_at (Γ := []) φ c d h X hcongr
    (by simp [φ, foSubM, FOFormula.usesVar,
          natEq_false_of_ne (show c ≠ d by omega), natEq_false_of_ne (show c ≠ X by omega),
          natEq_false_of_ne (show c ≠ h by omega),
            natEq_false_of_ne (show c ≠ max d X + 1 by omega)])
    (by simp [φ, FOFormula.hasFree, hasFree_foSubM,
          natEq_false_of_ne (show h ≠ d by omega), natEq_false_of_ne (show h ≠ X by omega)])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ND.weakenNil (ND.exE_free (fun _ hm => by cases hm)
    (by simp [FOFormula.hasFree, hasFree_foSubM,
          natEq_false_of_ne (show c ≠ P by omega), natEq_false_of_ne (show c ≠ z by omega),
          natEq_false_of_ne (show c ≠ X by omega)]) hhull ?_)
  have hXc : ND CGB2Ax ([.and (foHullP (φ d h) c d h) (foHullB (φ d X) c d)]) (.mem X c) :=
    hullB_elim_uniq (Γ := ([.and (foHullP (φ d h) c d h) (foHullB (φ d X) c d)]))
      (φ := fun u => φ u X)
      (fun d₁ d₂ => .impI (.impE (.impE (ND.weakenNil (hcongr d₁ d₂ X X)) ND.hyp0) (.eqRefl X)))
      (fun χ hχ => by cases hχ with
        | head => simp [foHullP, foHullB, FOFormula.hasFree]
        | tail _ ht => cases ht)
      (by simp [φ, FOFormula.hasFree, hasFree_foSubM,
            natEq_false_of_ne (show d ≠ X by omega)])
      (by omega) (by omega) (ND.andER ND.hyp0) (ND.andI (foSubM_refl X) (.eqRefl X)) (ND.eqSymm
        (ND.andER ND.hyp0))
  have hall_c :
    ND CGB2Ax ([.and (foHullP (φ d h) c d h) (foHullB (φ d X) c d)])
    (.all z (.iff (.mem z c) (foSubM z X))) := by
    refine ND.allI_free (fun χ hχ => by cases hχ with
      | head => simp [φ, foHullP, foHullB, foHullS, foSub, FOFormula.hasFree, hasFree_foSubM,
          natEq_false_of_ne (show z ≠ d by omega), natEq_false_of_ne (show z ≠ h by omega),
          natEq_false_of_ne (show z ≠ c by omega), natEq_false_of_ne hzX]
      | tail _ ht => cases ht) (ND.iffI (.impI ?_) (.impI ?_))
    · have hex :
        ND CGB2Ax (.mem z c :: [.and (foHullP (φ d h) c d h) (foHullB (φ d X) c d)])
        (.ex h (φ z h)) :=
        hullP_upper_at hcongr
          (by simp [φ, FOFormula.hasFree, hasFree_foSubM,
                natEq_false_of_ne (show d ≠ z by omega), natEq_false_of_ne (show d ≠ X by omega),
                natEq_false_of_ne (show d ≠ h by omega)])
          (by omega) (by omega) (by omega) (by omega) (ND.andEL ND.hyp1) ND.hyp0
      exact ND.exE_free (fun χ hχ => by cases hχ with
        | head =>
          simp [FOFormula.hasFree, natEq_false_of_ne (show h ≠ z by omega),
            natEq_false_of_ne (show h ≠ c by omega)]
        | tail _ ht => cases ht with
          | head => simp [φ, foHullP, foHullB, FOFormula.hasFree, hasFree_foSubM,
              natEq_false_of_ne (show h ≠ d by omega),
              natEq_false_of_ne (show h ≠ c by omega), natEq_false_of_ne (show h ≠ X by omega)]
          | tail _ ht2 => cases ht2)
        (by
          simp [hasFree_foSubM, natEq_false_of_ne (show h ≠ z by omega),
            natEq_false_of_ne (show h ≠ X by omega)])
        hex (ND.andEL ND.hyp0)
    · have hBz :
        ND CGB2Ax (foSubM z X :: [.and (foHullP (φ d h) c d h) (foHullB (φ d X) c d)]) (foHullB
        (φ d z) c d) :=
        hullP_hullB_at hcongr
          (by simp [φ, FOFormula.hasFree, hasFree_foSubM,
                natEq_false_of_ne (show h ≠ d by omega), natEq_false_of_ne (show h ≠ X by omega),
                natEq_false_of_ne (show h ≠ z by omega)])
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (ND.andEL ND.hyp1) (ND.weaken1 hXc) ND.hyp0
      exact hullB_elim_uniq (Γ := foSubM z X :: [.and (foHullP (φ d h) c d h)
        (foHullB (φ d X) c d)]) (φ := fun u => φ u z)
        (fun d₁ d₂ => .impI (.impE (.impE (ND.weakenNil (hcongr d₁ d₂ z z)) ND.hyp0) (.eqRefl z)))
        (fun χ hχ => by cases hχ with
          | head =>
            simp [hasFree_foSubM, natEq_false_of_ne (show d ≠ z by omega),
              natEq_false_of_ne (show d ≠ X by omega)]
          | tail _ ht => cases ht with
            | head => simp [foHullP, foHullB, FOFormula.hasFree]
            | tail _ ht2 => cases ht2)
        (by simp [φ, FOFormula.hasFree, hasFree_foSubM,
              natEq_false_of_ne (show d ≠ z by omega), natEq_false_of_ne (show d ≠ X by omega)])
        (by omega) (by omega) hBz (ND.andI ND.hyp0 (.eqRefl z)) (ND.eqSymm (ND.andER ND.hyp0))
  exact ND.exI_via_eq (x := P) (y := c)
    (.impI (ND.allCongr_free (fun χ hχ => by cases hχ with
      | head =>
        simp [FOFormula.hasFree, natEq_false_of_ne hzP, natEq_false_of_ne (show z ≠ c by omega)]
      | tail _ ht => cases ht) (ND.iffCongr (ND.mem_congr_iff (.eqRefl z) ND.hyp0) (ND.iffRefl _))))
    (by simp [FOFormula.hasFree, hasFree_foSubM, natEq_false_of_ne (show P ≠ c by omega),
          natEq_false_of_ne hPX, natEq_false_of_ne (Ne.symm hzP)]) hall_c

end SetPredRules

end ConjectureMachines.Zf173.Logic
