/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFKits

/-!
# Stages toolkit (`Cryptids.Semantics.Zf173.ZFStagesBase`)

Variable-hygiene toolkit for the `Stages` development: `freshIn`, named-variable quantifier
rules (`allI_at`, `allE_at`, `exI_at`, `exE_at`), simp lemmas computing `subst`/`usesVar`/
`hasBound` on the frozen macros, and the basic `fSub` / `fIsHier` API.
-/


@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace ZFStages

/-! ## 1. Generic toolkit -/

theorem mem_head' {α : Type} (a : α) (l : List α) : a ∈ a :: l := List.Mem.head _
theorem mem_tail' {α : Type} {a : α} (b : α) {l : List α} (h : a ∈ l) : a ∈ b :: l :=
  List.Mem.tail _ h

/-- Look up a hypothesis in a concrete context. -/
scoped syntax "nhyp" : tactic
scoped macro_rules
  | `(tactic| nhyp) =>
    `(tactic| (apply ND.hyp; repeat (first
      | (with_reducible exact mem_head' _ _)
      | apply mem_tail')))

/-- `usesVar`-based freshness of `z` in a context. -/
def freshIn (z : Nat) : List FOFormula → Bool
  | [] => true
  | ψ :: Γ => !ψ.usesVar z && freshIn z Γ

theorem freshIn_spec {z : Nat} : ∀ {Γ : List FOFormula}, freshIn z Γ = true →
    ∀ ψ ∈ Γ, ψ.usesVar z = false
  | [], _, _, hψ => nomatch hψ
  | φ :: Γ, h, ψ, hψ => by
    have h' : (!φ.usesVar z && freshIn z Γ) = true := h
    cases hφ : φ.usesVar z with
    | true =>
      rw [hφ] at h'; simp only [Bool.not_true, Bool.false_and] at h'; exact Bool.noConfusion h'
    | false =>
      rw [hφ] at h'
      simp only [Bool.not_false, Bool.true_and] at h'
      cases hψ with
      | head => exact hφ
      | tail _ ht => exact freshIn_spec h' ψ ht

theorem freshIn_hasFree {z : Nat} {Γ : List FOFormula} (h : freshIn z Γ = true) :
    ∀ ψ ∈ Γ, ψ.hasFree z = false :=
  fun ψ hψ => FOFormula.hasFree_eq_false_of_usesVar (freshIn_spec h ψ hψ)

/-! ## 2. Macro simp lemmas -/

theorem subst_fSub {B a b x y : Nat} (hx : x ≠ B) :
    (fSub B a b).subst x y = fSub B (if a = x then y else a) (if b = x then y else b) := by
  simp only [fSub, FOFormula.subst, ite_eq_right (Ne.symm hx)]

theorem usesVar_fSub {B a b v : Nat} (h1 : v ≠ B) (h2 : v ≠ a) (h3 : v ≠ b) :
    (fSub B a b).usesVar v = false := by
  simp only [fSub, FOFormula.usesVar, natEq_false_of_ne h1, natEq_false_of_ne h2,
    natEq_false_of_ne h3, Bool.or_false]

theorem hasBound_fSub {B a b v : Nat} (h1 : v ≠ B) : (fSub B a b).hasBound v = false := by
  simp only [fSub, FOFormula.hasBound, natEq_false_of_ne h1, Bool.or_false]

theorem subst_fRegOn {B h x y : Nat} (hx : x < B ∨ B + 3 ≤ x) :
    (fRegOn B h).subst x y = fRegOn B (if h = x then y else h) := by
  simp (disch := omega) only [fRegOn, FOFormula.subst, subst_fSub, ite_eq_right]

theorem usesVar_fRegOn {B h v : Nat} (hv : v < B ∨ B + 3 ≤ v) (hh : v ≠ h) :
    (fRegOn B h).usesVar v = false := by
  simp (disch := omega) only [fRegOn, FOFormula.usesVar, usesVar_fSub, natEq_false_of_ne,
    Bool.or_false]

theorem hasBound_fRegOn {B h v : Nat} (hv : v < B ∨ B + 3 ≤ v) :
    (fRegOn B h).hasBound v = false := by
  simp (disch := omega) only [fRegOn, FOFormula.hasBound, hasBound_fSub, natEq_false_of_ne,
    Bool.or_false]

theorem subst_fIsHier {B h x y : Nat} (hx : x < B ∨ B + 4 ≤ x) :
    (fIsHier B h).subst x y = fIsHier B (if h = x then y else h) := by
  simp (disch := omega) only [fIsHier, FOFormula.subst, subst_fSub, subst_fRegOn, ite_eq_right]

theorem usesVar_fIsHier {B h v : Nat} (hv : v < B ∨ B + 4 ≤ v) (hh : v ≠ h) :
    (fIsHier B h).usesVar v = false := by
  simp (disch := omega) only [fIsHier, FOFormula.usesVar, usesVar_fSub, usesVar_fRegOn,
    natEq_false_of_ne, Bool.or_false]

theorem hasBound_fIsHier {B h v : Nat} (hv : v < B ∨ B + 4 ≤ v) :
    (fIsHier B h).hasBound v = false := by
  simp (disch := omega) only [fIsHier, FOFormula.hasBound, hasBound_fSub, hasBound_fRegOn,
    natEq_false_of_ne, Bool.or_false]

theorem subst_fWF {K x v w : Nat} (hv : v < K ∨ K + 5 ≤ v) :
    (fWF K x).subst v w = fWF K (if x = v then w else x) := by
  simp (disch := omega) only [fWF, FOFormula.subst, subst_fIsHier, ite_eq_right]

theorem usesVar_fWF {K x v : Nat} (hv : v < K ∨ K + 5 ≤ v) (hx : v ≠ x) :
    (fWF K x).usesVar v = false := by
  simp (disch := omega) only [fWF, FOFormula.usesVar, usesVar_fIsHier, natEq_false_of_ne,
    Bool.or_false]

theorem hasBound_fWF {K x v : Nat} (hv : v < K ∨ K + 5 ≤ v) :
    (fWF K x).hasBound v = false := by
  simp (disch := omega) only [fWF, FOFormula.hasBound, hasBound_fIsHier, natEq_false_of_ne,
    Bool.or_false]

/-- `Stg(x) := ∃ H, IsHier(H) ∧ x ∈ H` (binders `K..K+4`). -/
def fStg (K x : Nat) : FOFormula := .ex K (.and (fIsHier (K + 1) K) (.mem x K))

theorem subst_fStg {K x v w : Nat} (hv : v < K ∨ K + 5 ≤ v) :
    (fStg K x).subst v w = fStg K (if x = v then w else x) := by
  simp (disch := omega) only [fStg, FOFormula.subst, subst_fIsHier, ite_eq_right]

theorem usesVar_fStg {K x v : Nat} (hv : v < K ∨ K + 5 ≤ v) (hx : v ≠ x) :
    (fStg K x).usesVar v = false := by
  simp (disch := omega) only [fStg, FOFormula.usesVar, usesVar_fIsHier, natEq_false_of_ne,
    Bool.or_false]

theorem hasBound_fStg {K x v : Nat} (hv : v < K ∨ K + 5 ≤ v) :
    (fStg K x).hasBound v = false := by
  simp (disch := omega) only [fStg, FOFormula.hasBound, hasBound_fIsHier, natEq_false_of_ne,
    Bool.or_false]


/-! ## 2a. Generic substitution lemmas -/

theorem subst_of_hasFree_false {x z : Nat} :
    ∀ (φ : FOFormula), φ.hasFree x = false → φ.subst x z = φ
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [FOFormula.hasFree, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormula.subst, ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2)]
  | .mem a b, h => by
    simp only [FOFormula.hasFree, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormula.subst, ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2)]
  | .imp φ ψ, h => by
    simp only [FOFormula.hasFree, Bool.or_eq_false_iff] at h
    simp only [FOFormula.subst, subst_of_hasFree_false φ h.1, subst_of_hasFree_false ψ h.2]
  | .all w φ, h => by
    simp only [FOFormula.subst]
    if hw : w = x then
      rw [ite_eq_left hw]
    else
      rw [ite_eq_right hw]
      have h' : φ.hasFree x = false := by
        have h2 := h
        simp only [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hw), Bool.not_false,
          Bool.true_and] at h2
        exact h2
      rw [subst_of_hasFree_false φ h']

theorem subst_subst_same {x y z : Nat} {φ : FOFormula} (hxy : x ≠ y) :
    (φ.subst x y).subst x z = φ.subst x y :=
  subst_of_hasFree_false _ (FOFormula.hasFree_subst_self_false hxy φ)

theorem subst_subst_fresh {x y z : Nat} :
    ∀ (φ : FOFormula), φ.usesVar z = false → (φ.subst x z).subst z y = φ.subst x y
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormula.subst]
    have ha : (if (if a = x then z else a) = z then y else (if a = x then z else a)) =
        (if a = x then y else a) := by
      if hax : a = x then rw [ite_eq_left hax, ite_eq_left rfl, ite_eq_left hax]
      else rw [ite_eq_right hax, ite_eq_right (Ne.symm h.1), ite_eq_right hax]
    have hb : (if (if b = x then z else b) = z then y else (if b = x then z else b)) =
        (if b = x then y else b) := by
      if hbx : b = x then rw [ite_eq_left hbx, ite_eq_left rfl, ite_eq_left hbx]
      else rw [ite_eq_right hbx, ite_eq_right (Ne.symm h.2), ite_eq_right hbx]
    rw [ha, hb]
  | .mem a b, h => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormula.subst]
    have ha : (if (if a = x then z else a) = z then y else (if a = x then z else a)) =
        (if a = x then y else a) := by
      if hax : a = x then rw [ite_eq_left hax, ite_eq_left rfl, ite_eq_left hax]
      else rw [ite_eq_right hax, ite_eq_right (Ne.symm h.1), ite_eq_right hax]
    have hb : (if (if b = x then z else b) = z then y else (if b = x then z else b)) =
        (if b = x then y else b) := by
      if hbx : b = x then rw [ite_eq_left hbx, ite_eq_left rfl, ite_eq_left hbx]
      else rw [ite_eq_right hbx, ite_eq_right (Ne.symm h.2), ite_eq_right hbx]
    rw [ha, hb]
  | .imp φ ψ, h => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff] at h
    simp only [FOFormula.subst, subst_subst_fresh φ h.1, subst_subst_fresh ψ h.2]
  | .all w φ, h => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    if hwx : w = x then
      simp only [FOFormula.subst, ite_eq_left hwx, ite_eq_right (Ne.symm h.1),
        FOFormula.subst_noop φ h.2]
    else
      simp only [FOFormula.subst, ite_eq_right hwx, ite_eq_right (Ne.symm h.1),
        subst_subst_fresh φ h.2]

theorem usesVar_subst_ne' {v x y : Nat} {φ : FOFormula} (hvy : v ≠ y)
    (h : φ.usesVar v = false) : (φ.subst x y).usesVar v = false :=
  FOFormula.usesVar_subst_ne hvy φ h

/-- Side-condition solver for `subst` / `usesVar` / `hasBound` / `freshIn` goals. -/
scoped syntax "fo_simp" : tactic
scoped macro_rules
  | `(tactic| fo_simp) =>
    `(tactic| ((simp (disch := first | omega | assumption) only [FOFormula.subst,
      FOFormula.usesVar, FOFormula.hasBound, freshIn, natEq_false_of_ne, natEq_self,
      ite_eq_left, ite_eq_right, Bool.or_false, Bool.false_or, Bool.not_false, Bool.not_true,
      Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_true, Bool.true_or,
      subst_fSub, subst_fRegOn, subst_fIsHier, subst_fWF, subst_fStg,
      usesVar_fSub, usesVar_fRegOn, usesVar_fIsHier, usesVar_fWF, usesVar_fStg,
      hasBound_fSub, hasBound_fRegOn, hasBound_fIsHier, hasBound_fWF, hasBound_fStg,
      FOFormula.hasBound_subst, usesVar_subst_ne', subst_subst_same, subst_subst_fresh])
      <;> try rfl))

/-- `fo_simp` with extra simp lemmas/hypotheses. -/
scoped syntax "fo_simp_with" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
scoped macro_rules
  | `(tactic| fo_simp_with [$extra,*]) =>
    `(tactic| ((simp (disch := first | omega | assumption) only [FOFormula.subst,
      FOFormula.usesVar, FOFormula.hasBound, freshIn, natEq_false_of_ne, natEq_self,
      ite_eq_left, ite_eq_right, Bool.or_false, Bool.false_or, Bool.not_false, Bool.not_true,
      Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_true, Bool.true_or,
      subst_fSub, subst_fRegOn, subst_fIsHier, subst_fWF, subst_fStg,
      usesVar_fSub, usesVar_fRegOn, usesVar_fIsHier, usesVar_fWF, usesVar_fStg,
      hasBound_fSub, hasBound_fRegOn, hasBound_fIsHier, hasBound_fWF, hasBound_fStg,
      FOFormula.hasBound_subst, usesVar_subst_ne', subst_subst_same, subst_subst_fresh, $extra,*])
      <;> try rfl))

/-! ## 2b. Named-variable quantifier rules (side conditions are auto-params) -/

variable {Ax : FOFormula → Prop}

theorem allI_at {Γ : List FOFormula} {x : Nat} {φ : FOFormula} (z : Nat) (φz : FOFormula)
    (d : ND Ax Γ φz)
    (hfr : freshIn z Γ = true := by fo_simp) (hbz : φz.hasBound z = false := by fo_simp)
    (hux : φz.usesVar x = false := by fo_simp) (heq : φz.subst z x = φ := by fo_simp) :
    ND Ax Γ (.all x φ) := by
  have h1 : ND Ax Γ (.all z φz) := ND.allI_free (freshIn_hasFree hfr) d
  have h2 := ND.alphaRename_nil (Ax := Ax) (x := z) (y := x) hbz hux
  rw [heq] at h2
  exact .impE (ND.iffEL (ND.weakenNil h2)) h1

/-- `allI` keeping the binder name (the binder itself must be fresh). -/
theorem allI_self {Γ : List FOFormula} {x : Nat} {φ : FOFormula}
    (d : ND Ax Γ φ) (hfr : freshIn x Γ = true := by fo_simp) : ND Ax Γ (.all x φ) :=
  ND.allI_free (freshIn_hasFree hfr) d

theorem allE_at {Γ : List FOFormula} {x : Nat} {φ : FOFormula} (y : Nat) (φy : FOFormula)
    (d : ND Ax Γ (.all x φ))
    (hbx : φ.hasBound x = false := by fo_simp) (hby : φ.hasBound y = false := by fo_simp)
    (heq : φ.subst x y = φy := by fo_simp) : ND Ax Γ φy := by
  rw [← heq]; exact ND.allE hbx hby d

theorem exI_at {Γ : List FOFormula} {x : Nat} {φ : FOFormula} (y : Nat) (φy : FOFormula)
    (d : ND Ax Γ φy)
    (hbx : φ.hasBound x = false := by fo_simp) (hby : φ.hasBound y = false := by fo_simp)
    (heq : φ.subst x y = φy := by fo_simp) : ND Ax Γ (.ex x φ) := by
  rw [← heq] at d; exact ND.exI hbx hby d

theorem exE_at {Γ : List FOFormula} {x : Nat} {φ θ : FOFormula} (z : Nat) (φz : FOFormula)
    (dex : ND Ax Γ (.ex x φ)) (d : ND Ax (φz :: Γ) θ)
    (hbx : φ.hasBound x = false := by fo_simp) (huz : φ.usesVar z = false := by fo_simp)
    (heq : φ.subst x z = φz := by fo_simp)
    (hfr : freshIn z Γ = true := by fo_simp) (hθ : θ.usesVar z = false := by fo_simp) :
    ND Ax Γ θ := by
  have hal := ND.alphaRename_nil (Ax := Ax) (x := x) (y := z) (φ := .not φ)
    (by simp only [FOFormula.hasBound, hbx, Bool.or_false])
    (by simp only [FOFormula.usesVar, huz, Bool.or_false])
  have h3 : ND Ax Γ (.not (.all z ((FOFormula.not φ).subst x z))) :=
    .impE (ND.iffEL (ND.weakenNil (ND.notCongr hal))) dex
  have e : (FOFormula.not φ).subst x z = .not φz := by
    change FOFormula.imp (φ.subst x z) .bot = _
    rw [heq]
  rw [e] at h3
  exact ND.exE_free (freshIn_hasFree hfr) (FOFormula.hasFree_eq_false_of_usesVar hθ) h3 d

/-- `exE` keeping the binder name (the binder itself must be fresh). -/
theorem exE_self {Γ : List FOFormula} {x : Nat} {φ θ : FOFormula}
    (dex : ND Ax Γ (.ex x φ)) (d : ND Ax (φ :: Γ) θ)
    (hfr : freshIn x Γ = true := by fo_simp) (hθ : θ.usesVar x = false := by fo_simp) :
    ND Ax Γ θ :=
  ND.exE_free (freshIn_hasFree hfr) (FOFormula.hasFree_eq_false_of_usesVar hθ) dex d

theorem app1 {Γ : List FOFormula} {A C : FOFormula} (c : ND Ax [] (.imp A C))
    (a : ND Ax Γ A) : ND Ax Γ C := .impE (ND.weakenNil c) a

theorem app2 {Γ : List FOFormula} {A B C : FOFormula} (c : ND Ax [] (.imp A (.imp B C)))
    (a : ND Ax Γ A) (b : ND Ax Γ B) : ND Ax Γ C := .impE (.impE (ND.weakenNil c) a) b

theorem app3 {Γ : List FOFormula} {A B C D : FOFormula}
    (c : ND Ax [] (.imp A (.imp B (.imp C D))))
    (a : ND Ax Γ A) (b : ND Ax Γ B) (cc : ND Ax Γ C) : ND Ax Γ D :=
  .impE (.impE (.impE (ND.weakenNil c) a) b) cc

theorem app4 {Γ : List FOFormula} {A B C D E : FOFormula}
    (c : ND Ax [] (.imp A (.imp B (.imp C (.imp D E)))))
    (a : ND Ax Γ A) (b : ND Ax Γ B) (cc : ND Ax Γ C) (d : ND Ax Γ D) : ND Ax Γ E :=
  .impE (.impE (.impE (.impE (ND.weakenNil c) a) b) cc) d

theorem app5 {Γ : List FOFormula} {A B C D E F : FOFormula}
    (c : ND Ax [] (.imp A (.imp B (.imp C (.imp D (.imp E F))))))
    (a : ND Ax Γ A) (b : ND Ax Γ B) (cc : ND Ax Γ C) (d : ND Ax Γ D) (e : ND Ax Γ E) :
    ND Ax Γ F :=
  .impE (.impE (.impE (.impE (.impE (ND.weakenNil c) a) b) cc) d) e

theorem app6 {Γ : List FOFormula} {A B C D E F G : FOFormula}
    (c : ND Ax [] (.imp A (.imp B (.imp C (.imp D (.imp E (.imp F G)))))))
    (a : ND Ax Γ A) (b : ND Ax Γ B) (cc : ND Ax Γ C) (d : ND Ax Γ D) (e : ND Ax Γ E)
    (f : ND Ax Γ F) : ND Ax Γ G :=
  .impE (.impE (.impE (.impE (.impE (.impE (ND.weakenNil c) a) b) cc) d) e) f

/-! ## 3. `fSub` API -/

theorem fSub_E (C a b z : Nat) {Γ : List FOFormula}
    (d : ND Ax Γ (fSub C a b)) (dz : ND Ax Γ (.mem z a))
    (ha : a ≠ C := by omega) (hb : b ≠ C := by omega) (_hz : z ≠ C := by omega) :
    ND Ax Γ (.mem z b) := by
  unfold fSub at d
  exact .impE (allE_at z (.imp (.mem z a) (.mem z b)) d) dz

theorem fSub_I_at (C a b z : Nat) {Γ : List FOFormula}
    (d : ND Ax (.mem z a :: Γ) (.mem z b)) (hfr : freshIn z Γ = true := by fo_simp)
    (ha : a ≠ C := by omega) (hb : b ≠ C := by omega)
    (hza : z ≠ a := by omega) (hzb : z ≠ b := by omega) (hzC : z ≠ C := by omega) :
    ND Ax Γ (fSub C a b) := by
  unfold fSub
  exact allI_at z (.imp (.mem z a) (.mem z b)) (.impI d) hfr

theorem fSub_shift (C D a b : Nat) {Γ : List FOFormula} (d : ND Ax Γ (fSub C a b))
    (haC : a ≠ C := by omega) (hbC : b ≠ C := by omega)
    (haD : a ≠ D := by omega) (hbD : b ≠ D := by omega) : ND Ax Γ (fSub D a b) := by
  if hCD : C = D then
    subst hCD; exact d
  else
    have h := ND.alphaRename_nil (Ax := Ax) (x := C) (y := D)
      (φ := .imp (.mem C a) (.mem C b)) (by fo_simp) (by fo_simp)
    have e : (FOFormula.imp (.mem C a) (.mem C b)).subst C D = .imp (.mem D a) (.mem D b) := by
      fo_simp
    rw [e] at h
    exact .impE (ND.iffEL (ND.weakenNil h)) d


/-! ## 2c. Propositional helpers and separation -/

theorem notImp_L {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ (.not (.imp φ ψ))) :
    ND Ax Γ φ :=
  ND.byContra (ND.notE (ND.weaken1 d) (.impI (ND.absurd ND.hyp0 ND.hyp1)))

theorem notImp_R {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ (.not (.imp φ ψ))) :
    ND Ax Γ (.not ψ) :=
  ND.notI (ND.notE (ND.weaken1 d) (.impI ND.hyp1))

theorem notAll_ex {Γ : List FOFormula} {x : Nat} {φ : FOFormula}
    (d : ND Ax Γ (.not (.all x φ))) : ND Ax Γ (.ex x (.not φ)) := by
  refine ND.notI (ND.notE (ND.weaken1 d) ?_)
  have h1 : ND Ax [] (.all x (.imp (.not (.not φ)) φ)) := .allI (fun _ hm => nomatch hm) ND.dne
  exact .impE (.impE .allDist (ND.weakenNil h1)) ND.hyp0

/-- Trichotomy formula `a ∈ b ∨ a = b ∨ b ∈ a`. -/
abbrev triF (a b : Nat) : FOFormula := .or (.mem a b) (.or (.eq a b) (.mem b a))

/-- Separation formula `∀ z, z ∈ A ↔ z ∈ a ∧ φ`. -/
abbrev sepF (A a z : Nat) (φ : FOFormula) : FOFormula :=
  .all z (.iff (.mem z A) (.and (.mem z a) φ))

theorem sep_iff (A a z y : Nat) (φ φy : FOFormula) {Γ : List FOFormula}
    (D : ND Ax Γ (sepF A a z φ))
    (hbz : φ.hasBound z = false := by fo_simp) (hby : φ.hasBound y = false := by fo_simp)
    (heq : φ.subst z y = φy := by fo_simp)
    (hAz : A ≠ z := by omega) (haz : a ≠ z := by omega) :
    ND Ax Γ (.iff (.mem y A) (.and (.mem y a) φy)) :=
  allE_at y _ D (by fo_simp_with [hbz]) (by fo_simp_with [hby]) (by fo_simp_with [heq])

theorem sep_in (A a z y : Nat) (φ φy : FOFormula) {Γ : List FOFormula}
    (D : ND Ax Γ (sepF A a z φ)) (dy : ND Ax Γ (.mem y A))
    (hbz : φ.hasBound z = false := by fo_simp) (hby : φ.hasBound y = false := by fo_simp)
    (heq : φ.subst z y = φy := by fo_simp)
    (hAz : A ≠ z := by omega) (haz : a ≠ z := by omega) :
    ND Ax Γ (.and (.mem y a) φy) :=
  .impE (ND.iffEL (sep_iff A a z y φ φy D hbz hby heq hAz haz)) dy

theorem sep_intro (A a z y : Nat) (φ φy : FOFormula) {Γ : List FOFormula}
    (D : ND Ax Γ (sepF A a z φ)) (da : ND Ax Γ (.mem y a)) (dφ : ND Ax Γ φy)
    (hbz : φ.hasBound z = false := by fo_simp) (hby : φ.hasBound y = false := by fo_simp)
    (heq : φ.subst z y = φy := by fo_simp)
    (hAz : A ≠ z := by omega) (haz : a ≠ z := by omega) :
    ND Ax Γ (.mem y A) :=
  .impE (ND.iffER (sep_iff A a z y φ φy D hbz hby heq hAz haz)) (ND.andI da dφ)

theorem sep_sub (C A a z w : Nat) (φ : FOFormula) {Γ : List FOFormula}
    (D : ND Ax Γ (sepF A a z φ))
    (hfr : freshIn w Γ = true := by fo_simp)
    (hbz : φ.hasBound z = false := by fo_simp) (hbw : φ.hasBound w = false := by fo_simp)
    (hAz : A ≠ z := by omega) (haz : a ≠ z := by omega) (hAC : A ≠ C := by omega)
    (haC : a ≠ C := by omega) (hwA : w ≠ A := by omega) (hwa : w ≠ a := by omega)
    (hwC : w ≠ C := by omega) :
    ND Ax Γ (fSub C A a) :=
  fSub_I_at C A a w (ND.andEL (sep_in A a z w φ (φ.subst z w) (ND.weaken1 D) ND.hyp0 hbz hbw rfl
    hAz haz)) hfr hAC haC hwA hwa hwC

/-! ## 4. `fIsHier` API (base `B`; free arguments `≥ B + 4`) -/

theorem hier_reg (B H A a : Nat) {Γ : List FOFormula}
    (dH : ND Ax Γ (fIsHier B H)) (dA : ND Ax Γ (fSub (B + 1) A H)) (da : ND Ax Γ (.mem a A))
    (hH : B + 4 ≤ H := by omega) (hA : B + 4 ≤ A := by omega) (_ha : B + 4 ≤ a := by omega) :
    ND Ax Γ (.ex (B + 1) (.and (.mem (B + 1) A)
      (.all (B + 2) (.imp (.mem (B + 2) A) (.not (.mem (B + 2) (B + 1))))))) := by
  have hr : ND Ax Γ (fRegOn B H) := ND.andEL dH
  unfold fRegOn at hr
  have h1 := allE_at A (.imp (.and (fSub (B + 1) A H) (.ex (B + 1) (.mem (B + 1) A)))
    (.ex (B + 1) (.and (.mem (B + 1) A)
      (.all (B + 2) (.imp (.mem (B + 2) A) (.not (.mem (B + 2) (B + 1)))))))) hr
  exact .impE h1 (ND.andI dA (exI_at a (.mem a A) da))

theorem hier_cum (B H S x : Nat) {Γ : List FOFormula}
    (dH : ND Ax Γ (fIsHier B H)) (dS : ND Ax Γ (.mem S H))
    (hH : B + 4 ≤ H := by omega) (hS : B + 4 ≤ S := by omega) (hx : B + 4 ≤ x := by omega) :
    ND Ax Γ (.iff (.mem x S)
      (.ex (B + 2) (.and (.mem (B + 2) H) (.and (.mem (B + 2) S) (fSub (B + 3) x (B + 2)))))) := by
  have hc := ND.andER dH
  have h1 := allE_at S (.imp (.mem S H) (.all (B + 1) (.iff (.mem (B + 1) S)
      (.ex (B + 2) (.and (.mem (B + 2) H) (.and (.mem (B + 2) S)
        (fSub (B + 3) (B + 1) (B + 2)))))))) hc
  exact allE_at x _ (.impE h1 dS)

theorem hier_cumE (B H S x : Nat) {Γ : List FOFormula}
    (dH : ND Ax Γ (fIsHier B H)) (dS : ND Ax Γ (.mem S H)) (dx : ND Ax Γ (.mem x S))
    (hH : B + 4 ≤ H := by omega) (hS : B + 4 ≤ S := by omega) (hx : B + 4 ≤ x := by omega) :
    ND Ax Γ (.ex (B + 2) (.and (.mem (B + 2) H) (.and (.mem (B + 2) S)
      (fSub (B + 3) x (B + 2))))) :=
  .impE (ND.iffEL (hier_cum B H S x dH dS)) dx

theorem hier_cumI (B H S T x : Nat) {Γ : List FOFormula}
    (dH : ND Ax Γ (fIsHier B H)) (dS : ND Ax Γ (.mem S H)) (dT : ND Ax Γ (.mem T H))
    (dTS : ND Ax Γ (.mem T S)) (dx : ND Ax Γ (fSub (B + 3) x T))
    (hH : B + 4 ≤ H := by omega) (hS : B + 4 ≤ S := by omega) (hT : B + 4 ≤ T := by omega)
    (hx : B + 4 ≤ x := by omega) : ND Ax Γ (.mem x S) :=
  .impE (ND.iffER (hier_cum B H S x dH dS))
    (exI_at T (.and (.mem T H) (.and (.mem T S) (fSub (B + 3) x T)))
      (ND.andI dT (ND.andI dTS dx)))

end ZFStages

end ConjectureMachines.Semantics.Zf173
