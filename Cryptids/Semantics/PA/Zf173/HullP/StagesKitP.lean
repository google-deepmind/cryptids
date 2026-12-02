/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.HullP.FOFormulaP
public import Cryptids.Semantics.Zf173.ZFStagesColl
public import Cryptids.Semantics.Zf173.ZFStagesWF
public import Cryptids.Semantics.Zf173.ZFStagesStg
public import Cryptids.Semantics.Zf173.ZFStagesHier

/-!
# `StagesKitP`: Relativized `coll` and `minWit` over `FOFormulaP` (`HullP.StagesKitP`)
-/

attribute [-simp] Nat.add_eq_left Nat.left_eq_add Nat.add_eq_right Nat.right_eq_add

@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173.HullP

open ConjectureMachines
open ConjectureMachines.Zf173.Logic
open ConjectureMachines.Semantics.Zf173

namespace ZFStagesP
/-! ## 1. Generic toolkit -/

theorem mem_head' {α : Type} (a : α) (l : List α) : a ∈ a :: l := List.Mem.head _
theorem mem_tail' {α : Type} {a : α} (b : α) {l : List α} (h : a ∈ l) : a ∈ b :: l :=
  List.Mem.tail _ h

/-- Look up a hypothesis in a concrete context. -/
local syntax "nhypP" : tactic
local macro_rules
  | `(tactic| nhypP) =>
    `(tactic| (apply NDP.hyp; repeat (first | (exact mem_head' _ _) | apply mem_tail')))

/-- `usesVar`-based freshness of `z` in a context. -/
def freshIn (z : Nat) : List FOFormulaP → Bool
  | [] => true
  | ψ :: Γ => !ψ.usesVar z && freshIn z Γ

theorem freshIn_spec {z : Nat} : ∀ {Γ : List FOFormulaP}, freshIn z Γ = true →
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

theorem freshIn_hasFree {z : Nat} {Γ : List FOFormulaP} (h : freshIn z Γ = true) :
    ∀ ψ ∈ Γ, ψ.hasFree z = false :=
  fun ψ hψ => FOFormulaP.hasFree_eq_false_of_usesVar (freshIn_spec h ψ hψ)

/-! ## 2. Macro simp lemmas -/

theorem subst_fSubP {B a b x y : Nat} (hx : x ≠ B) :
    (fSubP B a b).subst x y = fSubP B (if a = x then y else a) (if b = x then y else b) := by
  simp only [fSubP, FOFormulaP.subst, ite_eq_right (Ne.symm hx)]

theorem usesVar_fSubP {B a b v : Nat} (h1 : v ≠ B) (h2 : v ≠ a) (h3 : v ≠ b) :
    (fSubP B a b).usesVar v = false := by
  simp only [fSubP, FOFormulaP.usesVar, FOFormulaP.natEq_false_of_ne' h1,
    FOFormulaP.natEq_false_of_ne' h2,
    FOFormulaP.natEq_false_of_ne' h3, Bool.or_false]

theorem hasBound_fSubP {B a b v : Nat} (h1 : v ≠ B) : (fSubP B a b).hasBound v = false := by
  simp only [fSubP, FOFormulaP.hasBound, FOFormulaP.natEq_false_of_ne' h1, Bool.or_false]

theorem subst_fRegOnP {B h x y : Nat} (hx : x < B ∨ B + 3 ≤ x) :
    (fRegOnP B h).subst x y = fRegOnP B (if h = x then y else h) := by
  simp (disch := omega) only [fRegOnP, FOFormulaP.not, FOFormulaP.and, FOFormulaP.ex,
    FOFormulaP.subst, subst_fSubP, ite_eq_right]

theorem usesVar_fRegOnP {B h v : Nat} (hv : v < B ∨ B + 3 ≤ v) (hh : v ≠ h) :
    (fRegOnP B h).usesVar v = false := by
  simp (disch := omega) only [fRegOnP, FOFormulaP.not, FOFormulaP.and, FOFormulaP.ex,
    FOFormulaP.usesVar, usesVar_fSubP, FOFormulaP.natEq_false_of_ne', Bool.or_false]

theorem hasBound_fRegOnP {B h v : Nat} (hv : v < B ∨ B + 3 ≤ v) :
    (fRegOnP B h).hasBound v = false := by
  simp (disch := omega) only [fRegOnP, FOFormulaP.not, FOFormulaP.and, FOFormulaP.ex,
    FOFormulaP.hasBound, hasBound_fSubP, FOFormulaP.natEq_false_of_ne', Bool.or_false]

theorem subst_fIsHierP {B h x y : Nat} (hx : x < B ∨ B + 4 ≤ x) :
    (fIsHierP B h).subst x y = fIsHierP B (if h = x then y else h) := by
  simp (disch := omega) only [fIsHierP, FOFormulaP.not, FOFormulaP.and, FOFormulaP.iff,
    FOFormulaP.ex,
    FOFormulaP.subst, subst_fSubP, subst_fRegOnP, ite_eq_right]

theorem usesVar_fIsHierP {B h v : Nat} (hv : v < B ∨ B + 4 ≤ v) (hh : v ≠ h) :
    (fIsHierP B h).usesVar v = false := by
  simp (disch := omega) only [fIsHierP, FOFormulaP.not, FOFormulaP.and, FOFormulaP.iff,
    FOFormulaP.ex,
    FOFormulaP.usesVar, usesVar_fSubP, usesVar_fRegOnP, FOFormulaP.natEq_false_of_ne',
      Bool.or_false]

theorem hasBound_fIsHierP {B h v : Nat} (hv : v < B ∨ B + 4 ≤ v) :
    (fIsHierP B h).hasBound v = false := by
  simp (disch := omega) only [fIsHierP, FOFormulaP.not, FOFormulaP.and, FOFormulaP.iff,
    FOFormulaP.ex,
    FOFormulaP.hasBound, hasBound_fSubP, hasBound_fRegOnP, FOFormulaP.natEq_false_of_ne',
      Bool.or_false]

theorem subst_fWFP {K x v w : Nat} (hv : v < K ∨ K + 5 ≤ v) :
    (fWFP K x).subst v w = fWFP K (if x = v then w else x) := by
  simp (disch := omega) only [fWFP, FOFormulaP.not, FOFormulaP.and, FOFormulaP.ex,
    FOFormulaP.subst, subst_fIsHierP, ite_eq_right]

theorem usesVar_fWFP {K x v : Nat} (hv : v < K ∨ K + 5 ≤ v) (hx : v ≠ x) :
    (fWFP K x).usesVar v = false := by
  simp (disch := omega) only [fWFP, FOFormulaP.not, FOFormulaP.and, FOFormulaP.ex,
    FOFormulaP.usesVar, usesVar_fIsHierP, FOFormulaP.natEq_false_of_ne', Bool.or_false]

theorem hasBound_fWFP {K x v : Nat} (hv : v < K ∨ K + 5 ≤ v) :
    (fWFP K x).hasBound v = false := by
  simp (disch := omega) only [fWFP, FOFormulaP.not, FOFormulaP.and, FOFormulaP.ex,
    FOFormulaP.hasBound, hasBound_fIsHierP, FOFormulaP.natEq_false_of_ne', Bool.or_false]

/-- `Stg(x) := ∃ H, IsHier(H) ∧ x ∈ H` (binders `K..K+4`). -/
def fStgP (K x : Nat) : FOFormulaP := .ex K (.and (fIsHierP (K + 1) K) (.mem x K))

theorem subst_fStgP {K x v w : Nat} (hv : v < K ∨ K + 5 ≤ v) :
    (fStgP K x).subst v w = fStgP K (if x = v then w else x) := by
  simp (disch := omega) only [fStgP, FOFormulaP.not, FOFormulaP.and, FOFormulaP.ex,
    FOFormulaP.subst, subst_fIsHierP, ite_eq_right]

theorem usesVar_fStgP {K x v : Nat} (hv : v < K ∨ K + 5 ≤ v) (hx : v ≠ x) :
    (fStgP K x).usesVar v = false := by
  simp (disch := omega) only [fStgP, FOFormulaP.not, FOFormulaP.and, FOFormulaP.ex,
    FOFormulaP.usesVar, usesVar_fIsHierP, FOFormulaP.natEq_false_of_ne', Bool.or_false]

theorem hasBound_fStgP {K x v : Nat} (hv : v < K ∨ K + 5 ≤ v) :
    (fStgP K x).hasBound v = false := by
  simp (disch := omega) only [fStgP, FOFormulaP.not, FOFormulaP.and, FOFormulaP.ex,
    FOFormulaP.hasBound, hasBound_fIsHierP, FOFormulaP.natEq_false_of_ne', Bool.or_false]


/-! ## 2a. Generic substitution lemmas -/

private theorem listSubst_of_listUsesVar_false {x z : Nat} :
    ∀ xs : List Nat, FOFormulaP.listUsesVar x xs = false → FOFormulaP.listSubst x z xs = xs
  | [], _ => rfl
  | a :: xs, h => by
    simp only [FOFormulaP.listUsesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormulaP.listSubst, ite_eq_right (Ne.symm h.1),
      listSubst_of_listUsesVar_false xs h.2]

private theorem listSubst_listSubst_fresh {x y z : Nat} :
    ∀ xs : List Nat, FOFormulaP.listUsesVar z xs = false →
      FOFormulaP.listSubst z y (FOFormulaP.listSubst x z xs) = FOFormulaP.listSubst x y xs
  | [], _ => rfl
  | a :: xs, h => by
    simp only [FOFormulaP.listUsesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormulaP.listSubst]
    have ha : (if (if a = x then z else a) = z then y else (if a = x then z else a)) =
        (if a = x then y else a) := by
      if hax : a = x then rw [ite_eq_left hax, ite_eq_left rfl, ite_eq_left hax]
      else rw [ite_eq_right hax, ite_eq_right (Ne.symm h.1), ite_eq_right hax]
    rw [ha, listSubst_listSubst_fresh xs h.2]

theorem subst_of_hasFree_false {x z : Nat} :
    ∀ (φ : FOFormulaP), φ.hasFree x = false → φ.subst x z = φ
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [FOFormulaP.hasFree, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormulaP.subst, ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2)]
  | .mem a b, h => by
    simp only [FOFormulaP.hasFree, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormulaP.subst, ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2)]
  | .pred _ xs _, h => by
    simp only [FOFormulaP.hasFree] at h
    simp only [FOFormulaP.subst, listSubst_of_listUsesVar_false xs h]
  | .imp φ ψ, h => by
    simp only [FOFormulaP.hasFree, Bool.or_eq_false_iff] at h
    simp only [FOFormulaP.subst, subst_of_hasFree_false φ h.1, subst_of_hasFree_false ψ h.2]
  | .all w φ, h => by
    simp only [FOFormulaP.subst]
    if hw : w = x then
      rw [ite_eq_left hw]
    else
      rw [ite_eq_right hw]
      have h' : φ.hasFree x = false := by
        have h2 := h
        simp only [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (Ne.symm hw), Bool.not_false,
          Bool.true_and] at h2
        exact h2
      rw [subst_of_hasFree_false φ h']

theorem subst_subst_same {x y z : Nat} {φ : FOFormulaP} (hxy : x ≠ y) :
    (φ.subst x y).subst x z = φ.subst x y :=
  subst_of_hasFree_false _ (FOFormulaP.hasFree_subst_self_false hxy φ)

theorem subst_subst_fresh {x y z : Nat} :
    ∀ (φ : FOFormulaP), φ.usesVar z = false → (φ.subst x z).subst z y = φ.subst x y
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormulaP.subst]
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
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormulaP.subst]
    have ha : (if (if a = x then z else a) = z then y else (if a = x then z else a)) =
        (if a = x then y else a) := by
      if hax : a = x then rw [ite_eq_left hax, ite_eq_left rfl, ite_eq_left hax]
      else rw [ite_eq_right hax, ite_eq_right (Ne.symm h.1), ite_eq_right hax]
    have hb : (if (if b = x then z else b) = z then y else (if b = x then z else b)) =
        (if b = x then y else b) := by
      if hbx : b = x then rw [ite_eq_left hbx, ite_eq_left rfl, ite_eq_left hbx]
      else rw [ite_eq_right hbx, ite_eq_right (Ne.symm h.2), ite_eq_right hbx]
    rw [ha, hb]
  | .pred _ xs _, h => by
    simp only [FOFormulaP.usesVar] at h
    simp only [FOFormulaP.subst, listSubst_listSubst_fresh xs h]
  | .imp φ ψ, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff] at h
    simp only [FOFormulaP.subst, subst_subst_fresh φ h.1, subst_subst_fresh ψ h.2]
  | .all w φ, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    if hwx : w = x then
      simp only [FOFormulaP.subst, ite_eq_left hwx, ite_eq_right (Ne.symm h.1),
        FOFormulaP.subst_noop φ h.2]
    else
      simp only [FOFormulaP.subst, ite_eq_right hwx, ite_eq_right (Ne.symm h.1),
        subst_subst_fresh φ h.2]

theorem usesVar_subst_ne' {v x y : Nat} {φ : FOFormulaP} (hvy : v ≠ y)
    (h : φ.usesVar v = false) : (φ.subst x y).usesVar v = false :=
  FOFormulaP.usesVar_subst_ne hvy φ h

/-- Side-condition solver for `subst` / `usesVar` / `hasBound` / `freshIn` goals. -/
local syntax "fo_simpP" : tactic
local macro_rules
  | `(tactic| fo_simpP) =>
    `(tactic| ((simp (disch := first | omega | assumption) only [FOFormulaP.not, FOFormulaP.or,
      FOFormulaP.and, FOFormulaP.iff, FOFormulaP.ex, FOFormulaP.subst,
      FOFormulaP.usesVar, FOFormulaP.hasBound, freshIn, FOFormulaP.natEq_false_of_ne', natEq_self,
      ite_eq_left, ite_eq_right, ↓reduceIte, Bool.or_false, Bool.false_or, Bool.not_false,
        Bool.not_true,
      Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_true, Bool.true_or,
        Bool.or_self,
      subst_fSubP, subst_fRegOnP, subst_fIsHierP, subst_fWFP, subst_fStgP,
      usesVar_fSubP, usesVar_fRegOnP, usesVar_fIsHierP, usesVar_fWFP, usesVar_fStgP,
      hasBound_fSubP, hasBound_fRegOnP, hasBound_fIsHierP, hasBound_fWFP, hasBound_fStgP,
      FOFormulaP.hasBound_subst, usesVar_subst_ne', subst_subst_same, subst_subst_fresh])
      <;> try rfl))

/-- `fo_simp` with extra simp lemmas/hypotheses. -/
local syntax "fo_simp_withP" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| fo_simp_withP [$extra,*]) =>
    `(tactic| ((simp (disch := first | omega | assumption) only [FOFormulaP.not, FOFormulaP.or,
      FOFormulaP.and, FOFormulaP.iff, FOFormulaP.ex, FOFormulaP.subst,
      FOFormulaP.usesVar, FOFormulaP.hasBound, freshIn, FOFormulaP.natEq_false_of_ne', natEq_self,
      ite_eq_left, ite_eq_right, ↓reduceIte, Bool.or_false, Bool.false_or, Bool.not_false,
        Bool.not_true,
      Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_true, Bool.true_or,
        Bool.or_self,
      subst_fSubP, subst_fRegOnP, subst_fIsHierP, subst_fWFP, subst_fStgP,
      usesVar_fSubP, usesVar_fRegOnP, usesVar_fIsHierP, usesVar_fWFP, usesVar_fStgP,
      hasBound_fSubP, hasBound_fRegOnP, hasBound_fIsHierP, hasBound_fWFP, hasBound_fStgP,
      FOFormulaP.hasBound_subst, usesVar_subst_ne', subst_subst_same, subst_subst_fresh, $extra,*])
      <;> try rfl))

/-! ## 2b. Named-variable quantifier rules (side conditions are auto-params) -/

variable {Ax : FOFormulaP → Prop}

def allI_at {Γ : List FOFormulaP} {x : Nat} {φ : FOFormulaP} (z : Nat) (φz : FOFormulaP)
    (d : NDP Ax Γ φz)
    (hfr : freshIn z Γ = true := by fo_simpP) (hbz : φz.hasBound z = false := by fo_simpP)
    (hux : φz.usesVar x = false := by fo_simpP) (heq : φz.subst z x = φ := by fo_simpP) :
    NDP Ax Γ (.all x φ) := by
  have h1 : NDP Ax Γ (.all z φz) := NDP.allI_free (freshIn_hasFree hfr) d
  have h2 := NDP.alphaRename_nil (Ax := Ax) (x := z) (y := x) hbz hux
  rw [heq] at h2
  exact .impE (NDP.iffEL (NDP.weakenNil h2)) h1

/-- `allI` keeping the binder name (the binder itself must be fresh). -/
def allI_self {Γ : List FOFormulaP} {x : Nat} {φ : FOFormulaP}
    (d : NDP Ax Γ φ) (hfr : freshIn x Γ = true := by fo_simpP) : NDP Ax Γ (.all x φ) :=
  NDP.allI_free (freshIn_hasFree hfr) d

def allE_at {Γ : List FOFormulaP} {x : Nat} {φ : FOFormulaP} (y : Nat) (φy : FOFormulaP)
    (d : NDP Ax Γ (.all x φ))
    (hbx : φ.hasBound x = false := by fo_simpP) (hby : φ.hasBound y = false := by fo_simpP)
    (heq : φ.subst x y = φy := by fo_simpP) : NDP Ax Γ φy := by
  rw [← heq]; exact NDP.allE hbx hby d

def exI_at {Γ : List FOFormulaP} {x : Nat} {φ : FOFormulaP} (y : Nat) (φy : FOFormulaP)
    (d : NDP Ax Γ φy)
    (hbx : φ.hasBound x = false := by fo_simpP) (hby : φ.hasBound y = false := by fo_simpP)
    (heq : φ.subst x y = φy := by fo_simpP) : NDP Ax Γ (.ex x φ) := by
  rw [← heq] at d; exact NDP.exI hbx hby d

def exE_at {Γ : List FOFormulaP} {x : Nat} {φ θ : FOFormulaP} (z : Nat) (φz : FOFormulaP)
    (dex : NDP Ax Γ (.ex x φ)) (d : NDP Ax (φz :: Γ) θ)
    (hbx : φ.hasBound x = false := by fo_simpP) (huz : φ.usesVar z = false := by fo_simpP)
    (heq : φ.subst x z = φz := by fo_simpP)
    (hfr : freshIn z Γ = true := by fo_simpP) (hθ : θ.usesVar z = false := by fo_simpP) :
    NDP Ax Γ θ := by
  have hal := NDP.alphaRename_nil (Ax := Ax) (x := x) (y := z) (φ := .not φ)
    (by simp only [FOFormulaP.not, FOFormulaP.hasBound, hbx, Bool.or_false])
    (by simp only [FOFormulaP.not, FOFormulaP.usesVar, huz, Bool.or_false])
  have h3 : NDP Ax Γ (.not (.all z ((FOFormulaP.not φ).subst x z))) :=
    .impE (NDP.iffEL (NDP.weakenNil (NDP.notCongr hal))) dex
  have e : (FOFormulaP.not φ).subst x z = .not φz := by
    change FOFormulaP.imp (φ.subst x z) .bot = FOFormulaP.imp φz .bot
    rw [heq]
  rw [e] at h3
  exact NDP.exE_free (freshIn_hasFree hfr) (FOFormulaP.hasFree_eq_false_of_usesVar hθ) h3 d

/-- `exE` keeping the binder name (the binder itself must be fresh). -/
def exE_self {Γ : List FOFormulaP} {x : Nat} {φ θ : FOFormulaP}
    (dex : NDP Ax Γ (.ex x φ)) (d : NDP Ax (φ :: Γ) θ)
    (hfr : freshIn x Γ = true := by fo_simpP) (hθ : θ.usesVar x = false := by fo_simpP) :
    NDP Ax Γ θ :=
  NDP.exE_free (freshIn_hasFree hfr) (FOFormulaP.hasFree_eq_false_of_usesVar hθ) dex d

def app1 {Γ : List FOFormulaP} {A C : FOFormulaP} (c : NDP Ax [] (.imp A C))
    (a : NDP Ax Γ A) : NDP Ax Γ C := .impE (NDP.weakenNil c) a

def app2 {Γ : List FOFormulaP} {A B C : FOFormulaP} (c : NDP Ax [] (.imp A (.imp B C)))
    (a : NDP Ax Γ A) (b : NDP Ax Γ B) : NDP Ax Γ C := .impE (.impE (NDP.weakenNil c) a) b

def app3 {Γ : List FOFormulaP} {A B C D : FOFormulaP}
    (c : NDP Ax [] (.imp A (.imp B (.imp C D))))
    (a : NDP Ax Γ A) (b : NDP Ax Γ B) (cc : NDP Ax Γ C) : NDP Ax Γ D :=
  .impE (.impE (.impE (NDP.weakenNil c) a) b) cc

def app4 {Γ : List FOFormulaP} {A B C D E : FOFormulaP}
    (c : NDP Ax [] (.imp A (.imp B (.imp C (.imp D E)))))
    (a : NDP Ax Γ A) (b : NDP Ax Γ B) (cc : NDP Ax Γ C) (d : NDP Ax Γ D) : NDP Ax Γ E :=
  .impE (.impE (.impE (.impE (NDP.weakenNil c) a) b) cc) d

def app5 {Γ : List FOFormulaP} {A B C D E F : FOFormulaP}
    (c : NDP Ax [] (.imp A (.imp B (.imp C (.imp D (.imp E F))))))
    (a : NDP Ax Γ A) (b : NDP Ax Γ B) (cc : NDP Ax Γ C) (d : NDP Ax Γ D) (e : NDP Ax Γ E) :
    NDP Ax Γ F :=
  .impE (.impE (.impE (.impE (.impE (NDP.weakenNil c) a) b) cc) d) e

def app6 {Γ : List FOFormulaP} {A B C D E F G : FOFormulaP}
    (c : NDP Ax [] (.imp A (.imp B (.imp C (.imp D (.imp E (.imp F G)))))))
    (a : NDP Ax Γ A) (b : NDP Ax Γ B) (cc : NDP Ax Γ C) (d : NDP Ax Γ D) (e : NDP Ax Γ E)
    (f : NDP Ax Γ F) : NDP Ax Γ G :=
  .impE (.impE (.impE (.impE (.impE (.impE (NDP.weakenNil c) a) b) cc) d) e) f

/-! ## 3. `fSubP` API -/

def fSub_E (C a b z : Nat) {Γ : List FOFormulaP}
    (d : NDP Ax Γ (fSubP C a b)) (dz : NDP Ax Γ (.mem z a))
    (ha : a ≠ C := by omega) (hb : b ≠ C := by omega) (_hz : z ≠ C := by omega) :
    NDP Ax Γ (.mem z b) := by
  unfold fSubP at d
  exact .impE (allE_at z (.imp (.mem z a) (.mem z b)) d) dz

def fSub_I_at (C a b z : Nat) {Γ : List FOFormulaP}
    (d : NDP Ax (.mem z a :: Γ) (.mem z b)) (hfr : freshIn z Γ = true := by fo_simpP)
    (ha : a ≠ C := by omega) (hb : b ≠ C := by omega)
    (hza : z ≠ a := by omega) (hzb : z ≠ b := by omega) (hzC : z ≠ C := by omega) :
    NDP Ax Γ (fSubP C a b) := by
  unfold fSubP
  exact allI_at z (.imp (.mem z a) (.mem z b)) (.impI d) hfr

def fSub_shift (C D a b : Nat) {Γ : List FOFormulaP} (d : NDP Ax Γ (fSubP C a b))
    (haC : a ≠ C := by omega) (hbC : b ≠ C := by omega)
    (haD : a ≠ D := by omega) (hbD : b ≠ D := by omega) : NDP Ax Γ (fSubP D a b) := by
  if hCD : C = D then
    subst hCD; exact d
  else
    have h := NDP.alphaRename_nil (Ax := Ax) (x := C) (y := D)
      (φ := .imp (.mem C a) (.mem C b)) (by fo_simpP) (by fo_simpP)
    have e : (FOFormulaP.imp (.mem C a) (.mem C b)).subst C D = .imp (.mem D a) (.mem D b) := by
      fo_simpP
    rw [e] at h
    exact .impE (NDP.iffEL (NDP.weakenNil h)) d


/-! ## 2c. Propositional helpers and separation -/

def notImp_L {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d : NDP Ax Γ (.not (.imp φ ψ))) :
    NDP Ax Γ φ :=
  NDP.byContra (NDP.notE (NDP.weaken1 d) (.impI (NDP.absurd NDP.hyp0 NDP.hyp1)))

def notImp_R {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d : NDP Ax Γ (.not (.imp φ ψ))) :
    NDP Ax Γ (.not ψ) :=
  NDP.notI (NDP.notE (NDP.weaken1 d) (.impI NDP.hyp1))

def notAll_ex {Γ : List FOFormulaP} {x : Nat} {φ : FOFormulaP}
    (d : NDP Ax Γ (.not (.all x φ))) : NDP Ax Γ (.ex x (.not φ)) := by
  refine NDP.notI (NDP.notE (NDP.weaken1 d) ?_)
  have h1 : NDP Ax [] (.all x (.imp (.not (.not φ)) φ)) := NDP.allI rfl (.impI (.dne NDP.hyp0))
  exact .impE (.allDist (NDP.weakenNil h1)) NDP.hyp0

/-- Trichotomy formula `a ∈ b ∨ a = b ∨ b ∈ a`. -/
abbrev triF (a b : Nat) : FOFormulaP := .or (.mem a b) (.or (.eq a b) (.mem b a))

/-- Separation formula `∀ z, z ∈ A ↔ z ∈ a ∧ φ`. -/
abbrev sepF (A a z : Nat) (φ : FOFormulaP) : FOFormulaP :=
  .all z (.iff (.mem z A) (.and (.mem z a) φ))

def sep_iff (A a z y : Nat) (φ φy : FOFormulaP) {Γ : List FOFormulaP}
    (D : NDP Ax Γ (sepF A a z φ))
    (hbz : φ.hasBound z = false := by fo_simpP) (hby : φ.hasBound y = false := by fo_simpP)
    (heq : φ.subst z y = φy := by fo_simpP)
    (hAz : A ≠ z := by omega) (haz : a ≠ z := by omega) :
    NDP Ax Γ (.iff (.mem y A) (.and (.mem y a) φy)) :=
  allE_at y _ D (by fo_simp_withP [hbz]) (by fo_simp_withP [hby]) (by fo_simp_withP [heq])

def sep_in (A a z y : Nat) (φ φy : FOFormulaP) {Γ : List FOFormulaP}
    (D : NDP Ax Γ (sepF A a z φ)) (dy : NDP Ax Γ (.mem y A))
    (hbz : φ.hasBound z = false := by fo_simpP) (hby : φ.hasBound y = false := by fo_simpP)
    (heq : φ.subst z y = φy := by fo_simpP)
    (hAz : A ≠ z := by omega) (haz : a ≠ z := by omega) :
    NDP Ax Γ (.and (.mem y a) φy) :=
  .impE (NDP.iffEL (sep_iff A a z y φ φy D hbz hby heq hAz haz)) dy

def sep_intro (A a z y : Nat) (φ φy : FOFormulaP) {Γ : List FOFormulaP}
    (D : NDP Ax Γ (sepF A a z φ)) (da : NDP Ax Γ (.mem y a)) (dφ : NDP Ax Γ φy)
    (hbz : φ.hasBound z = false := by fo_simpP) (hby : φ.hasBound y = false := by fo_simpP)
    (heq : φ.subst z y = φy := by fo_simpP)
    (hAz : A ≠ z := by omega) (haz : a ≠ z := by omega) :
    NDP Ax Γ (.mem y A) :=
  .impE (NDP.iffER (sep_iff A a z y φ φy D hbz hby heq hAz haz)) (NDP.andI da dφ)

def sep_sub (C A a z w : Nat) (φ : FOFormulaP) {Γ : List FOFormulaP}
    (D : NDP Ax Γ (sepF A a z φ))
    (hfr : freshIn w Γ = true := by fo_simpP)
    (hbz : φ.hasBound z = false := by fo_simpP) (hbw : φ.hasBound w = false := by fo_simpP)
    (hAz : A ≠ z := by omega) (haz : a ≠ z := by omega) (hAC : A ≠ C := by omega)
    (haC : a ≠ C := by omega) (hwA : w ≠ A := by omega) (hwa : w ≠ a := by omega)
    (hwC : w ≠ C := by omega) :
    NDP Ax Γ (fSubP C A a) :=
  fSub_I_at C A a w (NDP.andEL (sep_in A a z w φ (φ.subst z w) (NDP.weaken1 D) NDP.hyp0 hbz hbw rfl
    hAz haz)) hfr hAC haC hwA hwa hwC

/-! ## 4. `fIsHierP` API (base `B`; free arguments `≥ B + 4`) -/

def hier_reg (B H A a : Nat) {Γ : List FOFormulaP}
    (dH : NDP Ax Γ (fIsHierP B H)) (dA : NDP Ax Γ (fSubP (B + 1) A H)) (da : NDP Ax Γ (.mem a A))
    (hH : B + 4 ≤ H := by omega) (hA : B + 4 ≤ A := by omega) (_ha : B + 4 ≤ a := by omega) :
    NDP Ax Γ (.ex (B + 1) (.and (.mem (B + 1) A)
      (.all (B + 2) (.imp (.mem (B + 2) A) (.not (.mem (B + 2) (B + 1))))))) := by
  have hr : NDP Ax Γ (fRegOnP B H) := NDP.andEL dH
  unfold fRegOnP at hr
  have h1 := allE_at A (.imp (.and (fSubP (B + 1) A H) (.ex (B + 1) (.mem (B + 1) A)))
    (.ex (B + 1) (.and (.mem (B + 1) A)
      (.all (B + 2) (.imp (.mem (B + 2) A) (.not (.mem (B + 2) (B + 1)))))))) hr
  exact .impE h1 (NDP.andI dA (exI_at a (.mem a A) da))

def hier_cum (B H S x : Nat) {Γ : List FOFormulaP}
    (dH : NDP Ax Γ (fIsHierP B H)) (dS : NDP Ax Γ (.mem S H))
    (hH : B + 4 ≤ H := by omega) (hS : B + 4 ≤ S := by omega) (hx : B + 4 ≤ x := by omega) :
    NDP Ax Γ (.iff (.mem x S)
      (.ex (B + 2) (.and (.mem (B + 2) H) (.and (.mem (B + 2) S) (fSubP (B + 3) x (B + 2)))))) := by
  have hc := NDP.andER dH
  have h1 := allE_at S (.imp (.mem S H) (.all (B + 1) (.iff (.mem (B + 1) S)
      (.ex (B + 2) (.and (.mem (B + 2) H) (.and (.mem (B + 2) S)
        (fSubP (B + 3) (B + 1) (B + 2)))))))) hc
  exact allE_at x _ (.impE h1 dS)

def hier_cumE (B H S x : Nat) {Γ : List FOFormulaP}
    (dH : NDP Ax Γ (fIsHierP B H)) (dS : NDP Ax Γ (.mem S H)) (dx : NDP Ax Γ (.mem x S))
    (hH : B + 4 ≤ H := by omega) (hS : B + 4 ≤ S := by omega) (hx : B + 4 ≤ x := by omega) :
    NDP Ax Γ (.ex (B + 2) (.and (.mem (B + 2) H) (.and (.mem (B + 2) S)
      (fSubP (B + 3) x (B + 2))))) :=
  .impE (NDP.iffEL (hier_cum B H S x dH dS)) dx

def hier_cumI (B H S T x : Nat) {Γ : List FOFormulaP}
    (dH : NDP Ax Γ (fIsHierP B H)) (dS : NDP Ax Γ (.mem S H)) (dT : NDP Ax Γ (.mem T H))
    (dTS : NDP Ax Γ (.mem T S)) (dx : NDP Ax Γ (fSubP (B + 3) x T))
    (hH : B + 4 ≤ H := by omega) (hS : B + 4 ≤ S := by omega) (hT : B + 4 ≤ T := by omega)
    (hx : B + 4 ≤ x := by omega) : NDP Ax Γ (.mem x S) :=
  .impE (NDP.iffER (hier_cum B H S x dH dS))
    (exI_at T (.and (.mem T H) (.and (.mem T S) (fSubP (B + 3) x T)))
      (NDP.andI dT (NDP.andI dTS dx)))

/-! ## Lifted Pure Stages Lemmas (`ZFStages.*` via `NDP.ofPure`) -/

def stg_intro (K H x : Nat) {Γ : List FOFormulaP}
    (dH : NDP Ax Γ (fIsHierP (K + 1) H)) (dx : NDP Ax Γ (.mem x H))
    (hH : K + 5 ≤ H := by omega) (hx : K + 5 ≤ x := by omega) : NDP Ax Γ (fStgP K x) := by
  unfold fStgP
  exact exI_at H (.and (fIsHierP (K + 1) H) (.mem x H)) (NDP.andI dH dx)

def stg_elim (K x h : Nat) {Γ : List FOFormulaP} {θ : FOFormulaP}
    (d : NDP Ax Γ (fStgP K x)) (k : NDP Ax (.and (fIsHierP (K + 1) h) (.mem x h) :: Γ) θ)
    (hfr : freshIn h Γ = true := by fo_simpP) (hθ : θ.usesVar h = false := by fo_simpP)
    (hx : K + 5 ≤ x := by omega) (hh : K + 5 ≤ h := by omega) (hxh : x ≠ h := by omega) :
    NDP Ax Γ θ := by
  unfold fStgP at d
  exact exE_at h _ d k (hfr := hfr) (hθ := hθ)

def wf_intro (K H S x : Nat) {Γ : List FOFormulaP}
    (dH : NDP Ax Γ (fIsHierP (K + 1) H)) (dS : NDP Ax Γ (.mem S H)) (dx : NDP Ax Γ (.mem x S))
    (hH : K + 5 ≤ H := by omega) (_hS : K + 5 ≤ S := by omega) (hx : K + 5 ≤ x := by omega) :
    NDP Ax Γ (fWFP K x) := by
  unfold fWFP
  exact exI_at H (.and (fIsHierP (K + 1) H) (.ex (K + 1) (.and (.mem (K + 1) H) (.mem x (K + 1)))))
    (NDP.andI dH (exI_at S (.and (.mem S H) (.mem x S)) (NDP.andI dS dx)))

def wf_elim (K x h S : Nat) {Γ : List FOFormulaP} {θ : FOFormulaP}
    (d : NDP Ax Γ (fWFP K x))
    (k : NDP Ax (.and (.mem S h) (.mem x S) ::
      .and (fIsHierP (K + 1) h) (.ex (K + 1) (.and (.mem (K + 1) h) (.mem x (K + 1)))) :: Γ) θ)
    (hfr : freshIn h Γ = true := by fo_simpP) (hfrS : freshIn S Γ = true := by fo_simpP)
    (hθ : θ.usesVar h = false := by fo_simpP) (hθS : θ.usesVar S = false := by fo_simpP)
    (hx : K + 5 ≤ x := by omega) (hh : K + 5 ≤ h := by omega) (hS : K + 5 ≤ S := by omega)
    (hxh : x ≠ h := by omega) (hxS : x ≠ S := by omega) (hhS : h ≠ S := by omega) :
    NDP Ax Γ θ := by
  unfold fWFP at d
  exact exE_at h _ d (exE_at S (.and (.mem S h) (.mem x S)) (NDP.andER NDP.hyp0) k
    (hfr := by fo_simp_withP [hfrS]) (hθ := hθS)) (hfr := hfr) (hθ := hθ)

def stg_tri (_kB : BasicSetsKitP) (K S T : Nat) {Γ : List FOFormulaP}
    (dS : NDP ZFAxP Γ (fStgP K S)) (dT : NDP ZFAxP Γ (fStgP K T))
    (hS : K + 5 ≤ S := by omega) (hT : K + 5 ≤ T := by omega) : NDP ZFAxP Γ (triF S T) :=
  app2 (NDP.ofPure (fun _ => ZFAxP.ofPure)
    (_root_.ConjectureMachines.Semantics.Zf173.ZFStages.stg_tri_core
    _root_.ConjectureMachines.Semantics.Zf173.basicSetsKit K (K + 5 + S +
    T) S T hS hT (by omega) (by omega) (by omega))) dS dT

def stg_dc (_kB : BasicSetsKitP) (K H S T : Nat) {Γ : List FOFormulaP}
    (dH : NDP ZFAxP Γ (fIsHierP (K +
      1) H)) (dS : NDP ZFAxP Γ (.mem S H)) (dT : NDP ZFAxP Γ (fStgP K T))
    (dTS : NDP ZFAxP Γ (.mem T S))
    (hH : K + 5 ≤ H := by omega) (hS : K + 5 ≤ S := by omega) (hT : K + 5 ≤ T := by omega) :
    NDP ZFAxP Γ (.mem T H) :=
  app4 (NDP.ofPure (fun _ => ZFAxP.ofPure)
    (_root_.ConjectureMachines.Semantics.Zf173.ZFStages.stg_dc_core
    _root_.ConjectureMachines.Semantics.Zf173.basicSetsKit K (K + 5 + H + S +
    T) H S T hH hS hT (by omega) (by omega) (by omega) (by omega))) dH dS dT dTS

def hier_shift (B B' h : Nat) {Γ : List FOFormulaP} (d : NDP ZFAxP Γ (fIsHierP B h))
    (hh : B + 4 ≤ h := by omega) (hh' : B' + 4 ≤ h := by omega) : NDP ZFAxP Γ (fIsHierP B' h) :=
  app1 (NDP.ofPure (fun _ => ZFAxP.ofPure)
    (_root_.ConjectureMachines.Semantics.Zf173.ZFStages.hier_shift_core B B' (B + B' + h +
    5) h hh hh' (by omega) (by omega) (by omega))) d

def hier_t3 (_kB : BasicSetsKitP) (B H S x y : Nat) {Γ : List FOFormulaP}
    (dH : NDP ZFAxP Γ (fIsHierP B H)) (dS : NDP ZFAxP Γ (.mem S H)) (dx : NDP ZFAxP Γ (.mem x S))
    (dy : NDP ZFAxP Γ (.mem y x))
    (hH : B + 4 ≤ H := by omega) (hS : B + 4 ≤ S := by omega) (hx : B + 4 ≤ x := by omega)
    (hy : B + 4 ≤ y := by omega) :
    NDP ZFAxP Γ (.mem y S) :=
  app4 (NDP.ofPure (fun _ => ZFAxP.ofPure)
    (_root_.ConjectureMachines.Semantics.Zf173.ZFStages.hier_t3_core
    _root_.ConjectureMachines.Semantics.Zf173.basicSetsKit B (B + 4 + H + S + x +
    y) H S x y hH (by omega) hS hx hy (by omega) (by omega) (by omega) (by omega))) dH dS dx dy

def wfset (_kB : BasicSetsKitP) (K c u : Nat) {Γ : List FOFormulaP}
    (d : NDP ZFAxP Γ (.all u (.imp (.mem u c) (fWFP K u))))
    (hc : K + 5 ≤ c := by omega) (hu : u < K ∨ K + 5 ≤ u := by omega) (hcu : c ≠ u := by omega) :
    NDP ZFAxP Γ (fWFP K c) :=
  app1 (NDP.ofPure (fun _ => ZFAxP.ofPure)
    (_root_.ConjectureMachines.Semantics.Zf173.ZFStages.wfset_core
    _root_.ConjectureMachines.Semantics.Zf173.basicSetsKit K (K + 5 + c +
    u) c u hc hu hcu (by omega) (by omega) (by omega))) d

def uni_iff (U a z y v : Nat) {Γ : List FOFormulaP}
    (D : NDP Ax Γ (.all z (.iff (.mem z U) (.ex y (.and (.mem z y) (.mem y a))))))
    (hUz : U ≠ z := by omega) (haz : a ≠ z := by omega) (hyz : y ≠ z := by omega)
    (hvy : v ≠ y := by omega) :
    NDP Ax Γ (.iff (.mem v U) (.ex y (.and (.mem v y) (.mem y a)))) :=
  allE_at v _ D

def uni_intro (U a z y v Y : Nat) {Γ : List FOFormulaP}
    (D : NDP Ax Γ (.all z (.iff (.mem z U) (.ex y (.and (.mem z y) (.mem y a))))))
    (dv : NDP Ax Γ (.mem v Y)) (dY : NDP Ax Γ (.mem Y a))
    (hUz : U ≠ z := by omega) (haz : a ≠ z := by omega) (hyz : y ≠ z := by omega)
    (hvy : v ≠ y := by omega) (hay : a ≠ y := by omega) (_hYy : Y ≠ y := by omega) :
    NDP Ax Γ (.mem v U) :=
  .impE (NDP.iffER (uni_iff U a z y v D)) (exI_at Y (.and (.mem v Y) (.mem Y a)) (NDP.andI dv dY))

theorem usesVar_subst_self' {x y : Nat} {φ : FOFormulaP} (hxy : x ≠ y)
    (h : φ.hasBound x = false) : (φ.subst x y).usesVar x = false :=
  FOFormulaP.usesVar_subst_self hxy φ h

theorem subst_noop' {x y : Nat} {φ : FOFormulaP} (h : φ.usesVar x = false) : φ.subst x y = φ :=
  FOFormulaP.subst_noop φ h

/-- `a` is a least stage satisfying `θ(s)` (binder `t` for the minimality clause). -/
abbrev lsAt (K : Nat) (θ : FOFormulaP) (s t a : Nat) : FOFormulaP :=
  .and (fStgP K a) (.and (θ.subst s a)
    (.all t (.imp (fStgP K t) (.imp (.mem t a) (.not (θ.subst s t))))))

/-- Discharger: arithmetic, hypotheses, and `usesVar`/`hasBound` through substitutions. -/
local syntax "fo_dischP" : tactic
local macro_rules
  | `(tactic| fo_dischP) => `(tactic| first
      | omega
      | assumption
      | (apply usesVar_subst_ne' <;> fo_dischP)
      | (apply usesVar_subst_self' <;> fo_dischP)
      | (rw [FOFormulaP.hasBound_subst]; fo_dischP))

/-- Extended side-condition solver: also uses all local hypotheses (tried first). -/
local macro_rules
  | `(tactic| fo_simpP) => `(tactic| ((simp (disch := fo_dischP) only [
      lsAt, FOFormulaP.not, FOFormulaP.or, FOFormulaP.and, FOFormulaP.iff, FOFormulaP.ex,
        FOFormulaP.subst_self, subst_noop', usesVar_subst_self', ↓reduceIte,
      FOFormulaP.subst, FOFormulaP.usesVar, FOFormulaP.hasBound, freshIn,
        FOFormulaP.natEq_false_of_ne',
      natEq_self, ite_eq_left, ite_eq_right, Bool.or_false, Bool.false_or, Bool.not_false,
        Bool.not_true,
      Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_true, Bool.true_or,
      Bool.or_self, subst_fSubP, subst_fRegOnP, subst_fIsHierP, subst_fWFP, subst_fStgP,
      usesVar_fSubP, usesVar_fRegOnP, usesVar_fIsHierP, usesVar_fWFP, usesVar_fStgP,
      hasBound_fSubP, hasBound_fRegOnP, hasBound_fIsHierP, hasBound_fWFP, hasBound_fStgP,
      FOFormulaP.hasBound_subst, usesVar_subst_ne', subst_subst_same, subst_subst_fresh, *])
      <;> try rfl))

def ls_exists_core (kB : BasicSetsKitP) (K M s t s₀ : Nat) (θ : FOFormulaP)
    (hs : K + 5 ≤ s) (ht : K + 5 ≤ t) (hs₀ : K + 5 ≤ s₀) (hM : K + 5 ≤ M) (hsM : s < M)
    (htM : t < M) (hs₀M : s₀ < M) (hst : s ≠ t)
    (hθM : θ.freshVar ≤ M) (hθs : θ.hasBound s = false) (hθs₀ : θ.hasBound s₀ = false)
    (hθt : θ.usesVar t = false) :
    NDP ZFAxP [] (.imp (fStgP K s₀) (.imp (θ.subst s s₀) (.ex s (lsAt K θ s t s)))) := by
  have u0 : θ.usesVar M = false := FOFormulaP.usesVar_of_ge_freshVar θ (by omega)
  have u1 : θ.usesVar (M + 1) = false := FOFormulaP.usesVar_of_ge_freshVar θ (by omega)
  have u2 : θ.usesVar (M + 2) = false := FOFormulaP.usesVar_of_ge_freshVar θ (by omega)
  have u3 : θ.usesVar (M + 3) = false := FOFormulaP.usesVar_of_ge_freshVar θ (by omega)
  have u4 : θ.usesVar (M + 4) = false := FOFormulaP.usesVar_of_ge_freshVar θ (by omega)
  have b2 : θ.hasBound (M + 2) = false := FOFormulaP.hasBound_eq_false_of_usesVar u2
  have b3 : θ.hasBound (M + 3) = false := FOFormulaP.hasBound_eq_false_of_usesVar u3
  have b4 : θ.hasBound (M + 4) = false := FOFormulaP.hasBound_eq_false_of_usesVar u4
  have bt : θ.hasBound t = false := FOFormulaP.hasBound_eq_false_of_usesVar hθt
  refine .impI (.impI ?_)
  refine stg_elim K s₀ M (by nhypP) ?_
  refine exE_self (kB.sep _ M (M + 1) s θ (by omega) (by omega) (by omega) u1 hθs) ?_
  refine NDP.cut (φ := .mem s₀ (M + 1)) (sep_intro (M + 1) M s s₀ θ (θ.subst s s₀) (by nhypP)
    (NDP.andER (φ := fIsHierP (K + 1) M) (by nhypP)) (by nhypP) hθs hθs₀ rfl) ?_
  refine NDP.cut (φ := fSubP (K + 2) (M + 1) M) (sep_sub (K + 2) (M + 1) M s (M +
    2) θ (by nhypP)) ?_
  refine exE_at (M + 3) (.and (.mem (M + 3) (M + 1))
      (.all (K + 3) (.imp (.mem (K + 3) (M + 1)) (.not (.mem (K + 3) (M + 3))))))
    (hier_reg (K + 1) M (M + 1) s₀ (by apply NDP.andEL; nhypP) (by nhypP) (by nhypP)) ?_
  refine NDP.cut (φ := .and (.mem (M + 3) M) (θ.subst s (M + 3))) (sep_in (M + 1) M s (M + 3) θ
    (θ.subst s (M + 3)) (by nhypP) (by apply NDP.andEL; nhypP) hθs b3 rfl) ?_
  refine exI_at (M + 3) (lsAt K θ s t (M + 3)) ?_
  refine NDP.andI (stg_intro K M (M + 3) (by apply NDP.andEL; nhypP) (by apply NDP.andEL; nhypP))
    (NDP.andI (by apply NDP.andER; nhypP) ?_)
  refine allI_at (M + 4) (.imp (fStgP K (M + 4)) (.imp (.mem (M + 4) (M + 3))
    (.not (θ.subst s (M + 4))))) (.impI (.impI (.impI ?_)))
  refine NDP.notE (.impE (allE_at (M + 4) (.imp (.mem (M + 4) (M + 1)) (.not (.mem (M + 4) (M +
    3))))
    (x := K + 3) (φ := .imp (.mem (K + 3) (M + 1)) (.not (.mem (K + 3) (M + 3))))
    (by apply NDP.andER; nhypP)) ?_) (by nhypP)
  exact sep_intro (M + 1) M s (M + 4) θ (θ.subst s (M + 4)) (by nhypP)
    (stg_dc kB K M (M + 3) (M +
      4) (by apply NDP.andEL; nhypP) (by apply NDP.andEL; nhypP) (by nhypP) (by nhypP))
    (by nhypP) hθs b4 rfl

def ls_exists (kB : BasicSetsKitP) (K s t s₀ : Nat) (θ θs₀ : FOFormulaP) {Γ : List FOFormulaP}
    (d1 : NDP ZFAxP Γ (fStgP K s₀)) (d2 : NDP ZFAxP Γ θs₀)
    (hθs : θ.hasBound s = false := by fo_simpP) (hθs₀ : θ.hasBound s₀ = false := by fo_simpP)
    (hθt : θ.usesVar t = false := by fo_simpP) (heq : θ.subst s s₀ = θs₀ := by fo_simpP)
    (hs : K + 5 ≤ s := by omega) (ht : K + 5 ≤ t := by omega) (hs₀ : K + 5 ≤ s₀ := by omega)
    (hst : s ≠ t := by omega) :
    NDP ZFAxP Γ (.ex s (lsAt K θ s t s)) :=
  app2 (ls_exists_core kB K (K + 5 + s + t + s₀ + θ.freshVar) s t s₀ θ hs ht hs₀ (by omega)
    (by omega) (by omega) (by omega) hst (by omega) hθs hθs₀ hθt) d1 (by rw [heq]; exact d2)

def ls_unique_core (kB : BasicSetsKitP) (K s t a b : Nat) (θ : FOFormulaP)
    (ha : K + 5 ≤ a) (hb : K + 5 ≤ b) (ht : K + 5 ≤ t) (hat : a ≠ t) (hbt : b ≠ t)
    (hθt : θ.usesVar t = false) (hθa : θ.hasBound a = false) (hθb : θ.hasBound b = false) :
    NDP ZFAxP [] (.imp (lsAt K θ s t a) (.imp (lsAt K θ s t b) (.eq a b))) := by
  have bt : θ.hasBound t = false := FOFormulaP.hasBound_eq_false_of_usesVar hθt
  refine .impI (.impI ?_)
  refine NDP.orE (stg_tri kB K a b (NDP.andEL NDP.hyp1) (NDP.andEL NDP.hyp0)) ?_
    (NDP.orE NDP.hyp0 ?_ ?_)
  · exact NDP.efqE (NDP.notE (.impE (.impE (allE_at a (.imp (fStgP K a) (.imp (.mem a b)
      (.not (θ.subst s a)))) (x := t) (φ := .imp (fStgP K t) (.imp (.mem t b) (.not (θ.subst s t))))
      (by apply NDP.andER; focus (apply NDP.andER; nhypP))) (by apply NDP.andEL; nhypP)) (by nhypP))
      (NDP.andEL (ψ := .all t (.imp (fStgP K t) (.imp (.mem t a) (.not (θ.subst s t)))))
        (by apply NDP.andER; nhypP)))
  · exact NDP.hyp0
  · exact NDP.efqE (NDP.notE (.impE (.impE (allE_at b (.imp (fStgP K b) (.imp (.mem b a)
      (.not (θ.subst s b)))) (x := t) (φ := .imp (fStgP K t) (.imp (.mem t a) (.not (θ.subst s t))))
      (by apply NDP.andER; focus (apply NDP.andER; nhypP))) (by apply NDP.andEL; nhypP)) (by nhypP))
      (NDP.andEL (ψ := .all t (.imp (fStgP K t) (.imp (.mem t b) (.not (θ.subst s t)))))
        (by apply NDP.andER; nhypP)))

def ls_unique (kB : BasicSetsKitP) (K s t a b : Nat) (θ : FOFormulaP) {Γ : List FOFormulaP}
    (da : NDP ZFAxP Γ (lsAt K θ s t a)) (db : NDP ZFAxP Γ (lsAt K θ s t b))
    (hθt : θ.usesVar t = false) (hθa : θ.hasBound a = false) (hθb : θ.hasBound b = false)
    (ha : K + 5 ≤ a := by omega) (hb : K + 5 ≤ b := by omega) (ht : K + 5 ≤ t := by omega)
    (hat : a ≠ t := by omega) (hbt : b ≠ t := by omega) :
    NDP ZFAxP Γ (.eq a b) :=
  app2 (ls_unique_core kB K s t a b θ ha hb ht hat hbt hθt hθa hθb) da db

/-- Collection of least stages: `∃ b, ∀ s, s ∈ b ↔ ∃ p ∈ X, s is a least θ(p, ·)-stage`. -/
def ls_coll_core (kB : BasicSetsKitP) (K M X Bv p s t : Nat) (θ : FOFormulaP)
    (_hX : X < K ∨ K + 5 ≤ X) (hBv : K + 5 ≤ Bv) (hp : p < K ∨ K + 5 ≤ p) (hs : K + 5 ≤ s)
    (ht : K + 5 ≤ t) (hM : K + 5 ≤ M) (hXM : X < M) (hBvM : Bv < M) (hpM : p < M) (hsM : s <
      M) (htM : t < M)
    (hXBv : X ≠ Bv) (hXp : X ≠ p) (hXs : X ≠ s) (hBvp : Bv ≠ p) (hBvs : Bv ≠ s) (hps : p ≠ s)
    (hst : s ≠ t) (hpt : p ≠ t) (hBvt : Bv ≠ t)
    (hθM : θ.freshVar ≤ M) (hθs : θ.hasBound s = false) (hθp : θ.hasBound p = false)
    (hθt : θ.usesVar t = false) (hθBv : θ.usesVar Bv = false) :
    NDP ZFAxP [] (.ex Bv (.all s (.iff (.mem s Bv) (.ex p (.and (.mem p X) (lsAt K θ s t s)))))) :=
      by
  have u0 : θ.usesVar M = false := FOFormulaP.usesVar_of_ge_freshVar θ (by omega)
  have u1 : θ.usesVar (M + 1) = false := FOFormulaP.usesVar_of_ge_freshVar θ (by omega)
  have u2 : θ.usesVar (M + 2) = false := FOFormulaP.usesVar_of_ge_freshVar θ (by omega)
  have b0 : θ.hasBound M = false := FOFormulaP.hasBound_eq_false_of_usesVar u0
  have b1 : θ.hasBound (M + 1) = false := FOFormulaP.hasBound_eq_false_of_usesVar u1
  have b2 : θ.hasBound (M + 2) = false := FOFormulaP.hasBound_eq_false_of_usesVar u2
  have bt : θ.hasBound t = false := FOFormulaP.hasBound_eq_false_of_usesVar hθt
  refine .impE (kB.rep [] X Bv p M s (lsAt K θ s t s) hXBv hXp (by omega) hXs hBvp (by omega)
    hBvs (by omega) hps (by omega) (by fo_simpP) (by fo_simpP) (by fo_simpP) (by fo_simpP)) ?_
  refine allI_self ?_
  refine NDP.byCases (φ := .ex s (lsAt K θ s t s)) ?_ ?_
  · refine exE_at (M + 1) (lsAt K θ s t (M + 1)) NDP.hyp0 ?_
    refine exI_at (M + 1) (.all s (.imp (lsAt K θ s t s) (.eq s (M + 1)))) ?_
    refine allI_at (M + 2) (.imp (lsAt K θ s t (M + 2)) (.eq (M + 2) (M + 1))) (.impI ?_)
    exact ls_unique kB K s t (M + 2) (M + 1) θ NDP.hyp0 NDP.hyp1 hθt b2 b1
  · refine NDP.exI_same ?_
    refine allI_at (M + 1) (.imp (lsAt K θ s t (M + 1)) (.eq (M + 1) M)) (.impI ?_)
    exact NDP.efqE (NDP.notE NDP.hyp1 (exI_at (M + 1) (lsAt K θ s t (M + 1)) NDP.hyp0))

variable {Ax : FOFormulaP → Prop}

/-! ## Relativized Collection (Scott's trick) -/

/-- `a` is a least stage containing a `ψ`-witness `w`. -/
abbrev lsWitF (K w : Nat) (ψ : FOFormulaP) (a t : Nat) : FOFormulaP :=
  .and (fStgP K a) (.and (.ex w (.and (.mem w a) ψ))
    (.all t (.imp (fStgP K t) (.imp (.mem t a) (.not (.ex w (.and (.mem w t) ψ)))))))

def coll_core (kB : BasicSetsKitP) (K X W p w : Nat) (ψ : FOFormulaP)
    (hX : X < K) (hW : W < K) (hp : p < K) (hw : w < K) (hψK : ψ.freshVar ≤ K)
    (hXW : X ≠ W) (hXp : X ≠ p) (hXw : X ≠ w) (hWp : W ≠ p) (hWw : W ≠ w) (hpw : p ≠ w)
    (hψW : ψ.usesVar W = false) (hψX : ψ.usesVar X = false) (hψp : ψ.hasBound p = false)
    (hψw : ψ.hasBound w = false) :
    NDP ZFAxP [] (.ex W (.and (fWFP K W)
      (.all p (.imp (.mem p X)
        (.imp (.ex w (.and (fWFP K w) ψ)) (.ex w (.and (.mem w W) ψ))))))) := by
  have v0 : ψ.usesVar (K + 5) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v1 : ψ.usesVar (K + 6) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v2 : ψ.usesVar (K + 7) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v3 : ψ.usesVar (K + 8) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v4 : ψ.usesVar (K + 9) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v5 : ψ.usesVar (K + 10) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v6 : ψ.usesVar (K + 11) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v7 : ψ.usesVar (K + 12) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v8 : ψ.usesVar (K + 13) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v9 : ψ.usesVar (K + 14) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v10 : ψ.usesVar (K + 15) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v11 : ψ.usesVar (K + 16) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v12 : ψ.usesVar (K + 17) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have c0 : ψ.hasBound (K + 5) = false := FOFormulaP.hasBound_eq_false_of_usesVar v0
  have c1 : ψ.hasBound (K + 6) = false := FOFormulaP.hasBound_eq_false_of_usesVar v1
  have c2 : ψ.hasBound (K + 7) = false := FOFormulaP.hasBound_eq_false_of_usesVar v2
  have c3 : ψ.hasBound (K + 8) = false := FOFormulaP.hasBound_eq_false_of_usesVar v3
  have c4 : ψ.hasBound (K + 9) = false := FOFormulaP.hasBound_eq_false_of_usesVar v4
  have c5 : ψ.hasBound (K + 10) = false := FOFormulaP.hasBound_eq_false_of_usesVar v5
  have c6 : ψ.hasBound (K + 11) = false := FOFormulaP.hasBound_eq_false_of_usesVar v6
  have c7 : ψ.hasBound (K + 12) = false := FOFormulaP.hasBound_eq_false_of_usesVar v7
  have c8 : ψ.hasBound (K + 13) = false := FOFormulaP.hasBound_eq_false_of_usesVar v8
  have c9 : ψ.hasBound (K + 14) = false := FOFormulaP.hasBound_eq_false_of_usesVar v9
  have c10 : ψ.hasBound (K + 15) = false := FOFormulaP.hasBound_eq_false_of_usesVar v10
  have c11 : ψ.hasBound (K + 16) = false := FOFormulaP.hasBound_eq_false_of_usesVar v11
  have c12 : ψ.hasBound (K + 17) = false := FOFormulaP.hasBound_eq_false_of_usesVar v12
  have cW : ψ.hasBound W = false := FOFormulaP.hasBound_eq_false_of_usesVar hψW
  have cX : ψ.hasBound X = false := FOFormulaP.hasBound_eq_false_of_usesVar hψX
  -- `b := {least stage with a ψ(p, ·)-witness : p ∈ X}` (`b = K+5`, `s = K+7`, `t = K+8`)
  refine exE_self (NDP.weakenNil (ls_coll_core kB K (K + 9) X (K + 5) p (K + 7) (K + 8)
    (.ex w (.and (.mem w (K + 7)) ψ)) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp only [FOFormulaP.freshVar, FOFormulaP.not, FOFormulaP.and, FOFormulaP.ex]; omega)
      (by fo_simpP) (by fo_simpP) (by fo_simpP)
    (by fo_simpP))) ?_
  -- `W₀ := ⋃ b` (`K+9`)
  refine exE_self (kB.union _ (K + 5) (K + 9) (K + 10) (K + 11) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)) ?_
  refine exI_at (K + 9) (.and (fWFP K (K + 9)) (.all p (.imp (.mem p X)
    (.imp (.ex w (.and (fWFP K w) ψ)) (.ex w (.and (.mem w (K + 9)) ψ)))))) (NDP.andI ?_ ?_)
  · -- `WF(W₀)`
    refine wfset kB K (K + 9) (K + 12) (allI_self (.impI ?_))
    refine exE_at (K + 13) (.and (.mem (K + 12) (K + 13)) (.mem (K + 13) (K + 5)))
      (.impE (NDP.iffEL (uni_iff (K + 9) (K + 5) (K + 10) (K + 11) (K + 12) (by nhypP)))
        NDP.hyp0) ?_
    refine exE_at (K + 14) (.and (.mem (K + 14) X)
        (lsWitF K w (ψ.subst p (K + 14)) (K + 13) (K + 8)))
      (.impE (NDP.iffEL (allE_at (K + 13) (.iff (.mem (K + 13) (K + 5)) (.ex p (.and (.mem p X)
          (lsWitF K w ψ (K + 13) (K + 8)))))
        (x := K + 7) (φ := .iff (.mem (K + 7) (K + 5)) (.ex p (.and (.mem p X)
          (lsAt K (.ex w (.and (.mem w (K + 7)) ψ)) (K + 7) (K + 8) (K + 7))))) (by nhypP)))
        (NDP.andER (φ := .mem (K + 12) (K + 13)) (by nhypP))) ?_
    refine stg_elim K (K + 13) (K + 15) (by apply NDP.andEL; focus (apply NDP.andER; nhypP)) ?_
    exact wf_intro K (K + 15) (K + 13) (K +
      12) (by apply NDP.andEL; nhypP) (by apply NDP.andER; nhypP)
      (by apply NDP.andEL; nhypP)
  · -- the collection property, with eigenvariable `p₀ = K+12`
    refine allI_at (K + 12) (.imp (.mem (K + 12) X)
      (.imp (.ex w (.and (fWFP K w) (ψ.subst p (K + 12))))
        (.ex w (.and (.mem w (K + 9)) (ψ.subst p (K + 12)))))) (.impI (.impI ?_))
    refine exE_at (K + 13) (.and (fWFP K (K + 13)) ((ψ.subst p (K + 12)).subst w (K + 13)))
      NDP.hyp0 ?_
    refine wf_elim K (K + 13) (K + 14) (K + 15) (NDP.andEL NDP.hyp0) ?_
    refine exE_at (K + 16) (lsWitF K w (ψ.subst p (K + 12)) (K + 16) (K + 8))
      (ls_exists kB K (K + 7) (K + 8) (K + 15) (.ex w (.and (.mem w (K + 7)) (ψ.subst p (K + 12))))
        (.ex w (.and (.mem w (K + 15)) (ψ.subst p (K + 12))))
        (stg_intro K (K + 14) (K + 15) (by apply NDP.andEL; nhypP) (by apply NDP.andEL; nhypP))
        (exI_at (K + 13) (.and (.mem (K + 13) (K + 15)) ((ψ.subst p (K + 12)).subst w (K + 13)))
          (NDP.andI (by apply NDP.andER; nhypP) (NDP.andER (φ := fWFP K (K + 13)) (by nhypP))))) ?_
    refine exE_at (K + 17) (.and (.mem (K + 17) (K + 16)) ((ψ.subst p (K + 12)).subst w (K + 17)))
      (NDP.andEL (NDP.andER NDP.hyp0)) ?_
    refine exI_at (K + 17) (.and (.mem (K + 17) (K + 9)) ((ψ.subst p (K + 12)).subst w (K + 17)))
      (NDP.andI ?_ (NDP.andER NDP.hyp0))
    refine uni_intro (K + 9) (K + 5) (K + 10) (K + 11) (K + 17) (K + 16) (by nhypP)
      (NDP.andEL NDP.hyp0) ?_
    exact .impE (NDP.iffER (allE_at (K + 16) (.iff (.mem (K + 16) (K + 5)) (.ex p (.and (.mem p X)
        (lsWitF K w ψ (K + 16) (K + 8)))))
      (x := K + 7) (φ := .iff (.mem (K + 7) (K + 5)) (.ex p (.and (.mem p X)
        (lsAt K (.ex w (.and (.mem w (K + 7)) ψ)) (K + 7) (K + 8) (K + 7))))) (by nhypP)))
      (exI_at (K + 12) (.and (.mem (K + 12) X) (lsWitF K w (ψ.subst p (K + 12)) (K + 16) (K + 8)))
        (NDP.andI (by nhypP) (by nhypP)))

/-! ## Minimal witnesses -/

/-- `a` is a least stage containing a witness `v` of `ψ[w := v]`. -/
abbrev lsWit2F (K w v : Nat) (ψ : FOFormulaP) (a t : Nat) : FOFormulaP :=
  .and (fStgP K a) (.and (.ex v (.and (.mem v a) (ψ.subst w v)))
    (.all t (.imp (fStgP K t) (.imp (.mem t a) (.not (.ex v (.and (.mem v t) (ψ.subst w v))))))))

def minwit_core (kB : BasicSetsKitP) (K w v H S : Nat) (ψ : FOFormulaP)
    (hw : w < K) (hv : v < K) (hH : H < K) (hS : S < K) (hψK : ψ.freshVar ≤ K)
    (hwv : w ≠ v) (hwH : w ≠ H) (hwS : w ≠ S) (hvH : v ≠ H) (hvS : v ≠ S) (hHS : H ≠ S)
    (hψv : ψ.usesVar v = false) (hψH : ψ.usesVar H = false) (hψS : ψ.usesVar S = false)
    (hψw : ψ.hasBound w = false) :
    NDP ZFAxP [] (.imp (.ex w (.and (fWFP K w) ψ))
      (.ex w (.and (fWFP K w) (.and ψ
        (.all H (.imp (fIsHierP K H) (.all S (.imp (.mem S H)
          (.imp (.ex v (.and (.mem v S) (ψ.subst w v))) (.mem w S)))))))))) := by
  have v0 : ψ.usesVar (K + 5) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v1 : ψ.usesVar (K + 6) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v2 : ψ.usesVar (K + 7) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v3 : ψ.usesVar (K + 8) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v4 : ψ.usesVar (K + 9) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v5 : ψ.usesVar (K + 10) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v6 : ψ.usesVar (K + 11) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v7 : ψ.usesVar (K + 12) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v8 : ψ.usesVar (K + 13) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have c0 : ψ.hasBound (K + 5) = false := FOFormulaP.hasBound_eq_false_of_usesVar v0
  have c1 : ψ.hasBound (K + 6) = false := FOFormulaP.hasBound_eq_false_of_usesVar v1
  have c2 : ψ.hasBound (K + 7) = false := FOFormulaP.hasBound_eq_false_of_usesVar v2
  have c3 : ψ.hasBound (K + 8) = false := FOFormulaP.hasBound_eq_false_of_usesVar v3
  have c4 : ψ.hasBound (K + 9) = false := FOFormulaP.hasBound_eq_false_of_usesVar v4
  have c5 : ψ.hasBound (K + 10) = false := FOFormulaP.hasBound_eq_false_of_usesVar v5
  have c6 : ψ.hasBound (K + 11) = false := FOFormulaP.hasBound_eq_false_of_usesVar v6
  have c7 : ψ.hasBound (K + 12) = false := FOFormulaP.hasBound_eq_false_of_usesVar v7
  have c8 : ψ.hasBound (K + 13) = false := FOFormulaP.hasBound_eq_false_of_usesVar v8
  have cv : ψ.hasBound v = false := FOFormulaP.hasBound_eq_false_of_usesVar hψv
  have cH : ψ.hasBound H = false := FOFormulaP.hasBound_eq_false_of_usesVar hψH
  have cS : ψ.hasBound S = false := FOFormulaP.hasBound_eq_false_of_usesVar hψS
  refine .impI ?_
  -- w₀ = K+5, h₀ = K+6, S₀ = K+9 (s = K+7, t = K+8 are binder names)
  refine exE_at (K + 5) (.and (fWFP K (K + 5)) (ψ.subst w (K + 5))) NDP.hyp0 ?_
  refine wf_elim K (K + 5) (K + 6) (K + 9) (NDP.andEL NDP.hyp0) ?_
  refine exE_at (K + 10) (lsWit2F K w v ψ (K + 10) (K + 8))
    (ls_exists kB K (K + 7) (K + 8) (K + 9) (.ex v (.and (.mem v (K + 7)) (ψ.subst w v)))
      (.ex v (.and (.mem v (K + 9)) (ψ.subst w v)))
      (stg_intro K (K + 6) (K + 9) (by apply NDP.andEL; nhypP) (by apply NDP.andEL; nhypP))
      (exI_at (K + 5) (.and (.mem (K + 5) (K + 9)) (ψ.subst w (K + 5)))
        (NDP.andI (by apply NDP.andER; nhypP) (NDP.andER (φ := fWFP K (K + 5)) (by nhypP))))) ?_
  refine exE_at (K + 11) (.and (.mem (K + 11) (K + 10)) (ψ.subst w (K + 11)))
    (NDP.andEL (NDP.andER NDP.hyp0)) ?_
  refine exI_at (K + 11) (.and (fWFP K (K + 11)) (.and (ψ.subst w (K + 11))
    (.all H (.imp (fIsHierP K H) (.all S (.imp (.mem S H)
      (.imp (.ex v (.and (.mem v S) (ψ.subst w v))) (.mem (K + 11) S))))))))
    (NDP.andI ?_ (NDP.andI (NDP.andER NDP.hyp0) ?_))
  · refine stg_elim K (K + 10) (K + 12) (by apply NDP.andEL; nhypP) ?_
    exact wf_intro K (K + 12) (K + 10) (K +
      11) (by apply NDP.andEL; nhypP) (by apply NDP.andER; nhypP)
      (by apply NDP.andEL; nhypP)
  · refine allI_at (K + 12) (.imp (fIsHierP K (K + 12)) (.all S (.imp (.mem S (K + 12))
      (.imp (.ex v (.and (.mem v S) (ψ.subst w v))) (.mem (K + 11) S))))) (.impI ?_)
    refine allI_at (K + 13) (.imp (.mem (K + 13) (K + 12))
      (.imp (.ex v (.and (.mem v (K + 13)) (ψ.subst w v))) (.mem (K + 11) (K + 13))))
      (.impI (.impI ?_))
    refine NDP.cut (φ := fIsHierP (K + 1) (K + 12)) (hier_shift K (K + 1) (K + 12) (by nhypP)) ?_
    refine NDP.orE (stg_tri kB K (K + 10) (K + 13) (by apply NDP.andEL; nhypP)
      (stg_intro K (K + 12) (K + 13) (by nhypP) (by nhypP))) ?_ (NDP.orE NDP.hyp0 ?_ ?_)
    · exact hier_t3 kB (K + 1) (K + 12) (K + 13) (K + 10) (K + 11) (by nhypP) (by nhypP) (by nhypP)
        (by apply NDP.andEL; nhypP)
    · exact NDP.eqMemRE NDP.hyp0 (by apply NDP.andEL; nhypP)
    · refine NDP.efqE (NDP.notE (.impE (.impE (allE_at (K + 13) (.imp (fStgP K (K + 13))
        (.imp (.mem (K + 13) (K + 10)) (.not (.ex v (.and (.mem v (K + 13)) (ψ.subst w v))))))
        (x := K + 8) (φ := .imp (fStgP K (K + 8)) (.imp (.mem (K + 8) (K + 10))
          (.not (.ex v (.and (.mem v (K + 8)) (ψ.subst w v))))))
        (by apply NDP.andER; focus (apply NDP.andER; nhypP)))
        (stg_intro K (K + 12) (K + 13) (by nhypP) (by nhypP))) (by nhypP)) (by nhypP))

end ZFStagesP

def stagesKitP (kB : BasicSetsKitP) : StagesKitP where
  shift := fun _Γ K K' x h1 h2 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      ((_root_.ConjectureMachines.Semantics.Zf173.stagesKit
      _root_.ConjectureMachines.Semantics.Zf173.basicSetsKit).shift [] K K' x h1 h2))
  nonempty := fun _Γ K x h1 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      ((_root_.ConjectureMachines.Semantics.Zf173.stagesKit
      _root_.ConjectureMachines.Semantics.Zf173.basicSetsKit).nonempty [] K x h1))
  notSelf := fun _Γ K x h1 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      ((_root_.ConjectureMachines.Semantics.Zf173.stagesKit
      _root_.ConjectureMachines.Semantics.Zf173.basicSetsKit).notSelf [] K x h1))
  elem := fun _Γ K x y h1 h2 h3 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      ((_root_.ConjectureMachines.Semantics.Zf173.stagesKit
      _root_.ConjectureMachines.Semantics.Zf173.basicSetsKit).elem [] K x y h1 h2 h3))
  set := fun _Γ K c u h1 h2 h3 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      ((_root_.ConjectureMachines.Semantics.Zf173.stagesKit
      _root_.ConjectureMachines.Semantics.Zf173.basicSetsKit).set [] K c u h1 h2 h3))
  coll := fun _Γ K X W p w ψ hX hW hp hw hψK hXW hXp hXw hWp hWw hpw hψW hψX hψp hψw =>
    NDP.weakenNil
      (ZFStagesP.coll_core kB K X W p w ψ hX hW hp hw hψK hXW hXp hXw hWp hWw hpw hψW hψX hψp hψw)
  minWit := fun _Γ K w v H S ψ hw hv hH hS hψK hwv hwH hwS hvH hvS hHS hψv hψH hψS hψw =>
    NDP.weakenNil
      (ZFStagesP.minwit_core kB K w v H S ψ hw hv hH hS hψK hwv hwH hwS hvH hvS hHS hψv hψH hψS hψw)

end ConjectureMachines.Semantics.PA.Zf173.HullP
