/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFBasicSets3
public import Cryptids.Semantics.Zf173.ZFStages

/-!
# First-Order Formulas with Predicates, `NDP`, and `BasicSetsKitP` (`HullP.FOFormulaP`)

Extends `FOFormula` with an `n`-ary predicate placeholder `.pred (p : Nat) (xs : List Nat)` and
natural deduction `NDP : List FOFormulaP → FOFormulaP → Type` with `NDP.ofPure` lifting any
pure `ND ZFAx Γ₀ φ₀` derivation in one step, while tracking `varBound` and `predLenOK` on
proof derivations for the schematic predicate-instantiation compiler `(P)`.
-/

attribute [-simp] Nat.add_eq_left Nat.left_eq_add Nat.add_eq_right Nat.right_eq_add

@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173.HullP

open ConjectureMachines
open ConjectureMachines.Zf173.Logic
open ConjectureMachines.Semantics.Zf173

/-! ## 1. Syntax `FOFormulaP` & Syntactic Operations -/

/-- First-order formula with schematic predicate atoms `.pred p xs` (`2 ≤ xs.length`). -/
inductive FOFormulaP : Type where
  | bot : FOFormulaP
  | eq (x y : Nat) : FOFormulaP
  | mem (x y : Nat) : FOFormulaP
  | pred (p : Nat) (xs : List Nat) (hok : 2 ≤ xs.length := by decide) : FOFormulaP
  | imp (φ ψ : FOFormulaP) : FOFormulaP
  | all (x : Nat) (φ : FOFormulaP) : FOFormulaP

namespace FOFormulaP

def not (φ : FOFormulaP) : FOFormulaP := .imp φ .bot
def or (φ ψ : FOFormulaP) : FOFormulaP := .imp (.not φ) ψ
def and (φ ψ : FOFormulaP) : FOFormulaP := .not (.imp φ (.not ψ))
def iff (φ ψ : FOFormulaP) : FOFormulaP := .and (.imp φ ψ) (.imp ψ φ)
def ex (x : Nat) (φ : FOFormulaP) : FOFormulaP := .not (.all x (.not φ))

def listUsesVar (v : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => natEq v x || listUsesVar v xs

@[simp] theorem listUsesVar_nil (v : Nat) : listUsesVar v [] = false := rfl
@[simp] theorem listUsesVar_cons (v x : Nat) (xs : List Nat) :
    listUsesVar v (x :: xs) = (natEq v x || listUsesVar v xs) := rfl

def usesVar (v : Nat) : FOFormulaP → Bool
  | .bot => false
  | .eq x y => natEq v x || natEq v y
  | .mem x y => natEq v x || natEq v y
  | .pred _ xs _ => listUsesVar v xs
  | .imp φ ψ => usesVar v φ || usesVar v ψ
  | .all x φ => natEq v x || usesVar v φ

def hasFree (v : Nat) : FOFormulaP → Bool
  | .bot => false
  | .eq x y => natEq v x || natEq v y
  | .mem x y => natEq v x || natEq v y
  | .pred _ xs _ => listUsesVar v xs
  | .imp φ ψ => hasFree v φ || hasFree v ψ
  | .all x φ => !natEq v x && hasFree v φ

def hasBound (v : Nat) : FOFormulaP → Bool
  | .bot => false
  | .eq _ _ => false
  | .mem _ _ => false
  | .pred _ _ _ => false
  | .imp φ ψ => hasBound v φ || hasBound v ψ
  | .all x φ => natEq v x || hasBound v φ

def listFreshVar : List Nat → Nat
  | [] => 0
  | x :: xs => max (x + 1) (listFreshVar xs)

def freshVar : FOFormulaP → Nat
  | .bot => 0
  | .eq x y => max (x + 1) (y + 1)
  | .mem x y => max (x + 1) (y + 1)
  | .pred _ xs _ => listFreshVar xs
  | .imp φ ψ => max (freshVar φ) (freshVar ψ)
  | .all x φ => max (x + 1) (freshVar φ)

def listSubst (x y : Nat) : List Nat → List Nat
  | [] => []
  | v :: vs => (if v = x then y else v) :: listSubst x y vs

@[simp] theorem listSubst_nil (x y : Nat) : listSubst x y [] = [] := rfl
@[simp] theorem listSubst_cons (x y v : Nat) (vs : List Nat) :
    listSubst x y (v :: vs) = (if v = x then y else v) :: listSubst x y vs := rfl

@[simp] theorem listSubst_append (x y : Nat) (a b : List Nat) :
    listSubst x y (a ++ b) = listSubst x y a ++ listSubst x y b := by
  induction a with
  | nil => rfl
  | cons v vs ih => simp [listSubst, ih]

@[simp] theorem listSubst_length (x y : Nat) (xs : List Nat) :
    (listSubst x y xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [listSubst, ih]

def subst (x y : Nat) : FOFormulaP → FOFormulaP
  | .bot => .bot
  | .eq a b => .eq (if a = x then y else a) (if b = x then y else b)
  | .mem a b => .mem (if a = x then y else a) (if b = x then y else b)
  | .pred p xs hok => .pred p (listSubst x y xs) (by rw [listSubst_length]; exact hok)
  | .imp φ ψ => .imp (subst x y φ) (subst x y ψ)
  | .all w φ => if w = x then .all w φ else .all w (subst x y φ)

def predLenOK : FOFormulaP → Bool
  | .bot => true
  | .eq _ _ => true
  | .mem _ _ => true
  | .pred _ xs _ => decide (2 ≤ xs.length)
  | .imp φ ψ => predLenOK φ && predLenOK ψ
  | .all _ φ => predLenOK φ

theorem predLenOK_always : ∀ φ : FOFormulaP, φ.predLenOK = true
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .pred _ _ hok => decide_eq_true hok
  | .imp φ ψ => by simp [predLenOK, predLenOK_always φ, predLenOK_always ψ]
  | .all _ φ => predLenOK_always φ

def freshCtx (x : Nat) : List FOFormulaP → Bool
  | [] => true
  | ψ :: Γ => !ψ.hasFree x && freshCtx x Γ

def ctxFreshVar : List FOFormulaP → Nat
  | [] => 0
  | ψ :: Γ => max ψ.freshVar (ctxFreshVar Γ)

def ctxPredLenOK : List FOFormulaP → Bool
  | [] => true
  | ψ :: Γ => ψ.predLenOK && ctxPredLenOK Γ

theorem ctxPredLenOK_always : ∀ Γ : List FOFormulaP, ctxPredLenOK Γ = true
  | [] => rfl
  | ψ :: Γ => by simp [ctxPredLenOK, predLenOK_always ψ, ctxPredLenOK_always Γ]

/-! ### Syntactic Lemmas -/

@[simp] theorem natEq_eq_true_iff {a b : Nat} : natEq a b = true ↔ a = b := natEq_eq_true

theorem natEq_eq_false_iff {a b : Nat} : natEq a b = false ↔ a ≠ b := by
  unfold natEq
  by_cases h : a = b
  · rw [ite_eq_left h]; exact ⟨fun hc => Bool.noConfusion hc, fun hn => absurd h hn⟩
  · rw [ite_eq_right h]; exact ⟨fun _ => h, fun _ => rfl⟩

@[simp] theorem natEq_false_of_ne' {a b : Nat} (h : a ≠ b) : natEq a b = false :=
  natEq_eq_false_iff.mpr h

theorem natEq_comm (a b : Nat) : natEq a b = natEq b a := by
  by_cases h : a = b
  · subst h; rfl
  · simp [natEq_false_of_ne' h, natEq_false_of_ne' (Ne.symm h)]

theorem usesVar_eq_hasFree_or_hasBound (v : Nat) :
    ∀ φ : FOFormulaP, φ.usesVar v = (φ.hasFree v || φ.hasBound v)
  | .bot => rfl
  | .eq _ _ => by simp [usesVar, hasFree, hasBound]
  | .mem _ _ => by simp [usesVar, hasFree, hasBound]
  | .pred _ _ _ => by simp [usesVar, hasFree, hasBound]
  | .imp φ ψ => by
    simp only [usesVar, hasFree, hasBound, usesVar_eq_hasFree_or_hasBound v φ,
      usesVar_eq_hasFree_or_hasBound v ψ]
    cases φ.hasFree v <;> cases φ.hasBound v <;> cases ψ.hasFree v <;> cases ψ.hasBound v <;> rfl
  | .all x φ => by
    simp only [usesVar, hasFree, hasBound, usesVar_eq_hasFree_or_hasBound v φ]
    cases natEq v x <;> cases φ.hasFree v <;> cases φ.hasBound v <;> rfl

theorem hasBound_eq_false_of_usesVar {v : Nat} {φ : FOFormulaP} (h : φ.usesVar v = false) :
    φ.hasBound v = false := by
  rw [usesVar_eq_hasFree_or_hasBound, Bool.or_eq_false_iff] at h
  exact h.2

theorem hasFree_eq_false_of_usesVar {v : Nat} {φ : FOFormulaP} (h : φ.usesVar v = false) :
    φ.hasFree v = false := by
  rw [usesVar_eq_hasFree_or_hasBound, Bool.or_eq_false_iff] at h
  exact h.1

theorem listUsesVar_of_ge_listFreshVar {v : Nat} :
    ∀ xs : List Nat, listFreshVar xs ≤ v → listUsesVar v xs = false
  | [], _ => rfl
  | x :: xs, hv => by
    simp only [listFreshVar, max_le_iff] at hv
    simp only [listUsesVar_cons, Bool.or_eq_false_iff]
    exact ⟨natEq_false_of_ne' (by omega), listUsesVar_of_ge_listFreshVar xs hv.2⟩

theorem usesVar_of_ge_freshVar {v : Nat} :
    ∀ φ : FOFormulaP, φ.freshVar ≤ v → φ.usesVar v = false
  | .bot, _ => rfl
  | .eq a b, hv => by
    simp only [freshVar, max_le_iff] at hv
    simp [usesVar, natEq_false_of_ne' (by omega : v ≠ a), natEq_false_of_ne' (by omega : v ≠ b)]
  | .mem a b, hv => by
    simp only [freshVar, max_le_iff] at hv
    simp [usesVar, natEq_false_of_ne' (by omega : v ≠ a), natEq_false_of_ne' (by omega : v ≠ b)]
  | .pred _ xs _, hv => listUsesVar_of_ge_listFreshVar xs hv
  | .imp φ ψ, hv => by
    simp only [freshVar, max_le_iff] at hv
    simp [usesVar, usesVar_of_ge_freshVar φ hv.1, usesVar_of_ge_freshVar ψ hv.2]
  | .all x φ, hv => by
    simp only [freshVar, max_le_iff] at hv
    simp [usesVar, natEq_false_of_ne' (by omega : v ≠ x), usesVar_of_ge_freshVar φ hv.2]

theorem hasBound_subst (v x y : Nat) : ∀ φ : FOFormulaP, (φ.subst x y).hasBound v = φ.hasBound v
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .pred _ _ _ => rfl
  | .imp φ ψ => by simp [subst, hasBound, hasBound_subst v x y φ, hasBound_subst v x y ψ]
  | .all w φ => by
    by_cases hwx : w = x
    · simp [subst, hwx, hasBound]
    · simp [subst, hwx, hasBound, hasBound_subst v x y φ]

theorem listUsesVar_listSubst_ne {v x y : Nat} (hvy : v ≠ y) :
    ∀ xs : List Nat, listUsesVar v xs = false → listUsesVar v (listSubst x y xs) = false
  | [], _ => rfl
  | a :: xs, h => by
    simp only [listUsesVar_cons, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp only [listSubst_cons, listUsesVar_cons, Bool.or_eq_false_iff]
    refine ⟨?_, listUsesVar_listSubst_ne hvy xs h.2⟩
    by_cases hax : a = x
    · simp [hax, natEq_false_of_ne' hvy]
    · simp [hax, natEq_false_of_ne' h.1]

theorem usesVar_subst_ne {v x y : Nat} (hvy : v ≠ y) :
    ∀ φ : FOFormulaP, φ.usesVar v = false → (φ.subst x y).usesVar v = false
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp only [subst, usesVar, Bool.or_eq_false_iff]
    constructor
    · by_cases hax : a = x <;> simp [hax, natEq_false_of_ne' hvy, natEq_false_of_ne' h.1]
    · by_cases hbx : b = x <;> simp [hbx, natEq_false_of_ne' hvy, natEq_false_of_ne' h.2]
  | .mem a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp only [subst, usesVar, Bool.or_eq_false_iff]
    constructor
    · by_cases hax : a = x <;> simp [hax, natEq_false_of_ne' hvy, natEq_false_of_ne' h.1]
    · by_cases hbx : b = x <;> simp [hbx, natEq_false_of_ne' hvy, natEq_false_of_ne' h.2]
  | .pred _ xs _, h => listUsesVar_listSubst_ne hvy xs h
  | .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [subst, usesVar, usesVar_subst_ne hvy φ h.1, usesVar_subst_ne hvy ψ h.2]
  | .all w φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    by_cases hwx : w = x
    · subst hwx; simp [subst, usesVar, natEq_false_of_ne' h.1, h.2]
    · simp [subst, hwx, usesVar, natEq_false_of_ne' h.1, usesVar_subst_ne hvy φ h.2]

theorem listUsesVar_listSubst_self {x y : Nat} (hxy : x ≠ y) :
    ∀ xs : List Nat, listUsesVar x (listSubst x y xs) = false
  | [] => rfl
  | a :: xs => by
    simp only [listSubst_cons, listUsesVar_cons, Bool.or_eq_false_iff]
    refine ⟨?_, listUsesVar_listSubst_self hxy xs⟩
    by_cases hax : a = x
    · subst hax; simp [natEq_false_of_ne' hxy]
    · simp [hax, natEq_false_of_ne' (Ne.symm hax)]

theorem usesVar_subst_self {x y : Nat} (hxy : x ≠ y) :
    ∀ φ : FOFormulaP, φ.hasBound x = false → (φ.subst x y).usesVar x = false
  | .bot, _ => rfl
  | .eq a b, _ => by
    simp only [subst, usesVar, Bool.or_eq_false_iff]
    constructor
    · by_cases hax : a = x
      · subst hax; simp [natEq_false_of_ne' hxy]
      · simp [hax, natEq_false_of_ne' (Ne.symm hax)]
    · by_cases hbx : b = x
      · subst hbx; simp [natEq_false_of_ne' hxy]
      · simp [hbx, natEq_false_of_ne' (Ne.symm hbx)]
  | .mem a b, _ => by
    simp only [subst, usesVar, Bool.or_eq_false_iff]
    constructor
    · by_cases hax : a = x
      · subst hax; simp [natEq_false_of_ne' hxy]
      · simp [hax, natEq_false_of_ne' (Ne.symm hax)]
    · by_cases hbx : b = x
      · subst hbx; simp [natEq_false_of_ne' hxy]
      · simp [hbx, natEq_false_of_ne' (Ne.symm hbx)]
  | .pred _ xs _, _ => listUsesVar_listSubst_self hxy xs
  | .imp φ ψ, h => by
    simp only [hasBound, Bool.or_eq_false_iff] at h
    simp [subst, usesVar, usesVar_subst_self hxy φ h.1, usesVar_subst_self hxy ψ h.2]
  | .all w φ, h => by
    simp only [hasBound, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp [subst, Ne.symm h.1, usesVar, natEq_false_of_ne' h.1, usesVar_subst_self hxy φ h.2]

theorem hasFree_subst_ne {v x y : Nat} (hvy : v ≠ y) :
    ∀ φ : FOFormulaP, φ.hasFree v = false → (φ.subst x y).hasFree v = false
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [hasFree, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp only [subst, hasFree, Bool.or_eq_false_iff]
    constructor
    · by_cases hax : a = x <;> simp [hax, natEq_false_of_ne' hvy, natEq_false_of_ne' h.1]
    · by_cases hbx : b = x <;> simp [hbx, natEq_false_of_ne' hvy, natEq_false_of_ne' h.2]
  | .mem a b, h => by
    simp only [hasFree, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp only [subst, hasFree, Bool.or_eq_false_iff]
    constructor
    · by_cases hax : a = x <;> simp [hax, natEq_false_of_ne' hvy, natEq_false_of_ne' h.1]
    · by_cases hbx : b = x <;> simp [hbx, natEq_false_of_ne' hvy, natEq_false_of_ne' h.2]
  | .pred _ xs _, h => listUsesVar_listSubst_ne hvy xs h
  | .imp φ ψ, h => by
    simp only [hasFree, Bool.or_eq_false_iff] at h
    simp [subst, hasFree, hasFree_subst_ne hvy φ h.1, hasFree_subst_ne hvy ψ h.2]
  | .all w φ, h => by
    by_cases hvw : v = w
    · subst hvw
      by_cases hvx : v = x <;> simp [subst, hvx, hasFree]
    · simp only [hasFree, natEq_false_of_ne' hvw, Bool.not_false, Bool.true_and] at h
      by_cases hwx : w = x <;>
        simp [subst, hwx, hasFree, natEq_false_of_ne' hvw, hasFree_subst_ne hvy φ h, h]

theorem hasFree_subst_self_false {x y : Nat} (hxy : x ≠ y) :
    ∀ φ : FOFormulaP, (φ.subst x y).hasFree x = false
  | .bot => rfl
  | .eq a b => by
    simp only [subst, hasFree, Bool.or_eq_false_iff]
    constructor
    · by_cases hax : a = x
      · subst hax; simp [natEq_false_of_ne' hxy]
      · simp [hax, natEq_false_of_ne' (Ne.symm hax)]
    · by_cases hbx : b = x
      · subst hbx; simp [natEq_false_of_ne' hxy]
      · simp [hbx, natEq_false_of_ne' (Ne.symm hbx)]
  | .mem a b => by
    simp only [subst, hasFree, Bool.or_eq_false_iff]
    constructor
    · by_cases hax : a = x
      · subst hax; simp [natEq_false_of_ne' hxy]
      · simp [hax, natEq_false_of_ne' (Ne.symm hax)]
    · by_cases hbx : b = x
      · subst hbx; simp [natEq_false_of_ne' hxy]
      · simp [hbx, natEq_false_of_ne' (Ne.symm hbx)]
  | .pred _ xs _ => listUsesVar_listSubst_self hxy xs
  | .imp φ ψ =>
    by simp [subst, hasFree, hasFree_subst_self_false hxy φ, hasFree_subst_self_false hxy ψ]
  | .all w φ => by
    by_cases hwx : w = x
    · simp [subst, hwx, hasFree]
    · simp [subst, hwx, hasFree, natEq_false_of_ne' (Ne.symm hwx), hasFree_subst_self_false hxy φ]

theorem listSubst_noop {x y : Nat} :
    ∀ xs : List Nat, listUsesVar x xs = false → listSubst x y xs = xs
  | [], _ => rfl
  | a :: xs, h => by
    simp only [listUsesVar_cons, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp [listSubst_cons, Ne.symm h.1, listSubst_noop xs h.2]

theorem subst_noop {x y : Nat} : ∀ φ : FOFormulaP, φ.usesVar x = false → φ.subst x y = φ
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp [subst, Ne.symm h.1, Ne.symm h.2]
  | .mem a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp [subst, Ne.symm h.1, Ne.symm h.2]
  | .pred p xs _, h => by simp [subst, listSubst_noop xs h]
  | .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [subst, subst_noop φ h.1, subst_noop ψ h.2]
  | .all w φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp [subst, Ne.symm h.1, subst_noop φ h.2]

theorem listSubst_self (x : Nat) : ∀ xs : List Nat, listSubst x x xs = xs
  | [] => rfl
  | a :: xs => by
    by_cases h : a = x <;> simp [listSubst_cons, h, listSubst_self x xs]

@[simp] theorem subst_self (x : Nat) : ∀ φ : FOFormulaP, φ.subst x x = φ
  | .bot => rfl
  | .eq a b => by by_cases ha : a = x <;> by_cases hb : b = x <;> simp [subst, ha, hb]
  | .mem a b => by by_cases ha : a = x <;> by_cases hb : b = x <;> simp [subst, ha, hb]
  | .pred p xs _ => by simp [subst, listSubst_self x xs]
  | .imp φ ψ => by simp [subst, subst_self x φ, subst_self x ψ]
  | .all w φ => by by_cases hw : w = x <;> simp [subst, hw, subst_self x φ]

theorem listSubst_subst_cancel {x y : Nat} :
    ∀ xs : List Nat, listUsesVar y xs = false → listSubst y x (listSubst x y xs) = xs
  | [], _ => rfl
  | a :: xs, h => by
    simp only [listUsesVar_cons, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp only [listSubst_cons]
    have ha : (if (if a = x then y else a) = y then x else (if a = x then y else a)) = a := by
      by_cases hax : a = x
      · simp [hax]
      · simp [hax, Ne.symm h.1]
    rw [ha, listSubst_subst_cancel xs h.2]

theorem subst_subst_cancel {x y : Nat} :
    ∀ φ : FOFormulaP, φ.usesVar y = false → (φ.subst x y).subst y x = φ
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    have key : ∀ c,
      y ≠ c → (if (if c = x then y else c) = y then x else (if c = x then y else c)) = c := by
      intro c hc; by_cases hcx : c = x <;> simp [hcx, Ne.symm hc]
    simp only [subst]; rw [key a h.1, key b h.2]
  | .mem a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    have key : ∀ c,
      y ≠ c → (if (if c = x then y else c) = y then x else (if c = x then y else c)) = c := by
      intro c hc; by_cases hcx : c = x <;> simp [hcx, Ne.symm hc]
    simp only [subst]; rw [key a h.1, key b h.2]
  | .pred p xs _, h => by simp [subst, listSubst_subst_cancel xs h]
  | .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [subst, subst_subst_cancel φ h.1, subst_subst_cancel ψ h.2]
  | .all w φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    by_cases hwx : w = x
    · simp [subst, hwx, subst_noop φ h.2]
    · simp [subst, hwx, Ne.symm h.1, subst_subst_cancel φ h.2]

theorem listFreshVar_listSubst_le {x y : Nat} :
    ∀ xs : List Nat, listFreshVar (listSubst x y xs) ≤ max (y + 1) (listFreshVar xs)
  | [] => by simp [listFreshVar]
  | a :: xs => by
    have ih := listFreshVar_listSubst_le (x := x) (y := y) xs
    simp only [listSubst_cons, listFreshVar]
    by_cases hax : a = x <;> simp [hax] <;> omega

theorem freshVar_subst_le {x y : Nat} :
    ∀ φ : FOFormulaP, (φ.subst x y).freshVar ≤ max (y + 1) φ.freshVar
  | .bot => by simp [subst, freshVar]
  | .eq a b => by
    simp only [subst, freshVar]
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb] <;> omega
  | .mem a b => by
    simp only [subst, freshVar]
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb] <;> omega
  | .pred _ xs _ => listFreshVar_listSubst_le xs
  | .imp φ ψ => by
    have h1 := freshVar_subst_le (x := x) (y := y) φ
    have h2 := freshVar_subst_le (x := x) (y := y) ψ
    simp only [subst, freshVar]
    omega
  | .all w φ => by
    by_cases hw : w = x
    · simp [subst, hw, freshVar]
    · have h1 := freshVar_subst_le (x := x) (y := y) φ
      simp only [subst, ite_eq_right hw, freshVar]
      omega

@[simp] theorem predLenOK_subst {x y : Nat} :
    ∀ φ : FOFormulaP, (φ.subst x y).predLenOK = φ.predLenOK
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .pred _ xs _ => by simp [subst, predLenOK]
  | .imp φ ψ => by simp [subst, predLenOK, predLenOK_subst φ, predLenOK_subst ψ]
  | .all w φ => by by_cases hw : w = x <;> simp [subst, hw, predLenOK, predLenOK_subst φ]

theorem freshCtx_of_forall {x : Nat} :
    ∀ Γ : List FOFormulaP, (∀ ψ ∈ Γ, ψ.hasFree x = false) → freshCtx x Γ = true
  | [], _ => rfl
  | ψ :: Γ, h => by
    have hψ : ψ.hasFree x = false := h ψ (List.Mem.head _)
    have hΓ : freshCtx x Γ = true := freshCtx_of_forall Γ fun χ hχ => h χ (List.Mem.tail _ hχ)
    simp [freshCtx, hψ, hΓ]

theorem freshCtx_forall {x : Nat} :
    ∀ {Γ : List FOFormulaP}, freshCtx x Γ = true → ∀ ψ ∈ Γ, ψ.hasFree x = false
  | [], _, _, h => nomatch h
  | ψ :: Γ, h, χ, hχ => by
    simp only [freshCtx, Bool.and_eq_true, Bool.not_eq_true'] at h
    cases hχ with
    | head => exact h.1
    | tail _ ht => exact freshCtx_forall h.2 χ ht

/-! ### Alpha-Freshening `freshAlpha` -/

def freshAlphaAux (nextB : Nat) : FOFormulaP → FOFormulaP × Nat
  | .bot => (.bot, nextB)
  | .eq x y => (.eq x y, nextB)
  | .mem x y => (.mem x y, nextB)
  | .pred p xs hok => (.pred p xs hok, nextB)
  | .imp φ ψ =>
    let r1 := freshAlphaAux nextB φ
    let r2 := freshAlphaAux r1.2 ψ
    (.imp r1.1 r2.1, r2.2)
  | .all x φ =>
    let r := freshAlphaAux (nextB + 1) φ
    (.all nextB (r.1.subst x nextB), r.2)

def freshAlpha (B : Nat) (φ : FOFormulaP) : FOFormulaP :=
  (freshAlphaAux (max B φ.freshVar) φ).1

theorem freshAlphaAux_mono (B : Nat) : ∀ φ : FOFormulaP, B ≤ (freshAlphaAux B φ).2
  | .bot | .eq _ _ | .mem _ _ | .pred _ _ _ => Nat.le_refl B
  | .imp φ ψ => Nat.le_trans (freshAlphaAux_mono B φ) (freshAlphaAux_mono (freshAlphaAux B φ).2 ψ)
  | .all _ φ => Nat.le_trans (Nat.le_succ B) (freshAlphaAux_mono (B + 1) φ)

theorem freshAlphaAux_hasBound_false (B v : Nat) :
    ∀ φ : FOFormulaP, v < B → (freshAlphaAux B φ).1.hasBound v = false
  | .bot, _ => rfl
  | .eq _ _, _ => rfl
  | .mem _ _, _ => rfl
  | .pred _ _ _, _ => rfl
  | .imp φ ψ, hv => by
    have h1 := freshAlphaAux_hasBound_false B v φ hv
    have h2 := freshAlphaAux_hasBound_false (freshAlphaAux B φ).2 v ψ
      (Nat.lt_of_lt_of_le hv (freshAlphaAux_mono B φ))
    simp [freshAlphaAux, hasBound, h1, h2]
  | .all x φ, hv => by
    have h1 := freshAlphaAux_hasBound_false (B + 1) v φ (Nat.lt_succ_of_lt hv)
    simp only [freshAlphaAux, hasBound, Bool.or_eq_false_iff]
    exact ⟨natEq_false_of_ne' (Nat.ne_of_lt hv), by rw [hasBound_subst]; exact h1⟩

theorem freshAlpha_hasBound_false (B v : Nat) (φ : FOFormulaP) (hv : v < B) :
    (freshAlpha B φ).hasBound v = false :=
  freshAlphaAux_hasBound_false (max B φ.freshVar) v φ (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))

theorem freshAlphaAux_usesVar_false (B v : Nat) :
    ∀ φ : FOFormulaP, v < B → φ.hasFree v = false → (freshAlphaAux B φ).1.usesVar v = false
  | .bot, _, _ => rfl
  | .eq a b, _, h => h
  | .mem a b, _, h => h
  | .pred _ _ _, _, h => h
  | .imp φ ψ, hv, h => by
    simp only [hasFree, Bool.or_eq_false_iff] at h
    have h1 := freshAlphaAux_usesVar_false B v φ hv h.1
    have h2 := freshAlphaAux_usesVar_false (freshAlphaAux B φ).2 v ψ
      (Nat.lt_of_lt_of_le hv (freshAlphaAux_mono B φ)) h.2
    simp [freshAlphaAux, usesVar, h1, h2]
  | .all x φ, hv, h => by
    by_cases hvx : v = x
    · subst hvx
      have ih := freshAlphaAux_hasBound_false (B + 1) v φ (Nat.lt_succ_of_lt hv)
      have huv := usesVar_subst_self (Nat.ne_of_lt hv) (freshAlphaAux (B + 1) φ).1 ih
      simp only [freshAlphaAux, usesVar, Bool.or_eq_false_iff]
      exact ⟨natEq_false_of_ne' (Nat.ne_of_lt hv), huv⟩
    · simp only [hasFree, natEq_false_of_ne' hvx, Bool.not_false, Bool.true_and] at h
      have h1 := freshAlphaAux_usesVar_false (B + 1) v φ (Nat.lt_succ_of_lt hv) h
      simp only [freshAlphaAux, usesVar, Bool.or_eq_false_iff]
      exact ⟨natEq_false_of_ne' (Nat.ne_of_lt hv), usesVar_subst_ne (Nat.ne_of_lt hv) _ h1⟩

theorem freshAlpha_usesVar_false (B v : Nat) (φ : FOFormulaP) (hv : v < B)
    (hf : φ.hasFree v = false) : (freshAlpha B φ).usesVar v = false :=
  freshAlphaAux_usesVar_false (max B φ.freshVar) v φ (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))
    hf

end FOFormulaP

/-! ## 2. Pure Embedding `FOFormula → FOFormulaP` & `ZFAxP` -/

/-- Structural injection from pure `FOFormula` into `FOFormulaP`. -/
def toFormulaP : FOFormula → FOFormulaP
  | .bot => .bot
  | .eq x y => .eq x y
  | .mem x y => .mem x y
  | .imp φ ψ => .imp (toFormulaP φ) (toFormulaP ψ)
  | .all x φ => .all x (toFormulaP φ)

@[simp] theorem toFormulaP_bot : toFormulaP .bot = .bot := rfl
@[simp] theorem toFormulaP_eq (x y : Nat) : toFormulaP (.eq x y) = .eq x y := rfl
@[simp] theorem toFormulaP_mem (x y : Nat) : toFormulaP (.mem x y) = .mem x y := rfl
@[simp] theorem toFormulaP_imp (φ ψ : FOFormula) :
    toFormulaP (.imp φ ψ) = .imp (toFormulaP φ) (toFormulaP ψ) := rfl
@[simp] theorem toFormulaP_all (x : Nat) (φ : FOFormula) :
    toFormulaP (.all x φ) = .all x (toFormulaP φ) := rfl
@[simp] theorem toFormulaP_not (φ : FOFormula) : toFormulaP φ.not = (toFormulaP φ).not := rfl
@[simp] theorem toFormulaP_or (φ ψ : FOFormula) :
    toFormulaP (φ.or ψ) = (toFormulaP φ).or (toFormulaP ψ) := rfl
@[simp] theorem toFormulaP_and (φ ψ : FOFormula) :
    toFormulaP (φ.and ψ) = (toFormulaP φ).and (toFormulaP ψ) := rfl
@[simp] theorem toFormulaP_iff (φ ψ : FOFormula) :
    toFormulaP (φ.iff ψ) = (toFormulaP φ).iff (toFormulaP ψ) := rfl
@[simp] theorem toFormulaP_ex (x : Nat) (φ : FOFormula) :
    toFormulaP (φ.ex x) = (toFormulaP φ).ex x := rfl

@[simp] theorem toFormulaP_predLenOK : ∀ φ : FOFormula, (toFormulaP φ).predLenOK = true
  | .bot | .eq _ _ | .mem _ _ => rfl
  | .imp φ ψ => by simp [FOFormulaP.predLenOK, toFormulaP_predLenOK φ, toFormulaP_predLenOK ψ]
  | .all _ φ => toFormulaP_predLenOK φ

@[simp] theorem toFormulaP_usesVar (v : Nat) :
    ∀ φ : FOFormula, (toFormulaP φ).usesVar v = φ.usesVar v
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .imp φ ψ =>
    by simp [toFormulaP, FOFormulaP.usesVar, FOFormula.usesVar, toFormulaP_usesVar v φ,
      toFormulaP_usesVar v ψ]
  | .all x φ => by simp [toFormulaP, FOFormulaP.usesVar, FOFormula.usesVar, toFormulaP_usesVar v φ]

@[simp] theorem toFormulaP_hasFree (v : Nat) :
    ∀ φ : FOFormula, (toFormulaP φ).hasFree v = φ.hasFree v
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .imp φ ψ =>
    by simp [toFormulaP, FOFormulaP.hasFree, FOFormula.hasFree, toFormulaP_hasFree v φ,
      toFormulaP_hasFree v ψ]
  | .all x φ => by simp [toFormulaP, FOFormulaP.hasFree, FOFormula.hasFree, toFormulaP_hasFree v φ]

@[simp] theorem toFormulaP_hasBound (v : Nat) :
    ∀ φ : FOFormula, (toFormulaP φ).hasBound v = φ.hasBound v
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .imp φ ψ =>
    by simp [toFormulaP, FOFormulaP.hasBound, FOFormula.hasBound, toFormulaP_hasBound v φ,
      toFormulaP_hasBound v ψ]
  | .all x φ =>
    by simp [toFormulaP, FOFormulaP.hasBound, FOFormula.hasBound, toFormulaP_hasBound v φ]

@[simp] theorem toFormulaP_subst (x y : Nat) :
    ∀ φ : FOFormula, (toFormulaP φ).subst x y = toFormulaP (φ.subst x y)
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .imp φ ψ =>
    by simp [toFormulaP, FOFormulaP.subst, FOFormula.subst, toFormulaP_subst x y φ,
      toFormulaP_subst x y ψ]
  | .all w φ =>
    by by_cases hw : w = x <;> simp [toFormulaP, FOFormulaP.subst, FOFormula.subst, hw,
      toFormulaP_subst x y φ]

@[simp] theorem toFormulaP_fSub (B a b : Nat) :
    toFormulaP (fSub B a b) = .all B (.imp (.mem B a) (.mem B b)) := rfl

@[simp] theorem toFormulaP_fRegOn (B h : Nat) :
    toFormulaP (fRegOn B h) =
      .all B (.imp (.and (toFormulaP (fSub (B + 1) B h)) (.ex (B + 1) (.mem (B + 1) B)))
        (.ex (B + 1) (.and (.mem (B + 1) B)
          (.all (B + 2) (.imp (.mem (B + 2) B) (.not (.mem (B + 2) (B + 1)))))))) := rfl

/-- `ZFAxP` mirrors `ZFAx` over `FOFormulaP` (allowing `.pred` inside Replacement instances). -/
def foAxRepRhsP (φ : FOFormulaP) : FOFormulaP :=
  .ex 3 (.and (.mem 3 0) (.all 1 φ))

def foAxRepP (φ : FOFormulaP) : FOFormulaP :=
  .imp (.all 3 (.ex 1 (.all 2 (.imp (.all 1 φ) (.eq 2 1)))))
    (.ex 1 (.all 2 (.iff (.mem 2 1) (foAxRepRhsP φ))))

inductive ZFAxP : FOFormulaP → Prop where
  | ext : ZFAxP (toFormulaP foAxExt)
  | rep (φ : FOFormulaP) : ZFAxP (foAxRepP φ)
  | pow : ZFAxP (toFormulaP foAxPow)
  | uni : ZFAxP (toFormulaP foAxUni)
  | inf : ZFAxP (toFormulaP foAxInf)

@[simp] theorem toFormulaP_foAxRep (φ : FOFormula) :
    toFormulaP (foAxRep φ) = foAxRepP (toFormulaP φ) := rfl

theorem ZFAxP.ofPure {ψ : FOFormula} (h : ZFAx ψ) : ZFAxP (toFormulaP ψ) := by
  cases h with
  | ext => exact .ext
  | rep φ => rw [toFormulaP_foAxRep]; exact .rep (toFormulaP φ)
  | pow => exact .pow
  | uni => exact .uni
  | inf => exact .inf

/-! ## 3. Natural Deduction `NDP` (`Type`-valued with `ofPure`, `varBound`, `predLenOK`) -/

inductive NDP (Ax : FOFormulaP → Prop) : List FOFormulaP → FOFormulaP → Type where
  | ax {Γ φ} : Ax φ → NDP Ax Γ φ
  | hyp {Γ φ} : φ ∈ Γ → NDP Ax Γ φ
  | weaken {Γ φ} (ψ) : NDP Ax Γ φ → NDP Ax (ψ :: Γ) φ
  | impI {Γ φ ψ} : NDP Ax (φ :: Γ) ψ → NDP Ax Γ (.imp φ ψ)
  | impE {Γ φ ψ} : NDP Ax Γ (.imp φ ψ) → NDP Ax Γ φ → NDP Ax Γ ψ
  | efq {Γ} (φ) : NDP Ax Γ .bot → NDP Ax Γ φ
  | dne {Γ φ} : NDP Ax Γ (.imp (.imp φ .bot) .bot) → NDP Ax Γ φ
  | allI {x Γ φ} : FOFormulaP.freshCtx x Γ = true → NDP Ax Γ φ → NDP Ax Γ (.all x φ)
  | allE {x y Γ φ} : φ.hasBound x = false → φ.hasBound y = false →
      NDP Ax Γ (.all x φ) → NDP Ax Γ (φ.subst x y)
  | allDist {x Γ φ ψ} : NDP Ax Γ (.all x (.imp φ ψ)) → NDP Ax Γ (.imp (.all x φ) (.all x ψ))
  | eqRefl {Γ} (x) : NDP Ax Γ (.eq x x)
  | eqTrans {Γ} (x y z) : NDP Ax Γ (.imp (.eq x y) (.imp (.eq x z) (.eq y z)))
  | eqMemL {Γ} (x y z) : NDP Ax Γ (.imp (.eq x y) (.imp (.mem x z) (.mem y z)))
  | eqMemR {Γ} (x y z) : NDP Ax Γ (.imp (.eq x y) (.imp (.mem z x) (.mem z y)))
  | eqPred {Γ p} (xs : List Nat) (idx y : Nat) (hidx : idx < xs.length) (hok : 2 ≤
      xs.length := by decide) :
      NDP Ax Γ (.imp (.eq (xs[idx]'hidx) y)
        (.imp (.pred p xs hok) (.pred p (xs.set idx y) (by rw [List.length_set]; exact hok))))
  | ofPure {Γ₀ φ₀} : (∀ ψ, ZFAx ψ → Ax (toFormulaP ψ)) → ND ZFAx Γ₀ φ₀ →
      NDP Ax (Γ₀.map toFormulaP) (toFormulaP φ₀)

def NDP.varBound {Ax : FOFormulaP → Prop} : ∀ {Γ φ}, NDP Ax Γ φ → Nat
  | Γ, φ, .ax _ => max φ.freshVar (FOFormulaP.ctxFreshVar Γ)
  | Γ, φ, .hyp _ => max φ.freshVar (FOFormulaP.ctxFreshVar Γ)
  | _, _, .weaken ψ d => max ψ.freshVar d.varBound
  | _, _, .impI d => d.varBound
  | _, _, .impE d1 d2 => max d1.varBound d2.varBound
  | _, φ, .efq _ d => max φ.freshVar d.varBound
  | _, _, .dne d => d.varBound
  | _, _, .allI (x := x) _ d => max (x + 1) d.varBound
  | _, _, .allE (x := x) (y := y) _ _ d => max (x + 1) (max (y + 1) d.varBound)
  | _, _, .allDist (x := x) d => max (x + 1) d.varBound
  | Γ, _, .eqRefl x => max (x + 1) (FOFormulaP.ctxFreshVar Γ)
  | Γ, _, .eqTrans x y z => max (x + 1) (max (y + 1) (max (z + 1) (FOFormulaP.ctxFreshVar Γ)))
  | Γ, _, .eqMemL x y z => max (x + 1) (max (y + 1) (max (z + 1) (FOFormulaP.ctxFreshVar Γ)))
  | Γ, _, .eqMemR x y z => max (x + 1) (max (y + 1) (max (z + 1) (FOFormulaP.ctxFreshVar Γ)))
  | Γ, _, .eqPred xs _ y _ _ =>
    max (y + 1) (max (FOFormulaP.listFreshVar xs) (FOFormulaP.ctxFreshVar Γ))
  | _, _, .ofPure (Γ₀ := Γ₀) (φ₀ := φ₀) _ _ =>
    max (toFormulaP φ₀).freshVar (FOFormulaP.ctxFreshVar (Γ₀.map toFormulaP))

def NDP.predLenOK {Ax : FOFormulaP → Prop} : ∀ {Γ φ}, NDP Ax Γ φ → Bool
  | Γ, φ, .ax _ => φ.predLenOK && FOFormulaP.ctxPredLenOK Γ
  | Γ, _, .hyp _ => FOFormulaP.ctxPredLenOK Γ
  | _, _, .weaken ψ d => ψ.predLenOK && d.predLenOK
  | _, _, .impI d => d.predLenOK
  | _, _, .impE d1 d2 => d1.predLenOK && d2.predLenOK
  | _, φ, .efq _ d => φ.predLenOK && d.predLenOK
  | _, _, .dne d => d.predLenOK
  | _, _, .allI _ d => d.predLenOK
  | _, _, .allE _ _ d => d.predLenOK
  | _, _, .allDist d => d.predLenOK
  | Γ, _, .eqRefl _ => FOFormulaP.ctxPredLenOK Γ
  | Γ, _, .eqTrans _ _ _ => FOFormulaP.ctxPredLenOK Γ
  | Γ, _, .eqMemL _ _ _ => FOFormulaP.ctxPredLenOK Γ
  | Γ, _, .eqMemR _ _ _ => FOFormulaP.ctxPredLenOK Γ
  | Γ, _, .eqPred xs _ _ _ _ => decide (2 ≤ xs.length) && FOFormulaP.ctxPredLenOK Γ
  | _, _, .ofPure _ _ => true

theorem NDP.predLenOK_always {Ax : FOFormulaP → Prop} :
    ∀ {Γ φ} (d : NDP Ax Γ φ), d.predLenOK = true
  | Γ, φ, .ax _ =>
    by simp [NDP.predLenOK, FOFormulaP.predLenOK_always, FOFormulaP.ctxPredLenOK_always]
  | Γ, _, .hyp _ => FOFormulaP.ctxPredLenOK_always Γ
  | _, _, .weaken ψ d =>
    by simp [NDP.predLenOK, FOFormulaP.predLenOK_always ψ, NDP.predLenOK_always d]
  | _, _, .impI d => NDP.predLenOK_always d
  | _, _, .impE d1 d2 => by simp [NDP.predLenOK, NDP.predLenOK_always d1, NDP.predLenOK_always d2]
  | _, φ, .efq _ d => by simp [NDP.predLenOK, FOFormulaP.predLenOK_always φ, NDP.predLenOK_always d]
  | _, _, .dne d => NDP.predLenOK_always d
  | _, _, .allI _ d => NDP.predLenOK_always d
  | _, _, .allE _ _ d => NDP.predLenOK_always d
  | _, _, .allDist d => NDP.predLenOK_always d
  | Γ, _, .eqRefl _ => FOFormulaP.ctxPredLenOK_always Γ
  | Γ, _, .eqTrans _ _ _ => FOFormulaP.ctxPredLenOK_always Γ
  | Γ, _, .eqMemL _ _ _ => FOFormulaP.ctxPredLenOK_always Γ
  | Γ, _, .eqMemR _ _ _ => FOFormulaP.ctxPredLenOK_always Γ
  | Γ, _, .eqPred xs _ _ _ hok => by
    simp [NDP.predLenOK, decide_eq_true hok, FOFormulaP.ctxPredLenOK_always]
  | _, _, .ofPure _ _ => rfl

private theorem listFreshVar_set_le (y : Nat) :
    ∀ (xs : List Nat) (idx : Nat),
      FOFormulaP.listFreshVar (xs.set idx y) ≤ max (y + 1) (FOFormulaP.listFreshVar xs)
  | [], _ => by simp [FOFormulaP.listFreshVar]
  | a :: xs, 0 => by simp [FOFormulaP.listFreshVar]; omega
  | a :: xs, idx + 1 => by
    have ih := listFreshVar_set_le y xs idx
    simp only [List.set_cons_succ, FOFormulaP.listFreshVar]
    omega

private theorem freshVar_le_ctxFreshVar {Γ : List FOFormulaP} {φ : FOFormulaP} (h : φ ∈ Γ) :
    φ.freshVar ≤ FOFormulaP.ctxFreshVar Γ := by
  induction Γ with
  | nil => nomatch h
  | cons a Γ ih =>
    simp only [FOFormulaP.ctxFreshVar]
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ ht => exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

private theorem mem_le_listFreshVar {v : Nat} :
    ∀ {xs : List Nat}, v ∈ xs → v + 1 ≤ FOFormulaP.listFreshVar xs
  | [], h => nomatch h
  | _ :: _, .head _ => le_max_left _ _
  | _ :: _, .tail _ ht => le_trans (mem_le_listFreshVar ht) (le_max_right _ _)

theorem NDP.freshVar_le_varBound {Ax : FOFormulaP → Prop} :
    ∀ {Γ φ} (d : NDP Ax Γ φ), φ.freshVar ≤ d.varBound ∧ FOFormulaP.ctxFreshVar Γ ≤ d.varBound
  | Γ, φ, .ax _ => by dsimp only [NDP.varBound]; exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  | Γ, φ, .hyp h => by
    dsimp only [NDP.varBound]
    exact ⟨Nat.le_trans (freshVar_le_ctxFreshVar h) (Nat.le_max_right _ _), Nat.le_max_right _ _⟩
  | _, φ, .weaken ψ d => by
    have ih := d.freshVar_le_varBound
    dsimp only [NDP.varBound, FOFormulaP.ctxFreshVar]
    omega
  | Γ, .imp φ ψ, .impI d => by
    have ih := d.freshVar_le_varBound
    simp only [FOFormulaP.ctxFreshVar] at ih
    dsimp only [NDP.varBound, FOFormulaP.freshVar]; omega
  | Γ, ψ, .impE d1 d2 => by
    have ih1 := d1.freshVar_le_varBound
    have ih2 := d2.freshVar_le_varBound
    simp only [FOFormulaP.freshVar] at ih1
    dsimp only [NDP.varBound]; omega
  | Γ, φ, .efq _ d => by
    have ih := d.freshVar_le_varBound
    dsimp only [NDP.varBound]
    exact ⟨Nat.le_max_left _ _, Nat.le_trans ih.2 (Nat.le_max_right _ _)⟩
  | Γ, φ, .dne d => by
    have ih := d.freshVar_le_varBound
    simp only [FOFormulaP.freshVar, Nat.max_zero] at ih
    dsimp only [NDP.varBound]
    exact ih
  | Γ, .all x φ, .allI _ d => by
    have ih := d.freshVar_le_varBound
    dsimp only [NDP.varBound, FOFormulaP.freshVar]; omega
  | Γ, _, .allE (x := x) (y := y) (φ := φ₀) _ _ d => by
    have ih := d.freshVar_le_varBound
    simp only [FOFormulaP.freshVar] at ih
    have hle := FOFormulaP.freshVar_subst_le (x := x) (y := y) φ₀
    dsimp only [NDP.varBound]; omega
  | Γ, .imp (.all x φ) (.all _ ψ), .allDist d => by
    have ih := d.freshVar_le_varBound
    simp only [FOFormulaP.freshVar] at ih ⊢
    dsimp only [NDP.varBound]; omega
  | Γ, _, .eqRefl x => by
    dsimp only [NDP.varBound, FOFormulaP.freshVar]
    omega
  | Γ, _, .eqTrans x y z => by
    dsimp only [NDP.varBound, FOFormulaP.freshVar]
    omega
  | Γ, _, .eqMemL x y z => by
    dsimp only [NDP.varBound, FOFormulaP.freshVar]
    omega
  | Γ, _, .eqMemR x y z => by
    dsimp only [NDP.varBound, FOFormulaP.freshVar]
    omega
  | Γ, _, .eqPred xs idx y hidx _ => by
    have hset := listFreshVar_set_le y xs idx
    have hmem : xs[idx]'hidx + 1 ≤ FOFormulaP.listFreshVar xs :=
      mem_le_listFreshVar (List.getElem_mem hidx)
    dsimp only [NDP.varBound, FOFormulaP.freshVar]
    omega
  | _, _, .ofPure (Γ₀ := Γ₀) (φ₀ := φ₀) _ _ => by
    dsimp only [NDP.varBound]; exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

private theorem predLenOK_of_mem {Γ : List FOFormulaP} {φ : FOFormulaP}
    (hΓ : FOFormulaP.ctxPredLenOK Γ = true) (h : φ ∈ Γ) : φ.predLenOK = true := by
  induction Γ with
  | nil => nomatch h
  | cons a Γ ih =>
    simp only [FOFormulaP.ctxPredLenOK, Bool.and_eq_true] at hΓ
    cases h with
    | head => exact hΓ.1
    | tail _ ht => exact ih hΓ.2 ht

private theorem ctxPredLenOK_map_toFormulaP :
    ∀ Γ₀ : List FOFormula, FOFormulaP.ctxPredLenOK (Γ₀.map toFormulaP) = true
  | [] => rfl
  | φ :: Γ => by simp [FOFormulaP.ctxPredLenOK, toFormulaP_predLenOK, ctxPredLenOK_map_toFormulaP Γ]

theorem NDP.predLenOK_spec {Ax : FOFormulaP → Prop} :
    ∀ {Γ φ} (d : NDP Ax Γ φ), d.predLenOK = true →
      φ.predLenOK = true ∧ FOFormulaP.ctxPredLenOK Γ = true
  | Γ, φ, .ax _, h => by simp only [NDP.predLenOK, Bool.and_eq_true] at h; exact h
  | Γ, φ, .hyp hm, h => ⟨predLenOK_of_mem h hm, h⟩
  | _, φ, .weaken ψ d, h => by
    simp only [NDP.predLenOK, Bool.and_eq_true] at h
    have ih := d.predLenOK_spec h.2
    exact ⟨ih.1, by simp [FOFormulaP.ctxPredLenOK, h.1, ih.2]⟩
  | Γ, .imp φ ψ, .impI d, h => by
    have ih := d.predLenOK_spec h
    simp only [FOFormulaP.ctxPredLenOK, Bool.and_eq_true] at ih
    exact ⟨by simp [FOFormulaP.predLenOK, ih.1, ih.2.1], ih.2.2⟩
  | Γ, ψ, .impE d1 d2, h => by
    simp only [NDP.predLenOK, Bool.and_eq_true] at h
    have ih1 := d1.predLenOK_spec h.1
    simp only [FOFormulaP.predLenOK, Bool.and_eq_true] at ih1
    exact ⟨ih1.1.2, ih1.2⟩
  | Γ, φ, .efq _ d, h => by
    simp only [NDP.predLenOK, Bool.and_eq_true] at h
    exact ⟨h.1, (d.predLenOK_spec h.2).2⟩
  | Γ, φ, .dne d, h => by
    have ih := d.predLenOK_spec h
    simp only [FOFormulaP.predLenOK, Bool.and_eq_true] at ih
    exact ⟨ih.1.1.1, ih.2⟩
  | Γ, .all x φ, .allI _ d, h => by
    have ih := d.predLenOK_spec h
    exact ⟨ih.1, ih.2⟩
  | Γ, _, .allE _ _ d, h => by
    have ih := d.predLenOK_spec h
    simp only [FOFormulaP.predLenOK] at ih
    exact ⟨by simpa [FOFormulaP.predLenOK_subst] using ih.1, ih.2⟩
  | Γ, .imp (.all x φ) (.all _ ψ), .allDist d, h => by
    have ih := d.predLenOK_spec h
    simp only [FOFormulaP.predLenOK, Bool.and_eq_true] at ih ⊢
    exact ⟨⟨ih.1.1, ih.1.2⟩, ih.2⟩
  | Γ, _, .eqRefl _, h => ⟨rfl, h⟩
  | Γ, _, .eqTrans _ _ _, h => ⟨rfl, h⟩
  | Γ, _, .eqMemL _ _ _, h => ⟨rfl, h⟩
  | Γ, _, .eqMemR _ _ _, h => ⟨rfl, h⟩
  | Γ, _, .eqPred xs _ _ _ _, h => by
    simp only [NDP.predLenOK, Bool.and_eq_true] at h
    refine ⟨?_, h.2⟩
    simpa [FOFormulaP.predLenOK, List.length_set] using h.1
  | _, _, .ofPure _ _, _ => ⟨toFormulaP_predLenOK _, ctxPredLenOK_map_toFormulaP _⟩

/-! ## 4. Derived `NDP` Rules Matching `FOLCore.ND` -/

namespace NDP

section Derived
variable {Ax : FOFormulaP → Prop}

def hyp0 {Γ : List FOFormulaP} {φ : FOFormulaP} : NDP Ax (φ :: Γ) φ :=
  .hyp (List.Mem.head _)

def hyp1 {Γ : List FOFormulaP} {a φ : FOFormulaP} : NDP Ax (a :: φ :: Γ) φ :=
  .weaken a hyp0

def hyp2 {Γ : List FOFormulaP} {a b φ : FOFormulaP} : NDP Ax (a :: b :: φ :: Γ) φ :=
  .weaken a hyp1

def hyp3 {Γ : List FOFormulaP} {a b c φ : FOFormulaP} : NDP Ax (a :: b :: c :: φ :: Γ) φ :=
  .weaken a hyp2

def weaken1 {Γ : List FOFormulaP} {a φ : FOFormulaP} (d : NDP Ax Γ φ) : NDP Ax (a :: Γ) φ :=
  .weaken a d

def weakenNil {Γ : List FOFormulaP} {φ : FOFormulaP} (d : NDP Ax [] φ) : NDP Ax Γ φ := by
  induction Γ with
  | nil => exact d
  | cons a _ ih => exact .weaken a ih

def id (Γ : List FOFormulaP) (φ : FOFormulaP) : NDP Ax Γ (.imp φ φ) :=
  .impI hyp0

def absurd {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d1 : NDP Ax Γ φ) (d2 : NDP Ax Γ (.not φ)) :
    NDP Ax Γ ψ :=
  .efq ψ (.impE d2 d1)

def notI {Γ : List FOFormulaP} {φ : FOFormulaP} (d : NDP Ax (φ :: Γ) .bot) :
    NDP Ax Γ (.not φ) :=
  .impI d

def notE {Γ : List FOFormulaP} {φ : FOFormulaP} (d1 : NDP Ax Γ (.not φ)) (d2 : NDP Ax Γ φ) :
    NDP Ax Γ .bot :=
  .impE d1 d2

def efqE {Γ : List FOFormulaP} {φ : FOFormulaP} (d : NDP Ax Γ .bot) : NDP Ax Γ φ :=
  .efq φ d

def byContra {Γ : List FOFormulaP} {φ : FOFormulaP} (d : NDP Ax (.not φ :: Γ) .bot) :
    NDP Ax Γ φ :=
  .dne (.impI d)

def byCases {Γ : List FOFormulaP} {φ ψ : FOFormulaP}
    (d1 : NDP Ax (φ :: Γ) ψ) (d2 : NDP Ax (.not φ :: Γ) ψ) : NDP Ax Γ ψ := by
  refine .dne (.impI ?_)
  have hnotφ : NDP Ax (.not ψ :: Γ) (.not φ) :=
    notI (notE (φ := ψ) hyp1 (.impE (weaken1 (weaken1 (.impI d1))) hyp0))
  exact notE (φ := ψ) hyp0 (.impE (weaken1 (.impI d2)) hnotφ)

def cut {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d1 : NDP Ax Γ φ) (d2 : NDP Ax (φ :: Γ) ψ) :
    NDP Ax Γ ψ :=
  .impE (.impI d2) d1

def andI {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d1 : NDP Ax Γ φ) (d2 : NDP Ax Γ ψ) :
    NDP Ax Γ (.and φ ψ) :=
  notI (.impE (.impE hyp0 (weaken1 d1)) (weaken1 d2))

def andEL {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d : NDP Ax Γ (.and φ ψ)) :
    NDP Ax Γ φ :=
  byContra (notE (weaken1 d) (.impI (efqE (notE (φ := φ) hyp1 hyp0))))

def andER {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d : NDP Ax Γ (.and φ ψ)) :
    NDP Ax Γ ψ :=
  byContra (notE (weaken1 d) (.impI (weaken1 hyp0)))

def orIL {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d : NDP Ax Γ φ) : NDP Ax Γ (.or φ ψ) :=
  .impI (absurd (weaken1 d) hyp0)

def orIR {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d : NDP Ax Γ ψ) : NDP Ax Γ (.or φ ψ) :=
  .impI (weaken1 d)

def orE {Γ : List FOFormulaP} {φ ψ χ : FOFormulaP}
    (d : NDP Ax Γ (.or φ ψ)) (d1 : NDP Ax (φ :: Γ) χ) (d2 : NDP Ax (ψ :: Γ) χ) :
    NDP Ax Γ χ :=
  byCases (φ := φ) d1 (cut (.impE (weaken1 d) hyp0) (.impE (weaken1 (weaken1 (.impI d2))) hyp0))

def iffI {Γ : List FOFormulaP} {φ ψ : FOFormulaP}
    (d1 : NDP Ax Γ (.imp φ ψ)) (d2 : NDP Ax Γ (.imp ψ φ)) : NDP Ax Γ (.iff φ ψ) :=
  andI d1 d2

def iffEL {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d : NDP Ax Γ (.iff φ ψ)) :
    NDP Ax Γ (.imp φ ψ) :=
  andEL d

def iffER {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d : NDP Ax Γ (.iff φ ψ)) :
    NDP Ax Γ (.imp ψ φ) :=
  andER d

def iffRefl {Γ : List FOFormulaP} (φ : FOFormulaP) : NDP Ax Γ (.iff φ φ) :=
  iffI (id Γ φ) (id Γ φ)

def iffSymm {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d : NDP Ax Γ (.iff φ ψ)) :
    NDP Ax Γ (.iff ψ φ) :=
  iffI (iffER d) (iffEL d)

def iffTrans {Γ : List FOFormulaP} {φ ψ χ : FOFormulaP}
    (d1 : NDP Ax Γ (.iff φ ψ)) (d2 : NDP Ax Γ (.iff ψ χ)) : NDP Ax Γ (.iff φ χ) :=
  iffI (.impI (.impE (weaken1 (iffEL d2)) (.impE (weaken1 (iffEL d1)) hyp0)))
    (.impI (.impE (weaken1 (iffER d1)) (.impE (weaken1 (iffER d2)) hyp0)))

def impCongr {Γ : List FOFormulaP} {φ₁ φ₂ ψ₁ ψ₂ : FOFormulaP}
    (h1 : NDP Ax Γ (.iff φ₁ φ₂)) (h2 : NDP Ax Γ (.iff ψ₁ ψ₂)) :
    NDP Ax Γ (.iff (.imp φ₁ ψ₁) (.imp φ₂ ψ₂)) :=
  iffI
    (.impI (.impI (.impE (weaken1 (weaken1 (iffEL h2)))
      (.impE hyp1 (.impE (weaken1 (weaken1 (iffER h1))) hyp0)))))
    (.impI (.impI (.impE (weaken1 (weaken1 (iffER h2)))
      (.impE hyp1 (.impE (weaken1 (weaken1 (iffEL h1))) hyp0)))))

def notCongr {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (h : NDP Ax Γ (.iff φ ψ)) :
    NDP Ax Γ (.iff (.not φ) (.not ψ)) :=
  impCongr h (iffRefl .bot)

def allI_free {x : Nat} {Γ : List FOFormulaP} {φ : FOFormulaP}
    (hfr : ∀ ψ ∈ Γ, ψ.hasFree x = false) (d : NDP Ax Γ φ) : NDP Ax Γ (.all x φ) :=
  .allI (FOFormulaP.freshCtx_of_forall Γ hfr) d

def allCongr_nil {x : Nat} {φ ψ : FOFormulaP} (h : NDP Ax [] (.iff φ ψ)) :
    NDP Ax [] (.iff (.all x φ) (.all x ψ)) :=
  iffI
    (.allDist (.allI rfl (iffEL h)))
    (.allDist (.allI rfl (iffER h)))

def exI {x y : Nat} {Γ : List FOFormulaP} {φ : FOFormulaP}
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false)
    (d : NDP Ax Γ (φ.subst x y)) : NDP Ax Γ (.ex x φ) := by
  refine notI ?_
  have h1 : NDP Ax (.all x (.not φ) :: Γ) (.not (φ.subst x y)) :=
    .allE (by simp [FOFormulaP.hasBound, FOFormulaP.not, hbx])
      (by simp [FOFormulaP.hasBound, FOFormulaP.not, hby]) hyp0
  exact notE h1 (weaken1 d)

def alphaRename_nil {x y : Nat} {φ : FOFormulaP}
    (hbx : φ.hasBound x = false) (huy : φ.usesVar y = false) :
    NDP Ax [] (.iff (.all x φ) (.all y (φ.subst x y))) := by
  have hyf : φ.hasFree y = false := FOFormulaP.hasFree_eq_false_of_usesVar huy
  have hby : φ.hasBound y = false := FOFormulaP.hasBound_eq_false_of_usesVar huy
  refine iffI (.impI ?_) (.impI ?_)
  · refine allI_free (fun ψ hψ => ?_) ?_
    · cases hψ with
      | head => simp [FOFormulaP.hasFree, hyf]
      | tail _ ht => cases ht
    · exact .allE hbx hby hyp0
  · refine allI_free (fun ψ hψ => ?_) ?_
    · cases hψ with
      | head =>
        by_cases hxy : x = y
        · subst hxy; simp [FOFormulaP.hasFree]
        · have huv := FOFormulaP.usesVar_subst_self hxy φ hbx
          simp [FOFormulaP.hasFree, FOFormulaP.hasFree_eq_false_of_usesVar huv]
      | tail _ ht => cases ht
    · have hb1 : (φ.subst x y).hasBound y = false := by
        rw [FOFormulaP.hasBound_subst]; exact hby
      have hb2 : (φ.subst x y).hasBound x = false := by
        rw [FOFormulaP.hasBound_subst]; exact hbx
      have h := NDP.allE hb1 hb2 (hyp0 (Ax := Ax) (Γ := []) (φ := .all y (φ.subst x y)))
      rwa [FOFormulaP.subst_subst_cancel φ huy] at h

def freshAlphaAux_iff {B' : Nat} :
    ∀ φ : FOFormulaP, φ.freshVar ≤ B' → NDP Ax [] (.iff φ (FOFormulaP.freshAlphaAux B' φ).1)
  | .bot, _ => iffRefl _
  | .eq _ _, _ => iffRefl _
  | .mem _ _, _ => iffRefl _
  | .pred _ _ _, _ => iffRefl _
  | .imp φ ψ, h => by
    simp only [FOFormulaP.freshVar, max_le_iff] at h
    have h1 := freshAlphaAux_iff (B' := B') φ h.1
    have h2 := freshAlphaAux_iff (B' := (FOFormulaP.freshAlphaAux B' φ).2) ψ
      (Nat.le_trans h.2 (FOFormulaP.freshAlphaAux_mono B' φ))
    exact impCongr h1 h2
  | .all x φ, h => by
    simp only [FOFormulaP.freshVar, max_le_iff] at h
    have hxB' : x < B' := h.1
    have h1 := freshAlphaAux_iff (B' := B' + 1) φ (Nat.le_trans h.2 (Nat.le_succ B'))
    have hc : NDP Ax [] (.iff (.all x φ) (.all x (FOFormulaP.freshAlphaAux (B' + 1) φ).1)) :=
      allCongr_nil h1
    have hbx : (FOFormulaP.freshAlphaAux (B' + 1) φ).1.hasBound x = false :=
      FOFormulaP.freshAlphaAux_hasBound_false (B' + 1) x φ (Nat.lt_succ_of_lt hxB')
    have hfB' : φ.hasFree B' = false :=
      FOFormulaP.hasFree_eq_false_of_usesVar (FOFormulaP.usesVar_of_ge_freshVar φ h.2)
    have huB' : (FOFormulaP.freshAlphaAux (B' + 1) φ).1.usesVar B' = false :=
      FOFormulaP.freshAlphaAux_usesVar_false (B' + 1) B' φ (Nat.lt_succ_self B') hfB'
    exact iffTrans hc (alphaRename_nil hbx huB')

def freshAlpha_iff (B : Nat) (φ : FOFormulaP) :
    NDP Ax [] (.iff φ (FOFormulaP.freshAlpha B φ)) :=
  freshAlphaAux_iff φ (Nat.le_max_right B φ.freshVar)

def allE_same_any {x : Nat} {Γ : List FOFormulaP} {φ : FOFormulaP}
    (d : NDP Ax Γ (.all x φ)) : NDP Ax Γ φ := by
  let B := max φ.freshVar (x + 1)
  have hxB : x < B := Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_max_right _ _)
  have hiff := freshAlpha_iff (Ax := Ax) B φ
  have h1 : NDP Ax Γ (.all x (FOFormulaP.freshAlpha B φ)) :=
    .impE (weakenNil (iffEL (allCongr_nil hiff))) d
  have hbx : (FOFormulaP.freshAlpha B φ).hasBound x = false :=
    FOFormulaP.freshAlpha_hasBound_false B x φ hxB
  have h2 : NDP Ax Γ ((FOFormulaP.freshAlpha B φ).subst x x) := .allE hbx hbx h1
  rw [FOFormulaP.subst_self] at h2
  exact .impE (weakenNil (iffER hiff)) h2

def exI_same {x : Nat} {Γ : List FOFormulaP} {φ : FOFormulaP}
    (d : NDP Ax Γ φ) : NDP Ax Γ (.ex x φ) :=
  notI (notE (allE_same_any hyp0) (weaken1 d))

def exE_free {x : Nat} {Γ : List FOFormulaP} {φ ψ : FOFormulaP}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree x = false) (hψ : ψ.hasFree x = false)
    (dex : NDP Ax Γ (.ex x φ)) (d : NDP Ax (φ :: Γ) ψ) : NDP Ax Γ ψ := by
  refine byContra ?_
  have hnot : NDP Ax (.not ψ :: Γ) (.all x (.not φ)) :=
    allI_free (fun χ hc => by
      cases hc with
      | head => simp [FOFormulaP.not, FOFormulaP.hasFree, hψ]
      | tail _ ht =>
        exact hΓ χ ht) (notI (notE (φ := ψ) hyp1 (.impE (weaken1 (weaken1 (.impI d))) hyp0)))
  exact notE (weaken1 dex) hnot

def vacQuant_free {x : Nat} {Γ : List FOFormulaP} {φ : FOFormulaP}
    (hf : φ.hasFree x = false) : NDP Ax Γ (.imp φ (.all x φ)) :=
  weakenNil (.impI (allI_free (fun χ hc => by
    cases hc with
    | head => exact hf
    | tail _ ht => nomatch ht) hyp0))

def eqSymm {Γ : List FOFormulaP} {x y : Nat} (h : NDP Ax Γ (.eq x y)) : NDP Ax Γ (.eq y x) :=
  .impE (.impE (.eqTrans x y x) h) (.eqRefl x)

def eqTrans' {Γ : List FOFormulaP} {x y z : Nat}
    (h1 : NDP Ax Γ (.eq x y)) (h2 : NDP Ax Γ (.eq y z)) : NDP Ax Γ (.eq x z) :=
  .impE (.impE (.eqTrans y x z) (eqSymm h1)) h2

def eqMemLE {Γ : List FOFormulaP} {x y z : Nat}
    (heq : NDP Ax Γ (.eq x y)) (hm : NDP Ax Γ (.mem x z)) : NDP Ax Γ (.mem y z) :=
  .impE (.impE (.eqMemL x y z) heq) hm

def eqMemRE {Γ : List FOFormulaP} {x y z : Nat}
    (heq : NDP Ax Γ (.eq x y)) (hm : NDP Ax Γ (.mem z x)) : NDP Ax Γ (.mem z y) :=
  .impE (.impE (.eqMemR x y z) heq) hm

def eqPredIffAux {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {p x y : Nat} (pfx : List Nat) :
    ∀ (rest : List Nat) (hok : 2 ≤ (pfx ++ rest).length),
      NDP Ax Γ (.imp (.eq x y) (.iff (.pred p (pfx ++ rest) hok)
        (.pred p (pfx ++ FOFormulaP.listSubst x y rest)
          (by
            rw [List.length_append, FOFormulaP.listSubst_length, ← List.length_append]
            exact hok))))
  | [], _ => by simp only [FOFormulaP.listSubst, List.append_nil]; exact .impI (iffRefl _)
  | a :: rest, hok => by
    have hok' : 2 ≤ ((pfx ++ [a]) ++ rest).length := by simpa [List.append_assoc] using hok
    have ih := eqPredIffAux (Ax := Ax) (Γ := Γ) (p := p) (x := x) (y := y) (pfx ++ [a]) rest hok'
    by_cases hax : a = x
    · subst hax
      simp only [FOFormulaP.listSubst_cons]
      have hok_y : 2 ≤ ((pfx ++ [y]) ++ rest).length := by
        simpa [List.append_assoc] using hok
      have ih_y := eqPredIffAux (Ax := Ax) (Γ := Γ) (p := p) (x := a) (y := y) (pfx ++
        [y]) rest hok_y
      have hidx : pfx.length < (pfx ++ a :: rest).length := by simp
      have hget : (pfx ++ a :: rest)[pfx.length]'hidx = a := by simp
      have hset1 : (pfx ++ a :: rest).set pfx.length y = pfx ++ y :: rest := by
        simp [List.set_append_right]
      have hidx2 : pfx.length < (pfx ++ y :: rest).length := by simp
      have hget2 : (pfx ++ y :: rest)[pfx.length]'hidx2 = y := by simp
      have hset2 : (pfx ++ y :: rest).set pfx.length a = pfx ++ a :: rest := by
        simp [List.set_append_right]
      have hoky1 : 2 ≤ (pfx ++ y :: rest).length := by simpa using hok
      have hoky2 : 2 ≤ (pfx ++ y :: FOFormulaP.listSubst a y rest).length := by
        simpa [FOFormulaP.listSubst_length] using hok
      have ih_y' : NDP Ax Γ ((FOFormulaP.eq a y).imp
          ((FOFormulaP.pred p (pfx ++ y :: rest) hoky1).iff
            (FOFormulaP.pred p (pfx ++ y :: FOFormulaP.listSubst a y rest) hoky2))) := by
        simpa [List.append_assoc] using ih_y
      refine .impI (iffTrans (ψ := FOFormulaP.pred p (pfx ++ y :: rest) hoky1) ?_ ?_)
      · refine iffI (.impI ?_) (.impI ?_)
        · have he := NDP.eqPred (Ax := Ax)
            (Γ := FOFormulaP.pred p (pfx ++ a :: rest) hok :: FOFormulaP.eq a y :: Γ)
            (p := p) (pfx ++ a :: rest) pfx.length y hidx hok
          rw [hget] at he
          simp only [hset1] at he
          exact .impE (.impE he hyp1) hyp0
        · have he := NDP.eqPred (Ax := Ax)
            (Γ := FOFormulaP.pred p (pfx ++ y :: rest) hoky1 :: FOFormulaP.eq a y :: Γ)
            (p := p) (pfx ++ y :: rest) pfx.length a hidx2 hoky1
          rw [hget2] at he
          simp only [hset2] at he
          exact .impE (.impE he (eqSymm hyp1)) hyp0
      · exact .impE (weaken1 ih_y') hyp0
    · simp only [FOFormulaP.listSubst_cons, ite_eq_right hax]
      simpa [List.append_assoc] using ih

def eqSubst_iff_nil {Ax : FOFormulaP → Prop} {x y : Nat} : ∀ (φ : FOFormulaP),
    φ.hasBound x = false → φ.hasBound y = false →
    NDP Ax [] (.imp (.eq x y) (.iff φ (φ.subst x y)))
  | .bot, _, _ => .impI (iffRefl _)
  | .eq a b, _, _ => by
    simp only [FOFormulaP.subst]
    by_cases ha : a = x <;> by_cases hb : b = x
    · subst ha hb; simp only []
      exact .impI (iffI (.impI (eqTrans' (eqSymm hyp1) (eqTrans' hyp0 hyp1)))
        (.impI (eqTrans' hyp1 (eqTrans' hyp0 (eqSymm hyp1)))))
    · subst ha; simp only [ite_eq_right hb]
      exact .impI (iffI (.impI (eqTrans' (eqSymm hyp1) hyp0)) (.impI (eqTrans' hyp1 hyp0)))
    · subst hb; simp only [ite_eq_right ha]
      exact .impI (iffI (.impI (eqTrans' hyp0 hyp1)) (.impI (eqTrans' hyp0 (eqSymm hyp1))))
    · simp only [ite_eq_right ha, ite_eq_right hb]; exact .impI (iffRefl _)
  | .mem a b, _, _ => by
    simp only [FOFormulaP.subst]
    by_cases ha : a = x <;> by_cases hb : b = x
    · subst ha hb; simp only []
      exact .impI (iffI (.impI (eqMemRE hyp1 (eqMemLE hyp1 hyp0)))
        (.impI (eqMemRE (eqSymm hyp1) (eqMemLE (eqSymm hyp1) hyp0))))
    · subst ha; simp only [ite_eq_right hb]
      exact .impI (iffI (.impI (eqMemLE hyp1 hyp0)) (.impI (eqMemLE (eqSymm hyp1) hyp0)))
    · subst hb; simp only [ite_eq_right ha]
      exact .impI (iffI (.impI (eqMemRE hyp1 hyp0)) (.impI (eqMemRE (eqSymm hyp1) hyp0)))
    · simp only [ite_eq_right ha, ite_eq_right hb]; exact .impI (iffRefl _)
  | .pred p xs hok, _, _ => by
    simpa [FOFormulaP.subst] using eqPredIffAux (Ax := Ax) (Γ := []) (p := p) (x := x) (y := y)
      [] xs hok
  | .imp φ ψ, hbx, hby => by
    simp only [FOFormulaP.hasBound, Bool.or_eq_false_iff] at hbx hby
    have ih1 := eqSubst_iff_nil (Ax := Ax) (x := x) (y := y) φ hbx.1 hby.1
    have ih2 := eqSubst_iff_nil (Ax := Ax) (x := x) (y := y) ψ hbx.2 hby.2
    exact .impI (impCongr (.impE (weaken1 ih1) hyp0) (.impE (weaken1 ih2) hyp0))
  | .all w φ, hbx, hby => by
    simp only [FOFormulaP.hasBound, Bool.or_eq_false_iff, FOFormulaP.natEq_eq_false_iff] at hbx hby
    have hwx : w ≠ x := Ne.symm hbx.1
    have hwy : w ≠ y := Ne.symm hby.1
    have ih := eqSubst_iff_nil (Ax := Ax) (x := x) (y := y) φ hbx.2 hby.2
    simp only [FOFormulaP.subst, ite_eq_right hwx]
    have hEqFree : (FOFormulaP.eq x y).hasFree w = false := by
      simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' hwx,
        FOFormulaP.natEq_false_of_ne' hwy]
    have hfw : ∀ χ ∈ [FOFormulaP.eq x y], χ.hasFree w = false := fun χ hχ => by
      cases hχ with
      | head => exact hEqFree
      | tail _ ht => cases ht
    have hiff : NDP Ax [FOFormulaP.eq x y] (.iff φ (φ.subst x y)) :=
      .impE (weaken1 ih) hyp0
    refine .impI (iffI (.impI ?_) (.impI ?_))
    · refine allI_free (fun χ hχ => ?_) ?_
      · cases hχ with
        | head => simp [FOFormulaP.hasFree]
        | tail _ ht => exact hfw χ ht
      · exact .impE (weaken1 (iffEL hiff)) (allE_same_any hyp0)
    · refine allI_free (fun χ hχ => ?_) ?_
      · cases hχ with
        | head => simp [FOFormulaP.hasFree]
        | tail _ ht => exact hfw χ ht
      · exact .impE (weaken1 (iffER hiff)) (allE_same_any hyp0)

def eqSubst {Γ : List FOFormulaP} {x y : Nat} {φ : FOFormulaP}
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false)
    (he : NDP Ax Γ (.eq x y)) (hφ : NDP Ax Γ φ) : NDP Ax Γ (φ.subst x y) :=
  .impE (iffEL (.impE (weakenNil (eqSubst_iff_nil φ hbx hby)) he)) hφ

def eqSubstRev {Γ : List FOFormulaP} {x y : Nat} {φ : FOFormulaP}
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false)
    (he : NDP Ax Γ (.eq x y)) (hφ : NDP Ax Γ (φ.subst x y)) : NDP Ax Γ φ :=
  .impE (iffER (.impE (weakenNil (eqSubst_iff_nil φ hbx hby)) he)) hφ

end Derived
end NDP

/-! ## 5. `ZFKits` Shapes & Kit Structures Over `FOFormulaP` -/

def fSubP (B a b : Nat) : FOFormulaP := .all B (.imp (.mem B a) (.mem B b))

def fRegOnP (B h : Nat) : FOFormulaP :=
  .all B (.imp (.and (fSubP (B + 1) B h) (.ex (B + 1) (.mem (B + 1) B)))
    (.ex (B + 1) (.and (.mem (B + 1) B)
      (.all (B + 2) (.imp (.mem (B + 2) B) (.not (.mem (B + 2) (B + 1))))))))

def fIsHierP (B h : Nat) : FOFormulaP :=
  .and (fRegOnP B h)
    (.all B (.imp (.mem B h) (.all (B + 1) (.iff (.mem (B + 1) B)
      (.ex (B + 2) (.and (.mem (B + 2) h)
        (.and (.mem (B + 2) B) (fSubP (B + 3) (B + 1) (B + 2)))))))))

def fWFP (K x : Nat) : FOFormulaP :=
  .ex K (.and (fIsHierP (K + 1) K) (.ex (K + 1) (.and (.mem (K + 1) K) (.mem x (K + 1)))))

def fStgP (K s : Nat) : FOFormulaP :=
  .ex K (.and (fIsHierP (K + 1) K) (.mem s K))

@[simp] theorem toFormulaP_fIsHier (B h : Nat) : toFormulaP (fIsHier B h) = fIsHierP B h := rfl
@[simp] theorem toFormulaP_fWF (K x : Nat) : toFormulaP (fWF K x) = fWFP K x := rfl
@[simp] theorem toFormulaP_fStg (K s : Nat) : toFormulaP (ZFStages.fStg K s) = fStgP K s := rfl

def extShapeP (a b z : Nat) : FOFormulaP := .imp (.all z (.iff (.mem z a) (.mem z b))) (.eq a b)

def repShapeP (a b x y z : Nat) (R : FOFormulaP) : FOFormulaP :=
  .imp (.all x (.ex y (.all z (.imp R (.eq z y)))))
    (.ex b (.all z (.iff (.mem z b) (.ex x (.and (.mem x a) R)))))

def powShapeP (a p z t : Nat) : FOFormulaP :=
  .ex p (.all z (.iff (.mem z p) (.all t (.imp (.mem t z) (.mem t a)))))

def unionShapeP (a u z y : Nat) : FOFormulaP :=
  .ex u (.all z (.iff (.mem z u) (.ex y (.and (.mem z y) (.mem y a)))))

def emptyShapeP (e z : Nat) : FOFormulaP := .ex e (.all z (.not (.mem z e)))

def pairShapeP (s x y z : Nat) : FOFormulaP :=
  .ex s (.all z (.iff (.mem z s) (.or (.eq z x) (.eq z y))))

def infShapeP (x y a z b : Nat) : FOFormulaP :=
  .ex y (.and (.mem x y) (.all a (.imp (.mem a y)
    (.ex z (.and (.mem z y) (.all b (.iff (.mem b z) (.eq b a))))))))

def ExtStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (a b z : Nat), z ≠ a → z ≠ b → NDP ZFAxP Γ (extShapeP a b z)

def SepStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (a b z : Nat) (φ : FOFormulaP),
    a ≠ b → a ≠ z → b ≠ z → φ.usesVar b = false → φ.hasBound z = false →
    NDP ZFAxP Γ (.ex b (.all z (.iff (.mem z b) (.and (.mem z a) φ))))

def RepStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (a b x y z : Nat) (R : FOFormulaP),
    a ≠ b → a ≠ x → a ≠ y → a ≠ z → b ≠ x → b ≠ y → b ≠ z → x ≠ y → x ≠ z → y ≠ z →
    R.usesVar b = false → R.usesVar y = false → R.hasBound x = false → R.hasBound z = false →
    NDP ZFAxP Γ (repShapeP a b x y z R)

def PowStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (a p z t : Nat),
    a ≠ p → a ≠ z → a ≠ t → p ≠ z → p ≠ t → z ≠ t → NDP ZFAxP Γ (powShapeP a p z t)

def UnionStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (a u z y : Nat),
    a ≠ u → a ≠ z → a ≠ y → u ≠ z → u ≠ y → z ≠ y → NDP ZFAxP Γ (unionShapeP a u z y)

def EmptyStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (e z : Nat), e ≠ z → NDP ZFAxP Γ (emptyShapeP e z)

def PairStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (s x y z : Nat),
    s ≠ x → s ≠ y → s ≠ z → z ≠ x → z ≠ y → NDP ZFAxP Γ (pairShapeP s x y z)

def InfStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (x y a z b : Nat),
    x ≠ y → x ≠ a → x ≠ z → x ≠ b → y ≠ a → y ≠ z → y ≠ b → a ≠ z → a ≠ b → z ≠ b →
    NDP ZFAxP Γ (infShapeP x y a z b)

structure BasicSetsKitP : Type where
  ext : ExtStmtP
  sep : SepStmtP
  rep : RepStmtP
  pow : PowStmtP
  union : UnionStmtP
  empty : EmptyStmtP
  pair : PairStmtP
  inf : InfStmtP

def WFShiftStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (K K' x : Nat), x < K → x < K' →
    NDP ZFAxP Γ (.iff (fWFP K x) (fWFP K' x))

def WFNonemptyStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (K x : Nat), x < K → NDP ZFAxP Γ (.ex x (fWFP K x))

def WFNotSelfStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (K x : Nat), x < K → NDP ZFAxP Γ (.imp (fWFP K x) (.not (.mem x x)))

def WFElemStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (K x y : Nat), x < K → y < K → x ≠ y →
    NDP ZFAxP Γ (.imp (fWFP K x) (.imp (.mem y x) (fWFP K y)))

def WFSetStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (K c u : Nat), c < K → u < K → c ≠ u →
    NDP ZFAxP Γ (.imp (.all u (.imp (.mem u c) (fWFP K u))) (fWFP K c))

def CollWFStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (K X W p w : Nat) (ψ : FOFormulaP),
    X < K → W < K → p < K → w < K → ψ.freshVar ≤ K →
    X ≠ W → X ≠ p → X ≠ w → W ≠ p → W ≠ w → p ≠ w →
    ψ.usesVar W = false → ψ.usesVar X = false → ψ.hasBound p = false → ψ.hasBound w = false →
    NDP ZFAxP Γ (.ex W (.and (fWFP K W)
      (.all p (.imp (.mem p X)
        (.imp (.ex w (.and (fWFP K w) ψ)) (.ex w (.and (.mem w W) ψ)))))))

def MinWitStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (K w v H S : Nat) (ψ : FOFormulaP),
    w < K → v < K → H < K → S < K → ψ.freshVar ≤ K →
    w ≠ v → w ≠ H → w ≠ S → v ≠ H → v ≠ S → H ≠ S →
    ψ.usesVar v = false → ψ.usesVar H = false → ψ.usesVar S = false → ψ.hasBound w = false →
    NDP ZFAxP Γ (.imp (.ex w (.and (fWFP K w) ψ))
      (.ex w (.and (fWFP K w) (.and ψ
        (.all H (.imp (fIsHierP K H) (.all S (.imp (.mem S H)
          (.imp (.ex v (.and (.mem v S) (ψ.subst w v))) (.mem w S))))))))))

structure StagesKitP : Type where
  shift : WFShiftStmtP
  nonempty : WFNonemptyStmtP
  notSelf : WFNotSelfStmtP
  elem : WFElemStmtP
  set : WFSetStmtP
  coll : CollWFStmtP
  minWit : MinWitStmtP

def psi2P (ψ : FOFormulaP) (d h u p : Nat) : FOFormulaP := (ψ.subst d u).subst h p

def hullClosP (K : Nat) (ψ : FOFormulaP) (d h C u p w : Nat) : FOFormulaP :=
  .all u (.imp (fWFP K u) (.imp (.mem u C)
    (.and (.ex p (.and (fWFP K p) (psi2P ψ d h u p)))
      (.all p (.imp (fWFP K p) (.imp (fSubP K p u)
        (.imp (.ex w (.and (fWFP K w) (psi2P ψ d h w p)))
          (.ex w (.and (fWFP K w) (.and (.mem w C) (psi2P ψ d h w p)))))))))))

def hullSeedP (K : Nat) (ψ : FOFormulaP) (d C w : Nat) : FOFormulaP :=
  .imp (.ex w (.and (fWFP K w) (ψ.subst d w)))
    (.ex w (.and (fWFP K w) (.and (.mem w C) (ψ.subst d w))))

/-! ## 6. Replacement & Separation over `FOFormulaP` -/

section RepSep
variable {Ax : FOFormulaP → Prop}

def ndInst {Γ : List FOFormulaP} {x y : Nat} {φ : FOFormulaP}
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false) (h : NDP Ax [] φ) :
    NDP Ax Γ (φ.subst x y) :=
  NDP.weakenNil (.allE hbx hby (NDP.allI rfl h))

def ndIffMP {Γ : List FOFormulaP} {φ ψ : FOFormulaP}
    (h : NDP Ax Γ (.iff φ ψ)) (d : NDP Ax Γ φ) : NDP Ax Γ ψ :=
  .impE (NDP.iffEL h) d

def ndIffMPR {Γ : List FOFormulaP} {φ ψ : FOFormulaP}
    (h : NDP Ax Γ (.iff φ ψ)) (d : NDP Ax Γ ψ) : NDP Ax Γ φ :=
  .impE (NDP.iffER h) d

def exCongrNil {x : Nat} {φ ψ : FOFormulaP} (h : NDP Ax [] (.iff φ ψ)) :
    NDP Ax [] (.iff (.ex x φ) (.ex x ψ)) :=
  NDP.notCongr (NDP.allCongr_nil (NDP.notCongr h))

def andCongrG {Γ : List FOFormulaP} {φ₁ φ₂ ψ₁ ψ₂ : FOFormulaP}
    (h1 : NDP Ax Γ (.iff φ₁ φ₂)) (h2 : NDP Ax Γ (.iff ψ₁ ψ₂)) :
    NDP Ax Γ (.iff (.and φ₁ ψ₁) (.and φ₂ ψ₂)) :=
  NDP.notCongr (NDP.impCongr h1 (NDP.notCongr h2))

def iffCongrG {Γ : List FOFormulaP} {φ₁ φ₂ ψ₁ ψ₂ : FOFormulaP}
    (h1 : NDP Ax Γ (.iff φ₁ φ₂)) (h2 : NDP Ax Γ (.iff ψ₁ ψ₂)) :
    NDP Ax Γ (.iff (.iff φ₁ ψ₁) (.iff φ₂ ψ₂)) :=
  andCongrG (NDP.impCongr h1 h2) (NDP.impCongr h2 h1)

def orCongrG {Γ : List FOFormulaP} {φ₁ φ₂ ψ₁ ψ₂ : FOFormulaP}
    (h1 : NDP Ax Γ (.iff φ₁ φ₂)) (h2 : NDP Ax Γ (.iff ψ₁ ψ₂)) :
    NDP Ax Γ (.iff (.or φ₁ ψ₁) (.or φ₂ ψ₂)) :=
  NDP.impCongr (NDP.notCongr h1) h2

def exAlphaNil {x y : Nat} {φ : FOFormulaP}
    (hbx : φ.hasBound x = false) (hy : φ.usesVar y = false) :
    NDP Ax [] (.iff (.ex x φ) (.ex y (φ.subst x y))) := by
  have hbx' : (FOFormulaP.not φ).hasBound x = false := by
    simp only [FOFormulaP.not, FOFormulaP.hasBound, hbx, Bool.or_false]
  have hy' : (FOFormulaP.not φ).usesVar y = false := by
    simp only [FOFormulaP.not, FOFormulaP.usesVar, hy, Bool.or_false]
  exact NDP.notCongr (NDP.alphaRename_nil (Ax := Ax) hbx' hy')

def allVacIff {Γ : List FOFormulaP} {x : Nat} {φ : FOFormulaP} (hf : φ.hasFree x = false) :
    NDP Ax Γ (.iff (.all x φ) φ) :=
  NDP.iffI (.impI (NDP.allE_same_any NDP.hyp0)) (NDP.vacQuant_free hf)

def allMonoNil {x : Nat} {φ ψ : FOFormulaP} (h : NDP Ax [] (.imp φ ψ)) :
    NDP Ax [] (.imp (.all x φ) (.all x ψ)) :=
  NDP.allDist (NDP.allI rfl h)

def exMonoNil {x : Nat} {φ ψ : FOFormulaP} (h : NDP Ax [] (.imp φ ψ)) :
    NDP Ax [] (.imp (.ex x φ) (.ex x ψ)) :=
  NDP.impI (NDP.notI (NDP.notE (NDP.weaken1 NDP.hyp0)
    (.impE (NDP.weakenNil (allMonoNil (x := x) (NDP.impI (NDP.notI
      (NDP.notE (NDP.weaken1 NDP.hyp0) (.impE (NDP.weakenNil h) NDP.hyp0)))))) NDP.hyp0)))



/-! ## 7. Substitution Commutation -/

theorem subst_comm {x y u v : Nat} (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) :
    ∀ φ : FOFormulaP, (φ.subst x y).subst u v = (φ.subst u v).subst x y
  | .bot => rfl
  | .eq a b => by
    simp only [FOFormulaP.subst]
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
    simp only [FOFormulaP.subst]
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
  | .pred p xs hok => by
    simp only [FOFormulaP.subst]
    congr 1
    clear hok
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [FOFormulaP.listSubst_cons]
      have ha : (if (if a = x then y else a) = u then v else (if a = x then y else a)) =
          (if (if a = u then v else a) = x then y else (if a = u then v else a)) := by
        by_cases hax : a = x
        · rw [hax]; simp [hyu, hxu]
        · by_cases hau : a = u
          · have hux : u ≠ x := fun h => hax (hau.trans h)
            rw [hau]; simp [hux, Ne.symm hxv]
          · simp [hax, hau]
      rw [ha, ih]
  | .imp φ ψ => by
    simp only [FOFormulaP.subst]
    rw [subst_comm hxu hxv hyu φ, subst_comm hxu hxv hyu ψ]
  | .all w φ => by
    by_cases hwx : w = x
    · rw [hwx]; simp [FOFormulaP.subst, hxu]
    · by_cases hwu : w = u
      · rw [hwu]
        have hux : u ≠ x := fun h => hwx (hwu.trans h)
        simp [FOFormulaP.subst, hux]
      · simp only [FOFormulaP.subst, ite_eq_right hwx, ite_eq_right hwu]
        rw [subst_comm hxu hxv hyu φ]



theorem repShapeP_subst (a b x y z u v : Nat) (R : FOFormulaP)
    (hbu : b ≠ u) (hxu : x ≠ u) (hyu : y ≠ u) (hzu : z ≠ u) :
    (repShapeP a b x y z R).subst u v =
      repShapeP (if a = u then v else a) b x y z (R.subst u v) := by
  simp [repShapeP, FOFormulaP.subst, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
    hbu, hxu, hyu, hzu]

theorem repShapeP_hasBound (a b x y z v : Nat) (R : FOFormulaP) :
    (repShapeP a b x y z R).hasBound v =
      (natEq v x || natEq v y || natEq v z || natEq v b || R.hasBound v) := by
  simp only [repShapeP, FOFormulaP.hasBound, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
    FOFormulaP.ex, Bool.or_false]
  cases natEq v x <;> cases natEq v y <;> cases natEq v z <;> cases natEq v b <;>
    cases R.hasBound v <;> rfl

theorem repShapeP_usesVar_false (a b x y z v : Nat) (R : FOFormulaP)
    (ha : v ≠ a) (hb : v ≠ b) (hx : v ≠ x) (hy : v ≠ y) (hz : v ≠ z) (hR : R.usesVar v = false) :
    (repShapeP a b x y z R).usesVar v = false := by
  simp [repShapeP, FOFormulaP.usesVar, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
    FOFormulaP.ex,
    natEq, ha, hb, hx, hy, hz, hR]

def repShapeP_congr {Ax : FOFormulaP → Prop} (a b x y z : Nat) {R R' : FOFormulaP}
    (h : NDP Ax [] (.iff R R')) :
    NDP Ax [] (.iff (repShapeP a b x y z R) (repShapeP a b x y z R')) :=
  NDP.impCongr
    (NDP.allCongr_nil (exCongrNil (NDP.allCongr_nil (NDP.impCongr h (NDP.iffRefl _)))))
    (exCongrNil (NDP.allCongr_nil (iffCongrG (NDP.iffRefl _)
      (exCongrNil (andCongrG (NDP.iffRefl _) h)))))

/-- The raw axiom formula in the `ψ`-slot used by `rep_core`. -/
def repPsi (R : FOFormulaP) (x z : Nat) : FOFormulaP := (R.subst x 3).subst z 2

def rep_core (a b x y z : Nat) (R : FOFormulaP)
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hx : 4 ≤ x) (hy : 4 ≤ y) (hz : 4 ≤ z)
    (hab : a ≠ b) (hax : a ≠ x) (_hay : a ≠ y) (haz : a ≠ z) (_hbx : b ≠ x) (_hby : b ≠ y)
    (hbz : b ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hR0 : R.usesVar 0 = false) (hR1 : R.usesVar 1 = false) (hR2 : R.usesVar 2 = false)
    (hR3 : R.usesVar 3 = false) (hRb : R.usesVar b = false) (hRy : R.usesVar y = false)
    (hRbx : R.hasBound x = false) (hRbz : R.hasBound z = false) (hRba : R.hasBound a = false) :
    NDP ZFAxP [] (repShapeP a b x y z R) := by
  -- Facts about `R3 := R[x:=3]` and `ψ := R3[z:=2]`.
  have hR3_0 : (R.subst x 3).usesVar 0 = false := FOFormulaP.usesVar_subst_ne (by omega) R hR0
  have hR3_1 : (R.subst x 3).usesVar 1 = false := FOFormulaP.usesVar_subst_ne (by omega) R hR1
  have hR3_2 : (R.subst x 3).usesVar 2 = false := FOFormulaP.usesVar_subst_ne (by omega) R hR2
  have hR3_b : (R.subst x 3).usesVar b = false := FOFormulaP.usesVar_subst_ne (by omega) R hRb
  have hR3_y : (R.subst x 3).usesVar y = false := FOFormulaP.usesVar_subst_ne (by omega) R hRy
  have hR3_x : (R.subst x 3).usesVar x = false := FOFormulaP.usesVar_subst_self (by omega) R hRbx
  have hRhb3 : R.hasBound 3 = false := FOFormulaP.hasBound_eq_false_of_usesVar hR3
  have hRhb1 : R.hasBound 1 = false := FOFormulaP.hasBound_eq_false_of_usesVar hR1
  have hRhb2 : R.hasBound 2 = false := FOFormulaP.hasBound_eq_false_of_usesVar hR2
  have hRhb0 : R.hasBound 0 = false := FOFormulaP.hasBound_eq_false_of_usesVar hR0
  have hRhby : R.hasBound y = false := FOFormulaP.hasBound_eq_false_of_usesVar hRy
  have hRhbb : R.hasBound b = false := FOFormulaP.hasBound_eq_false_of_usesVar hRb
  have hR3hb : ∀ v, (R.subst x 3).hasBound v = R.hasBound v :=
    fun v => FOFormulaP.hasBound_subst v x 3 R
  have hψhb : ∀ v, (repPsi R x z).hasBound v = R.hasBound v := fun v => by
    unfold repPsi; rw [FOFormulaP.hasBound_subst, FOFormulaP.hasBound_subst]
  have hψ0 : (repPsi R x z).usesVar 0 = false :=
    FOFormulaP.usesVar_subst_ne (by omega) _ hR3_0
  have hψ1 : (repPsi R x z).usesVar 1 = false :=
    FOFormulaP.usesVar_subst_ne (by omega) _ hR3_1
  have hψb : (repPsi R x z).usesVar b = false :=
    FOFormulaP.usesVar_subst_ne (by omega) _ hR3_b
  have hψz : (repPsi R x z).usesVar z = false :=
    FOFormulaP.usesVar_subst_self (by omega) _ (by rw [hR3hb]; exact hRbz)
  have hψx : (repPsi R x z).usesVar x = false :=
    FOFormulaP.usesVar_subst_ne (by omega) _ hR3_x
  have hψf1 : (repPsi R x z).hasFree 1 = false := FOFormulaP.hasFree_eq_false_of_usesVar hψ1
  -- Raw axiom instance with `0 := a`.
  have hraw : NDP ZFAxP [] (foAxRepP (repPsi R x z)) := .ax (ZFAxP.rep _)
  have hb0 : (foAxRepP (repPsi R x z)).hasBound 0 = false := by
    simp [foAxRepP, foAxRepRhsP, FOFormulaP.hasBound, FOFormulaP.iff, FOFormulaP.and,
      FOFormulaP.not,
      FOFormulaP.ex, natEq, hψhb, hRhb0]
  have hba : (foAxRepP (repPsi R x z)).hasBound a = false := by
    have ha1 : a ≠ 1 := by omega
    have ha2 : a ≠ 2 := by omega
    have ha3 : a ≠ 3 := by omega
    simp [foAxRepP, foAxRepRhsP, FOFormulaP.hasBound, FOFormulaP.iff, FOFormulaP.and,
      FOFormulaP.not,
      FOFormulaP.ex, natEq, hψhb, hRba, ha1, ha2, ha3]
  have hrawA := ndInst (Γ := []) (x := 0) (y := a) hb0 hba hraw
  have hrawA_eq : (foAxRepP (repPsi R x z)).subst 0 a =
      .imp (.all 3 (.ex 1 (.all 2 (.imp (.all 1 (repPsi R x z)) (.eq 2 1)))))
        (.ex 1 (.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (.all 1 (repPsi R x z))))))) := by
    simp [foAxRepP, foAxRepRhsP, FOFormulaP.subst, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
      FOFormulaP.ex, FOFormulaP.subst_noop (y := a) _ hψ0]
  rw [hrawA_eq] at hrawA
  -- Hypothesis `H` and its instance at `x := 3`.
  have hH1 : NDP ZFAxP [FOFormulaP.all x (.ex y (.all z (.imp R (.eq z y))))]
      (.ex y (.all z (.imp (R.subst x 3) (.eq z y)))) := by
    have hbx1 : (FOFormulaP.ex y (.all z (.imp R (.eq z y)))).hasBound x = false := by
      simp [FOFormulaP.hasBound, FOFormulaP.ex, FOFormulaP.not, natEq, hxy, hxz, hRbx]
    have hbx2 : (FOFormulaP.ex y (.all z (.imp R (.eq z y)))).hasBound 3 = false := by
      have hy3 : (3 : Nat) ≠ y := by omega
      have hz3 : (3 : Nat) ≠ z := by omega
      simp [FOFormulaP.hasBound, FOFormulaP.ex, FOFormulaP.not, natEq, hy3, hz3, hRhb3]
    have h :=
      NDP.allE (Ax := ZFAxP) (Γ := [FOFormulaP.all x (.ex y (.all z (.imp R (.eq z y))))])
      hbx1 hbx2 NDP.hyp0
    have heq : (FOFormulaP.ex y (.all z (.imp R (.eq z y)))).subst x 3 =
        .ex y (.all z (.imp (R.subst x 3) (.eq z y))) := by
      simp [FOFormulaP.subst, FOFormulaP.ex, FOFormulaP.not, Ne.symm hxy, Ne.symm hxz]
    rwa [heq] at h
  have hiff1 : NDP ZFAxP [] (.iff (.ex y (.all z (.imp (R.subst x 3) (.eq z y))))
      (.ex 1 (.all 2 (.imp (.all 1 (repPsi R x z)) (.eq 2 1))))) := by
    have hba1 : (FOFormulaP.all z (.imp (R.subst x 3) (.eq z y))).hasBound y = false := by
      simp [FOFormulaP.hasBound, natEq, hyz, hR3hb, hRhby]
    have hya1 : (FOFormulaP.all z (.imp (R.subst x 3) (.eq z y))).usesVar 1 = false := by
      have h1z : (1 : Nat) ≠ z := by omega
      have h1y : (1 : Nat) ≠ y := by omega
      simp [FOFormulaP.usesVar, natEq, h1z, h1y, hR3_1]
    have ha1 := exAlphaNil (Ax := ZFAxP) hba1 hya1
    have hs1 : (FOFormulaP.all z (.imp (R.subst x 3) (.eq z y))).subst y 1 =
        .all z (.imp (R.subst x 3) (.eq z 1)) := by
      simp [FOFormulaP.subst, Ne.symm hyz, FOFormulaP.subst_noop (y := 1) _ hR3_y]
    rw [hs1] at ha1
    have hbb1 : (FOFormulaP.imp (R.subst x 3) (.eq z 1)).hasBound z = false := by
      simp [FOFormulaP.hasBound, hR3hb, hRbz]
    have hyb1 : (FOFormulaP.imp (R.subst x 3) (.eq z 1)).usesVar 2 = false := by
      have h2z : (2 : Nat) ≠ z := by omega
      simp [FOFormulaP.usesVar, natEq, h2z, hR3_2]
    have hb1 := NDP.alphaRename_nil (Ax := ZFAxP) hbb1 hyb1
    have hs2 : (FOFormulaP.imp (R.subst x 3) (.eq z 1)).subst z 2 =
        .imp (repPsi R x z) (.eq 2 1) := by
      have hz1 : z ≠ 1 := by omega
      simp [FOFormulaP.subst, repPsi, Ne.symm hz1]
    rw [hs2] at hb1
    have hc :
      NDP ZFAxP [] (.iff (.imp (repPsi R x z) (.eq 2 1)) (.imp (.all 1 (repPsi R x z))
      (.eq 2 1))) :=
      NDP.impCongr (NDP.iffSymm (allVacIff hψf1)) (NDP.iffRefl _)
    exact NDP.iffTrans ha1 (exCongrNil (NDP.iffTrans hb1 (NDP.allCongr_nil hc)))
  have hHf3 : (FOFormulaP.all x (.ex y (.all z (.imp R (.eq z y))))).hasFree 3 = false := by
    apply FOFormulaP.hasFree_eq_false_of_usesVar
    have h3x : (3 : Nat) ≠ x := by omega
    have h3y : (3 : Nat) ≠ y := by omega
    have h3z : (3 : Nat) ≠ z := by omega
    simp [FOFormulaP.usesVar, FOFormulaP.ex, FOFormulaP.not, natEq, h3x, h3y, h3z, hR3]
  have hRH : NDP ZFAxP [FOFormulaP.all x (.ex y (.all z (.imp R (.eq z y))))]
      (.all 3 (.ex 1 (.all 2 (.imp (.all 1 (repPsi R x z)) (.eq 2 1))))) :=
    NDP.allI_free (fun χ hχ => by
      cases hχ with
      | head => exact hHf3
      | tail _ ht => cases ht) (ndIffMP (NDP.weakenNil hiff1) hH1)
  have hRC :=
    NDP.impE (NDP.weakenNil (Γ := [FOFormulaP.all x (.ex y (.all z (.imp R (.eq z y))))]) hrawA) hRH
  -- Convert the raw conclusion to the target conclusion.
  have hiff2 : NDP ZFAxP [] (.iff
      (.ex 1 (.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (.all 1 (repPsi R x z)))))))
      (.ex b (.all z (.iff (.mem z b) (.ex x (.and (.mem x a) R)))))) := by
    have hd : NDP ZFAxP [] (.iff
        (.ex 1 (.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (.all 1 (repPsi R x z)))))))
        (.ex 1 (.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (repPsi R x z))))))) :=
      exCongrNil (NDP.allCongr_nil (iffCongrG (NDP.iffRefl _)
        (exCongrNil (andCongrG (NDP.iffRefl _) (allVacIff hψf1)))))
    have hbe :
      (FOFormulaP.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (repPsi R x z))))).hasBound 1
        = false := by
      simp [FOFormulaP.hasBound, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
        natEq,
        hψhb, hRhb1]
    have hye :
      (FOFormulaP.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (repPsi R x z))))).usesVar b
        = false := by
      have hb1 : b ≠ 1 := by omega
      have hb2 : b ≠ 2 := by omega
      have hb3 : b ≠ 3 := by omega
      simp [FOFormulaP.usesVar, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
        natEq,
        hb1, hb2, hb3, Ne.symm hab, hψb]
    have he := exAlphaNil (Ax := ZFAxP) hbe hye
    have hse :
      (FOFormulaP.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (repPsi R x z))))).subst 1 b
        = .all 2 (.iff (.mem 2 b) (.ex 3 (.and (.mem 3 a) (repPsi R x z)))) := by
      have ha1 : a ≠ 1 := by omega
      simp [FOFormulaP.subst, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex, ha1,
        FOFormulaP.subst_noop (y := b) _ hψ1]
    rw [hse] at he
    have hbf : (FOFormulaP.iff (.mem 2 b) (.ex 3 (.and (.mem 3 a) (repPsi R x z)))).hasBound 2
        = false := by
      simp [FOFormulaP.hasBound, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
        natEq,
        hψhb, hRhb2]
    have hyf : (FOFormulaP.iff (.mem 2 b) (.ex 3 (.and (.mem 3 a) (repPsi R x z)))).usesVar z
        = false := by
      have hz2 : z ≠ 2 := by omega
      have hz3 : z ≠ 3 := by omega
      simp [FOFormulaP.usesVar, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
        natEq,
        hz2, hz3, Ne.symm hbz, Ne.symm haz, hψz]
    have hf := NDP.alphaRename_nil (Ax := ZFAxP) hbf hyf
    have hsf : (FOFormulaP.iff (.mem 2 b) (.ex 3 (.and (.mem 3 a) (repPsi R x z)))).subst 2 z
        = .iff (.mem z b) (.ex 3 (.and (.mem 3 a) (R.subst x 3))) := by
      have hb2 : b ≠ 2 := by omega
      have ha2 : a ≠ 2 := by omega
      have hc : (repPsi R x z).subst 2 z = R.subst x 3 := by
        unfold repPsi; exact FOFormulaP.subst_subst_cancel _ hR3_2
      simp [FOFormulaP.subst, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex, hb2,
        ha2, hc]
    rw [hsf] at hf
    have hbg : (FOFormulaP.and (.mem 3 a) (R.subst x 3)).hasBound 3 = false := by
      simp [FOFormulaP.hasBound, FOFormulaP.and, FOFormulaP.not, hR3hb, hRhb3]
    have hyg : (FOFormulaP.and (.mem 3 a) (R.subst x 3)).usesVar x = false := by
      have hx3 : x ≠ 3 := by omega
      simp [FOFormulaP.usesVar, FOFormulaP.and, FOFormulaP.not, natEq, hx3, Ne.symm hax, hR3_x]
    have hg := exAlphaNil (Ax := ZFAxP) hbg hyg
    have hsg : (FOFormulaP.and (.mem 3 a) (R.subst x 3)).subst 3 x = .and (.mem x a) R := by
      have ha3 : a ≠ 3 := by omega
      simp [FOFormulaP.subst, FOFormulaP.and, FOFormulaP.not, ha3,
        FOFormulaP.subst_subst_cancel R hR3]
    rw [hsg] at hg
    exact NDP.iffTrans hd (NDP.iffTrans he
      (exCongrNil (NDP.iffTrans hf (NDP.allCongr_nil (iffCongrG (NDP.iffRefl _) hg)))))
  exact NDP.impI (ndIffMP (NDP.weakenNil hiff2) hRC)

/-- General-position Replacement (`RepStmtP`). -/
def repStmt : RepStmtP := by
  intro Γ a b x y z R hab hax hay haz hbx hby hbz hxy hxz hyz hRb hRy hRbx hRbz
  let M := a + b + x + y + z + R.freshVar
  have hM : M = a + b + x + y + z + R.freshVar := rfl
  have hRu : ∀ v, M < v → R.usesVar v = false := fun v hv =>
    FOFormulaP.usesVar_of_ge_freshVar R (by omega)
  have hRf : ∀ v, M < v → R.hasFree v = false := fun v hv =>
    FOFormulaP.hasFree_eq_false_of_usesVar (hRu v hv)
  -- W1: freshen the binders of `R` above `M + 20`.
  have hR1iff : NDP ZFAxP [] (.iff R (FOFormulaP.freshAlpha (M + 20) R)) :=
    NDP.freshAlpha_iff (M + 20) R
  have hR1hb : ∀ v, v < M + 20 → (FOFormulaP.freshAlpha (M + 20) R).hasBound v = false :=
    fun v hv => FOFormulaP.freshAlpha_hasBound_false (M + 20) v R hv
  have hR1u : ∀ v, v < M + 20 → R.hasFree v = false →
      (FOFormulaP.freshAlpha (M + 20) R).usesVar v = false :=
    fun v hv hf => FOFormulaP.freshAlpha_usesVar_false (M + 20) v R hv hf
  generalize FOFormulaP.freshAlpha (M + 20) R = R1 at hR1iff hR1hb hR1u
  have hR1_b : R1.usesVar b = false :=
    hR1u b (by omega) (FOFormulaP.hasFree_eq_false_of_usesVar hRb)
  have hR1_y : R1.usesVar y = false :=
    hR1u y (by omega) (FOFormulaP.hasFree_eq_false_of_usesVar hRy)
  have hR1_big : ∀ v, M < v → v < M + 20 → R1.usesVar v = false :=
    fun v h1 h2 => hR1u v h2 (hRf v h1)
  have hW1 := repShapeP_congr (Ax := ZFAxP) a b x y z hR1iff
  -- W2: rename the binders `x, y, z, b` to `M+5, M+6, M+7, M+8`.
  have hA_x := NDP.alphaRename_nil (Ax := ZFAxP) (x := x) (y := M + 5)
    (φ := .ex y (.all z (.imp R1 (.eq z y))))
    (by simp [FOFormulaP.hasBound, FOFormulaP.ex, FOFormulaP.not, natEq, hxy, hxz,
          hR1hb x (by omega)])
    (by
      have h1 : M + 5 ≠ y := by omega
      have h2 : M + 5 ≠ z := by omega
      simp [FOFormulaP.usesVar, FOFormulaP.ex, FOFormulaP.not, natEq, h1, h2,
        hR1_big (M + 5) (by omega) (by omega)])
  have hsA1 : (FOFormulaP.ex y (.all z (.imp R1 (.eq z y)))).subst x (M + 5) =
      .ex y (.all z (.imp (R1.subst x (M + 5)) (.eq z y))) := by
    simp [FOFormulaP.subst, FOFormulaP.ex, FOFormulaP.not, Ne.symm hxy, Ne.symm hxz]
  rw [hsA1] at hA_x
  have hR1x_y : (R1.subst x (M + 5)).usesVar y = false :=
    FOFormulaP.usesVar_subst_ne (by omega) R1 hR1_y
  have hA_y := exAlphaNil (Ax := ZFAxP) (x := y) (y := M + 6)
    (φ := .all z (.imp (R1.subst x (M + 5)) (.eq z y)))
    (by simp [FOFormulaP.hasBound, natEq, hyz, FOFormulaP.hasBound_subst, hR1hb y (by omega)])
    (by
      have h1 : M + 6 ≠ y := by omega
      have h2 : M + 6 ≠ z := by omega
      simp [FOFormulaP.usesVar, natEq, h1, h2,
        FOFormulaP.usesVar_subst_ne (show M + 6 ≠ M + 5 by omega) R1 (hR1_big (M +
          6) (by omega) (by omega))])
  have hsA2 : (FOFormulaP.all z (.imp (R1.subst x (M + 5)) (.eq z y))).subst y (M + 6) =
      .all z (.imp (R1.subst x (M + 5)) (.eq z (M + 6))) := by
    simp [FOFormulaP.subst, Ne.symm hyz, FOFormulaP.subst_noop (y := M + 6) _ hR1x_y]
  rw [hsA2] at hA_y
  have hA_z := NDP.alphaRename_nil (Ax := ZFAxP) (x := z) (y := M + 7)
    (φ := .imp (R1.subst x (M + 5)) (.eq z (M + 6)))
    (by simp [FOFormulaP.hasBound, FOFormulaP.hasBound_subst, hR1hb z (by omega)])
    (by
      have h1 : M + 7 ≠ z := by omega
      have h2 : M + 7 ≠ M + 6 := by omega
      simp [FOFormulaP.usesVar, natEq, h1,
        FOFormulaP.usesVar_subst_ne (show M + 7 ≠ M + 5 by omega) R1 (hR1_big (M +
          7) (by omega) (by omega))])
  have hsA3 : (FOFormulaP.imp (R1.subst x (M + 5)) (.eq z (M + 6))).subst z (M + 7) =
      .imp ((R1.subst x (M + 5)).subst z (M + 7)) (.eq (M + 7) (M + 6)) := by
    have h1 : M + 6 ≠ z := by omega
    simp [FOFormulaP.subst, h1]
  rw [hsA3] at hA_z
  have hA := NDP.iffTrans hA_x (NDP.allCongr_nil (NDP.iffTrans hA_y (exCongrNil hA_z)))
  have hC_b := exAlphaNil (Ax := ZFAxP) (x := b) (y := M + 8)
    (φ := .all z (.iff (.mem z b) (.ex x (.and (.mem x a) R1))))
    (by
      simp [FOFormulaP.hasBound, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
        natEq,
          hbz, hbx, hR1hb b (by omega)])
    (by
      have h1 : M + 8 ≠ z := by omega
      have h2 : M + 8 ≠ b := by omega
      have h3 : M + 8 ≠ x := by omega
      have h4 : M + 8 ≠ a := by omega
      simp [FOFormulaP.usesVar, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
        natEq,
        h1, h2, h3, h4, hR1_big (M + 8) (by omega) (by omega)])
  have hsC1 : (FOFormulaP.all z (.iff (.mem z b) (.ex x (.and (.mem x a) R1)))).subst b (M + 8) =
      .all z (.iff (.mem z (M + 8)) (.ex x (.and (.mem x a) R1))) := by
    simp [FOFormulaP.subst, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
      Ne.symm hbz, Ne.symm hbx, hab, FOFormulaP.subst_noop (y := M + 8) _ hR1_b]
  rw [hsC1] at hC_b
  have hC_z := NDP.alphaRename_nil (Ax := ZFAxP) (x := z) (y := M + 7)
    (φ := .iff (.mem z (M + 8)) (.ex x (.and (.mem x a) R1)))
    (by
      simp [FOFormulaP.hasBound, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
        natEq,
          Ne.symm hxz, hR1hb z (by omega)])
    (by
      have h1 : M + 7 ≠ z := by omega
      have h2 : M + 7 ≠ M + 8 := by omega
      have h3 : M + 7 ≠ x := by omega
      have h4 : M + 7 ≠ a := by omega
      simp [FOFormulaP.usesVar, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
        natEq,
        h1, h3, h4, hR1_big (M + 7) (by omega) (by omega)])
  have hsC2 : (FOFormulaP.iff (.mem z (M + 8)) (.ex x (.and (.mem x a) R1))).subst z (M + 7) =
      .iff (.mem (M + 7) (M + 8)) (.ex x (.and (.mem x a) (R1.subst z (M + 7)))) := by
    have h1 : M + 8 ≠ z := by omega
    simp [FOFormulaP.subst, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex, h1,
      hxz, haz]
  rw [hsC2] at hC_z
  have hC_x := exAlphaNil (Ax := ZFAxP) (x := x) (y := M + 5)
    (φ := .and (.mem x a) (R1.subst z (M + 7)))
    (by simp [FOFormulaP.hasBound, FOFormulaP.and, FOFormulaP.not, FOFormulaP.hasBound_subst,
          hR1hb x (by omega)])
    (by
      have h1 : M + 5 ≠ x := by omega
      have h2 : M + 5 ≠ a := by omega
      simp [FOFormulaP.usesVar, FOFormulaP.and, FOFormulaP.not, natEq, h1, h2,
        FOFormulaP.usesVar_subst_ne (show M + 5 ≠ M + 7 by omega) R1 (hR1_big (M +
          5) (by omega) (by omega))])
  have hsC3 : (FOFormulaP.and (.mem x a) (R1.subst z (M + 7))).subst x (M + 5) =
      .and (.mem (M + 5) a) ((R1.subst x (M + 5)).subst z (M + 7)) := by
    have hcomm : (R1.subst z (M + 7)).subst x (M + 5) = (R1.subst x (M + 5)).subst z (M + 7) :=
      subst_comm (Ne.symm hxz) (show z ≠ M + 5 by omega) (show M + 7 ≠ x by omega) R1
    simp [FOFormulaP.subst, FOFormulaP.and, FOFormulaP.not, hax, hcomm]
  rw [hsC3] at hC_x
  have hC := NDP.iffTrans hC_b
    (exCongrNil (NDP.iffTrans hC_z (NDP.allCongr_nil (iffCongrG (NDP.iffRefl _) hC_x))))
  have hW2 : NDP ZFAxP [] (.iff (repShapeP a b x y z R1)
      (repShapeP a (M + 8) (M + 5) (M + 6) (M + 7) ((R1.subst x (M + 5)).subst z (M + 7)))) :=
    NDP.impCongr hA hC
  -- W3: move `a` and the reserved variables `0..3` away, apply `rep_core`, move back.
  have hR2hb : ∀ v, v < M + 20 → ((R1.subst x (M + 5)).subst z (M + 7)).hasBound v = false := by
    intro v hv; rw [FOFormulaP.hasBound_subst, FOFormulaP.hasBound_subst]; exact hR1hb v hv
  have hR2u : ∀ v, M < v → v < M + 20 → v ≠ M + 5 → v ≠ M + 7 →
      ((R1.subst x (M + 5)).subst z (M + 7)).usesVar v = false := fun v h1 h2 h3 h4 =>
    FOFormulaP.usesVar_subst_ne h4 _ (FOFormulaP.usesVar_subst_ne h3 _ (hR1_big v h1 h2))
  generalize (R1.subst x (M + 5)).subst z (M + 7) = R2 at hW2 hR2hb hR2u
  have hS0u : ∀ v, M < v → v < M + 20 → v ≠ M + 5 → v ≠ M + 6 → v ≠ M + 7 → v ≠ M + 8 →
      (repShapeP a (M + 8) (M + 5) (M + 6) (M + 7) R2).usesVar v = false :=
        fun v h1 h2 h3 h4 h5 h6 =>
    repShapeP_usesVar_false _ _ _ _ _ _ _ (by omega) h6 h3 h4 h5 (hR2u v h1 h2 h3 h5)
  have hS0hb : ∀ v, v < M + 20 → v ≠ M + 5 → v ≠ M + 6 → v ≠ M + 7 → v ≠ M + 8 →
      ∀ (S : FOFormulaP),
        S.hasBound v = (repShapeP a (M + 8) (M + 5) (M + 6) (M + 7) R2).hasBound v →
      S.hasBound v = false := by
    intro v hv h3 h4 h5 h6 S hS
    rw [hS, repShapeP_hasBound]
    simp [natEq, h3, h4, h5, h6, hR2hb v hv]
  -- the moved formula
  let A := M + 14
  let G := M + 10
  have hcore : NDP ZFAxP [] (repShapeP A (M + 8) (M + 5) (M + 6) (M + 7)
      (((((R2.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).subst 3 (G + 3))) := by
    have hRa_hb : ∀ v, v < M + 20 →
        (((((R2.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).subst 3 (G + 3)).hasBound v
          = false := by
      intro v hv
      simp only [FOFormulaP.hasBound_subst]; exact hR2hb v hv
    apply rep_core A (M + 8) (M + 5) (M + 6) (M + 7) _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    · -- usesVar 0
      refine FOFormulaP.usesVar_subst_ne (by omega) _ (FOFormulaP.usesVar_subst_ne (by omega) _
        (FOFormulaP.usesVar_subst_ne (by omega) _ (FOFormulaP.usesVar_subst_self (by omega) _ ?_)))
      rw [FOFormulaP.hasBound_subst]; exact hR2hb 0 (by omega)
    · refine FOFormulaP.usesVar_subst_ne (by omega) _ (FOFormulaP.usesVar_subst_ne (by omega) _
        (FOFormulaP.usesVar_subst_self (by omega) _ ?_))
      simp only [FOFormulaP.hasBound_subst]; exact hR2hb 1 (by omega)
    · refine FOFormulaP.usesVar_subst_ne (by omega) _ (FOFormulaP.usesVar_subst_self
        (by omega) _ ?_)
      simp only [FOFormulaP.hasBound_subst]; exact hR2hb 2 (by omega)
    · refine FOFormulaP.usesVar_subst_self (by omega) _ ?_
      simp only [FOFormulaP.hasBound_subst]; exact hR2hb 3 (by omega)
    · -- usesVar (M + 8)
      refine FOFormulaP.usesVar_subst_ne (by omega) _ (FOFormulaP.usesVar_subst_ne (by omega) _
        (FOFormulaP.usesVar_subst_ne (by omega) _ (FOFormulaP.usesVar_subst_ne (by omega) _
          (FOFormulaP.usesVar_subst_ne (by omega) _ (hR2u (M +
            8) (by omega) (by omega) (by omega) (by omega))))))
    · refine FOFormulaP.usesVar_subst_ne (by omega) _ (FOFormulaP.usesVar_subst_ne (by omega) _
        (FOFormulaP.usesVar_subst_ne (by omega) _ (FOFormulaP.usesVar_subst_ne (by omega) _
          (FOFormulaP.usesVar_subst_ne (by omega) _ (hR2u (M +
            6) (by omega) (by omega) (by omega) (by omega))))))
    · exact hRa_hb (M + 5) (by omega)
    · exact hRa_hb (M + 7) (by omega)
    · exact hRa_hb A (by omega)
  -- rewrite `hcore` as successive substitutions of `S0`
  have e_a : (repShapeP a (M + 8) (M + 5) (M + 6) (M + 7) R2).subst a A =
      repShapeP A (M + 8) (M + 5) (M + 6) (M + 7) (R2.subst a A) := by
    rw [repShapeP_subst _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      ite_eq_left rfl]
  have e_0 : (repShapeP A (M + 8) (M + 5) (M + 6) (M + 7) (R2.subst a A)).subst 0 G =
      repShapeP A (M + 8) (M + 5) (M + 6) (M + 7) ((R2.subst a A).subst 0 G) := by
    rw [repShapeP_subst _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      ite_eq_right (show A ≠ 0 by omega)]
  have e_1 : (repShapeP A (M + 8) (M + 5) (M + 6) (M + 7) ((R2.subst a A).subst 0 G)).subst 1 (G +
    1) =
      repShapeP A (M + 8) (M + 5) (M + 6) (M + 7) (((R2.subst a A).subst 0 G).subst 1 (G + 1)) := by
    rw [repShapeP_subst _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      ite_eq_right (show A ≠ 1 by omega)]
  have e_2 : (repShapeP A (M + 8) (M + 5) (M + 6) (M + 7)
      (((R2.subst a A).subst 0 G).subst 1 (G + 1))).subst 2 (G + 2) =
      repShapeP A (M + 8) (M + 5) (M + 6) (M + 7)
        ((((R2.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)) := by
    rw [repShapeP_subst _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      ite_eq_right (show A ≠ 2 by omega)]
  have e_3 : (repShapeP A (M + 8) (M + 5) (M + 6) (M + 7)
      ((((R2.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2))).subst 3 (G + 3) =
      repShapeP A (M + 8) (M + 5) (M + 6) (M + 7)
        (((((R2.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).subst 3 (G + 3)) := by
    rw [repShapeP_subst _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      ite_eq_right (show A ≠ 3 by omega)]
  rw [← e_3, ← e_2, ← e_1, ← e_0, ← e_a] at hcore
  generalize hS0 : repShapeP a (M + 8) (M + 5) (M + 6) (M + 7) R2 = S0 at hcore hS0u hS0hb
  -- usesVar facts on the intermediate formulas
  have hS0A : S0.usesVar A = false := by
    exact hS0u A (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hu : ∀ k, k < 4 → S0.usesVar (G + k) = false := fun k hk => by
    exact hS0u (G + k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hSa_u : ∀ k, k < 4 → (S0.subst a A).usesVar (G + k) = false := fun k hk =>
    FOFormulaP.usesVar_subst_ne (by omega) _ (hu k hk)
  have hS1_u : ∀ k, 1 ≤ k → k < 4 → ((S0.subst a A).subst 0 G).usesVar (G + k) = false :=
    fun k h1 h2 =>
    FOFormulaP.usesVar_subst_ne (by omega) _ (hSa_u k h2)
  have hS2_u : ∀ k, 2 ≤ k → k < 4 →
      (((S0.subst a A).subst 0 G).subst 1 (G + 1)).usesVar (G + k) = false := fun k h1 h2 =>
    FOFormulaP.usesVar_subst_ne (by omega) _ (hS1_u k (by omega) h2)
  have hS3_u : ((((S0.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).usesVar (G + 3) =
    false :=
    FOFormulaP.usesVar_subst_ne (by omega) _ (hS2_u 3 (by omega) (by omega))
  have hbS : ∀ v, v < M + 20 → v ≠ M + 5 → v ≠ M + 6 → v ≠ M + 7 → v ≠ M + 8 →
      (((((S0.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).subst 3 (G + 3)).hasBound v =
        false ∧
      ((((S0.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).hasBound v = false ∧
      (((S0.subst a A).subst 0 G).subst 1 (G + 1)).hasBound v = false ∧
      ((S0.subst a A).subst 0 G).hasBound v = false ∧
      (S0.subst a A).hasBound v = false := by
    intro v hv h3 h4 h5 h6
    have h0 := hS0hb v hv h3 h4 h5 h6 S0 rfl
    simp only [FOFormulaP.hasBound_subst]
    exact ⟨h0, h0, h0, h0, h0⟩
  -- back-substitution
  have b3 :=
    ndInst (Γ := []) (x := G + 3) (y := 3) (hbS (G +
    3) (by omega) (by omega) (by omega) (by omega) (by omega)).1
    (hbS 3 (by omega) (by omega) (by omega) (by omega) (by omega)).1 hcore
  rw [FOFormulaP.subst_subst_cancel _ hS3_u] at b3
  have b2 :=
    ndInst (Γ := []) (x := G + 2) (y := 2) (hbS (G +
    2) (by omega) (by omega) (by omega) (by omega) (by omega)).2.1
    (hbS 2 (by omega) (by omega) (by omega) (by omega) (by omega)).2.1 b3
  rw [FOFormulaP.subst_subst_cancel _ (hS2_u 2 (by omega) (by omega))] at b2
  have b1 :=
    ndInst (Γ := []) (x := G + 1) (y := 1) (hbS (G +
    1) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.1
    (hbS 1 (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.1 b2
  rw [FOFormulaP.subst_subst_cancel _ (hS1_u 1 (by omega) (by omega))] at b1
  have hbG0 : ((S0.subst a A).subst 0 G).hasBound G = false :=
    (hbS G (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.1
  have hb00 : ((S0.subst a A).subst 0 G).hasBound 0 = false :=
    (hbS 0 (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.1
  have b0 := ndInst (Γ := []) (x := G) (y := 0) hbG0 hb00 b1
  have hSa_u0 : (FOFormulaP.subst a A S0).usesVar G = false := by
    have h := hSa_u 0 (by omega)
    simp only [Nat.add_zero] at h
    exact h
  rw [FOFormulaP.subst_subst_cancel _ hSa_u0] at b0
  have ba :=
    ndInst (Γ := []) (x := A) (y := a) (hbS A (by omega) (by omega) (by omega) (by omega)
    (by omega)).2.2.2.2
    (hbS a (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2 b0
  rw [FOFormulaP.subst_subst_cancel _ hS0A] at ba
  rw [← hS0] at ba
  exact NDP.weakenNil (ndIffMPR hW1 (ndIffMPR hW2 ba))

def exMonoG {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {x : Nat} {A B : FOFormulaP}
    (hΓ : ∀ ψ ∈ Γ, ψ.hasFree x = false)
    (himp : NDP Ax Γ (.all x (.imp A B))) (hex : NDP Ax Γ (.ex x A)) : NDP Ax Γ (.ex x B) := by
  refine NDP.notI (NDP.notE (NDP.weaken1 hex) (NDP.allI_free (fun ψ hψ => ?_) (NDP.notI ?_)))
  · cases hψ with
    | head => simp [FOFormulaP.hasFree, natEq_self]
    | tail _ ht => exact hΓ ψ ht
  · exact NDP.notE (NDP.allE_same_any NDP.hyp1)
      (.impE (NDP.allE_same_any (NDP.weaken1 (NDP.weaken1 himp))) NDP.hyp0)

/-! ## 8. Separation -/

def sepStmt : SepStmtP := by
  intro Γ a b z φ hab haz hbz hφb hφz
  let x := a + b + z + φ.freshVar + 1
  have hxdef : x = a + b + z + φ.freshVar + 1 := rfl
  have hφx : φ.usesVar x = false := FOFormulaP.usesVar_of_ge_freshVar φ (by omega)
  have hφy : φ.usesVar (x + 1) = false := FOFormulaP.usesVar_of_ge_freshVar φ (by omega)
  have hxa : x ≠ a := by omega
  have hxb : x ≠ b := by omega
  have hxz : x ≠ z := by omega
  have hya : x + 1 ≠ a := by omega
  have hyb : x + 1 ≠ b := by omega
  have hyz : x + 1 ≠ z := by omega
  have hφxhb : (φ.subst z x).hasBound x = false := by
    rw [FOFormulaP.hasBound_subst]; exact FOFormulaP.hasBound_eq_false_of_usesVar hφx
  have hφxhbz : (φ.subst z x).hasBound z = false := by
    rw [FOFormulaP.hasBound_subst]; exact hφz
  have hφx_b : (φ.subst z x).usesVar b = false := FOFormulaP.usesVar_subst_ne (Ne.symm hxb) φ hφb
  have hφx_y : (φ.subst z x).usesVar (x + 1) = false := FOFormulaP.usesVar_subst_ne (by omega) φ hφy
  have hrep := repStmt [] a b x (x + 1) z (.and (.eq x z) (φ.subst z x))
    hab (Ne.symm hxa) (Ne.symm hya) haz (Ne.symm hxb) (Ne.symm hyb) hbz
    (by omega) hxz (by omega)
    (by simp [FOFormulaP.usesVar, FOFormulaP.and, FOFormulaP.not, natEq, Ne.symm hxb, hbz, hφx_b])
    (by simp [FOFormulaP.usesVar, FOFormulaP.and, FOFormulaP.not, natEq, hyz, hφx_y])
    (by simp [FOFormulaP.hasBound, FOFormulaP.and, FOFormulaP.not, hφxhb])
    (by simp [FOFormulaP.hasBound, FOFormulaP.and, FOFormulaP.not, hφxhbz])
  -- antecedent `∀ x ∃ y ∀ z (R → z = y)` with witness `y := x`
  have hant :
    NDP ZFAxP [] (.all x (.ex (x + 1) (.all z (.imp (.and (.eq x z) (φ.subst z x)) (.eq z (x +
    1)))))) := by
    refine NDP.allI rfl ?_
    have hb1 :
      (FOFormulaP.all z (.imp (.and (.eq x z) (φ.subst z x)) (.eq z (x + 1)))).hasBound (x + 1) =
      false := by
      simp [FOFormulaP.hasBound, FOFormulaP.and, FOFormulaP.not, natEq, hyz,
        FOFormulaP.hasBound_subst, FOFormulaP.hasBound_eq_false_of_usesVar hφy]
    have hb2 : (FOFormulaP.all z (.imp (.and (.eq x z) (φ.subst z x)) (.eq z (x + 1)))).hasBound x =
      false := by
      simp [FOFormulaP.hasBound, FOFormulaP.and, FOFormulaP.not, natEq, hxz, hφxhb]
    refine NDP.exI hb1 hb2 ?_
    have hs : (FOFormulaP.all z (.imp (.and (.eq x z) (φ.subst z x)) (.eq z (x + 1)))).subst (x +
      1) x =
        .all z (.imp (.and (.eq x z) (φ.subst z x)) (.eq z x)) := by
      simp [FOFormulaP.subst, FOFormulaP.and, FOFormulaP.not, Ne.symm hyz, show x ≠ x + 1 by omega,
        FOFormulaP.subst_noop (y := x) _ hφx_y]
    rw [hs]
    exact NDP.allI rfl (.impI (NDP.eqSymm (NDP.andEL NDP.hyp0)))
  have hcon := NDP.impE hrep hant
  -- `∃ x (x ∈ a ∧ (x = z ∧ φ[z:=x])) ↔ (z ∈ a ∧ φ)`
  have hkey : NDP ZFAxP [] (.iff (.ex x (.and (.mem x a) (.and (.eq x z) (φ.subst z x))))
      (.and (.mem z a) φ)) := by
    refine NDP.iffI (.impI ?_) (.impI ?_)
    · refine NDP.exE_free (fun ψ hψ => ?_) ?_ NDP.hyp0 ?_
      · cases hψ with
        | head => simp [FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
        | tail _ ht => cases ht
      · simp [FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.not, natEq, hxz, hxa,
          FOFormulaP.hasFree_eq_false_of_usesVar hφx]
      · have heq : NDP ZFAxP [FOFormulaP.and (.mem x a) (.and (.eq x z) (φ.subst z x)),
            .ex x (.and (.mem x a) (.and (.eq x z) (φ.subst z x)))] (.eq x z) :=
          NDP.andEL (NDP.andER NDP.hyp0)
        have hmem : NDP ZFAxP [FOFormulaP.and (.mem x a) (.and (.eq x z) (φ.subst z x)),
            .ex x (.and (.mem x a) (.and (.eq x z) (φ.subst z x)))] (.mem x a) := NDP.andEL NDP.hyp0
        have hφ' : NDP ZFAxP [FOFormulaP.and (.mem x a) (.and (.eq x z) (φ.subst z x)),
            .ex x (.and (.mem x a) (.and (.eq x z) (φ.subst z x)))] (φ.subst z x) :=
          NDP.andER (NDP.andER NDP.hyp0)
        have hφ'' := NDP.eqSubst (x := x) (y := z) hφxhb hφxhbz heq hφ'
        rw [FOFormulaP.subst_subst_cancel φ hφx] at hφ''
        exact NDP.andI (NDP.eqMemLE heq hmem) hφ''
    · have hb1 : (FOFormulaP.and (.mem x a) (.and (.eq x z) (φ.subst z x))).hasBound x = false := by
        simp [FOFormulaP.hasBound, FOFormulaP.and, FOFormulaP.not, hφxhb]
      have hb2 : (FOFormulaP.and (.mem x a) (.and (.eq x z) (φ.subst z x))).hasBound z = false := by
        simp [FOFormulaP.hasBound, FOFormulaP.and, FOFormulaP.not, hφxhbz]
      refine NDP.exI hb1 hb2 ?_
      have hs : (FOFormulaP.and (.mem x a) (.and (.eq x z) (φ.subst z x))).subst x z =
          .and (.mem z a) (.and (.eq z z) φ) := by
        simp [FOFormulaP.subst, FOFormulaP.and, FOFormulaP.not, Ne.symm hxa,
          FOFormulaP.subst_subst_cancel φ hφx]
      rw [hs]
      exact NDP.andI (NDP.andEL NDP.hyp0) (NDP.andI (.eqRefl z) (NDP.andER NDP.hyp0))
  have hfin := ndIffMP (exCongrNil (NDP.allCongr_nil (iffCongrG (NDP.iffRefl _) hkey))) hcon
  exact NDP.weakenNil hfin
end RepSep

/-! ## 9. `basicSetsKitP` -/

def basicSetsKitP : BasicSetsKitP where
  ext := fun _Γ a b z hza hzb =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      ((_root_.ConjectureMachines.Semantics.Zf173.basicSetsKit).ext [] a b z hza hzb))
  sep := sepStmt
  rep := repStmt
  pow := fun _Γ a p z t h1 h2 h3 h4 h5 h6 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      ((_root_.ConjectureMachines.Semantics.Zf173.basicSetsKit).pow [] a p z t h1 h2 h3 h4 h5 h6))
  union := fun _Γ a u z y h1 h2 h3 h4 h5 h6 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      ((_root_.ConjectureMachines.Semantics.Zf173.basicSetsKit).union [] a u z y h1 h2 h3 h4 h5 h6))
  empty := fun _Γ e z hez =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      ((_root_.ConjectureMachines.Semantics.Zf173.basicSetsKit).empty [] e z hez))
  pair := fun _Γ s x y z h1 h2 h3 h4 h5 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      ((_root_.ConjectureMachines.Semantics.Zf173.basicSetsKit).pair [] s x y z h1 h2 h3 h4 h5))
  inf := fun _Γ x y a z b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      ((_root_.ConjectureMachines.Semantics.Zf173.basicSetsKit).inf
      [] x y a z b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10))

end ConjectureMachines.Semantics.PA.Zf173.HullP
