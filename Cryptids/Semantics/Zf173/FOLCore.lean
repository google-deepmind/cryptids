/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Constructive First-Order Logic Natural Deduction Core (`Cryptids.Semantics.Zf173.FOLCore`)

Pure `Init`-only (no `Mathlib`, no `Classical.choice`, no `sorry`,
`permitted_axioms ⊆ ["propext", "Quot.sound"]`) shared first-order logic with equality
(`=`, `∈`, `⊥`, `→`, `∀`) and constructive Natural Deduction `ND Ax Γ φ`, compiling cleanly to both:
- `Challenge.lean`'s O'Rear `ZFProvable` (`ND_to_ZFProvable`), and
- `zf_173`'s `C_NEQ + G_B2` `CGB2Proof` (`ND_to_CGB2Proof`).

Note: Uses `DecidableEq Nat` (`if a = b`) / `natEq` instead of `BEq.beq` (`==`) to avoid
`Std.LawfulBEqOrd.equivBEq` pulling `Classical.choice`.
-/

@[expose] public section

namespace ConjectureMachines.Zf173.Logic

/-- Axiom-free boolean equality on `Nat` (avoids `Std.LawfulBEqOrd` pulling `Classical.choice`). -/
def natEq (a b : Nat) : Bool := if a = b then true else false

@[simp] theorem natEq_self (a : Nat) : natEq a a = true := by
  unfold natEq; exact ite_eq_left rfl

theorem natEq_eq_true {a b : Nat} : natEq a b = true ↔ a = b := by
  unfold natEq
  if h : a = b then
    rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
  else
    rw [ite_eq_right h]; exact ⟨fun hc => Bool.noConfusion hc, fun he => absurd he h⟩

theorem natEq_eq_false {a b : Nat} : natEq a b = false ↔ a ≠ b := by
  unfold natEq
  if h : a = b then
    rw [ite_eq_left h]; exact ⟨fun hc => Bool.noConfusion hc, fun hne => absurd h hne⟩
  else
    rw [ite_eq_right h]; exact ⟨fun _ => h, fun _ => rfl⟩

theorem natEq_false_of_ne {a b : Nat} (h : a ≠ b) : natEq a b = false :=
  natEq_eq_false.mpr h

/-! ## 1. First-Order Formulas in `{⊥, =, ∈, →, ∀}` -/

inductive FOFormula : Type where
  | bot : FOFormula
  | eq (x y : Nat) : FOFormula
  | mem (x y : Nat) : FOFormula
  | imp (φ ψ : FOFormula) : FOFormula
  | all (x : Nat) (φ : FOFormula) : FOFormula
  deriving DecidableEq, Repr

namespace FOFormula

abbrev top : FOFormula := .imp .bot .bot
abbrev not (φ : FOFormula) : FOFormula := .imp φ .bot
abbrev and (φ ψ : FOFormula) : FOFormula := .not (.imp φ (.not ψ))
abbrev or (φ ψ : FOFormula) : FOFormula := .imp (.not φ) ψ
abbrev iff (φ ψ : FOFormula) : FOFormula := .and (.imp φ ψ) (.imp ψ φ)
abbrev ex (x : Nat) (φ : FOFormula) : FOFormula := .not (.all x (.not φ))
abbrev ne (x y : Nat) : FOFormula := .not (.eq x y)

/-- Whether variable `v` occurs anywhere (free or bound) in `φ`. -/
def usesVar (v : Nat) : FOFormula → Bool
  | .bot => false
  | .eq x y => natEq v x || natEq v y
  | .mem x y => natEq v x || natEq v y
  | .imp φ ψ => φ.usesVar v || ψ.usesVar v
  | .all x φ => natEq v x || φ.usesVar v

/-- Whether variable `v` occurs free in `φ`. -/
def hasFree (v : Nat) : FOFormula → Bool
  | .bot => false
  | .eq x y => natEq v x || natEq v y
  | .mem x y => natEq v x || natEq v y
  | .imp φ ψ => φ.hasFree v || ψ.hasFree v
  | .all x φ => !natEq v x && φ.hasFree v

/-- Whether variable `v` occurs as a quantifier binder in `φ`. -/
def hasBound (v : Nat) : FOFormula → Bool
  | .bot => false
  | .eq _ _ => false
  | .mem _ _ => false
  | .imp φ ψ => φ.hasBound v || ψ.hasBound v
  | .all x φ => natEq v x || φ.hasBound v

/-- Strict upper bound on all variable indices occurring (free or bound) in `φ`. -/
def freshVar : FOFormula → Nat
  | .bot => 0
  | .eq x y => max (x + 1) (y + 1)
  | .mem x y => max (x + 1) (y + 1)
  | .imp φ ψ => max φ.freshVar ψ.freshVar
  | .all x φ => max (x + 1) φ.freshVar

/-- Strict upper bound on all variable indices in a list of formulas. -/
def freshVarList : List FOFormula → Nat
  | [] => 0
  | φ :: Γ => max φ.freshVar (freshVarList Γ)

/-- Capture-avoiding single-variable substitution `φ[x := y]` (when `y` is not bound in `φ`). -/
def subst (x y : Nat) : FOFormula → FOFormula
  | .bot => .bot
  | .eq a b => .eq (if a = x then y else a) (if b = x then y else b)
  | .mem a b => .mem (if a = x then y else a) (if b = x then y else b)
  | .imp φ ψ => .imp (φ.subst x y) (ψ.subst x y)
  | .all z φ => if z = x then .all z φ else .all z (φ.subst x y)

/-- Relativize all quantifiers to a unary predicate `P : Nat → FOFormula`. -/
def relativize (P : Nat → FOFormula) : FOFormula → FOFormula
  | .bot => .bot
  | .eq x y => .eq x y
  | .mem x y => .mem x y
  | .imp φ ψ => .imp (φ.relativize P) (ψ.relativize P)
  | .all x φ => .all x (.imp (P x) (φ.relativize P))

/-- Syntactic interpretation replacing atomic `=` and `∈` with arbitrary formulas `EqF, MemF`. -/
def interp (EqF MemF : Nat → Nat → FOFormula) : FOFormula → FOFormula
  | .bot => .bot
  | .eq x y => EqF x y
  | .mem x y => MemF x y
  | .imp φ ψ => .imp (φ.interp EqF MemF) (ψ.interp EqF MemF)
  | .all x φ => .all x (φ.interp EqF MemF)

/-- Rename all bound variables in `φ` so that every binder is strictly `≥ B`. -/
def renameBinders : FOFormula → Nat → FOFormula × Nat
  | .bot, B => (.bot, B)
  | .eq x y, B => (.eq x y, B)
  | .mem x y, B => (.mem x y, B)
  | .imp φ ψ, B =>
    let r1 := renameBinders φ B
    let r2 := renameBinders ψ r1.2
    (.imp r1.1 r2.1, r2.2)
  | .all x φ, B =>
    let r := renameBinders φ (max B (max (x + 1) φ.freshVar))
    let y := max r.2 (max (x + 1) r.1.freshVar)
    (.all y (r.1.subst x y), y + 1)

/-- Convenience wrapper returning the binder-renamed formula whose binders are all `≥ B`. -/
def freshAlpha (B : Nat) (φ : FOFormula) : FOFormula := (renameBinders φ B).1

/-! ### Pure Constructive Variable-Hygiene Lemmas -/

theorem usesVar_eq_hasFree_or_hasBound (v : Nat) :
    ∀ (φ : FOFormula), φ.usesVar v = (φ.hasFree v || φ.hasBound v)
  | .bot => rfl
  | .eq _ _ => by simp [usesVar, hasFree, hasBound]
  | .mem _ _ => by simp [usesVar, hasFree, hasBound]
  | .imp φ ψ => by
    simp only [usesVar, hasFree, hasBound, usesVar_eq_hasFree_or_hasBound v φ,
      usesVar_eq_hasFree_or_hasBound v ψ]
    cases φ.hasFree v <;> cases φ.hasBound v <;> cases ψ.hasFree v <;> cases ψ.hasBound v <;> rfl
  | .all x φ => by
    simp only [usesVar, hasFree, hasBound, usesVar_eq_hasFree_or_hasBound v φ]
    cases natEq v x <;> cases φ.hasFree v <;> cases φ.hasBound v <;> rfl

theorem usesVar_of_ge_freshVar : ∀ (φ : FOFormula) {v : Nat}, φ.freshVar ≤ v → φ.usesVar v = false
  | .bot, _, _ => rfl
  | .eq x y, v, h => by
    simp only [freshVar] at h
    have hx : v ≠ x := by omega
    have hy : v ≠ y := by omega
    simp [usesVar, natEq_false_of_ne hx, natEq_false_of_ne hy]
  | .mem x y, v, h => by
    simp only [freshVar] at h
    have hx : v ≠ x := by omega
    have hy : v ≠ y := by omega
    simp [usesVar, natEq_false_of_ne hx, natEq_false_of_ne hy]
  | .imp φ ψ, v, h => by
    simp only [freshVar] at h
    have h1 : φ.freshVar ≤ v := Nat.le_trans (Nat.le_max_left _ _) h
    have h2 : ψ.freshVar ≤ v := Nat.le_trans (Nat.le_max_right _ _) h
    simp [usesVar, usesVar_of_ge_freshVar φ h1, usesVar_of_ge_freshVar ψ h2]
  | .all x φ, v, h => by
    simp only [freshVar] at h
    have hx : v ≠ x := by omega
    have h1 : φ.freshVar ≤ v := Nat.le_trans (Nat.le_max_right _ _) h
    simp [usesVar, natEq_false_of_ne hx, usesVar_of_ge_freshVar φ h1]

theorem freshVar_le_freshVarList {φ : FOFormula} {Γ : List FOFormula} (h : φ ∈ Γ) :
    φ.freshVar ≤ freshVarList Γ := by
  induction Γ with
  | nil => cases h
  | cons ψ Δ ih =>
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ hm => exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

theorem usesVar_mem_of_ge_freshVarList {Γ : List FOFormula} {v : Nat} (hv : freshVarList Γ ≤ v) :
    ∀ ψ ∈ Γ, ψ.usesVar v = false := fun ψ hψ =>
  usesVar_of_ge_freshVar ψ (Nat.le_trans (freshVar_le_freshVarList hψ) hv)

theorem hasBound_eq_false_of_usesVar : ∀ {v : Nat} {φ : FOFormula},
    φ.usesVar v = false → φ.hasBound v = false
  | _, .bot, _ => rfl
  | _, .eq _ _, _ => rfl
  | _, .mem _ _, _ => rfl
  | v, .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [hasBound, hasBound_eq_false_of_usesVar h.1, hasBound_eq_false_of_usesVar h.2]
  | v, .all x φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [hasBound, h.1, hasBound_eq_false_of_usesVar h.2]

theorem hasFree_eq_false_of_usesVar : ∀ {v : Nat} {φ : FOFormula},
    φ.usesVar v = false → φ.hasFree v = false
  | _, .bot, _ => rfl
  | _, .eq _ _, h => h
  | _, .mem _ _, h => h
  | v, .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [hasFree, hasFree_eq_false_of_usesVar h.1, hasFree_eq_false_of_usesVar h.2]
  | v, .all x φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [hasFree, hasFree_eq_false_of_usesVar h.2]

theorem hasBound_subst (v x y : Nat) : ∀ (φ : FOFormula), (φ.subst x y).hasBound v = φ.hasBound v
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .imp φ ψ => by simp [subst, hasBound, hasBound_subst v x y φ, hasBound_subst v x y ψ]
  | .all z φ => by
    simp only [subst]
    if hzx : z = x then
      rw [ite_eq_left hzx]
    else
      rw [ite_eq_right hzx]; simp [hasBound, hasBound_subst v x y φ]

theorem hasFree_subst_ne {v x y : Nat} (hvx : v ≠ x) (hvy : v ≠ y) :
    ∀ (φ : FOFormula), (φ.subst x y).hasFree v = φ.hasFree v
  | .bot => rfl
  | .eq a b => by
    simp only [subst, hasFree]
    have ha : natEq v (if a = x then y else a) = natEq v a := by
      if hax : a = x then subst hax; simp [natEq_false_of_ne hvx, natEq_false_of_ne hvy]
      else rw [ite_eq_right hax]
    have hb : natEq v (if b = x then y else b) = natEq v b := by
      if hbx : b = x then subst hbx; simp [natEq_false_of_ne hvx, natEq_false_of_ne hvy]
      else rw [ite_eq_right hbx]
    rw [ha, hb]
  | .mem a b => by
    simp only [subst, hasFree]
    have ha : natEq v (if a = x then y else a) = natEq v a := by
      if hax : a = x then subst hax; simp [natEq_false_of_ne hvx, natEq_false_of_ne hvy]
      else rw [ite_eq_right hax]
    have hb : natEq v (if b = x then y else b) = natEq v b := by
      if hbx : b = x then subst hbx; simp [natEq_false_of_ne hvx, natEq_false_of_ne hvy]
      else rw [ite_eq_right hbx]
    rw [ha, hb]
  | .imp φ ψ => by simp [subst, hasFree, hasFree_subst_ne hvx hvy φ, hasFree_subst_ne hvx hvy ψ]
  | .all z φ => by
    simp only [subst]
    if hzx : z = x then rw [ite_eq_left hzx]
    else rw [ite_eq_right hzx]; simp [hasFree, hasFree_subst_ne hvx hvy φ]

theorem hasFree_subst_self_false {x y : Nat} (hxy : x ≠ y) :
    ∀ (φ : FOFormula), (φ.subst x y).hasFree x = false
  | .bot => rfl
  | .eq a b => by
    simp only [subst, hasFree, Bool.or_eq_false_iff, natEq_eq_false]
    constructor
    · if h : a = x then rw [ite_eq_left h]; exact hxy else rw [ite_eq_right h]; exact Ne.symm h
    · if h : b = x then rw [ite_eq_left h]; exact hxy else rw [ite_eq_right h]; exact Ne.symm h
  | .mem a b => by
    simp only [subst, hasFree, Bool.or_eq_false_iff, natEq_eq_false]
    constructor
    · if h : a = x then rw [ite_eq_left h]; exact hxy else rw [ite_eq_right h]; exact Ne.symm h
    · if h : b = x then rw [ite_eq_left h]; exact hxy else rw [ite_eq_right h]; exact Ne.symm h
  | .imp φ ψ => by
    simp [subst, hasFree, hasFree_subst_self_false hxy φ, hasFree_subst_self_false hxy ψ]
  | .all z φ => by
    simp only [subst]
    if hzx : z = x then
      rw [ite_eq_left hzx]; subst hzx; simp [hasFree]
    else
      rw [ite_eq_right hzx]; simp [hasFree, hasFree_subst_self_false hxy φ]

theorem usesVar_subst_self {x y : Nat} (hxy : x ≠ y) :
    ∀ (φ : FOFormula), φ.hasBound x = false → (φ.subst x y).usesVar x = false
  | .bot, _ => rfl
  | .eq a b, _ => by
    simp only [subst, usesVar, Bool.or_eq_false_iff, natEq_eq_false]
    constructor
    · if h : a = x then rw [ite_eq_left h]; exact hxy else rw [ite_eq_right h]; exact Ne.symm h
    · if h : b = x then rw [ite_eq_left h]; exact hxy else rw [ite_eq_right h]; exact Ne.symm h
  | .mem a b, _ => by
    simp only [subst, usesVar, Bool.or_eq_false_iff, natEq_eq_false]
    constructor
    · if h : a = x then rw [ite_eq_left h]; exact hxy else rw [ite_eq_right h]; exact Ne.symm h
    · if h : b = x then rw [ite_eq_left h]; exact hxy else rw [ite_eq_right h]; exact Ne.symm h
  | .imp φ ψ, h => by
    simp only [hasBound, Bool.or_eq_false_iff] at h
    simp [subst, usesVar, usesVar_subst_self hxy φ h.1, usesVar_subst_self hxy ψ h.2]
  | .all z φ, h => by
    simp only [hasBound, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [subst, ite_eq_right (Ne.symm h.1), usesVar, natEq_false_of_ne h.1,
      usesVar_subst_self hxy φ h.2, Bool.or_false]

theorem usesVar_subst_ne {v x y : Nat} (hvy : v ≠ y) :
    ∀ (φ : FOFormula), φ.usesVar v = false → (φ.subst x y).usesVar v = false
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [subst, usesVar, Bool.or_eq_false_iff, natEq_eq_false]
    constructor
    · if ha : a = x then rw [ite_eq_left ha]; exact hvy else rw [ite_eq_right ha]; exact h.1
    · if hb : b = x then rw [ite_eq_left hb]; exact hvy else rw [ite_eq_right hb]; exact h.2
  | .mem a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [subst, usesVar, Bool.or_eq_false_iff, natEq_eq_false]
    constructor
    · if ha : a = x then rw [ite_eq_left ha]; exact hvy else rw [ite_eq_right ha]; exact h.1
    · if hb : b = x then rw [ite_eq_left hb]; exact hvy else rw [ite_eq_right hb]; exact h.2
  | .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [subst, usesVar, usesVar_subst_ne hvy φ h.1, usesVar_subst_ne hvy ψ h.2]
  | .all z φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [subst]
    if hzx : z = x then
      rw [ite_eq_left hzx]; simp [usesVar, natEq_false_of_ne h.1, h.2]
    else
      rw [ite_eq_right hzx]; simp [usesVar, natEq_false_of_ne h.1, usesVar_subst_ne hvy φ h.2]

theorem subst_self (x : Nat) : ∀ (φ : FOFormula), φ.subst x x = φ
  | .bot => rfl
  | .eq a b => by
    simp only [subst]
    have ha : (if a = x then x else a) = a := by
      if h : a = x then rw [ite_eq_left h, h] else rw [ite_eq_right h]
    have hb : (if b = x then x else b) = b := by
      if h : b = x then rw [ite_eq_left h, h] else rw [ite_eq_right h]
    rw [ha, hb]
  | .mem a b => by
    simp only [subst]
    have ha : (if a = x then x else a) = a := by
      if h : a = x then rw [ite_eq_left h, h] else rw [ite_eq_right h]
    have hb : (if b = x then x else b) = b := by
      if h : b = x then rw [ite_eq_left h, h] else rw [ite_eq_right h]
    rw [ha, hb]
  | .imp φ ψ => by simp [subst, subst_self x φ, subst_self x ψ]
  | .all z φ => by
    simp only [subst]
    if hzx : z = x then rw [ite_eq_left hzx] else rw [ite_eq_right hzx, subst_self x φ]

theorem subst_noop {x y : Nat} : ∀ (φ : FOFormula), φ.usesVar x = false → φ.subst x y = φ
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp [subst, ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2)]
  | .mem a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp [subst, ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2)]
  | .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [subst, subst_noop φ h.1, subst_noop ψ h.2]
  | .all z φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp [subst, Ne.symm h.1, subst_noop φ h.2]

theorem subst_subst_cancel {x z : Nat} :
    ∀ (φ : FOFormula), φ.usesVar z = false → (φ.subst x z).subst z x = φ
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [subst]
    have ha : (if (if a = x then z else a) = z then x else if a = x then z else a) = a := by
      if hax : a = x then rw [ite_eq_left hax, ite_eq_left rfl, hax]
      else rw [ite_eq_right hax, ite_eq_right (Ne.symm h.1)]
    have hb : (if (if b = x then z else b) = z then x else if b = x then z else b) = b := by
      if hbx : b = x then rw [ite_eq_left hbx, ite_eq_left rfl, hbx]
      else rw [ite_eq_right hbx, ite_eq_right (Ne.symm h.2)]
    rw [ha, hb]
  | .mem a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [subst]
    have ha : (if (if a = x then z else a) = z then x else if a = x then z else a) = a := by
      if hax : a = x then rw [ite_eq_left hax, ite_eq_left rfl, hax]
      else rw [ite_eq_right hax, ite_eq_right (Ne.symm h.1)]
    have hb : (if (if b = x then z else b) = z then x else if b = x then z else b) = b := by
      if hbx : b = x then rw [ite_eq_left hbx, ite_eq_left rfl, hbx]
      else rw [ite_eq_right hbx, ite_eq_right (Ne.symm h.2)]
    rw [ha, hb]
  | .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [subst, subst_subst_cancel φ h.1, subst_subst_cancel ψ h.2]
  | .all w φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    if hwx : w = x then
      subst hwx
      simp [subst, Ne.symm h.1, subst_noop φ h.2]
    else
      simp [subst, hwx, Ne.symm h.1, subst_subst_cancel φ h.2]

theorem renameBinders_snd_ge : ∀ (φ : FOFormula) (B : Nat), B ≤ (renameBinders φ B).2
  | .bot, _ => Nat.le_refl _
  | .eq _ _, _ => Nat.le_refl _
  | .mem _ _, _ => Nat.le_refl _
  | .imp φ ψ, B =>
    Nat.le_trans (renameBinders_snd_ge φ B) (renameBinders_snd_ge ψ (renameBinders φ B).2)
  | .all x φ, B => by
    simp only [renameBinders]
    have h1 : B ≤ max B (max (x + 1) φ.freshVar) := Nat.le_max_left _ _
    have h2 := renameBinders_snd_ge φ (max B (max (x + 1) φ.freshVar))
    omega

theorem renameBinders_hasBound_false : ∀ (φ : FOFormula) (B v : Nat),
    v < B → (renameBinders φ B).1.hasBound v = false
  | .bot, _, _, _ => rfl
  | .eq _ _, _, _, _ => rfl
  | .mem _ _, _, _, _ => rfl
  | .imp φ ψ, B, v, hv => by
    simp only [renameBinders, hasBound]
    have h1 := renameBinders_hasBound_false φ B v hv
    have h2 := renameBinders_hasBound_false ψ (renameBinders φ B).2 v
      (Nat.lt_of_lt_of_le hv (renameBinders_snd_ge φ B))
    simp [h1, h2]
  | .all x φ, B, v, hv => by
    simp only [renameBinders, hasBound]
    have hB : B ≤ max B (max (x + 1) φ.freshVar) := Nat.le_max_left _ _
    have h1 := renameBinders_hasBound_false φ (max B (max (x + 1) φ.freshVar)) v
      (Nat.lt_of_lt_of_le hv hB)
    have h2 := renameBinders_snd_ge φ (max B (max (x + 1) φ.freshVar))
    have hne : v ≠ max (renameBinders φ (max B (max (x + 1) φ.freshVar))).2
        (max (x + 1) (renameBinders φ (max B (max (x + 1) φ.freshVar))).1.freshVar) := by omega
    simp [natEq_false_of_ne hne, hasBound_subst, h1]

theorem renameBinders_hasFree : ∀ (φ : FOFormula) (B v : Nat),
    (renameBinders φ B).1.hasFree v = φ.hasFree v
  | .bot, _, _ => rfl
  | .eq _ _, _, _ => rfl
  | .mem _ _, _, _ => rfl
  | .imp φ ψ, B, v => by
    simp [renameBinders, hasFree, renameBinders_hasFree φ B v,
      renameBinders_hasFree ψ (renameBinders φ B).2 v]
  | .all x φ, B, v => by
    simp only [renameBinders, hasFree]
    let B' := max B (max (x + 1) φ.freshVar)
    let r := renameBinders φ B'
    let y := max r.2 (max (x + 1) r.1.freshVar)
    have hB2 : B' ≤ r.2 := renameBinders_snd_ge φ B'
    have h_ih : r.1.hasFree v = φ.hasFree v := renameBinders_hasFree φ B' v
    change (!natEq v y && (r.1.subst x y).hasFree v) = (!natEq v x && φ.hasFree v)
    if hvy : v = y then
      subst hvy
      have hne_yx : y ≠ x := by omega
      have hfy_φ : φ.hasFree y = false :=
        hasFree_eq_false_of_usesVar (usesVar_of_ge_freshVar φ (by omega))
      simp [natEq_false_of_ne hne_yx, hfy_φ]
    else if hvx : v = x then
      subst hvx
      have hxy : v ≠ y := hvy
      simp [hasFree_subst_self_false hxy]
    else
      simp [natEq_false_of_ne hvy, natEq_false_of_ne hvx, hasFree_subst_ne hvx hvy, h_ih]

theorem freshAlpha_hasBound_false (B v : Nat) (φ : FOFormula) (hv : v < B) :
    (freshAlpha B φ).hasBound v = false :=
  renameBinders_hasBound_false φ B v hv

theorem freshAlpha_hasFree (B v : Nat) (φ : FOFormula) :
    (freshAlpha B φ).hasFree v = φ.hasFree v :=
  renameBinders_hasFree φ B v

theorem freshAlpha_usesVar_false (B v : Nat) (φ : FOFormula) (hv : v < B)
    (hf : φ.hasFree v = false) : (freshAlpha B φ).usesVar v = false := by
  rw [usesVar_eq_hasFree_or_hasBound, freshAlpha_hasFree, hf, freshAlpha_hasBound_false B v φ hv]
  rfl

end FOFormula

/-! ## 2. Minimal 14-Rule Constructive Natural Deduction (`ND Ax Γ φ`) -/

/-- Constructive first-order natural deduction with equality over an axiom set `Ax`. -/
inductive ND (Ax : FOFormula → Prop) : List FOFormula → FOFormula → Prop where
  | ax {Γ φ} : Ax φ → ND Ax Γ φ
  | hyp {Γ φ} : φ ∈ Γ → ND Ax Γ φ
  | weaken {Γ Δ φ} : (∀ ψ, ψ ∈ Γ → ψ ∈ Δ) → ND Ax Γ φ → ND Ax Δ φ
  | impI {Γ φ ψ} : ND Ax (φ :: Γ) ψ → ND Ax Γ (.imp φ ψ)
  | impE {Γ φ ψ} : ND Ax Γ (.imp φ ψ) → ND Ax Γ φ → ND Ax Γ ψ
  | efq {Γ φ} : ND Ax Γ (.imp .bot φ)
  | dne {Γ φ} : ND Ax Γ (.imp (.not (.not φ)) φ)
  | allI {Γ x φ} : (∀ ψ ∈ Γ, ψ.usesVar x = false) → ND Ax Γ φ → ND Ax Γ (.all x φ)
  | allE {Γ x y φ} : φ.hasBound x = false → φ.hasBound y = false →
      ND Ax Γ (.all x φ) → ND Ax Γ (φ.subst x y)
  | allDist {Γ x φ ψ} : ND Ax Γ (.imp (.all x (.imp φ ψ)) (.imp (.all x φ) (.all x ψ)))
  | eqRefl {Γ} (x : Nat) : ND Ax Γ (.eq x x)
  | eqTrans {Γ} (x y z : Nat) : ND Ax Γ (.imp (.eq x y) (.imp (.eq x z) (.eq y z)))
  | eqMemL {Γ} (x y z : Nat) : ND Ax Γ (.imp (.eq x y) (.imp (.mem x z) (.mem y z)))
  | eqMemR {Γ} (x y z : Nat) : ND Ax Γ (.imp (.eq x y) (.imp (.mem z x) (.mem z y)))

namespace ND

variable {Ax : FOFormula → Prop}

/-! ### Structural & Propositional Derived Rules -/

theorem weaken1 {Γ : List FOFormula} {ψ φ : FOFormula} (d : ND Ax Γ φ) :
    ND Ax (ψ :: Γ) φ :=
  .weaken (fun _ h => List.Mem.tail _ h) d

theorem weakenNil {Γ : List FOFormula} {φ : FOFormula} (d : ND Ax [] φ) :
    ND Ax Γ φ :=
  .weaken (fun _ h => by cases h) d

theorem hyp0 {Γ : List FOFormula} {φ : FOFormula} : ND Ax (φ :: Γ) φ :=
  .hyp (List.Mem.head _)

theorem hyp1 {Γ : List FOFormula} {a φ : FOFormula} : ND Ax (a :: φ :: Γ) φ :=
  .hyp (List.Mem.tail _ (List.Mem.head _))

theorem hyp2 {Γ : List FOFormula} {a b φ : FOFormula} : ND Ax (a :: b :: φ :: Γ) φ :=
  .hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

theorem hyp3 {Γ : List FOFormula} {a b c φ : FOFormula} : ND Ax (a :: b :: c :: φ :: Γ) φ :=
  .hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

theorem cut {Γ : List FOFormula} {φ ψ : FOFormula}
    (d1 : ND Ax Γ φ) (d2 : ND Ax (φ :: Γ) ψ) : ND Ax Γ ψ :=
  .impE (.impI d2) d1

theorem mapAx {Ax₁ Ax₂ : FOFormula → Prop} {Γ : List FOFormula} {φ : FOFormula}
    (h : ∀ ψ, Ax₁ ψ → ND Ax₂ [] ψ) (d : ND Ax₁ Γ φ) : ND Ax₂ Γ φ := by
  induction d with
  | ax ha => exact weakenNil (h _ ha)
  | hyp hm => exact .hyp hm
  | weaken hsub _ ih => exact .weaken hsub ih
  | impI _ ih => exact .impI ih
  | impE _ _ ih1 ih2 => exact .impE ih1 ih2
  | efq => exact .efq
  | dne => exact .dne
  | allI hfr _ ih => exact .allI hfr ih
  | allE hbx hby _ ih => exact .allE hbx hby ih
  | allDist => exact .allDist
  | eqRefl x => exact .eqRefl x
  | eqTrans x y z => exact .eqTrans x y z
  | eqMemL x y z => exact .eqMemL x y z
  | eqMemR x y z => exact .eqMemR x y z

theorem id {Γ : List FOFormula} (φ : FOFormula) : ND Ax Γ (.imp φ φ) :=
  .impI hyp0

theorem topI {Γ : List FOFormula} : ND Ax Γ .top :=
  id .bot

theorem efqE {Γ : List FOFormula} {φ : FOFormula} (d : ND Ax Γ .bot) : ND Ax Γ φ :=
  .impE .efq d

theorem dneE {Γ : List FOFormula} {φ : FOFormula} (d : ND Ax Γ (.not (.not φ))) : ND Ax Γ φ :=
  .impE .dne d

theorem notI {Γ : List FOFormula} {φ : FOFormula} (d : ND Ax (φ :: Γ) .bot) : ND Ax Γ (.not φ) :=
  .impI d

theorem notE {Γ : List FOFormula} {φ : FOFormula} (dn : ND Ax Γ (.not φ)) (d : ND Ax Γ φ) :
    ND Ax Γ .bot :=
  .impE dn d

theorem absurd {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ φ) (dn : ND Ax Γ (.not φ)) :
    ND Ax Γ ψ :=
  efqE (notE dn d)

theorem byContra {Γ : List FOFormula} {φ : FOFormula} (d : ND Ax ((.not φ) :: Γ) .bot) :
    ND Ax Γ φ :=
  dneE (.impI d)

theorem mt {Γ : List FOFormula} {φ ψ : FOFormula}
    (h : ND Ax Γ (.imp φ ψ)) (hn : ND Ax Γ (.not ψ)) : ND Ax Γ (.not φ) :=
  notI (notE (weaken1 hn) (.impE (weaken1 h) hyp0))

theorem impTrans {Γ : List FOFormula} {φ ψ χ : FOFormula}
    (h1 : ND Ax Γ (.imp φ ψ)) (h2 : ND Ax Γ (.imp ψ χ)) : ND Ax Γ (.imp φ χ) :=
  .impI (.impE (weaken1 h2) (.impE (weaken1 h1) hyp0))

theorem andI {Γ : List FOFormula} {φ ψ : FOFormula} (d1 : ND Ax Γ φ) (d2 : ND Ax Γ ψ) :
    ND Ax Γ (.and φ ψ) :=
  notI (notE (.impE hyp0 (weaken1 d1)) (weaken1 d2))

theorem andEL {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ (.and φ ψ)) : ND Ax Γ φ :=
  byContra (notE (weaken1 d) (.impI (absurd hyp0 hyp1)))

theorem andER {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ (.and φ ψ)) : ND Ax Γ ψ :=
  byContra (notE (weaken1 d) (.impI hyp1))

theorem orIL {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ φ) : ND Ax Γ (.or φ ψ) :=
  .impI (absurd (weaken1 d) hyp0)

theorem orIR {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ ψ) : ND Ax Γ (.or φ ψ) :=
  .impI (weaken1 d)

theorem orE {Γ : List FOFormula} {φ ψ χ : FOFormula}
    (dor : ND Ax Γ (.or φ ψ)) (d1 : ND Ax (φ :: Γ) χ) (d2 : ND Ax (ψ :: Γ) χ) : ND Ax Γ χ :=
  byContra (notE hyp0
    (cut (.impE (weaken1 dor) (notI (notE hyp1 (.weaken (fun _ h => by
      cases h with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (List.Mem.tail _ ht)) d1))))
      (.weaken (fun _ h => by
        cases h with
        | head => exact List.Mem.head _
        | tail _ ht => exact List.Mem.tail _ (List.Mem.tail _ ht)) d2)))

theorem em {Γ : List FOFormula} (φ : FOFormula) : ND Ax Γ (.or φ (.not φ)) :=
  .impI hyp0

theorem byCases {Γ : List FOFormula} {φ ψ : FOFormula}
    (d1 : ND Ax (φ :: Γ) ψ) (d2 : ND Ax ((.not φ) :: Γ) ψ) : ND Ax Γ ψ :=
  orE (em φ) d1 d2

theorem iffI {Γ : List FOFormula} {φ ψ : FOFormula}
    (d1 : ND Ax Γ (.imp φ ψ)) (d2 : ND Ax Γ (.imp ψ φ)) : ND Ax Γ (.iff φ ψ) :=
  andI d1 d2

theorem iffEL {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ (.iff φ ψ)) :
    ND Ax Γ (.imp φ ψ) :=
  andEL d

theorem iffER {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ (.iff φ ψ)) :
    ND Ax Γ (.imp ψ φ) :=
  andER d

theorem iffRefl {Γ : List FOFormula} (φ : FOFormula) : ND Ax Γ (.iff φ φ) :=
  iffI (id φ) (id φ)

theorem iffSymm {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ (.iff φ ψ)) :
    ND Ax Γ (.iff ψ φ) :=
  iffI (iffER d) (iffEL d)

theorem iffTrans {Γ : List FOFormula} {φ ψ χ : FOFormula}
    (d1 : ND Ax Γ (.iff φ ψ)) (d2 : ND Ax Γ (.iff ψ χ)) : ND Ax Γ (.iff φ χ) :=
  iffI (impTrans (iffEL d1) (iffEL d2)) (impTrans (iffER d2) (iffER d1))

theorem impCongr {Γ : List FOFormula} {φ₁ φ₂ ψ₁ ψ₂ : FOFormula}
    (h1 : ND Ax Γ (.iff φ₁ φ₂)) (h2 : ND Ax Γ (.iff ψ₁ ψ₂)) :
    ND Ax Γ (.iff (.imp φ₁ ψ₁) (.imp φ₂ ψ₂)) :=
  iffI
    (.impI (.impI (.impE (weaken1 (weaken1 (iffEL h2)))
      (.impE hyp1 (.impE (weaken1 (weaken1 (iffER h1))) hyp0)))))
    (.impI (.impI (.impE (weaken1 (weaken1 (iffER h2)))
      (.impE hyp1 (.impE (weaken1 (weaken1 (iffEL h1))) hyp0)))))

theorem notCongr {Γ : List FOFormula} {φ ψ : FOFormula}
    (h : ND Ax Γ (.iff φ ψ)) : ND Ax Γ (.iff (.not φ) (.not ψ)) :=
  impCongr h (iffRefl .bot)

/-! ### Equality Derived Rules -/

theorem eqSymm {Γ : List FOFormula} {x y : Nat} (h : ND Ax Γ (.eq x y)) : ND Ax Γ (.eq y x) :=
  .impE (.impE (.eqTrans x y x) h) (.eqRefl x)

theorem eqTrans' {Γ : List FOFormula} {x y z : Nat}
    (h1 : ND Ax Γ (.eq x y)) (h2 : ND Ax Γ (.eq y z)) : ND Ax Γ (.eq x z) :=
  .impE (.impE (.eqTrans y x z) (eqSymm h1)) h2

theorem eqMemLE {Γ : List FOFormula} {x y z : Nat}
    (heq : ND Ax Γ (.eq x y)) (hm : ND Ax Γ (.mem x z)) : ND Ax Γ (.mem y z) :=
  .impE (.impE (.eqMemL x y z) heq) hm

theorem eqMemRE {Γ : List FOFormula} {x y z : Nat}
    (heq : ND Ax Γ (.eq x y)) (hm : ND Ax Γ (.mem z x)) : ND Ax Γ (.mem z y) :=
  .impE (.impE (.eqMemR x y z) heq) hm

/-! ### Quantifier Derived Rules (First Clean, Then Unrestricted via `freshAlpha`) -/

theorem allE_same {Γ : List FOFormula} {x : Nat} {φ : FOFormula}
    (hbx : φ.hasBound x = false) (d : ND Ax Γ (.all x φ)) : ND Ax Γ φ := by
  have h := ND.allE (y := x) hbx hbx d
  rwa [FOFormula.subst_self] at h

theorem allCongr_nil {x : Nat} {φ ψ : FOFormula}
    (h : ND Ax [] (.iff φ ψ)) : ND Ax [] (.iff (.all x φ) (.all x ψ)) :=
  iffI
    (.impE .allDist (.allI (fun _ hm => nomatch hm) (iffEL h)))
    (.impE .allDist (.allI (fun _ hm => nomatch hm) (iffER h)))

theorem alphaRename_nil {x y : Nat} {φ : FOFormula}
    (hbx : φ.hasBound x = false) (hy : φ.usesVar y = false) :
    ND Ax [] (.iff (.all x φ) (.all y (φ.subst x y))) := by
  if hxy : x = y then
    subst hxy; rw [FOFormula.subst_self]; exact iffRefl _
  else
    have hby : φ.hasBound y = false := FOFormula.hasBound_eq_false_of_usesVar hy
    have h1 : ND Ax [] (.imp (.all x φ) (.all y (φ.subst x y))) := by
      refine .impI (.allI (fun ψ hψ => ?_) (.allE hbx hby hyp0))
      cases hψ with
      | head => simp [FOFormula.usesVar, natEq_false_of_ne (Ne.symm hxy), hy]
      | tail _ ht => cases ht
    have h2 : ND Ax [] (.imp (.all y (φ.subst x y)) (.all x φ)) := by
      refine .impI (.allI (fun ψ hψ => ?_) ?_)
      · cases hψ with
        | head =>
          simp [FOFormula.usesVar, natEq_false_of_ne hxy, FOFormula.usesVar_subst_self hxy φ hbx]
        | tail _ ht => cases ht
      · have he : ND Ax [.all y (φ.subst x y)] ((φ.subst x y).subst y x) :=
          ND.allE (x := y) (y := x) (φ := φ.subst x y)
            (by rw [FOFormula.hasBound_subst]; exact hby)
            (by rw [FOFormula.hasBound_subst]; exact hbx) hyp0
        rwa [FOFormula.subst_subst_cancel φ hy] at he
    exact iffI h1 h2

theorem renameBinders_iff_nil : ∀ (φ : FOFormula) (B : Nat),
    ND Ax [] (.iff φ (FOFormula.renameBinders φ B).1)
  | .bot, _ => iffRefl .bot
  | .eq x y, _ => iffRefl (.eq x y)
  | .mem x y, _ => iffRefl (.mem x y)
  | .imp φ ψ, B =>
    impCongr (renameBinders_iff_nil φ B)
      (renameBinders_iff_nil ψ (FOFormula.renameBinders φ B).2)
  | .all x φ, B => by
    simp only [FOFormula.renameBinders]
    let B' := max B (max (x + 1) φ.freshVar)
    let r := FOFormula.renameBinders φ B'
    let y := max r.2 (max (x + 1) r.1.freshVar)
    have hih : ND Ax [] (.iff φ r.1) := renameBinders_iff_nil φ B'
    have hc : ND Ax [] (.iff (.all x φ) (.all x r.1)) := allCongr_nil hih
    have hbx : r.1.hasBound x = false :=
      FOFormula.renameBinders_hasBound_false φ B' x (by omega)
    have hy : r.1.usesVar y = false :=
      FOFormula.usesVar_of_ge_freshVar r.1 (by omega)
    exact iffTrans hc (alphaRename_nil hbx hy)

theorem freshAlpha_iff {Γ : List FOFormula} (B : Nat) (φ : FOFormula) :
    ND Ax Γ (.iff φ (FOFormula.freshAlpha B φ)) :=
  weakenNil (renameBinders_iff_nil φ B)

private theorem contextEquiv {Γ₁ Γ₂ : List FOFormula} {φ : FOFormula}
    (heq : ∀ ψ, ψ ∈ Γ₁ → ND Ax Γ₂ ψ) (d : ND Ax Γ₁ φ) : ND Ax Γ₂ φ := by
  induction Γ₁ generalizing φ with
  | nil => exact weakenNil d
  | cons a L ih =>
    exact .impE (ih (fun ψ hψ => heq ψ (List.Mem.tail _ hψ)) (.impI d)) (heq a (List.Mem.head _))

/-- Unrestricted universal introduction: requires only `hasFree x = false` in `Γ`! -/
theorem allI_free {Γ : List FOFormula} {x : Nat} {φ : FOFormula}
    (hfree : ∀ ψ ∈ Γ, ψ.hasFree x = false) (d : ND Ax Γ φ) : ND Ax Γ (.all x φ) := by
  let Γ' := Γ.map (FOFormula.freshAlpha (x + 1))
  have h1 : ND Ax Γ' φ := contextEquiv (fun ψ hψ =>
    .impE (iffER (freshAlpha_iff (x + 1) ψ)) (.hyp (List.mem_map.mpr ⟨ψ, hψ, rfl⟩))) d
  have hfr' : ∀ χ ∈ Γ', χ.usesVar x = false := by
    intro χ hχ
    rcases List.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
    exact FOFormula.freshAlpha_usesVar_false (x + 1) x ψ (Nat.lt_succ_self x) (hfree ψ hψ)
  have h2 : ND Ax Γ' (.all x φ) := .allI hfr' h1
  exact contextEquiv (fun χ hχ => by
    rcases List.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
    exact .impE (iffEL (freshAlpha_iff (x + 1) ψ)) (.hyp hψ)) h2

/-- Unrestricted universal instantiation at the same variable `∀ x, φ → φ` (no `hasBound` needed!).
-/
theorem allE_same_any {Γ : List FOFormula} {x : Nat} {φ : FOFormula}
    (d : ND Ax Γ (.all x φ)) : ND Ax Γ φ := by
  let φ' := FOFormula.freshAlpha (x + 1) φ
  have hiff : ND Ax Γ (.iff φ φ') := freshAlpha_iff (x + 1) φ
  have h1 : ND Ax Γ (.all x φ') :=
    .impE (weakenNil (iffEL (allCongr_nil (renameBinders_iff_nil φ (x + 1))))) d
  have h2 : ND Ax Γ φ' :=
    allE_same (FOFormula.freshAlpha_hasBound_false (x + 1) x φ (Nat.lt_succ_self x)) h1
  exact .impE (iffER hiff) h2

/-- Vacuous quantification `φ → ∀ x, φ` whenever `x` is not free in `φ`. -/
theorem vacQuant_free {Γ : List FOFormula} {x : Nat} {φ : FOFormula}
    (hf : φ.hasFree x = false) : ND Ax Γ (.imp φ (.all x φ)) :=
  weakenNil (.impI (allI_free (fun ψ hψ => by
    cases hψ with
    | head => exact hf
    | tail _ ht => cases ht) hyp0))

/-- Universal quantifier congruence in any context `Γ`. -/
theorem allCongr {Γ : List FOFormula} {x : Nat} {φ ψ : FOFormula}
    (h : ND Ax Γ (.all x (.iff φ ψ))) : ND Ax Γ (.iff (.all x φ) (.all x ψ)) := by
  have h1 : ND Ax Γ (.all x (.imp φ ψ)) :=
    .impE (.impE .allDist (weakenNil (.allI (fun _ hm => nomatch hm) (.impI (iffEL hyp0))))) h
  have h2 : ND Ax Γ (.all x (.imp ψ φ)) :=
    .impE (.impE .allDist (weakenNil (.allI (fun _ hm => nomatch hm) (.impI (iffER hyp0))))) h
  exact iffI (.impE .allDist h1) (.impE .allDist h2)

/-- Tarski `B6b`: `∀ x ∀ y φ → ∀ y ∀ x φ` (unrestricted!). -/
theorem allSwap {Γ : List FOFormula} (x y : Nat) (φ : FOFormula) :
    ND Ax Γ (.imp (.all x (.all y φ)) (.all y (.all x φ))) := by
  refine weakenNil (.impI (allI_free (fun ψ hψ => ?_) (allI_free (fun ψ hψ => ?_) ?_)))
  · cases hψ with
    | head => simp [FOFormula.hasFree]
    | tail _ ht => cases ht
  · cases hψ with
    | head => simp [FOFormula.hasFree]
    | tail _ ht => cases ht
  · exact allE_same_any (allE_same_any hyp0)

/-- Tarski `B6c`: `∃ x ∀ x φ → φ` (unrestricted!). -/
theorem b6c {Γ : List FOFormula} (x : Nat) (φ : FOFormula) :
    ND Ax Γ (.imp (.ex x (.all x φ)) φ) := by
  refine weakenNil (.impI (allE_same_any (x := x) (byContra (notE hyp1 ?_))))
  refine allI_free (fun ψ hψ => ?_) hyp0
  cases hψ with
  | head => simp [FOFormula.hasFree]
  | tail _ ht =>
    cases ht with
    | head => simp [FOFormula.hasFree]
    | tail _ ht2 => cases ht2

/-- Full Leibniz substitution `Γ ⊢ x = y → (φ ↔ φ[x := y])` whenever `x, y` are not bound in `φ`. -/
theorem eqSubstIff {Γ : List FOFormula} {x y : Nat} :
    ∀ (φ : FOFormula), φ.hasBound x = false → φ.hasBound y = false →
      ND Ax Γ (.imp (.eq x y) (.iff φ (φ.subst x y)))
  | .bot, _, _ => .impI (iffRefl .bot)
  | .eq a b, _, _ => by
    simp only [FOFormula.subst]
    if ha : a = x then
      subst ha
      if hb : b = a then
        subst hb
        rw [ite_eq_left rfl]
        exact .impI (iffI (.impI (.eqRefl y)) (.impI (.eqRefl b)))
      else
        rw [ite_eq_left rfl, ite_eq_right hb]
        exact .impI (iffI (.impI (eqTrans' (eqSymm hyp1) hyp0)) (.impI (eqTrans' hyp1 hyp0)))
    else if hb : b = x then
      subst hb
      rw [ite_eq_right ha, ite_eq_left rfl]
      exact .impI (iffI (.impI (eqTrans' hyp0 hyp1)) (.impI (eqTrans' hyp0 (eqSymm hyp1))))
    else
      rw [ite_eq_right ha, ite_eq_right hb]
      exact .impI (iffRefl (.eq a b))
  | .mem a b, _, _ => by
    simp only [FOFormula.subst]
    if ha : a = x then
      subst ha
      if hb : b = a then
        subst hb
        rw [ite_eq_left rfl]
        exact .impI (iffI (.impI (eqMemRE hyp1 (eqMemLE hyp1 hyp0)))
          (.impI (eqMemRE (eqSymm hyp1) (eqMemLE (eqSymm hyp1) hyp0))))
      else
        rw [ite_eq_left rfl, ite_eq_right hb]
        exact .impI (iffI (.impI (eqMemLE hyp1 hyp0)) (.impI (eqMemLE (eqSymm hyp1) hyp0)))
    else if hb : b = x then
      subst hb
      rw [ite_eq_right ha, ite_eq_left rfl]
      exact .impI (iffI (.impI (eqMemRE hyp1 hyp0)) (.impI (eqMemRE (eqSymm hyp1) hyp0)))
    else
      rw [ite_eq_right ha, ite_eq_right hb]
      exact .impI (iffRefl (.mem a b))
  | .imp φ ψ, hbx, hby => by
    simp only [FOFormula.hasBound, Bool.or_eq_false_iff] at hbx hby
    exact .impI (impCongr (.impE (weaken1 (eqSubstIff φ hbx.1 hby.1)) hyp0)
      (.impE (weaken1 (eqSubstIff ψ hbx.2 hby.2)) hyp0))
  | .all z φ, hbx, hby => by
    simp only [FOFormula.hasBound, Bool.or_eq_false_iff, natEq_eq_false] at hbx hby
    simp only [FOFormula.subst, ite_eq_right (Ne.symm hbx.1)]
    refine weakenNil (.impI (allCongr (allI_free (fun ψ hψ => ?_) ?_)))
    · cases hψ with
      | head =>
        simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hbx.1),
          natEq_false_of_ne (Ne.symm hby.1)]
      | tail _ ht => cases ht
    · exact .impE (eqSubstIff φ hbx.2 hby.2) hyp0

theorem eqSubst {Γ : List FOFormula} {x y : Nat} {φ : FOFormula}
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false)
    (heq : ND Ax Γ (.eq x y)) (hφ : ND Ax Γ φ) : ND Ax Γ (φ.subst x y) :=
  .impE (iffEL (.impE (eqSubstIff φ hbx hby) heq)) hφ

theorem eqSubstRev {Γ : List FOFormula} {x y : Nat} {φ : FOFormula}
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false)
    (heq : ND Ax Γ (.eq x y)) (hφ : ND Ax Γ (φ.subst x y)) : ND Ax Γ φ :=
  .impE (iffER (.impE (eqSubstIff φ hbx hby) heq)) hφ

/-! ### Existential Introduction & Elimination -/

theorem exI {Γ : List FOFormula} {x y : Nat} {φ : FOFormula}
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false)
    (d : ND Ax Γ (φ.subst x y)) : ND Ax Γ (.ex x φ) :=
  notI (notE (.allE (φ := .not φ) (by simp [FOFormula.hasBound, hbx])
    (by simp [FOFormula.hasBound, hby]) hyp0) (weaken1 d))

theorem exI_same {Γ : List FOFormula} {x : Nat} {φ : FOFormula}
    (d : ND Ax Γ φ) : ND Ax Γ (.ex x φ) :=
  notI (notE (allE_same_any hyp0) (weaken1 d))

theorem exE_free {Γ : List FOFormula} {x : Nat} {φ θ : FOFormula}
    (hΓ : ∀ ψ ∈ Γ, ψ.hasFree x = false) (hθ : θ.hasFree x = false)
    (dex : ND Ax Γ (.ex x φ)) (dbody : ND Ax (φ :: Γ) θ) : ND Ax Γ θ := by
  refine byContra (notE (weaken1 dex) (allI_free (fun ψ hψ => ?_) (notI ?_)))
  · cases hψ with
    | head => simp [FOFormula.hasFree, hθ]
    | tail _ ht => exact hΓ ψ ht
  · exact notE hyp1 (.weaken (fun _ h => by
      cases h with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (List.Mem.tail _ ht)) dbody)

/-- Existential elimination renaming witness `x` to a completely fresh variable `z`! -/
theorem exE_fresh {Γ : List FOFormula} {x : Nat} {φ θ : FOFormula}
    (hbx : φ.hasBound x = false) (dex : ND Ax Γ (.ex x φ))
    (dbody : ∀ z : Nat,
      (∀ ψ ∈ Γ, ψ.usesVar z = false) → θ.usesVar z = false →
      φ.usesVar z = false → ND Ax ((φ.subst x z) :: Γ) θ) : ND Ax Γ θ := by
  let z := max (max (x + 1) (max φ.freshVar θ.freshVar)) (FOFormula.freshVarList Γ)
  have hzΓ : ∀ ψ ∈ Γ, ψ.usesVar z = false :=
    FOFormula.usesVar_mem_of_ge_freshVarList (Nat.le_max_right _ _)
  have hzθ : θ.usesVar z = false := FOFormula.usesVar_of_ge_freshVar θ (by omega)
  have hzφ : φ.usesVar z = false := FOFormula.usesVar_of_ge_freshVar φ (by omega)
  have hexz : ND Ax Γ (.ex z (φ.subst x z)) :=
    .impE (weakenNil (iffEL (notCongr (alphaRename_nil (φ := .not φ)
      (by simp [FOFormula.hasBound, hbx]) (by simp [FOFormula.usesVar, hzφ]))))) dex
  exact exE_free (fun ψ hψ => FOFormula.hasFree_eq_false_of_usesVar (hzΓ ψ hψ))
    (FOFormula.hasFree_eq_false_of_usesVar hzθ) hexz (dbody z hzΓ hzθ hzφ)

theorem exCongr {Γ : List FOFormula} {x : Nat} {φ ψ : FOFormula}
    (h : ND Ax Γ (.all x (.iff φ ψ))) : ND Ax Γ (.iff (.ex x φ) (.ex x ψ)) :=
  notCongr (allCongr (.impE (.impE .allDist
    (weakenNil (.allI (fun _ hm => nomatch hm) (.impI (notCongr hyp0))))) h))

/-! ### Tarski `S₂` Derived Axioms (All Constructive, Unrestricted) -/

theorem b1 {Γ : List FOFormula} (φ ψ χ : FOFormula) :
    ND Ax Γ (.imp (.imp φ ψ) (.imp (.imp ψ χ) (.imp φ χ))) :=
  .impI (.impI (impTrans hyp1 hyp0))

theorem b2 {Γ : List FOFormula} (φ : FOFormula) :
    ND Ax Γ (.imp (.imp (.not φ) φ) φ) :=
  .impI (byContra (notE hyp0 (.impE hyp1 hyp0)))

theorem b3 {Γ : List FOFormula} (φ ψ : FOFormula) :
    ND Ax Γ (.imp φ (.imp (.not φ) ψ)) :=
  .impI (.impI (absurd hyp1 hyp0))

theorem b7 {Γ : List FOFormula} (x y : Nat) : ND Ax Γ (.ex x (.eq x y)) := by
  have heq : ((FOFormula.eq x y).subst x y) = .eq y y := by
    simp [FOFormula.subst]
  exact exI (x := x) (y := y) (φ := .eq x y) rfl rfl (heq ▸ .eqRefl y)

end ND

end ConjectureMachines.Zf173.Logic
