/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.FOLCore

/-!
# Constructive `C_NEQ + G_B2` Hilbert Core & `ND` Compiler (`Cryptids.Semantics.Zf173.CGB2Core`)

Pure `Init`-only + `FOLCore` (no `Mathlib`, `Classical.choice`, or `sorry`;
`permitted_axioms ⊆ ["propext", "Quot.sound"]`) formalization of the `173`-state
`C_NEQ + G_B2` calculus and its constructive Natural Deduction compiler.

Gödel coding (`MUL4P4`, all compound codes `≥ 4`, codes `0, 1, 2, 3` are atoms):
* `cI a b = 4 * cPair a b + 4` (implication `a → b`),
* `cQ x a = 4 * cPair a x + 5` (universal quantification `∀ x, a`),
* `cM a b = 4 * cPair a b + 6` (negated membership `M'(a, b) := b ∉ a`),
* `cE a b = 4 * cPair a b + 7` (negated equality `E(a, b) := a ≠ b`),
* `cF = 2` (falsum), `0` is the trivial theorem, and the machine halts on deriving `1`.

Axioms: `A16`, `A5'`, `A2`, `A7` (with the machine's `u ≤ d` side condition) and the gated
`G := ¬(VM → (A34Q → Core))` (`a ≠ d`, `a ≠ h`), closed under `MP` and `GEN`.
-/


@[expose] public section

namespace ConjectureMachines.Zf173.Logic

/-! ## 1. Pure Computable Cantor Pairing (`tri (x + y) + y`) & `MUL4P4` 4-Tag Coding -/

def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

theorem tri_zero : tri 0 = 0 := rfl

theorem tri_succ (n : Nat) : tri (n + 1) = tri n + n + 1 := by
  simp only [tri]; omega

theorem le_tri (n : Nat) : n ≤ tri n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [tri_succ]; omega

theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl 0
  | succ b ih =>
    if hab : a ≤ b then
      have := ih hab; rw [tri_succ]; omega
    else
      have ha : a = b + 1 := by omega
      subst ha; exact Nat.le_refl _

/-- Cantor pairing `tri (x + y) + y`. -/
def cPair (x y : Nat) : Nat := tri (x + y) + y

def cUnpairAux (k s : Nat) : Nat × Nat :=
  if h : k ≤ s then (s - k, k)
  else cUnpairAux (k - (s + 1)) (s + 1)
termination_by k
decreasing_by omega

def cUnpair (n : Nat) : Nat × Nat := cUnpairAux n 0

private theorem cUnpairAux_step (k s : Nat) :
    cUnpairAux (k + (s + 1)) s = cUnpairAux k (s + 1) := by
  rw [cUnpairAux, dite_eq_right (by omega)]
  have hsub : k + (s + 1) - (s + 1) = k := by omega
  rw [hsub]

private theorem cUnpairAux_tri_add (d s y : Nat) (hy : y ≤ s + d) :
    cUnpairAux (tri (s + d) - tri s + y) s = (s + d - y, y) := by
  induction d generalizing s with
  | zero =>
    have h0 : tri (s + 0) - tri s + y = y := by simp
    rw [h0, cUnpairAux, dite_eq_left (by omega)]
    simp
  | succ d ih =>
    have h1 : s + (d + 1) = (s + 1) + d := by omega
    have h2 : tri (s + 1) = tri s + s + 1 := tri_succ s
    have h3 : tri (s + 1) ≤ tri ((s + 1) + d) := tri_mono (by omega)
    have htri : tri (s + (d + 1)) - tri s + y =
        (tri ((s + 1) + d) - tri (s + 1) + y) + (s + 1) := by
      rw [h1]; omega
    rw [htri, cUnpairAux_step, ih (s + 1) (by omega), h1]

@[simp]
theorem cUnpair_cPair (x y : Nat) : cUnpair (cPair x y) = (x, y) := by
  unfold cUnpair cPair
  have h := cUnpairAux_tri_add (x + y) 0 y (by omega)
  simpa [tri_zero] using h

private theorem cPair_cUnpairAux (k s : Nat) :
    cPair (cUnpairAux k s).1 (cUnpairAux k s).2 = tri s + k := by
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    rw [cUnpairAux]
    if hk : k ≤ s then
      rw [dite_eq_left hk]
      simp only [cPair]
      have hsum : s - k + k = s := by omega
      rw [hsum]
    else
      rw [dite_eq_right hk]
      have hlt : k - (s + 1) < k := by omega
      rw [ih (k - (s + 1)) hlt (s + 1), tri_succ]
      omega

@[simp]
theorem cPair_cUnpair (n : Nat) : cPair (cUnpair n).1 (cUnpair n).2 = n := by
  have h := cPair_cUnpairAux n 0
  simpa [cUnpair, tri_zero] using h

theorem left_le_cPair (x y : Nat) : x ≤ cPair x y := by
  unfold cPair; have := le_tri (x + y); omega

theorem right_le_cPair (x y : Nat) : y ≤ cPair x y := by
  unfold cPair; omega

theorem cUnpair_fst_le (n : Nat) : (cUnpair n).1 ≤ n := by
  have h := left_le_cPair (cUnpair n).1 (cUnpair n).2
  rwa [cPair_cUnpair] at h

theorem cUnpair_snd_le (n : Nat) : (cUnpair n).2 ≤ n := by
  have h := right_le_cPair (cUnpair n).1 (cUnpair n).2
  rwa [cPair_cUnpair] at h

theorem cUnpair_dec_fst_lt {c : Nat} (hc : ¬ c < 4) : (cUnpair ((c - 4) / 4)).1 < c := by
  have := cUnpair_fst_le ((c - 4) / 4); omega

theorem cUnpair_dec_snd_lt {c : Nat} (hc : ¬ c < 4) : (cUnpair ((c - 4) / 4)).2 < c := by
  have := cUnpair_snd_le ((c - 4) / 4); omega

def cI (a b : Nat) : Nat := 4 * cPair a b + 4
def cQ (x a : Nat) : Nat := 4 * cPair a x + 5
def cM (a b : Nat) : Nat := 4 * cPair a b + 6
def cE (a b : Nat) : Nat := 4 * cPair a b + 7
abbrev cF : Nat := 2

theorem left_le_cI (a b : Nat) : a ≤ cI a b := by
  unfold cI; have := left_le_cPair a b; omega

theorem right_le_cI (a b : Nat) : b ≤ cI a b := by
  unfold cI; have := right_le_cPair a b; omega

theorem left_lt_cI (a b : Nat) : a < cI a b := by
  unfold cI; have := left_le_cPair a b; omega

theorem right_lt_cI (a b : Nat) : b < cI a b := by
  unfold cI; have := right_le_cPair a b; omega

theorem left_lt_cM (a b : Nat) : a < cM a b := by
  unfold cM; have := left_le_cPair a b; omega

theorem right_lt_cM (a b : Nat) : b < cM a b := by
  unfold cM; have := right_le_cPair a b; omega

theorem left_lt_cE (a b : Nat) : a < cE a b := by
  unfold cE; have := left_le_cPair a b; omega

theorem right_lt_cE (a b : Nat) : b < cE a b := by
  unfold cE; have := right_le_cPair a b; omega

theorem right_lt_cQ (x a : Nat) : x < cQ x a := by
  unfold cQ; have := right_le_cPair a x; omega

theorem body_lt_cQ (x a : Nat) : a < cQ x a := by
  unfold cQ; have := left_le_cPair a x; omega

theorem four_le_cI (a b : Nat) : 4 ≤ cI a b := by unfold cI; omega
theorem four_le_cQ (x a : Nat) : 4 ≤ cQ x a := by unfold cQ; omega
theorem four_le_cM (a b : Nat) : 4 ≤ cM a b := by unfold cM; omega
theorem four_le_cE (a b : Nat) : 4 ≤ cE a b := by unfold cE; omega

theorem cI_ne_cF (a b : Nat) : cI a b ≠ cF := by unfold cI; show _ ≠ 2; omega
theorem cQ_ne_cF (x a : Nat) : cQ x a ≠ cF := by unfold cQ; show _ ≠ 2; omega
theorem cM_ne_cF (a b : Nat) : cM a b ≠ cF := by unfold cM; show _ ≠ 2; omega
theorem cE_ne_cF (a b : Nat) : cE a b ≠ cF := by unfold cE; show _ ≠ 2; omega

/-- Every code `≥ 4` is exactly one of `cI`, `cQ`, `cM`, `cE` applied to its unpaired components. -/
theorem code_cases {c : Nat} (hc : ¬ c < 4) :
    ((c - 4) % 4 = 0 ∧ c = cI (cUnpair ((c - 4) / 4)).1 (cUnpair ((c - 4) / 4)).2) ∨
    ((c - 4) % 4 = 1 ∧ c = cQ (cUnpair ((c - 4) / 4)).2 (cUnpair ((c - 4) / 4)).1) ∨
    ((c - 4) % 4 = 2 ∧ c = cM (cUnpair ((c - 4) / 4)).1 (cUnpair ((c - 4) / 4)).2) ∨
    ((c - 4) % 4 = 3 ∧ c = cE (cUnpair ((c - 4) / 4)).1 (cUnpair ((c - 4) / 4)).2) := by
  have hre := cPair_cUnpair ((c - 4) / 4)
  have hdm := Nat.div_add_mod (c - 4) 4
  have hlt : (c - 4) % 4 < 4 := Nat.mod_lt _ (by decide)
  unfold cI cQ cM cE
  match h : (c - 4) % 4, hlt with
  | 0, _ => exact Or.inl ⟨rfl, by omega⟩
  | 1, _ => exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  | 2, _ => exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
  | 3, _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
  | n + 4, hn => exact absurd hn (by omega)

/-- Structural induction principle over codes (atoms `< 4` and the four tags). -/
theorem code_rec {P : Nat → Prop} (hatom : ∀ c, c < 4 → P c)
    (hI : ∀ a b, P a → P b → P (cI a b)) (hQ : ∀ x a, P a → P (cQ x a))
    (hM : ∀ a b, P (cM a b)) (hE : ∀ a b, P (cE a b)) : ∀ c, P c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    if hc : c < 4 then exact hatom c hc
    else
      have h1 := cUnpair_dec_fst_lt hc
      have h2 := cUnpair_dec_snd_lt hc
      rcases code_cases hc with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩
      · rw [he]; exact hI _ _ (ih _ h1) (ih _ h2)
      · rw [he]; exact hQ _ _ (ih _ h1)
      · rw [he]; exact hM _ _
      · rw [he]; exact hE _ _

private theorem dec_cI (a b : Nat) : (cI a b - 4) / 4 = cPair a b ∧ (cI a b - 4) % 4 = 0 := by
  unfold cI; constructor <;> omega
private theorem dec_cQ (x a : Nat) : (cQ x a - 4) / 4 = cPair a x ∧ (cQ x a - 4) % 4 = 1 := by
  unfold cQ; constructor <;> omega
private theorem dec_cM (a b : Nat) : (cM a b - 4) / 4 = cPair a b ∧ (cM a b - 4) % 4 = 2 := by
  unfold cM; constructor <;> omega
private theorem dec_cE (a b : Nat) : (cE a b - 4) / 4 = cPair a b ∧ (cE a b - 4) % 4 = 3 := by
  unfold cE; constructor <;> omega

private theorem not_lt4_cI (a b : Nat) : ¬ cI a b < 4 := by unfold cI; omega
private theorem not_lt4_cQ (x a : Nat) : ¬ cQ x a < 4 := by unfold cQ; omega
private theorem not_lt4_cM (a b : Nat) : ¬ cM a b < 4 := by unfold cM; omega
private theorem not_lt4_cE (a b : Nat) : ¬ cE a b < 4 := by unfold cE; omega

def cImpList : List Nat → Nat → Nat
  | [], φ => φ
  | a :: L, φ => cI a (cImpList L φ)

/-- Pure `natEq`-based variable occurrence predicate on raw codes (zero `Classical.choice`). -/
def cUsesVar (v : Nat) (c : Nat) : Bool :=
  if _hc : c < 4 then false
  else
    match (c - 4) % 4 with
    | 0 => cUsesVar v (cUnpair ((c - 4) / 4)).1 || cUsesVar v (cUnpair ((c - 4) / 4)).2
    | 1 => natEq v (cUnpair ((c - 4) / 4)).2 || cUsesVar v (cUnpair ((c - 4) / 4)).1
    | _ => natEq v (cUnpair ((c - 4) / 4)).1 || natEq v (cUnpair ((c - 4) / 4)).2
termination_by c
decreasing_by
  all_goals
    first
    | exact cUnpair_dec_fst_lt (by assumption)
    | exact cUnpair_dec_snd_lt (by assumption)

def cBoundIn (v : Nat) (c : Nat) : Bool :=
  if _hc : c < 4 then false
  else
    match (c - 4) % 4 with
    | 0 => cBoundIn v (cUnpair ((c - 4) / 4)).1 || cBoundIn v (cUnpair ((c - 4) / 4)).2
    | 1 => natEq v (cUnpair ((c - 4) / 4)).2 || cBoundIn v (cUnpair ((c - 4) / 4)).1
    | _ => false
termination_by c
decreasing_by
  all_goals
    first
    | exact cUnpair_dec_fst_lt (by assumption)
    | exact cUnpair_dec_snd_lt (by assumption)

/-- Pure-`{M'}` codes: no `E` tag, and atoms restricted to `0` (trivial theorem) and `cF = 2`. -/
def cPureMem (c : Nat) : Bool :=
  if _hc : c < 4 then natEq c 0 || natEq c 2
  else
    match (c - 4) % 4 with
    | 0 => cPureMem (cUnpair ((c - 4) / 4)).1 && cPureMem (cUnpair ((c - 4) / 4)).2
    | 1 => cPureMem (cUnpair ((c - 4) / 4)).1
    | 2 => true
    | _ => false
termination_by c
decreasing_by
  all_goals
    first
    | exact cUnpair_dec_fst_lt (by assumption)
    | exact cUnpair_dec_snd_lt (by assumption)

def cSubst (x y : Nat) (c : Nat) : Nat :=
  if _hc : c < 4 then c
  else
    match (c - 4) % 4 with
    | 0 => cI (cSubst x y (cUnpair ((c - 4) / 4)).1) (cSubst x y (cUnpair ((c - 4) / 4)).2)
    | 1 => if (cUnpair ((c - 4) / 4)).2 = x then c
        else cQ (cUnpair ((c - 4) / 4)).2 (cSubst x y (cUnpair ((c - 4) / 4)).1)
    | 2 => cM (if (cUnpair ((c - 4) / 4)).1 = x then y else (cUnpair ((c - 4) / 4)).1)
        (if (cUnpair ((c - 4) / 4)).2 = x then y else (cUnpair ((c - 4) / 4)).2)
    | _ => cE (if (cUnpair ((c - 4) / 4)).1 = x then y else (cUnpair ((c - 4) / 4)).1)
        (if (cUnpair ((c - 4) / 4)).2 = x then y else (cUnpair ((c - 4) / 4)).2)
termination_by c
decreasing_by
  all_goals
    first
    | exact cUnpair_dec_fst_lt (by assumption)
    | exact cUnpair_dec_snd_lt (by assumption)

/-! ### Simp Lemmas for `cUsesVar`, `cBoundIn`, `cPureMem`, `cSubst` -/

theorem cUsesVar_lt4 (v : Nat) {c : Nat} (hc : c < 4) : cUsesVar v c = false := by
  rw [cUsesVar, dite_eq_left hc]

theorem cUsesVar_cI (v a b : Nat) : cUsesVar v (cI a b) = (cUsesVar v a || cUsesVar v b) := by
  rw [cUsesVar, dite_eq_right (not_lt4_cI a b)]
  simp [(dec_cI a b).1, (dec_cI a b).2]

theorem cUsesVar_cQ (v x a : Nat) : cUsesVar v (cQ x a) = (natEq v x || cUsesVar v a) := by
  rw [cUsesVar, dite_eq_right (not_lt4_cQ x a)]
  simp [(dec_cQ x a).1, (dec_cQ x a).2]

theorem cUsesVar_cM (v a b : Nat) : cUsesVar v (cM a b) = (natEq v a || natEq v b) := by
  rw [cUsesVar, dite_eq_right (not_lt4_cM a b)]
  simp [(dec_cM a b).1, (dec_cM a b).2]

theorem cUsesVar_cE (v a b : Nat) : cUsesVar v (cE a b) = (natEq v a || natEq v b) := by
  rw [cUsesVar, dite_eq_right (not_lt4_cE a b)]
  simp [(dec_cE a b).1, (dec_cE a b).2]

theorem cUsesVar_cF (v : Nat) : cUsesVar v cF = false := cUsesVar_lt4 v (by decide)

theorem cBoundIn_lt4 (v : Nat) {c : Nat} (hc : c < 4) : cBoundIn v c = false := by
  rw [cBoundIn, dite_eq_left hc]

theorem cBoundIn_cI (v a b : Nat) : cBoundIn v (cI a b) = (cBoundIn v a || cBoundIn v b) := by
  rw [cBoundIn, dite_eq_right (not_lt4_cI a b)]
  simp [(dec_cI a b).1, (dec_cI a b).2]

theorem cBoundIn_cQ (v x a : Nat) : cBoundIn v (cQ x a) = (natEq v x || cBoundIn v a) := by
  rw [cBoundIn, dite_eq_right (not_lt4_cQ x a)]
  simp [(dec_cQ x a).1, (dec_cQ x a).2]

theorem cBoundIn_cM (v a b : Nat) : cBoundIn v (cM a b) = false := by
  rw [cBoundIn, dite_eq_right (not_lt4_cM a b)]
  simp [(dec_cM a b).2]

theorem cBoundIn_cE (v a b : Nat) : cBoundIn v (cE a b) = false := by
  rw [cBoundIn, dite_eq_right (not_lt4_cE a b)]
  simp [(dec_cE a b).2]

theorem cBoundIn_cF (v : Nat) : cBoundIn v cF = false := cBoundIn_lt4 v (by decide)

theorem cPureMem_cI (a b : Nat) : cPureMem (cI a b) = (cPureMem a && cPureMem b) := by
  rw [cPureMem, dite_eq_right (not_lt4_cI a b)]
  simp [(dec_cI a b).1, (dec_cI a b).2]

theorem cPureMem_cQ (x a : Nat) : cPureMem (cQ x a) = cPureMem a := by
  rw [cPureMem, dite_eq_right (not_lt4_cQ x a)]
  simp [(dec_cQ x a).1, (dec_cQ x a).2]

theorem cPureMem_cM (a b : Nat) : cPureMem (cM a b) = true := by
  rw [cPureMem, dite_eq_right (not_lt4_cM a b)]
  simp [(dec_cM a b).2]

theorem cPureMem_cE (a b : Nat) : cPureMem (cE a b) = false := by
  rw [cPureMem, dite_eq_right (not_lt4_cE a b)]
  simp [(dec_cE a b).2]

theorem cPureMem_cF : cPureMem cF = true := by
  rw [cPureMem, dite_eq_left (by decide)]; rfl

theorem cPureMem_zero : cPureMem 0 = true := by
  rw [cPureMem, dite_eq_left (by decide)]; rfl

theorem cPureMem_lt4 {c : Nat} (hc : c < 4) (hp : cPureMem c = true) : c = 0 ∨ c = 2 := by
  rw [cPureMem, dite_eq_left hc] at hp
  simp only [Bool.or_eq_true, natEq_eq_true] at hp
  exact hp

theorem cSubst_lt4 (x y : Nat) {c : Nat} (hc : c < 4) : cSubst x y c = c := by
  rw [cSubst, dite_eq_left hc]

theorem cSubst_cI (x y a b : Nat) : cSubst x y (cI a b) = cI (cSubst x y a) (cSubst x y b) := by
  rw [cSubst, dite_eq_right (not_lt4_cI a b)]
  simp [(dec_cI a b).1, (dec_cI a b).2]

theorem cSubst_cQ (x y z a : Nat) :
    cSubst x y (cQ z a) = if z = x then cQ z a else cQ z (cSubst x y a) := by
  rw [cSubst, dite_eq_right (not_lt4_cQ z a)]
  simp [(dec_cQ z a).1, (dec_cQ z a).2]

theorem cSubst_cM (x y a b : Nat) :
    cSubst x y (cM a b) = cM (if a = x then y else a) (if b = x then y else b) := by
  rw [cSubst, dite_eq_right (not_lt4_cM a b)]
  simp [(dec_cM a b).1, (dec_cM a b).2]

theorem cSubst_cE (x y a b : Nat) :
    cSubst x y (cE a b) = cE (if a = x then y else a) (if b = x then y else b) := by
  rw [cSubst, dite_eq_right (not_lt4_cE a b)]
  simp [(dec_cE a b).1, (dec_cE a b).2]

theorem cSubst_cF (x y : Nat) : cSubst x y cF = cF := cSubst_lt4 x y (by decide)

theorem cUsesVar_of_le {v c : Nat} (h : c ≤ v) : cUsesVar v c = false := by
  revert h
  refine code_rec (P := fun c => c ≤ v → cUsesVar v c = false) ?_ ?_ ?_ ?_ ?_ c
  · intro c hc _; exact cUsesVar_lt4 v hc
  · intro a b iha ihb h
    have ha := left_lt_cI a b; have hb := right_lt_cI a b
    rw [cUsesVar_cI, iha (by omega), ihb (by omega)]; rfl
  · intro x a iha h
    have hx := right_lt_cQ x a; have ha := body_lt_cQ x a
    rw [cUsesVar_cQ, iha (by omega), natEq_false_of_ne (by omega)]; rfl
  · intro a b h
    have ha := left_lt_cM a b; have hb := right_lt_cM a b
    rw [cUsesVar_cM, natEq_false_of_ne (by omega), natEq_false_of_ne (by omega)]; rfl
  · intro a b h
    have ha := left_lt_cE a b; have hb := right_lt_cE a b
    rw [cUsesVar_cE, natEq_false_of_ne (by omega), natEq_false_of_ne (by omega)]; rfl

theorem cBoundIn_eq_false_of_usesVar {v c : Nat} (h : cUsesVar v c = false) :
    cBoundIn v c = false := by
  revert h
  refine code_rec (P := fun c => cUsesVar v c = false → cBoundIn v c = false) ?_ ?_ ?_ ?_ ?_ c
  · intro c hc _; exact cBoundIn_lt4 v hc
  · intro a b iha ihb h
    rw [cUsesVar_cI, Bool.or_eq_false_iff] at h
    rw [cBoundIn_cI, iha h.1, ihb h.2]; rfl
  · intro x a iha h
    rw [cUsesVar_cQ, Bool.or_eq_false_iff] at h
    rw [cBoundIn_cQ, h.1, iha h.2]; rfl
  · intro a b _; exact cBoundIn_cM v a b
  · intro a b _; exact cBoundIn_cE v a b

theorem cPureMem_cSubst (x y : Nat) : ∀ c :
    Nat, cPureMem c = true → cPureMem (cSubst x y c) = true := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc hp; rw [cSubst_lt4 x y hc]; exact hp
  · intro a b iha ihb hp
    rw [cPureMem_cI, Bool.and_eq_true] at hp
    rw [cSubst_cI, cPureMem_cI, iha hp.1, ihb hp.2]; rfl
  · intro z a iha hp
    rw [cPureMem_cQ] at hp
    rw [cSubst_cQ]
    if hzx : z = x then
      rw [ite_eq_left hzx, cPureMem_cQ]; exact hp
    else
      rw [ite_eq_right hzx, cPureMem_cQ]; exact iha hp
  · intro a b _; rw [cSubst_cM]; exact cPureMem_cM _ _
  · intro a b hp; rw [cPureMem_cE] at hp; cases hp

theorem cBoundIn_cSubst (v x y : Nat) : ∀ c : Nat, cBoundIn v (cSubst x y c) = cBoundIn v c := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc; rw [cSubst_lt4 x y hc]
  · intro a b iha ihb; rw [cSubst_cI, cBoundIn_cI, cBoundIn_cI, iha, ihb]
  · intro z a iha
    rw [cSubst_cQ]
    if hzx : z = x then rw [ite_eq_left hzx]
    else rw [ite_eq_right hzx, cBoundIn_cQ, cBoundIn_cQ, iha]
  · intro a b; rw [cSubst_cM, cBoundIn_cM, cBoundIn_cM]
  · intro a b; rw [cSubst_cE, cBoundIn_cE, cBoundIn_cE]

private theorem ite_var_ne {a x y : Nat} (hxy : x ≠ y) : (if a = x then y else a) ≠ x := by
  if h : a = x then rw [ite_eq_left h]; exact Ne.symm hxy
  else rw [ite_eq_right h]; exact h

theorem cUsesVar_cSubst_self {x y : Nat} (hxy : x ≠ y) :
    ∀ c : Nat, cBoundIn x c = false → cUsesVar x (cSubst x y c) = false := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc _; rw [cSubst_lt4 x y hc]; exact cUsesVar_lt4 x hc
  · intro a b iha ihb hb
    rw [cBoundIn_cI, Bool.or_eq_false_iff] at hb
    rw [cSubst_cI, cUsesVar_cI, iha hb.1, ihb hb.2]; rfl
  · intro z a iha hb
    rw [cBoundIn_cQ, Bool.or_eq_false_iff, natEq_eq_false] at hb
    rw [cSubst_cQ, ite_eq_right (Ne.symm hb.1), cUsesVar_cQ, natEq_false_of_ne hb.1, iha hb.2]; rfl
  · intro a b _
    rw [cSubst_cM, cUsesVar_cM, natEq_false_of_ne (Ne.symm (ite_var_ne hxy)),
      natEq_false_of_ne (Ne.symm (ite_var_ne hxy))]; rfl
  · intro a b _
    rw [cSubst_cE, cUsesVar_cE, natEq_false_of_ne (Ne.symm (ite_var_ne hxy)),
      natEq_false_of_ne (Ne.symm (ite_var_ne hxy))]; rfl

private theorem ite_self (a x : Nat) : (if a = x then x else a) = a := by
  if h : a = x then rw [ite_eq_left h, h] else rw [ite_eq_right h]

theorem cSubst_self (x : Nat) : ∀ c : Nat, cSubst x x c = c := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc; exact cSubst_lt4 x x hc
  · intro a b iha ihb; rw [cSubst_cI, iha, ihb]
  · intro z a iha
    rw [cSubst_cQ]
    if hzx : z = x then rw [ite_eq_left hzx] else rw [ite_eq_right hzx, iha]
  · intro a b; rw [cSubst_cM, ite_self, ite_self]
  · intro a b; rw [cSubst_cE, ite_self, ite_self]

theorem cSubst_noop {x y : Nat} : ∀ c : Nat, cUsesVar x c = false → cSubst x y c = c := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc _; exact cSubst_lt4 x y hc
  · intro a b iha ihb h
    rw [cUsesVar_cI, Bool.or_eq_false_iff] at h
    rw [cSubst_cI, iha h.1, ihb h.2]
  · intro z a iha h
    rw [cUsesVar_cQ, Bool.or_eq_false_iff, natEq_eq_false] at h
    rw [cSubst_cQ, ite_eq_right (Ne.symm h.1), iha h.2]
  · intro a b h
    rw [cUsesVar_cM, Bool.or_eq_false_iff, natEq_eq_false, natEq_eq_false] at h
    rw [cSubst_cM, ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2)]
  · intro a b h
    rw [cUsesVar_cE, Bool.or_eq_false_iff, natEq_eq_false, natEq_eq_false] at h
    rw [cSubst_cE, ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2)]

private theorem ite_cancel {a x z : Nat} (h : a ≠ z) :
    (if (if a = x then z else a) = z then x else if a = x then z else a) = a := by
  if h1 : a = x then rw [ite_eq_left h1, ite_eq_left rfl, h1]
  else rw [ite_eq_right h1, ite_eq_right h]

theorem cSubst_cSubst_cancel {x z : Nat} :
    ∀ c : Nat, cUsesVar z c = false → cSubst z x (cSubst x z c) = c := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc _; rw [cSubst_lt4 x z hc, cSubst_lt4 z x hc]
  · intro a b iha ihb h
    rw [cUsesVar_cI, Bool.or_eq_false_iff] at h
    rw [cSubst_cI, cSubst_cI, iha h.1, ihb h.2]
  · intro w a iha h
    rw [cUsesVar_cQ, Bool.or_eq_false_iff, natEq_eq_false] at h
    rw [cSubst_cQ]
    if hwx : w = x then
      rw [ite_eq_left hwx]
      have huse : cUsesVar z (cQ w a) = false := by
        rw [cUsesVar_cQ, natEq_false_of_ne h.1, h.2]; rfl
      exact cSubst_noop _ huse
    else
      rw [ite_eq_right hwx, cSubst_cQ, ite_eq_right (Ne.symm h.1), iha h.2]
  · intro a b h
    rw [cUsesVar_cM, Bool.or_eq_false_iff, natEq_eq_false, natEq_eq_false] at h
    rw [cSubst_cM, cSubst_cM, ite_cancel (Ne.symm h.1), ite_cancel (Ne.symm h.2)]
  · intro a b h
    rw [cUsesVar_cE, Bool.or_eq_false_iff, natEq_eq_false, natEq_eq_false] at h
    rw [cSubst_cE, cSubst_cE, ite_cancel (Ne.symm h.1), ite_cancel (Ne.symm h.2)]

/-! ## 2. Exact `C_NEQ + G_B2` Calculus (Zero Axioms `[]`) -/

/-- `A16(a, d, h) := ∀h.(¬∀h.a → d) → (¬∀h.d → a)`. -/
def cAxA16 (a d h : Nat) : Nat :=
  cI (cQ h (cI (cI (cQ h a) cF) d)) (cI (cI (cQ h d) cF) a)

/-- `A5'(a, d, h) := ∀d.∀a.h → ∀a.∀d.h`. -/
def cAxA5' (a d h : Nat) : Nat := cI (cQ d (cQ a h)) (cQ a (cQ d h))

/-- `A2(d, h) := ¬∀h. E(d, h)` (`∃ h, d = h`). -/
def cAxA2 (d h : Nat) : Nat := cI (cQ h (cE d h)) cF

/-- `A7(a, d, h, u) := ((a → u) → d) → ((d → a) → (h → a))` (Łukasiewicz). -/
def cAxA7 (a d h u : Nat) : Nat := cI (cI (cI a u) d) (cI (cI d a) (cI h a))

/-- `VM(a, d, h) := M'(d, h) → ∀a. M'(d, h)`. -/
def cVMQ (a d h : Nat) : Nat := cI (cM d h) (cQ a (cM d h))

/-- `A34Q(a, d, h) := ((∀a.(M'(a,h) → M'(a,d))) → ¬∀a.(M'(h,a) → M'(d,a))) → E(d, h)`. -/
def cA34Q (a d h : Nat) : Nat :=
  cI (cI (cQ a (cI (cM a h) (cM a d))) (cI (cQ a (cI (cM h a) (cM d a))) cF)) (cE d h)

/-- Hull witness clause `B := ∀h.(a → ¬∀h.(a → M'(a, h)))`. -/
def cHB (a h : Nat) : Nat := cQ h (cI a (cI (cQ h (cI a (cM a h))) cF))

/-- `Sub := ∀a.(M'(h, a) → M'(d, a))`. -/
def cSubQ (a d h : Nat) : Nat := cQ a (cI (cM h a) (cM d a))

/-- `S := ∀d.(a → ¬∀d.(Sub → B))`. -/
def cHS (a d h : Nat) : Nat := cQ d (cI a (cI (cQ d (cI (cSubQ a d h) (cHB a h))) cF))

/-- `P := ∀h.(S → M'(a, h))`. -/
def cHP (a d h : Nat) : Nat := cQ h (cI (cHS a d h) (cM a h))

/-- `Core := ∀a.(B → ¬P)`. -/
def cCoreQ (a d h : Nat) : Nat := cQ a (cI (cHB a h) (cI (cHP a d h) cF))

/-- Gated hull axiom `G(a, d, h) := ¬(VM → (A34Q → Core))`. -/
def cAxG (a d h : Nat) : Nat := cI (cI (cVMQ a d h) (cI (cA34Q a d h) (cCoreQ a d h))) cF

/-- Exact `C_NEQ + G_B2` Hilbert calculus. -/
inductive CGB2Proof : Nat → Prop
  | ax0 : CGB2Proof 0
  | axA16 (a d h : Nat) : CGB2Proof (cAxA16 a d h)
  | axA5' (a d h : Nat) : CGB2Proof (cAxA5' a d h)
  | axA2 (d h : Nat) : CGB2Proof (cAxA2 d h)
  | axA7 (a d h u : Nat) (hu : u ≤ d) : CGB2Proof (cAxA7 a d h u)
  | axG (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) : CGB2Proof (cAxG a d h)
  | mp {a b : Nat} : CGB2Proof (cI a b) → CGB2Proof a → CGB2Proof b
  | gen (d : Nat) {a : Nat} : CGB2Proof a → CGB2Proof (cQ d a)

/-- Refutability (machine halting target): derivability of the atom `1`. -/
def CGB2Inconsistent : Prop := CGB2Proof 1

/-! ## 3. Constructive Łukasiewicz Propositional & Context Engine -/

-- The 35-step condensed detachment derivation (`gb2_luk1..32` below) encodes
-- Jan Łukasiewicz's (1948) single-axiom propositional proof following
-- Christoph Wernhard & Wolfgang Bibel (2023, *Investigations into Proof Structures*,
-- `arXiv:2304.12827`, `img4/gen_proptable_luk_02.tex`).
private theorem gb2_luk1 (v0 v1 v2 v3 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI (cI v2 v0) (cI v3 v0))) :=
  CGB2Proof.axA7 v0 v2 v3 v1 h0

private theorem gb2_luk2 (v0 v1 v2 v3 v4 : Nat) (h0 : v3 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) (cI v2 v1)) (cI v1 v3)) (cI v4 (cI v1 v3))) :=
  CGB2Proof.mp (gb2_luk1 (cI v1 v3) v0 (cI (cI v0 v1) (cI v2 v1)) v4
    (Nat.le_trans (left_le_cI v0 v1) (left_le_cI _ _))) (gb2_luk1 v1 v3 v0 v2 h0)

private theorem gb2_luk3 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v2 ≤ v3) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI (cI v3 v1) (cI v4 v1)))
      (cI v5 (cI (cI v3 v1) (cI v4 v1)))) :=
  CGB2Proof.mp (gb2_luk1 (cI (cI v3 v1) (cI v4 v1)) (cI v1 v2) (cI v0 (cI v1 v2)) v5
    (right_le_cI v0 (cI v1 v2))) (gb2_luk2 v3 v1 v4 v2 v0 h0)

private theorem gb2_luk4 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) v1) (cI v3 v1))) :=
  CGB2Proof.mp (gb2_luk3 (cI v1 0) v1 v2 (cI v1 v2) v3 v0 (right_le_cI v1 v2))
    (gb2_luk1 v1 0 (cI v1 v2) v3 (Nat.zero_le _))

private theorem gb2_luk5 (v0 v1 v2 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) v0) (cI v2 v0)) :=
  CGB2Proof.mp (gb2_luk4 0 v0 v1 v2) CGB2Proof.ax0

private theorem gb2_luk6 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v1 v2)) (cI v3 (cI v1 v2))) :=
  CGB2Proof.mp (gb2_luk1 (cI v1 v2) v1 (cI v0 v1) v3 (right_le_cI v0 v1)) (gb2_luk5 v1 v2 v0)

private theorem gb2_luk7 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 v1)) (cI v4 (cI v3 v1))) :=
  CGB2Proof.mp (gb2_luk1 (cI v3 v1) (cI v1 v2) (cI v0 (cI v1 v2)) v4
    (right_le_cI v0 (cI v1 v2))) (gb2_luk6 v3 v1 v2 v0)

private theorem gb2_luk8 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 (cI v2 v4))) (cI v5 (cI v3 (cI v2 v4)))) :=
  CGB2Proof.mp (gb2_luk1 (cI v3 (cI v2 v4)) (cI v1 v2) (cI v0 (cI v1 v2)) v5
    (right_le_cI v0 (cI v1 v2))) (gb2_luk7 v3 v2 v4 v1 v0)

private theorem gb2_luk9 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) v3) (cI v2 v3))) :=
  CGB2Proof.mp (gb2_luk8 (cI v3 0) v1 v2 (cI (cI v1 v2) v3) v3 v0)
    (gb2_luk1 v3 0 (cI v1 v2) v2 (Nat.zero_le _))

private theorem gb2_luk10 (v0 v1 v2 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI v1 v2)) :=
  CGB2Proof.mp (gb2_luk9 0 v0 v1 v2) CGB2Proof.ax0

private theorem gb2_luk11 (v0 v1 v2 : Nat) :
    CGB2Proof (cI v0 (cI (cI v0 v1) (cI v2 v1))) :=
  CGB2Proof.mp (gb2_luk10 (cI v1 0) v0 (cI (cI v0 v1) (cI v2 v1)))
    (gb2_luk1 v1 0 v0 v2 (Nat.zero_le _))

private theorem gb2_luk12 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) (cI v3 v2)) v0) (cI v4 v0)) :=
  CGB2Proof.mp (gb2_luk1 v0 v1 (cI (cI (cI v0 v1) v2) (cI v3 v2)) v4
    (Nat.le_trans (Nat.le_trans (right_le_cI v0 v1) (left_le_cI _ _)) (left_le_cI _ _)))
    (gb2_luk11 (cI v0 v1) v2 v3)

private theorem gb2_luk13 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI (cI (cI v1 v2) v3) (cI v4 v3))) (cI v5 (cI (cI (cI v1 v2) v3)
      (cI v4 v3)))) :=
  CGB2Proof.mp (gb2_luk1 (cI (cI (cI v1 v2) v3) (cI v4 v3)) v1 (cI v0 v1) v5
    (right_le_cI v0 v1)) (gb2_luk12 v1 v2 v3 v4 v0)

private theorem gb2_luk14 (v0 v1 v2 v3 v4 v5 v6 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3))) (cI v5 v1)) (cI v6 (cI v5 v1))) :=
  CGB2Proof.mp (gb2_luk1 (cI v5 v1) (cI (cI (cI v1 v2) v3) (cI v4 v3))
    (cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3))) v6
    (right_le_cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3)))) (gb2_luk13 v5 v1 v2 v3 v4 v0)

private theorem gb2_luk15 (v0 v1 v2 v3 v4 v5 v6 v7 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))))
      (cI v7 (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))))) :=
  CGB2Proof.mp (gb2_luk1 (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))) (cI v1 v2) (cI v0 (cI v1 v2)) v7
    (right_le_cI v0 (cI v1 v2))) (gb2_luk14 v3 v2 v4 v5 v6 v1 v0)

private theorem gb2_luk16 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) (cI v3 v4)) (cI (cI (cI v2 v5) v4) (cI v3 v4)))) :=
  CGB2Proof.mp (gb2_luk15 (cI (cI v3 v4) 0) v1 v2 (cI (cI v1 v2) (cI v3 v4)) v5 v4 v3 v0)
    (gb2_luk1 (cI v3 v4) 0 (cI v1 v2) (cI (cI v2 v5) v4) (Nat.zero_le _))

private theorem gb2_luk17 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v2 v3)) (cI (cI (cI v1 v4) v3) (cI v2 v3))) :=
  CGB2Proof.mp (gb2_luk16 0 v0 v1 v2 v3 v4) CGB2Proof.ax0

private theorem gb2_luk18 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v2 v3)) (cI (cI v0 v3) (cI v2 v3))) :=
  CGB2Proof.mp (gb2_luk17 (cI v3 0) v0 (cI v0 v3) (cI v2 v3) v1)
    (gb2_luk1 v3 0 v0 v2 (Nat.zero_le _))

private theorem gb2_luk19 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI v0 (cI v1 v2)) (cI (cI (cI v0 v3) v2) (cI v1 v2))) :=
  CGB2Proof.mp (gb2_luk18 v0 v3 (cI (cI v0 v3) v2) (cI v1 v2)) (gb2_luk11 (cI v0 v3) v2 v1)

private theorem gb2_luk20 (v0 v1 v2 v3 v4 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) v3) (cI v4 v0)) (cI (cI v2 v0) (cI v4 v0))) :=
  CGB2Proof.mp (gb2_luk19 (cI (cI v0 v1) v2) (cI v2 v0) (cI v4 v0) v3) (gb2_luk1 v0 v1 v2 v4 h0)

private theorem gb2_luk21 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) (cI v2 v1)) (cI (cI (cI v1 v3) v0) v4))
      (cI v5 (cI (cI (cI v1 v3) v0) v4))) :=
  CGB2Proof.mp (gb2_luk1 (cI (cI (cI v1 v3) v0) v4) (cI v2 v1) (cI (cI v0 v1) (cI v2 v1)) v5
    (right_le_cI (cI v0 v1) (cI v2 v1))) (gb2_luk20 v1 v3 v0 v4 v2 h0)

private theorem gb2_luk22 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤ cI v4 v2) (h1 : v5 ≤ v4) :
    CGB2Proof (cI v0 (cI (cI (cI (cI v1 v2) v3) (cI v4 v2)) (cI (cI (cI v2 v5) v4) (cI v1 v2)))) :=
  CGB2Proof.mp (gb2_luk21 (cI v4 v2) (cI v1 v2) (cI (cI v2 v5) v4) v3
    (cI (cI (cI v2 v5) v4) (cI v1 v2)) v0 h0)
    (gb2_luk21 v4 v2 v1 v5 (cI v1 v2) (cI (cI (cI v1 v2) v3) (cI v4 v2)) h1)

private theorem gb2_luk23 (v0 v1 v2 v3 v4 : Nat) (h0 : v2 ≤ cI v3 v1) (h1 : v4 ≤ v3) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI v3 v1)) (cI (cI (cI v1 v4) v3) (cI v0 v1))) :=
  CGB2Proof.mp (gb2_luk22 0 v0 v1 v2 v3 v4 h0 h1) CGB2Proof.ax0

private theorem gb2_luk24 (v0 v1 v2 v3 v4 : Nat) (h0 : v4 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI v3 v1)) (cI (cI (cI v1 v4) v0) (cI v3 v1))) :=
  CGB2Proof.mp (gb2_luk17 (cI (cI v3 v1) 0) (cI v0 v1) (cI (cI v1 v4) v0) (cI v3 v1) v2)
    (gb2_luk23 v3 v1 0 v0 v4 (Nat.zero_le _) h0)

private theorem gb2_luk25 (v0 v1 v2 v3 : Nat) (h0 : v2 ≤ v3) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) v3) (cI (cI v3 v1) (cI v0 v1))) :=
  CGB2Proof.mp (gb2_luk24 v3 (cI v0 v1) (cI v0 v1) (cI v3 v1) v2 h0) (gb2_luk18 v3 (cI v0 v1) v0 v1)

private theorem gb2_luk26 (v0 v1 : Nat) : CGB2Proof (cI v0 (cI v1 v1)) :=
  CGB2Proof.mp (gb2_luk6 (cI v1 0) v1 v1 v0) (gb2_luk5 v1 0 v1)

theorem gb2_cId (a : Nat) : CGB2Proof (cI a a) :=
  CGB2Proof.mp (gb2_luk26 0 a) CGB2Proof.ax0

private theorem gb2_luk28 (v0 v1 v2 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI (cI v2 v0) v0)) :=
  CGB2Proof.mp (gb2_luk24 v2 v0 v0 (cI v2 v0) v1 h0) (gb2_cId (cI (cI v2 v0) v0))

private theorem gb2_luk29 (v0 v1 : Nat) : CGB2Proof (cI v0 (cI (cI v0 v1) v1)) :=
  CGB2Proof.mp (gb2_luk10 (cI v1 0) v0 (cI (cI v0 v1) v1)) (gb2_luk28 v1 0 v0 (Nat.zero_le _))

private theorem gb2_luk30 (v0 v1 v2 : Nat) : CGB2Proof (cI (cI v0 v1) (cI (cI (cI v0 v2) v1) v1)) :=
  CGB2Proof.mp (gb2_luk18 v0 v2 (cI (cI v0 v2) v1) v1) (gb2_luk29 (cI v0 v2) v1)

private theorem gb2_luk31 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI (cI (cI v0 v3) v1) v1)) (cI (cI (cI v0 v3) v1) v1)) :=
  CGB2Proof.mp (gb2_luk30 (cI v0 v1) (cI (cI (cI v0 v3) v1) v1) v2) (gb2_luk30 v0 v1 v3)

private theorem gb2_luk32 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) v2) v3) (cI (cI v0 v2) v3)) :=
  CGB2Proof.mp (gb2_luk25 (cI v0 v2) v3 (cI (cI (cI v0 v1) v2) v2)
    (cI (cI (cI v0 v1) v2) v2) (Nat.le_refl _)) (gb2_luk31 v0 v2 v3 v1)

theorem gb2_cB (a b c : Nat) : CGB2Proof (cI (cI a b) (cI (cI b c) (cI a c))) :=
  CGB2Proof.mp (gb2_luk32 a c b (cI (cI b c) (cI a c))) (gb2_luk25 a c b b (Nat.le_refl _))

theorem gb2_cPeirce (a b : Nat) : CGB2Proof (cI (cI (cI a b) a) a) :=
  CGB2Proof.mp (gb2_luk30 a a b) (gb2_cId a)

theorem gb2_cK (a b : Nat) : CGB2Proof (cI a (cI b a)) :=
  CGB2Proof.mp (gb2_luk10 (cI 0 b) a (cI b a)) (gb2_luk10 0 b a)

theorem gb2_cComp {a b c : Nat} (hab : CGB2Proof (cI a b)) (hbc : CGB2Proof (cI b c)) :
    CGB2Proof (cI a c) :=
  CGB2Proof.mp (CGB2Proof.mp (gb2_cB a b c) hab) hbc

theorem gb2_cSwap (a b c : Nat) : CGB2Proof (cI (cI a (cI b c)) (cI b (cI a c))) :=
  gb2_cComp (gb2_cB a (cI b c) c) (CGB2Proof.mp (gb2_cB b (cI (cI b c) c) (cI a c)) (gb2_luk29 b c))

theorem gb2_cB' (a b c : Nat) : CGB2Proof (cI (cI b c) (cI (cI a b) (cI a c))) :=
  CGB2Proof.mp (gb2_cSwap (cI a b) (cI b c) (cI a c)) (gb2_cB a b c)

theorem gb2_cContr (a b : Nat) : CGB2Proof (cI (cI a (cI a b)) (cI a b)) :=
  gb2_cComp (CGB2Proof.mp
    (gb2_cB (cI (cI a b) a) a (cI a b)) (gb2_cPeirce a b)) (gb2_cPeirce (cI a b) a)

theorem gb2_cS (a b c : Nat) : CGB2Proof (cI (cI a (cI b c)) (cI (cI a b) (cI a c))) :=
  gb2_cComp
    (CGB2Proof.mp (gb2_cB' a (cI b c) (cI (cI a b) (cI a c))) (gb2_cB' a b c))
    (gb2_cComp (gb2_cSwap a (cI a b) (cI a c))
      (CGB2Proof.mp (gb2_cB' (cI a b) (cI a (cI a c)) (cI a c)) (gb2_cContr a c)))

/-- Ex falso `cF → x` from `A16` (instantiated at the theorem `T := cF → cF`). -/
theorem gb2_cExFalso (x : Nat) : CGB2Proof (cI cF x) := by
  let T := cI cF cF
  have h1 : CGB2Proof (cI (cI (cQ 0 x) cF) T) := CGB2Proof.mp (gb2_cK T _) (gb2_cId cF)
  have h2 : CGB2Proof (cI (cI (cQ 0 T) cF) x) :=
    CGB2Proof.mp (CGB2Proof.axA16 x T 0) (CGB2Proof.gen 0 h1)
  exact gb2_cComp (gb2_cK cF (cQ 0 T)) h2

/-- `cF = 2` refutes to the machine's halting atom `1` (`EFQ(1)`). -/
theorem cgb2Inconsistent_of_cF (h : CGB2Proof cF) : CGB2Inconsistent :=
  CGB2Proof.mp (gb2_cExFalso 1) h

theorem gb2_cDne (x : Nat) : CGB2Proof (cI (cI (cI x cF) cF) x) :=
  gb2_cComp (CGB2Proof.mp (gb2_cB' (cI x cF) cF x) (gb2_cExFalso x)) (gb2_cPeirce x cF)

abbrev cGB2ProvL (L : List Nat) (φ : Nat) : Prop := CGB2Proof (cImpList L φ)

theorem cGB2ProvL_of_proof {L : List Nat} {φ : Nat} (h : CGB2Proof φ) : cGB2ProvL L φ := by
  induction L with
  | nil => exact h
  | cons a _ ih => exact CGB2Proof.mp (gb2_cK _ a) ih

theorem cGB2ProvL_head (a : Nat) (L : List Nat) : cGB2ProvL (a :: L) a := by
  induction L with
  | nil => exact gb2_cId a
  | cons b L ih => exact CGB2Proof.mp (gb2_cSwap b a (cImpList L a)) (CGB2Proof.mp (gb2_cK _ b) ih)

theorem cGB2ProvL_tail {a : Nat} {L : List Nat} {φ : Nat} (h : cGB2ProvL L φ) :
    cGB2ProvL (a :: L) φ :=
  CGB2Proof.mp (gb2_cK _ a) h

theorem cGB2ProvL_mem {L : List Nat} {φ : Nat} (h : φ ∈ L) : cGB2ProvL L φ := by
  induction L with
  | nil => cases h
  | cons a L ih =>
    cases h with
    | head => exact cGB2ProvL_head φ L
    | tail _ hmem => exact cGB2ProvL_tail (ih hmem)

private theorem cGB2ImpList_mp (L : List Nat) (a b : Nat) :
    CGB2Proof (cI (cImpList L (cI a b)) (cI (cImpList L a) (cImpList L b))) := by
  induction L with
  | nil => exact gb2_cId (cI a b)
  | cons y L ih =>
    exact gb2_cComp (CGB2Proof.mp (gb2_cB' y _ _) ih) (gb2_cS y (cImpList L a) (cImpList L b))

theorem cGB2ProvL_mp {L : List Nat} {a b : Nat} (h1 : cGB2ProvL L (cI a b)) (h2 : cGB2ProvL L a) :
    cGB2ProvL L b :=
  CGB2Proof.mp (CGB2Proof.mp (cGB2ImpList_mp L a b) h1) h2

private theorem cGB2ImpList_push_in (a : Nat) (L : List Nat) (b : Nat) :
    CGB2Proof (cI (cI a (cImpList L b)) (cImpList L (cI a b))) := by
  induction L with
  | nil => exact gb2_cId (cI a b)
  | cons x L ih => exact gb2_cComp (gb2_cSwap a x (cImpList L b)) (CGB2Proof.mp (gb2_cB' x _ _) ih)

theorem cGB2ProvL_imp_intro {L : List Nat} {a b : Nat} (h : cGB2ProvL (a :: L) b) :
    cGB2ProvL L (cI a b) :=
  CGB2Proof.mp (cGB2ImpList_push_in a L b) h

theorem cGB2ProvL_imp_elim {L : List Nat} {a b : Nat} (h : cGB2ProvL L (cI a b)) :
    cGB2ProvL (a :: L) b :=
  cGB2ProvL_mp (cGB2ProvL_tail h) (cGB2ProvL_head a L)

theorem cGB2ProvL_mono {L₁ L₂ : List Nat} {φ : Nat} (hsub : ∀ x ∈ L₁, x ∈ L₂) (h : cGB2ProvL L₁ φ) :
    cGB2ProvL L₂ φ := by
  induction L₁ generalizing φ with
  | nil => exact cGB2ProvL_of_proof h
  | cons a L₁ ih =>
    have h1 : cGB2ProvL L₂ (cI a φ) :=
      ih (fun x hx => hsub x (List.Mem.tail a hx)) (cGB2ProvL_imp_intro h)
    exact cGB2ProvL_mp h1 (cGB2ProvL_mem (hsub a (List.Mem.head _)))


/-- Double-negation introduction `x → ¬¬x`. -/
theorem gb2_cDni (x : Nat) : CGB2Proof (cI x (cI (cI x cF) cF)) := gb2_luk29 x cF

/-! ## 4. Quantifier, Equality, and `G` Hilbert Completeness -/

/-! ### 4.1 Quantifier basics from `A16`, `A5'`, `A2` -/

theorem gb2_cAxA16 (a d h : Nat) :
    CGB2Proof (cI (cQ d (cI (cI (cQ d a) cF) h)) (cI (cI (cQ d h) cF) a)) :=
  CGB2Proof.axA16 a h d

theorem gb2_cAxA6 (d h : Nat) : CGB2Proof (cI (cI (cQ d (cI (cQ d h) cF)) cF) h) :=
  CGB2Proof.mp (gb2_cAxA16 h d (cI (cQ d h) cF)) (CGB2Proof.gen d (gb2_cId (cI (cQ d h) cF)))

theorem gb2_cRM (d X Y : Nat) (hXY : CGB2Proof (cI X Y)) : CGB2Proof (cI (cQ d X) (cQ d Y)) := by
  let arg := cI (cQ d X) cF
  have hst1 : CGB2Proof (cI (cI (cQ d arg) cF) Y) := gb2_cComp (gb2_cAxA6 d X) hXY
  have hcontra : CGB2Proof (cI (cI (cQ d Y) cF) arg) :=
    CGB2Proof.mp (gb2_cAxA16 arg d Y) (CGB2Proof.gen d hst1)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne (cQ d Y)))
    (cGB2ProvL_imp_intro ?_))
  exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hcontra) (cGB2ProvL_head _ _))
    (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))

theorem gb2_cAxA1 (a d h : Nat) : CGB2Proof (cI (cQ d a) (cI (cQ d (cI a h)) (cQ d h))) := by
  let arg := cI (cQ d a) (cI (cQ d (cI a h)) cF)
  have ht1 : CGB2Proof (cI (cI a cF) (cQ d (cI (cQ d a) cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne _))
      (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA6 d a)) (cGB2ProvL_head _ _))
  have hrm1 : CGB2Proof (cI (cQ d (cI (cQ d a) cF)) (cQ d arg)) := by
    refine gb2_cRM d (cI (cQ d a) cF) arg ?_
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (a := cQ d a) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
  have hbr1 : CGB2Proof (cI (cI a cF) (cQ d arg)) := gb2_cComp ht1 hrm1
  have ht3 : CGB2Proof (cI (cI (cI a h) cF) (cQ d (cI (cQ d (cI a h)) cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne _))
      (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA6 d (cI a h))) (cGB2ProvL_head _ _))
  have hrm2 : CGB2Proof (cI (cQ d (cI (cQ d (cI a h)) cF)) (cQ d arg)) :=
    gb2_cRM d (cI (cQ d (cI a h)) cF) arg (gb2_cK (cI (cQ d (cI a h)) cF) (cQ d a))
  have hbr2 : CGB2Proof (cI (cI (cI a h) cF) (cQ d arg)) := gb2_cComp ht3 hrm2
  have hant : CGB2Proof (cI (cI (cQ d arg) cF) h) := by
    refine @cGB2ProvL_imp_intro [] _ _ ?_
    have ha : cGB2ProvL [cI (cQ d arg) cF] a :=
      cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne a))
        (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
          (cGB2ProvL_mp (cGB2ProvL_of_proof hbr1) (cGB2ProvL_head _ _))))
    have hah : cGB2ProvL [cI (cQ d arg) cF] (cI a h) :=
      cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne (cI a h)))
        (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
          (cGB2ProvL_mp (cGB2ProvL_of_proof hbr2) (cGB2ProvL_head _ _))))
    exact cGB2ProvL_mp hah ha
  have hr0 : CGB2Proof (cI (cI (cQ d h) cF) arg) :=
    CGB2Proof.mp (gb2_cAxA16 arg d h) (CGB2Proof.gen d hant)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_of_proof
    (gb2_cDne (cQ d h)))
    (cGB2ProvL_imp_intro ?_)))
  exact cGB2ProvL_mp
    (cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hr0) (cGB2ProvL_head _ _))
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))

theorem cGB2ProvL_gen_list (d : Nat) {L : List Nat} {φ : Nat} (h : cGB2ProvL L φ) :
    cGB2ProvL (L.map (cQ d)) (cQ d φ) := by
  induction L generalizing φ with
  | nil => exact CGB2Proof.gen d h
  | cons a _ ih =>
    have h1 := ih (cGB2ProvL_imp_intro h)
    exact cGB2ProvL_imp_elim
      (cGB2ProvL_mp (cGB2ProvL_of_proof (CGB2Proof.mp (gb2_cSwap (cQ d a) (cQ d (cI a φ)) (cQ d φ))
        (gb2_cAxA1 a d φ))) h1)

/-- Discharge a `cQ v`-mapped context whose members are all vacuous in `v`. -/
theorem cGB2ProvL_discharge (v : Nat) : ∀ (L : List Nat) (ψ : Nat),
    (∀ c ∈ L, CGB2Proof (cI c (cQ v c))) → cGB2ProvL (L.map (cQ v)) ψ → cGB2ProvL L ψ
  | [], _, _, h => h
  | a :: L, ψ, hL, h => by
    have h1 : cGB2ProvL L (cI (cQ v a) ψ) :=
      cGB2ProvL_discharge v L _ (fun c hc => hL c (List.Mem.tail _ hc)) (cGB2ProvL_imp_intro h)
    exact cGB2ProvL_mp (cGB2ProvL_tail h1)
      (cGB2ProvL_mp (cGB2ProvL_of_proof (hL a (List.Mem.head _))) (cGB2ProvL_head a L))

/-- Generalization over a context that is vacuous in the generalized variable. -/
theorem cGB2ProvL_gen_vac (v : Nat) {L : List Nat} {φ : Nat}
    (hL : ∀ c ∈ L, CGB2Proof (cI c (cQ v c))) (h : cGB2ProvL L φ) : cGB2ProvL L (cQ v φ) :=
  cGB2ProvL_discharge v L _ hL (cGB2ProvL_gen_list v h)

theorem gb2_cDomainD (x : Nat) : CGB2Proof (cI (cQ x cF) cF) :=
  gb2_cComp (gb2_cRM x cF (cE 0 x) (gb2_cExFalso (cE 0 x))) (CGB2Proof.axA2 0 x)

/-! ### 4.2 Conjunction combinators (`cAnd a b := ¬(a → ¬b)`) -/

def cAnd (a b : Nat) : Nat := cI (cI a (cI b cF)) cF
def cIff (a b : Nat) : Nat := cAnd (cI a b) (cI b a)

theorem gb2_cAnd_intro {L : List Nat} {a b : Nat}
    (ha : cGB2ProvL L a) (hb : cGB2ProvL L b) : cGB2ProvL L (cAnd a b) :=
  cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_head _ _) (cGB2ProvL_tail ha))
    (cGB2ProvL_tail hb))

theorem gb2_cAnd_left {L : List Nat} {a b : Nat} (h : cGB2ProvL L (cAnd a b)) : cGB2ProvL L a :=
  cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne a))
    (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_tail h)
      (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cExFalso (cI b cF)))
        (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) (cGB2ProvL_head _ _))))))

theorem gb2_cAnd_right {L : List Nat} {a b : Nat} (h : cGB2ProvL L (cAnd a b)) : cGB2ProvL L b :=
  cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne b))
    (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_tail h)
      (cGB2ProvL_imp_intro (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))))))

theorem gb2_cAnd_elimL (a b : Nat) : CGB2Proof (cI (cAnd a b) a) :=
  @cGB2ProvL_imp_intro [] (cAnd a b) a (gb2_cAnd_left (b := b) (cGB2ProvL_head (cAnd a b) []))

theorem gb2_cAnd_elimR (a b : Nat) : CGB2Proof (cI (cAnd a b) b) :=
  @cGB2ProvL_imp_intro [] (cAnd a b) b (gb2_cAnd_right (a := a) (cGB2ProvL_head (cAnd a b) []))

theorem gb2_cAnd_intro2 (a b : Nat) : CGB2Proof (cI a (cI b (cAnd a b))) :=
  @cGB2ProvL_imp_intro [] a _ (cGB2ProvL_imp_intro (gb2_cAnd_intro
    (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) (cGB2ProvL_head b [a])))

/-! ### 4.3 Extraction of `VM`, `A34Q`, and `¬Core` from the gated `G` -/

theorem gb2_cVM (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    CGB2Proof (cI (cM d h) (cQ a (cM d h))) := by
  let VM := cVMQ a d h
  let R := cI (cA34Q a d h) (cCoreQ a d h)
  have hG : CGB2Proof (cI (cI VM R) cF) := CGB2Proof.axG a d h had hah
  have h1 : CGB2Proof (cI (cI VM cF) (cI VM R)) := CGB2Proof.mp (gb2_cB' VM cF R) (gb2_cExFalso R)
  exact CGB2Proof.mp (gb2_cDne VM) (gb2_cComp h1 hG)

theorem gb2_cA34Q (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) : CGB2Proof (cA34Q a d h) := by
  let VM := cVMQ a d h
  let A := cA34Q a d h
  let H := cCoreQ a d h
  have hG : CGB2Proof (cI (cI VM (cI A H)) cF) := CGB2Proof.axG a d h had hah
  have h1 : CGB2Proof (cI (cI A cF) (cI VM (cI A H))) :=
    gb2_cComp (CGB2Proof.mp (gb2_cB' A cF H) (gb2_cExFalso H)) (gb2_cK (cI A H) VM)
  exact CGB2Proof.mp (gb2_cDne A) (gb2_cComp h1 hG)

theorem gb2_cHull (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    CGB2Proof (cI (cCoreQ a d h) cF) := by
  let VM := cVMQ a d h
  let A := cA34Q a d h
  let H := cCoreQ a d h
  have hG : CGB2Proof (cI (cI VM (cI A H)) cF) := CGB2Proof.axG a d h had hah
  have h1 : CGB2Proof (cI H (cI VM (cI A H))) := gb2_cComp (gb2_cK H A) (gb2_cK (cI A H) VM)
  exact gb2_cComp h1 hG

/-! ### 4.4 Vacuous quantification for pure-`{M'}` codes -/

theorem gb2_cImp_vacQuant (v a b : Nat)
    (ha : CGB2Proof (cI a (cQ v a))) (hb : CGB2Proof (cI b (cQ v b))) :
    CGB2Proof (cI (cI a b) (cQ v (cI a b))) := by
  have hb_to : CGB2Proof (cI b (cQ v (cI a b))) :=
    gb2_cComp hb (gb2_cRM v b (cI a b) (gb2_cK b a))
  have hna_to : CGB2Proof (cI (cI a cF) (cQ v (cI a b))) := by
    have h1 := gb2_cComp (CGB2Proof.mp (gb2_cB _ a cF) (gb2_cAxA6 v a))
      (gb2_cDne (cQ v (cI (cQ v a) cF)))
    have h2 := gb2_cComp (CGB2Proof.mp (gb2_cB a (cQ v a) cF) ha)
      (CGB2Proof.mp (gb2_cB' a cF b) (gb2_cExFalso b))
    exact gb2_cComp h1 (gb2_cRM v (cI (cQ v a) cF) (cI a b) h2)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne (cQ v (cI a b))))
    (cGB2ProvL_imp_intro ?_))
  have hnb : cGB2ProvL [cI (cQ v (cI a b)) cF, cI a b] (cI b cF) :=
    cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof hb_to) (cGB2ProvL_head b _)))
  have ha' : cGB2ProvL [cI (cQ v (cI a b)) cF, cI a b] a :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne a))
      (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
        (cGB2ProvL_mp (cGB2ProvL_of_proof hna_to) (cGB2ProvL_head _ _))))
  exact cGB2ProvL_mp hnb (cGB2ProvL_mp (a := a) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
    ha')

theorem gb2_cVacQuant (v : Nat) :
    ∀ φ : Nat, cPureMem φ = true → cUsesVar v φ = false → CGB2Proof (cI φ (cQ v φ)) := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc hp _
    rcases cPureMem_lt4 hc hp with rfl | rfl
    · exact CGB2Proof.mp (gb2_cK (cQ v 0) 0) (CGB2Proof.gen v CGB2Proof.ax0)
    · exact gb2_cExFalso _
  · intro a b iha ihb hp hv
    rw [cPureMem_cI, Bool.and_eq_true] at hp
    rw [cUsesVar_cI, Bool.or_eq_false_iff] at hv
    exact gb2_cImp_vacQuant v a b (iha hp.1 hv.1) (ihb hp.2 hv.2)
  · intro z a iha hp hv
    rw [cPureMem_cQ] at hp
    rw [cUsesVar_cQ, Bool.or_eq_false_iff] at hv
    exact gb2_cComp (gb2_cRM z a (cQ v a) (iha hp hv.2)) (CGB2Proof.axA5' v z a)
  · intro a b _ hv
    rw [cUsesVar_cM, Bool.or_eq_false_iff, natEq_eq_false, natEq_eq_false] at hv
    exact gb2_cVM v a b hv.1 hv.2
  · intro a b hp; rw [cPureMem_cE] at hp; cases hp

theorem gb2_cVacQuant_neg (v ψ : Nat) (hp : cPureMem ψ = true) (hv : cUsesVar v ψ = false) :
    CGB2Proof (cI (cI ψ cF) (cQ v (cI ψ cF))) :=
  gb2_cImp_vacQuant v ψ cF (gb2_cVacQuant v ψ hp hv) (gb2_cExFalso (cQ v cF))

/-! ### 4.5 Self-instantiation `T : ∀x.ψ → ψ` for pure-`{M'}` codes (via the `G` hull) -/

private theorem gb2_cT_aux (x ψ φ : Nat) (hpφ : cPureMem φ = true) (hx : φ ≠ x)
    (h1 : CGB2Proof (cI ψ (cI φ cF))) (h2 : CGB2Proof (cI (cI ψ cF) φ)) :
    CGB2Proof (cI (cQ x ψ) ψ) := by
  let bin := cQ x (cI φ (cM φ x))
  let X := cI φ (cI bin cF)
  let B := cQ x X
  let P := cHP φ (φ + 1) x
  have s1 : CGB2Proof (cI (cQ x (cI φ cF)) bin) :=
    gb2_cRM x (cI φ cF) (cI φ (cM φ x)) (CGB2Proof.mp
      (gb2_cB' φ cF (cM φ x)) (gb2_cExFalso (cM φ x)))
  have s2 : cGB2ProvL [φ, cQ x (cI φ cF)] (cI X cF) := by
    refine cGB2ProvL_imp_intro ?_
    have hnb : cGB2ProvL [X, φ, cQ x (cI φ cF)] (cI bin cF) :=
      cGB2ProvL_mp (cGB2ProvL_head _ _) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
    have hb : cGB2ProvL [X, φ, cQ x (cI φ cF)] bin :=
      cGB2ProvL_mp (cGB2ProvL_of_proof s1) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.head _))))
    exact cGB2ProvL_mp hnb hb
  have s3 : CGB2Proof (cI (cI X cF) (cQ x (cI B cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne _))
      (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA6 x X)) (cGB2ProvL_head _ _))
  have s34 : CGB2Proof (cI (cI X cF) (cQ x (cI B (cI P cF)))) :=
    gb2_cComp s3 (gb2_cRM x (cI B cF) (cI B (cI P cF)) (CGB2Proof.mp
      (gb2_cB' B cF (cI P cF)) (gb2_cExFalso _)))
  have s14 : cGB2ProvL [φ, cQ x (cI φ cF)] (cQ x (cI B (cI P cF))) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof s34) s2
  have hvac : ∀ c ∈ [φ, cQ x (cI φ cF)], CGB2Proof (cI c (cQ φ c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact gb2_cVacQuant c c hpφ (cUsesVar_of_le (Nat.le_refl c))
    · refine gb2_cVacQuant φ _ ?_ ?_
      · rw [cPureMem_cQ, cPureMem_cI, hpφ, cPureMem_cF]; rfl
      · rw [cUsesVar_cQ, cUsesVar_cI, cUsesVar_of_le (Nat.le_refl φ), cUsesVar_cF,
          natEq_false_of_ne hx]
        rfl
  have s15 : cGB2ProvL [φ, cQ x (cI φ cF)] (cQ φ (cQ x (cI B (cI P cF)))) :=
    cGB2ProvL_gen_vac φ hvac s14
  have s16 : cGB2ProvL [φ, cQ x (cI φ cF)] (cQ x (cCoreQ φ (φ + 1) x)) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (CGB2Proof.axA5' x φ (cI B (cI P cF)))) s15
  have hG : CGB2Proof (cQ x (cI (cCoreQ φ (φ + 1) x) cF)) :=
    CGB2Proof.gen x (gb2_cHull φ (φ + 1) x (by omega) hx)
  have hQF : cGB2ProvL [φ, cQ x (cI φ cF)] (cQ x cF) :=
    cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA1 _ x cF)) s16) (cGB2ProvL_of_proof hG)
  have hF : cGB2ProvL [φ, cQ x (cI φ cF)] cF :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDomainD x)) hQF
  have hF' : CGB2Proof (cI (cQ x (cI φ cF)) (cI φ cF)) :=
    cGB2ProvL_imp_intro (cGB2ProvL_imp_intro hF)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne ψ))
    (cGB2ProvL_imp_intro ?_))
  have hqn : cGB2ProvL [cI ψ cF, cQ x ψ] (cQ x (cI φ cF)) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cRM x ψ (cI φ cF) h1)) (cGB2ProvL_mem (List.Mem.tail _
      (List.Mem.head _)))
  have ha : cGB2ProvL [cI ψ cF, cQ x ψ] φ :=
    cGB2ProvL_mp (cGB2ProvL_of_proof h2) (cGB2ProvL_head _ _)
  exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hF') hqn) ha

/-- Self-instantiation `∀x.ψ → ψ` for every pure-`{M'}` code `ψ`. -/
theorem gb2_cT (x ψ : Nat) (hp : cPureMem ψ = true) : CGB2Proof (cI (cQ x ψ) ψ) := by
  have hpn : cPureMem (cI ψ cF) = true := by rw [cPureMem_cI, hp, cPureMem_cF]; rfl
  if hx : cI ψ cF = x then
    have hp3 : cPureMem (cI (cI (cI ψ cF) cF) cF) = true := by
      rw [cPureMem_cI, cPureMem_cI, hpn, cPureMem_cF]; rfl
    have hne : cI (cI (cI ψ cF) cF) cF ≠ x := by
      have := left_lt_cI (cI (cI ψ cF) cF) cF; have := left_lt_cI (cI ψ cF) cF; omega
    exact gb2_cT_aux x ψ _ hp3 hne (gb2_cComp (gb2_cDni ψ) (gb2_cDni (cI (cI ψ cF) cF)))
      (gb2_cDni (cI ψ cF))
  else
    exact gb2_cT_aux x ψ (cI ψ cF) hpn hx (gb2_cDni ψ) (gb2_cId _)

/-! ### 4.6 Gated atomic transports from `A34Q` -/

/-- `¬E(d,h) → (M'(a,h) → M'(a,d))` for `a ∉ {d, h}`. -/
theorem gb2_cA3f (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    CGB2Proof (cI (cI (cE d h) cF) (cI (cM a h) (cM a d))) := by
  let Sub := cQ a (cI (cM a h) (cM a d))
  let SubL := cQ a (cI (cM h a) (cM d a))
  have hA : CGB2Proof (cI (cI Sub (cI SubL cF)) (cE d h)) := gb2_cA34Q a d h had hah
  have hsub : CGB2Proof (cI (cI (cE d h) cF) Sub) := by
    refine @cGB2ProvL_imp_intro [] _ _ ?_
    refine gb2_cAnd_left (b := SubL) ?_
    exact cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof hA) (cGB2ProvL_head _ _)))
  have hT := gb2_cT a (cI (cM a h) (cM a d)) (by rw [cPureMem_cI, cPureMem_cM, cPureMem_cM]; rfl)
  exact gb2_cComp hsub hT

/-- `¬E(d,h) → (M'(h,a) → M'(d,a))` for `a ∉ {d, h}`. -/
theorem gb2_cA4f (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    CGB2Proof (cI (cI (cE d h) cF) (cI (cM h a) (cM d a))) := by
  let Sub := cQ a (cI (cM a h) (cM a d))
  let SubL := cQ a (cI (cM h a) (cM d a))
  have hA : CGB2Proof (cI (cI Sub (cI SubL cF)) (cE d h)) := gb2_cA34Q a d h had hah
  have hsub : CGB2Proof (cI (cI (cE d h) cF) SubL) := by
    refine @cGB2ProvL_imp_intro [] _ _ ?_
    refine gb2_cAnd_right (a := Sub) ?_
    exact cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof hA) (cGB2ProvL_head _ _)))
  have hT := gb2_cT a (cI (cM h a) (cM d a)) (by rw [cPureMem_cI, cPureMem_cM, cPureMem_cM]; rfl)
  exact gb2_cComp hsub hT


/-! ### 4.7 Membership-style view: `cMt p q := ¬M'(q, p)` (`p ∈ q`) -/

/-- Positive membership `p ∈ q` as the code `¬M'(q, p)`. -/
def cMt (p q : Nat) : Nat := cI (cM q p) cF

theorem cPureMem_cMt (p q : Nat) : cPureMem (cMt p q) = true := by
  rw [cMt, cPureMem_cI, cPureMem_cM, cPureMem_cF]; rfl

theorem cUsesVar_cMt (v p q : Nat) : cUsesVar v (cMt p q) = (natEq v q || natEq v p) := by
  rw [cMt, cUsesVar_cI, cUsesVar_cM, cUsesVar_cF, Bool.or_false]

/-- Contraposition `(a → b) → (¬b → ¬a)`. -/
theorem gb2_cContra (a b : Nat) : CGB2Proof (cI (cI a b) (cI (cI b cF) (cI a cF))) := gb2_cB a b cF

/-- Contraposition of negations `(¬a → ¬b) → (b → a)`. -/
theorem gb2_cContraN (a b : Nat) : CGB2Proof (cI (cI (cI a cF) (cI b cF)) (cI b a)) := by
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  refine cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne a)) (cGB2ProvL_imp_intro ?_)
  exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.head _))))
    (cGB2ProvL_head _ _)) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))

/-- Template `A3_fwd(a,d,h)`: `¬E(h,d) → (a ∈ h → a ∈ d)` for `a ∉ {d, h}`. -/
theorem t_A3f (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    CGB2Proof (cI (cI (cE h d) cF) (cI (cMt a h) (cMt a d))) :=
  gb2_cComp (gb2_cA4f a h d hah had) (gb2_cContra (cM d a) (cM h a))

/-- Template `A4_fwd(a,d,h)`: `¬E(h,d) → (h ∈ a → d ∈ a)` for `a ∉ {d, h}`. -/
theorem t_A4f (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    CGB2Proof (cI (cI (cE h d) cF) (cI (cMt h a) (cMt d a))) :=
  gb2_cComp (gb2_cA3f a h d hah had) (gb2_cContra (cM a d) (cM a h))

/-! ### 4.8 Template-shaped `G_B2` hull (`a` = hull-formula code) -/

def tBin (φ a d : Nat) : Nat := cQ d (cI φ (cI (cMt d a) cF))
def tB (φ a d : Nat) : Nat := cQ d (cI φ (cI (tBin φ a d) cF))
def tSub (a d h : Nat) : Nat := cQ a (cI (cMt a h) (cMt a d))
def tS (φ a d h : Nat) : Nat := cQ h (cI (tSub a d h) (tB φ a d))
def tP (φ a d h : Nat) : Nat := cQ d (cI (cQ h (cI (tS φ a d h) (cI φ cF))) (cI (cMt d a) cF))
def tCore (φ a d h : Nat) : Nat := cQ a (cI (tP φ a d h) (cI (tB φ a d) cF))

private theorem gb2_cImpCongr {a a' b b' : Nat} (ha : CGB2Proof (cI a' a)) (hb : CGB2Proof
    (cI b b')) :
    CGB2Proof (cI (cI a b) (cI a' b')) :=
  gb2_cComp (CGB2Proof.mp (gb2_cB a' a b) ha) (CGB2Proof.mp (gb2_cB' a' b b') hb)

private theorem gb2_cNegCongr {a b : Nat} (h : CGB2Proof (cI a b)) :
    CGB2Proof (cI (cI b cF) (cI a cF)) :=
  CGB2Proof.mp (gb2_cContra a b) h

private theorem t_HB_to_tB (φ d : Nat) : CGB2Proof (cI (cHB φ d) (tB φ φ d)) := by
  refine gb2_cRM d _ _ (gb2_cImpCongr (gb2_cId φ) (gb2_cNegCongr ?_))
  exact gb2_cRM d _ _ (gb2_cImpCongr (gb2_cId φ) (gb2_cDne (cM φ d)))

private theorem t_tSub_to_cSubQ (φ d h : Nat) : CGB2Proof (cI (tSub φ d h) (cSubQ φ h d)) :=
  gb2_cRM φ _ _ (gb2_cContraN (cM h φ) (cM d φ))

/-- Template `¬core(φ, a := φ, d, h)` from the gated `G(φ, h, d)`. -/
theorem t_GB2 (φ d h : Nat) (hd : φ ≠ d) (hh : φ ≠ h) :
    CGB2Proof (cI (tCore φ φ d h) cF) := by
  have hS : CGB2Proof (cI (cQ h (cI (cSubQ φ h d) (cHB φ d))) (tS φ φ d h)) :=
    gb2_cRM h _ _ (gb2_cImpCongr (t_tSub_to_cSubQ φ d h) (t_HB_to_tB φ d))
  have hHS : CGB2Proof (cI (cQ h (cI (tS φ φ d h) (cI φ cF))) (cHS φ h d)) := by
    refine gb2_cRM h _ _ ?_
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))
      (cGB2ProvL_mp (cGB2ProvL_of_proof hS) (cGB2ProvL_head _ _))) (cGB2ProvL_mem (List.Mem.tail _
        (List.Mem.head _)))
  have hP : CGB2Proof (cI (cHP φ h d) (tP φ φ d h)) :=
    gb2_cRM d _ _ (gb2_cImpCongr hHS (gb2_cDni (cM φ d)))
  have hcore : CGB2Proof (cI (tCore φ φ d h) (cCoreQ φ h d)) := by
    refine gb2_cRM φ _ _ ?_
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))
      (cGB2ProvL_mp (cGB2ProvL_of_proof hP) (cGB2ProvL_head _ _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (t_HB_to_tB φ d)) (cGB2ProvL_mem (List.Mem.tail _
        (List.Mem.head _))))
  exact gb2_cComp hcore (gb2_cHull φ h d hh hd)


/-! ### 4.9 Template derivations: `P → ∀d(¬φ → d ∉ a)`, antimonotone renaming, quantifier-free
elimination -/

/-- `P → ∀d.(¬φ → ¬(d ∈ a))` (needs the inner `S`-variable `h` unused in `φ`). -/
theorem t_P_nphi (φ a d h : Nat) (hp : cPureMem φ = true) (hh : cUsesVar h φ = false) :
    CGB2Proof (cI (tP φ a d h) (cQ d (cI (cI φ cF) (cI (cMt d a) cF)))) := by
  have hn : CGB2Proof (cI (cI φ cF) (cQ h (cI (tS φ a d h) (cI φ cF)))) :=
    gb2_cComp (gb2_cVacQuant_neg h φ hp hh) (gb2_cRM h _ _ (gb2_cK (cI φ cF) (tS φ a d h)))
  exact gb2_cRM d _ _ (CGB2Proof.mp (gb2_cB _ _ _) hn)

/-- Antimonotone renaming `∀x(A1x → ¬A2x) → (A1y → ¬A2y)` from `y ⇒ x` transports under `¬E(y,x)`.
-/
theorem t_antimono (x y A1x A2x A1y A2y : Nat)
    (hv1 : CGB2Proof (cI A1y (cQ x A1y))) (hv2 : CGB2Proof (cI A2y (cQ x A2y)))
    (f1 : CGB2Proof (cI (cI (cE y x) cF) (cI A1y A1x)))
    (f2 : CGB2Proof (cI (cI (cE y x) cF) (cI A2y A2x))) :
    CGB2Proof (cI (cQ x (cI A1x (cI A2x cF))) (cI A1y (cI A2y cF))) := by
  have hinner : CGB2Proof (cI (cI A1x (cI A2x cF)) (cI A1y (cI A2y (cE y x)))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    refine cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne _)) (cGB2ProvL_imp_intro ?_)
    -- context: [¬E, A2y, A1y, A1x → ¬A2x]
    have h1 : cGB2ProvL [cI (cE y x) cF, A2y, A1y, cI A1x (cI A2x cF)] A1x :=
      cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof f1) (cGB2ProvL_head _ _))
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have h2 : cGB2ProvL [cI (cE y x) cF, A2y, A1y, cI A1x (cI A2x cF)] A2x :=
      cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof f2) (cGB2ProvL_head _ _))
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_mem
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h1) h2
  have hq : CGB2Proof (cI (cQ x (cI A1x (cI A2x cF))) (cQ x (cI A1y (cI A2y (cE y x))))) :=
    gb2_cRM x _ _ hinner
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
  -- context: [A2y, A1y, Q_x(...)]
  have hq1 : cGB2ProvL [A2y, A1y, cQ x (cI A1x (cI A2x cF))] (cQ x (cI A1y (cI A2y (cE y x)))) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof hq) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))
  have hqa : cGB2ProvL [A2y, A1y, cQ x (cI A1x (cI A2x cF))] (cQ x A1y) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof hv1) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
  have hqb : cGB2ProvL [A2y, A1y, cQ x (cI A1x (cI A2x cF))] (cQ x A2y) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof hv2) (cGB2ProvL_head _ _)
  have hq2 :=
    cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA1 A1y x (cI A2y (cE y x)))) hqa) hq1
  have hq3 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA1 A2y x (cE y x))) hqb) hq2
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (CGB2Proof.axA2 y x)) hq3

/-- Generalized antimonotone renaming `∀x(A1x → ¬A2x) → ∀y(A1y → ¬A2y)`. -/
theorem t_antimono_gen (x y A1x A2x A1y A2y : Nat)
    (hv1 : CGB2Proof (cI A1y (cQ x A1y))) (hv2 : CGB2Proof (cI A2y (cQ x A2y)))
    (hvy : CGB2Proof (cI (cQ x (cI A1x (cI A2x cF))) (cQ y (cQ x (cI A1x (cI A2x cF))))))
    (f1 : CGB2Proof (cI (cI (cE y x) cF) (cI A1y A1x)))
    (f2 : CGB2Proof (cI (cI (cE y x) cF) (cI A2y A2x))) :
    CGB2Proof (cI (cQ x (cI A1x (cI A2x cF))) (cQ y (cI A1y (cI A2y cF)))) :=
  gb2_cComp hvy (gb2_cRM y _ _ (t_antimono x y A1x A2x A1y A2y hv1 hv2 f1 f2))

/-- Core of the quantifier-free elimination `∀w(Aw → Bw) → (Au → Bu)` (template `p_qf_elim_imp`),
with an arbitrary hull formula `φ ↔ Au ∧ ¬Bu` whose code `a := φ` is fresh. -/
theorem t_qf_elim_core (w u Aw Bw Au Bu φ hh : Nat)
    (hφp : cPureMem φ = true) (hφu : φ ≠ u) (hφh : φ ≠ hh) (hhφ : cUsesVar hh φ = false)
    (hE1 : CGB2Proof (cI φ Au)) (hE2 : CGB2Proof (cI φ (cI Bu cF)))
    (hI : CGB2Proof (cI Au (cI (cI Bu cF) φ)))
    (fA : CGB2Proof (cI (cI (cE u w) cF) (cI Au Aw)))
    (fB : CGB2Proof (cI (cI (cE w u) cF) (cI Bw Bu)))
    (fMw : CGB2Proof (cI (cI (cE w u) cF) (cI (cMt w φ) (cMt u φ))))
    (fMu : CGB2Proof (cI (cI (cE u w) cF) (cI (cMt u φ) (cMt w φ))))
    (v1 : CGB2Proof (cI Bw (cQ u Bw))) (v2 : CGB2Proof (cI (cMt w φ) (cQ u (cMt w φ))))
    (v3 : CGB2Proof (cI Au (cQ w Au))) (v4 : CGB2Proof (cI (cMt u φ) (cQ w (cMt u φ))))
    (v5 : CGB2Proof (cI (cQ u (cI Bu (cI (cMt u φ) cF))) (cQ w (cQ u (cI Bu (cI (cMt u φ) cF))))))
    (v6 : CGB2Proof (cI (cQ w (cI Aw (cI (cMt w φ) cF))) (cQ u (cQ w (cI Aw (cI (cMt w φ) cF))))))
    (vH1 : CGB2Proof (cI (cQ w (cI Aw Bw)) (cQ φ (cQ w (cI Aw Bw)))))
    (vH2 : CGB2Proof (cI Au (cQ φ Au))) (vH3 : CGB2Proof (cI (cI Bu cF) (cQ φ (cI Bu cF)))) :
    CGB2Proof (cI (cQ w (cI Aw Bw)) (cI Au Bu)) := by
  let P := tP φ φ u hh
  let B := tB φ φ u
  let Mu := cMt u φ
  let Mw := cMt w φ
  -- (i)+(ii): P → ∀u(Bu → ¬Mu)
  have hP1 : CGB2Proof (cI P (cQ u (cI Bu (cI Mu cF)))) := by
    refine gb2_cComp (t_P_nphi φ φ u hh hφp hhφ) (gb2_cRM u _ _ ?_)
    exact CGB2Proof.mp (gb2_cB Bu (cI φ cF) (cI Mu cF))
      (gb2_cComp (gb2_cDni Bu) (gb2_cContra φ (cI Bu cF) |> fun h => CGB2Proof.mp h hE2))
  -- (iii): ∀u(Bu → ¬Mu) → ∀w(Bw → ¬Mw)
  have hP2 : CGB2Proof (cI (cQ u (cI Bu (cI Mu cF))) (cQ w (cI Bw (cI Mw cF)))) :=
    t_antimono_gen u w Bu Mu Bw Mw v1 v2 v5 fB fMw
  -- (v): ∀w(Aw → ¬Mw) → ∀u(Au → ¬Mu)
  have hP3 : CGB2Proof (cI (cQ w (cI Aw (cI Mw cF))) (cQ u (cI Au (cI Mu cF)))) :=
    t_antimono_gen w u Aw Mw Au Mu v3 v4 v6 fA fMu
  -- (iv): ∀w(Aw → Bw) → ∀w(Bw → ¬Mw) → ∀w(Aw → ¬Mw)
  have hcomb :
    CGB2Proof (cI (cQ w (cI Aw Bw)) (cI (cQ w (cI Bw (cI Mw cF))) (cQ w (cI Aw (cI Mw cF))))) := by
    have hb := gb2_cRM w _ _ (gb2_cB Aw Bw (cI Mw cF))
    have hA1 : CGB2Proof (cI (cQ w (cI (cI Bw (cI Mw cF)) (cI Aw (cI Mw cF))))
        (cI (cQ w (cI Bw (cI Mw cF))) (cQ w (cI Aw (cI Mw cF))))) :=
      CGB2Proof.mp (gb2_cSwap (cQ w (cI Bw (cI Mw cF)))
        (cQ w (cI (cI Bw (cI Mw cF)) (cI Aw (cI Mw cF)))) (cQ w (cI Aw (cI Mw cF))))
        (gb2_cAxA1 (cI Bw (cI Mw cF)) w (cI Aw (cI Mw cF)))
    exact gb2_cComp hb hA1
  -- (vi): ∀u(Au → ¬Mu) → ∀u(φ → ¬Mu) = bin
  have hw2 : CGB2Proof (cI (cQ u (cI Au (cI Mu cF))) (tBin φ φ u)) :=
    gb2_cRM u _ _ (CGB2Proof.mp (gb2_cB φ Au (cI Mu cF)) hE1)
  -- (vii): B → (φ → ¬bin)
  have hBT : CGB2Proof (cI B (cI φ (cI (tBin φ φ u) cF))) := by
    refine gb2_cT u _ ?_
    rw [cPureMem_cI, cPureMem_cI, cPureMem_cF, hφp, tBin, cPureMem_cQ, cPureMem_cI, hφp,
      cPureMem_cI,
      cPureMem_cMt, cPureMem_cF]; rfl
  -- (viii): [H1, H2, H3] ⊢ P → ¬B
  have hcore : cGB2ProvL [cI Bu cF, Au, cQ w (cI Aw Bw)] (cI P (cI B cF)) := by
    refine cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_)
    -- context [B, P, ¬Bu, Au, H1]
    have hqwb : cGB2ProvL [B, P, cI Bu cF, Au, cQ w (cI Aw Bw)] (cQ w (cI Bw (cI Mw cF))) :=
      cGB2ProvL_mp (cGB2ProvL_of_proof hP2)
        (cGB2ProvL_mp (cGB2ProvL_of_proof hP1) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))))
    have hqwa : cGB2ProvL [B, P, cI Bu cF, Au, cQ w (cI Aw Bw)] (cQ w (cI Aw (cI Mw cF))) :=
      cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hcomb)
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.head _))))))) hqwb
    have hbin : cGB2ProvL [B, P, cI Bu cF, Au, cQ w (cI Aw Bw)] (tBin φ φ u) :=
      cGB2ProvL_mp (cGB2ProvL_of_proof hw2) (cGB2ProvL_mp (cGB2ProvL_of_proof hP3) hqwa)
    have hφ : cGB2ProvL [B, P, cI Bu cF, Au, cQ w (cI Aw Bw)] φ :=
      cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hI)
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hBT) (cGB2ProvL_head _ _))
      hφ) hbin
  have hvac : ∀ c ∈ [cI Bu cF, Au, cQ w (cI Aw Bw)], CGB2Proof (cI c (cQ φ c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact vH3
    · exact vH2
    · exact vH1
  have hgen : cGB2ProvL [cI Bu cF, Au, cQ w (cI Aw Bw)] (tCore φ φ u hh) :=
    cGB2ProvL_gen_vac φ hvac hcore
  have hbot : cGB2ProvL [cI Bu cF, Au, cQ w (cI Aw Bw)] cF :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (t_GB2 φ u hh hφu hφh)) hgen
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne Bu)) (cGB2ProvL_imp_intro hbot)


/-- Padded quantifier-free elimination `∀w(Aw → Bw) → (Au → Bu)` for pure atoms `Aw, Bw, Au, Bu`
with all variables `< N`, given the two transports under `¬E`. -/
theorem t_qf_elim (w u Aw Bw Au Bu N : Nat)
    (hpAw : cPureMem Aw = true) (hpBw : cPureMem Bw = true) (hpAu : cPureMem Au = true)
    (hpBu : cPureMem Bu = true) (hwN : w < N) (huN : u < N) (hwu : w ≠ u)
    (hN : ∀ v, N ≤ v → cUsesVar v Aw = false ∧ cUsesVar v Bw = false ∧ cUsesVar v Au = false ∧
      cUsesVar v Bu = false)
    (hBw_u : cUsesVar u Bw = false) (hAw_u : cUsesVar u Aw = false)
    (hAu_w : cUsesVar w Au = false) (hBu_w : cUsesVar w Bu = false)
    (fA : CGB2Proof (cI (cI (cE u w) cF) (cI Au Aw)))
    (fB : CGB2Proof (cI (cI (cE w u) cF) (cI Bw Bu))) :
    CGB2Proof (cI (cQ w (cI Aw Bw)) (cI Au Bu)) := by
  let φ := cI (cQ N 0) (cAnd Au (cI Bu cF))
  have hNφ : N < φ := Nat.lt_of_lt_of_le (right_lt_cQ N 0) (left_le_cI _ _)
  have hφN := hN φ (Nat.le_of_lt hNφ)
  have hφu : φ ≠ u := by omega
  have hφw : φ ≠ w := by omega
  have hp : cPureMem φ = true := by
    simp only [φ, cAnd, cPureMem_cI, cPureMem_cQ, cPureMem_zero, cPureMem_cF, hpAu, hpBu,
      Bool.and_self]
  have hgenN : CGB2Proof (cQ N 0) := CGB2Proof.gen N CGB2Proof.ax0
  have hE0 : cGB2ProvL [φ] (cAnd Au (cI Bu cF)) :=
    cGB2ProvL_mp (cGB2ProvL_head _ _) (cGB2ProvL_of_proof hgenN)
  have hE1 : CGB2Proof (cI φ Au) := cGB2ProvL_imp_intro (gb2_cAnd_left hE0)
  have hE2 : CGB2Proof (cI φ (cI Bu cF)) := cGB2ProvL_imp_intro (gb2_cAnd_right hE0)
  have hI : CGB2Proof (cI Au (cI (cI Bu cF) φ)) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact gb2_cAnd_intro (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
  have fMw : CGB2Proof (cI (cI (cE w u) cF) (cI (cMt w φ) (cMt u φ))) := t_A4f φ u w hφu hφw
  have fMu : CGB2Proof (cI (cI (cE u w) cF) (cI (cMt u φ) (cMt w φ))) := t_A4f φ w u hφw hφu
  have v1 : CGB2Proof (cI Bw (cQ u Bw)) := gb2_cVacQuant u Bw hpBw hBw_u
  have v2 : CGB2Proof (cI (cMt w φ) (cQ u (cMt w φ))) :=
    gb2_cVacQuant u _ (cPureMem_cMt w φ) (by
      rw [cUsesVar_cMt, natEq_false_of_ne (Ne.symm hφu), natEq_false_of_ne (Ne.symm hwu)]; rfl)
  have v3 : CGB2Proof (cI Au (cQ w Au)) := gb2_cVacQuant w Au hpAu hAu_w
  have v4 : CGB2Proof (cI (cMt u φ) (cQ w (cMt u φ))) :=
    gb2_cVacQuant w _ (cPureMem_cMt u φ) (by
      rw [cUsesVar_cMt, natEq_false_of_ne (Ne.symm hφw), natEq_false_of_ne hwu]; rfl)
  have v5 :
    CGB2Proof (cI (cQ u (cI Bu (cI (cMt u φ) cF))) (cQ w (cQ u (cI Bu (cI (cMt u φ) cF))))) :=
    gb2_cVacQuant w _
      (by simp only [cPureMem_cQ, cPureMem_cI, cPureMem_cMt, cPureMem_cF, hpBu, Bool.and_self])
      (by simp only [cUsesVar_cQ, cUsesVar_cI, cUsesVar_cMt, cUsesVar_cF, hBu_w,
            natEq_false_of_ne hwu, natEq_false_of_ne (Ne.symm hφw), Bool.or_self])
  have v6 :
    CGB2Proof (cI (cQ w (cI Aw (cI (cMt w φ) cF))) (cQ u (cQ w (cI Aw (cI (cMt w φ) cF))))) :=
    gb2_cVacQuant u _
      (by simp only [cPureMem_cQ, cPureMem_cI, cPureMem_cMt, cPureMem_cF, hpAw, Bool.and_self])
      (by simp only [cUsesVar_cQ, cUsesVar_cI, cUsesVar_cMt, cUsesVar_cF, hAw_u,
            natEq_false_of_ne (Ne.symm hwu), natEq_false_of_ne (Ne.symm hφu), Bool.or_self])
  have vH1 : CGB2Proof (cI (cQ w (cI Aw Bw)) (cQ φ (cQ w (cI Aw Bw)))) :=
    gb2_cVacQuant φ _ (by simp only [cPureMem_cQ, cPureMem_cI, hpAw, hpBw, Bool.and_self])
      (by simp only [cUsesVar_cQ, cUsesVar_cI, hφN.1, hφN.2.1, natEq_false_of_ne hφw, Bool.or_self])
  have vH2 : CGB2Proof (cI Au (cQ φ Au)) := gb2_cVacQuant φ Au hpAu hφN.2.2.1
  have vH3 : CGB2Proof (cI (cI Bu cF) (cQ φ (cI Bu cF))) :=
    gb2_cVacQuant_neg φ Bu hpBu hφN.2.2.2
  exact t_qf_elim_core w u Aw Bw Au Bu φ (φ + 1) hp hφu (by omega) (cUsesVar_of_le (Nat.le_succ φ))
    hE1 hE2 hI fA fB fMw fMu v1 v2 v3 v4 v5 v6 vH1 vH2 vH3

/-! ### 4.10 Template forward-substitution relation `Fwd(w, h, d)` -/

/-- `Fwd(w, h, d) := ∀w(w ∈ h → w ∈ d) ∧ ∀w(h ∈ w → d ∈ w)`. -/
def tFwd (w h d : Nat) : Nat :=
  cAnd (cQ w (cI (cMt w h) (cMt w d))) (cQ w (cI (cMt h w) (cMt d w)))

/-- Template `A34Q_raw(w, d, h)`: `(Sub_t → ¬SubL_t) → E(h, d)` (from our `A34Q(w, h, d)`). -/
theorem t_A34Qraw (w d h : Nat) (hwd : w ≠ d) (hwh : w ≠ h) :
    CGB2Proof (cI (cI (cQ w (cI (cMt w h) (cMt w d))) (cI (cQ w (cI (cMt h w) (cMt d w))) cF))
      (cE h d)) := by
  have hA : CGB2Proof (cA34Q w h d) := gb2_cA34Q w h d hwh hwd
  have hV : CGB2Proof (cI (cQ w (cI (cM d w) (cM h w))) (cQ w (cI (cMt w h) (cMt w d)))) :=
    gb2_cRM w _ _ (gb2_cContra (cM d w) (cM h w))
  have hU : CGB2Proof (cI (cQ w (cI (cM w d) (cM w h))) (cQ w (cI (cMt h w) (cMt d w)))) :=
    gb2_cRM w _ _ (gb2_cContra (cM w d) (cM w h))
  refine gb2_cComp ?_ hA
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
  exact cGB2ProvL_mp
    (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (cGB2ProvL_mp (cGB2ProvL_of_proof hV) (cGB2ProvL_head _ _)))
    (cGB2ProvL_mp (cGB2ProvL_of_proof hU) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))))

/-- Existence of forward image `∃ d, Fwd(w, h, d)` encoded as `¬∀ d, ¬Fwd(w, h, d)`. -/
theorem t_exFwd (w h d : Nat) (hwh : w ≠ h) (hwd : w ≠ d) :
    CGB2Proof (cI (cQ d (cI (tFwd w h d) cF)) cF) := by
  have h1 : CGB2Proof (cI (cI (tFwd w h d) cF) (cE h d)) :=
    gb2_cComp (gb2_cDne _) (t_A34Qraw w d h hwd hwh)
  exact gb2_cComp (gb2_cRM d _ _ h1) (CGB2Proof.axA2 h d)

private theorem cUsesVar_cMt_false {v p q : Nat} (hp : v ≠ p) (hq : v ≠ q) :
    cUsesVar v (cMt p q) = false := by
  rw [cUsesVar_cMt, natEq_false_of_ne hq, natEq_false_of_ne hp]; rfl

/-- Template `FwdM_A3_fwd(w, h, d, u)`: `Fwd(w,h,d) → (u ∈ h → u ∈ d)` (`h, d, u` distinct, `w ∉ {h,
d}`). -/
theorem t_Fwd_A3f (w h d u : Nat) (_hhd : h ≠ d) (hhu : h ≠ u) (hdu : d ≠ u) (hwh : w ≠
    h) (hwd : w ≠ d) :
    CGB2Proof (cI (tFwd w h d) (cI (cMt u h) (cMt u d))) := by
  have hl : CGB2Proof (cI (tFwd w h d) (cQ w (cI (cMt w h) (cMt w d)))) :=
    gb2_cAnd_elimL (cQ w (cI (cMt w h) (cMt w d))) (cQ w (cI (cMt h w) (cMt d w)))
  if hwu : w = u then
    subst hwu
    exact gb2_cComp hl (gb2_cT w _ (by rw [cPureMem_cI, cPureMem_cMt, cPureMem_cMt]; rfl))
  else
    let N := max (max w u) (max h d) + 1
    refine gb2_cComp hl (t_qf_elim w u (cMt w h) (cMt w d) (cMt u h) (cMt u d) N
      (cPureMem_cMt _ _) (cPureMem_cMt _ _) (cPureMem_cMt _ _) (cPureMem_cMt _ _)
      (by omega) (by omega) hwu ?_ (cUsesVar_cMt_false (Ne.symm hwu) (by omega))
      (cUsesVar_cMt_false (Ne.symm hwu) (by omega)) (cUsesVar_cMt_false hwu hwh)
      (cUsesVar_cMt_false hwu hwd) (t_A4f h w u (Ne.symm hwh) hhu) (t_A4f d u w hdu (Ne.symm hwd)))
    intro v hv
    exact ⟨cUsesVar_cMt_false (by omega) (by omega), cUsesVar_cMt_false (by omega) (by omega),
      cUsesVar_cMt_false (by omega) (by omega), cUsesVar_cMt_false (by omega) (by omega)⟩

/-- Template `FwdM_A4_fwd(w, h, d, u)`: `Fwd(w,h,d) → (h ∈ u → d ∈ u)` (`h, d, u` distinct, `w ∉ {h,
d}`). -/
theorem t_Fwd_A4f (w h d u : Nat) (_hhd : h ≠ d) (hhu : h ≠ u) (hdu : d ≠ u) (hwh : w ≠
    h) (hwd : w ≠ d) :
    CGB2Proof (cI (tFwd w h d) (cI (cMt h u) (cMt d u))) := by
  have hr : CGB2Proof (cI (tFwd w h d) (cQ w (cI (cMt h w) (cMt d w)))) :=
    gb2_cAnd_elimR (cQ w (cI (cMt w h) (cMt w d))) (cQ w (cI (cMt h w) (cMt d w)))
  if hwu : w = u then
    subst hwu
    exact gb2_cComp hr (gb2_cT w _ (by rw [cPureMem_cI, cPureMem_cMt, cPureMem_cMt]; rfl))
  else
    let N := max (max w u) (max h d) + 1
    refine gb2_cComp hr (t_qf_elim w u (cMt h w) (cMt d w) (cMt h u) (cMt d u) N
      (cPureMem_cMt _ _) (cPureMem_cMt _ _) (cPureMem_cMt _ _) (cPureMem_cMt _ _)
      (by omega) (by omega) hwu ?_ (cUsesVar_cMt_false (by omega) (Ne.symm hwu))
      (cUsesVar_cMt_false (by omega) (Ne.symm hwu)) (cUsesVar_cMt_false hwh hwu)
      (cUsesVar_cMt_false hwd hwu) (t_A3f h w u (Ne.symm hwh) hhu) (t_A3f d u w hdu (Ne.symm hwd)))
    intro v hv
    exact ⟨cUsesVar_cMt_false (by omega) (by omega), cUsesVar_cMt_false (by omega) (by omega),
      cUsesVar_cMt_false (by omega) (by omega), cUsesVar_cMt_false (by omega) (by omega)⟩


/-- Template `prove_FwdM_rev` core: `Fwd(w,x,y) → (My → Mx)` from the transport `¬E(y,x) → (My →
Mx)`,
via the `G_B2` hull at the padded formula `φ := ∀N.0 → ¬(Fwd(w,x,y) → Mx)`. -/
theorem t_Fwd_rev_core (w x y Mx My N : Nat)
    (hpMx : cPureMem Mx = true) (hpMy : cPureMem My = true)
    (hxy : x ≠ y) (hwx : w ≠ x) (hwy : w ≠ y) (_hwN : w < N) (_hxN : x < N) (_hyN : y < N)
    (hN : ∀ v, N ≤ v → cUsesVar v Mx = false ∧ cUsesVar v My = false)
    (hxMy : cUsesVar x My = false)
    (fm : CGB2Proof (cI (cI (cE y x) cF) (cI My Mx))) :
    CGB2Proof (cI (tFwd w x y) (cI My Mx)) := by
  let F := tFwd w x y
  let φ := cI (cQ N 0) (cI (cI F Mx) cF)
  have hNφ : N < φ := Nat.lt_of_lt_of_le (right_lt_cQ N 0) (left_le_cI _ _)
  have hφx : φ ≠ x := by omega
  have hφy : φ ≠ y := by omega
  have hpF : cPureMem F = true := by
    simp only [F, tFwd, cAnd, cPureMem_cI, cPureMem_cQ, cPureMem_cMt, cPureMem_cF, Bool.and_self]
  have hp : cPureMem φ = true := by
    simp only [φ, cPureMem_cI, cPureMem_cQ, cPureMem_zero, cPureMem_cF, hpF, hpMx, Bool.and_self]
  have hpn : cPureMem (cI φ cF) = true := by rw [cPureMem_cI, hp, cPureMem_cF]; rfl
  have hgenN : CGB2Proof (cQ N 0) := CGB2Proof.gen N CGB2Proof.ax0
  have hE : CGB2Proof (cI φ (cI (cI F Mx) cF)) :=
    cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_head φ []) (cGB2ProvL_of_proof hgenN))
  have hI : CGB2Proof (cI (cI (cI F Mx) cF) φ) := gb2_cK _ _
  -- 1. P → ∀x(x ∈ φ → ¬Mx)
  have hmx : CGB2Proof (cI Mx (cI φ cF)) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hE) (cGB2ProvL_head _ _))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cK Mx F)) (cGB2ProvL_mem (List.Mem.tail _
        (List.Mem.head _))))
  have hs1 : CGB2Proof (cI (cI (cI φ cF) (cI (cMt x φ) cF)) (cI (cMt x φ) (cI Mx cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))
      (cGB2ProvL_mp (cGB2ProvL_of_proof hmx) (cGB2ProvL_head _ _)))
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
  have hPQ : CGB2Proof (cI (tP φ φ x (φ + 1)) (cQ x (cI (cMt x φ) (cI Mx cF)))) :=
    gb2_cComp (t_P_nphi φ φ x (φ + 1) hp (cUsesVar_of_le (Nat.le_succ φ))) (gb2_cRM x _ _ hs1)
  -- 2. ∀x(x ∈ φ → ¬Mx) → (y ∈ φ → ¬My)
  have hQe : CGB2Proof (cI (cQ x (cI (cMt x φ) (cI Mx cF))) (cI (cMt y φ) (cI My cF))) :=
    t_antimono x y (cMt x φ) Mx (cMt y φ) My
      (gb2_cVacQuant x _ (cPureMem_cMt y φ) (cUsesVar_cMt_false hxy (Ne.symm hφx)))
      (gb2_cVacQuant x My hpMy hxMy) (t_A4f φ x y hφx hφy) fm
  -- 3. ¬(y ∈ φ) → ∀x.bin
  have hFx : CGB2Proof (cI φ F) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne F))
      (cGB2ProvL_imp_intro ?_))
    have himp : cGB2ProvL [cI F cF, φ] (cI F Mx) :=
      cGB2ProvL_mp (cGB2ProvL_of_proof (CGB2Proof.mp
        (gb2_cB' F cF Mx) (gb2_cExFalso Mx))) (cGB2ProvL_head _ _)
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hE) (cGB2ProvL_mem (List.Mem.tail _
      (List.Mem.head _)))) himp
  have hcomb : CGB2Proof (cI (cI (cMt y φ) cF) (cI φ (cI (cMt x φ) cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    have hf : cGB2ProvL [cMt x φ, φ, cI (cMt y φ) cF] F :=
      cGB2ProvL_mp (cGB2ProvL_of_proof hFx) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
    have hy : cGB2ProvL [cMt x φ, φ, cI (cMt y φ) cF] (cMt y φ) :=
      cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_Fwd_A4f w x y φ hxy (Ne.symm hφx)
        (Ne.symm hφy) hwx hwy)) hf)
        (cGB2ProvL_head _ _)
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) hy
  have hvn : CGB2Proof (cI (cI (cMt y φ) cF) (cQ x (cI (cMt y φ) cF))) :=
    gb2_cVacQuant_neg x (cMt y φ) (cPureMem_cMt _ _) (cUsesVar_cMt_false hxy (Ne.symm hφx))
  have hnq : CGB2Proof (cI (cI (cMt y φ) cF) (tBin φ φ x)) := gb2_cComp hvn (gb2_cRM x _ _ hcomb)
  have hnqq : CGB2Proof (cI (cI (cMt y φ) cF) (cQ x (tBin φ φ x))) :=
    gb2_cComp hvn (gb2_cRM x _ _ hnq)
  -- 4. My → ∀x.¬φ
  have h0 : CGB2Proof (cI (tBin φ φ x) (cI (cI φ (cI (tBin φ φ x) cF)) (cI φ cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_head _ _))
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hstep : CGB2Proof (cI (cQ x (tBin φ φ x)) (cI (tB φ φ x) (cQ x (cI φ cF)))) := by
    have h1 := gb2_cRM x _ _ h0
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof
        (gb2_cAxA1 (cI φ (cI (tBin φ φ x) cF)) x (cI φ cF))) (cGB2ProvL_head _ _))
      (cGB2ProvL_mp (cGB2ProvL_of_proof h1) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))))
  have hbody : cGB2ProvL [cI (cQ x (cI φ cF)) cF, My] (cI (tP φ φ x (φ + 1)) (cI (tB φ φ x) cF)) :=
    by
    refine cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_)
    have hnmy : cGB2ProvL [tB φ φ x, tP φ φ x (φ + 1), cI (cQ x (cI φ cF)) cF,
      My] (cI (cMt y φ) cF) := by
      refine cGB2ProvL_imp_intro ?_
      have hq : cGB2ProvL [cMt y φ, tB φ φ x, tP φ φ x (φ + 1), cI (cQ x (cI φ cF)) cF, My]
          (cQ x (cI (cMt x φ) (cI Mx cF))) :=
        cGB2ProvL_mp (cGB2ProvL_of_proof hPQ) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.head _))))
      exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hQe) hq)
        (cGB2ProvL_head _ _))
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.head _))))))
    have hqq := cGB2ProvL_mp (cGB2ProvL_of_proof hnqq) hnmy
    have hqn := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hstep) hqq) (cGB2ProvL_head _ _)
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) hqn
  have hvac : ∀ c ∈ [cI (cQ x (cI φ cF)) cF, My], CGB2Proof (cI c (cQ φ c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine gb2_cVacQuant_neg φ _ (by rw [cPureMem_cQ]; exact hpn) ?_
      rw [cUsesVar_cQ, cUsesVar_cI, cUsesVar_of_le (Nat.le_refl φ), cUsesVar_cF,
        natEq_false_of_ne hφx]
      rfl
    · exact gb2_cVacQuant φ c hpMy (hN φ (Nat.le_of_lt hNφ)).2
  have hgen := cGB2ProvL_gen_vac φ hvac hbody
  have hbot : cGB2ProvL [cI (cQ x (cI φ cF)) cF, My] cF :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (t_GB2 φ x (φ + 1) hφx (by omega))) hgen
  have hmyq : CGB2Proof (cI My (cQ x (cI φ cF))) :=
    cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne _)) (cGB2ProvL_imp_intro hbot))
  -- 5. My → ¬φ
  have hmyn : CGB2Proof (cI My (cI φ cF)) := gb2_cComp hmyq (gb2_cT x (cI φ cF) hpn)
  -- 6. Fwd → (My → Mx)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  have hnn : cGB2ProvL [My, F] (cI F Mx) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne (cI F Mx)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (CGB2Proof.mp (gb2_cContra (cI (cI F Mx) cF) φ) hI))
        (cGB2ProvL_mp (cGB2ProvL_of_proof hmyn) (cGB2ProvL_head _ _)))
  exact cGB2ProvL_mp hnn (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))

/-- Template `cFwdM_A3_rev`: `Fwd(w,x,y) → (u ∈ y → u ∈ x)`. -/
theorem t_Fwd_rev3 (w x y u : Nat) (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hwx : w ≠
    x) (hwy : w ≠ y) :
    CGB2Proof (cI (tFwd w x y) (cI (cMt u y) (cMt u x))) :=
  t_Fwd_rev_core w x y (cMt u x) (cMt u y) (max (max w u) (max x y) + 1) (cPureMem_cMt _ _)
    (cPureMem_cMt _ _) hxy hwx hwy (by omega) (by omega) (by omega)
    (fun v hv => ⟨cUsesVar_cMt_false (by omega) (by omega),
      cUsesVar_cMt_false (by omega) (by omega)⟩)
    (cUsesVar_cMt_false (Ne.symm hux) hxy) (t_A3f u x y hux huy)

/-- Template `cFwdM_A4_rev`: `Fwd(w,x,y) → (y ∈ u → x ∈ u)`. -/
theorem t_Fwd_rev4 (w x y u : Nat) (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hwx : w ≠
    x) (hwy : w ≠ y) :
    CGB2Proof (cI (tFwd w x y) (cI (cMt y u) (cMt x u))) :=
  t_Fwd_rev_core w x y (cMt x u) (cMt y u) (max (max w u) (max x y) + 1) (cPureMem_cMt _ _)
    (cPureMem_cMt _ _) hxy hwx hwy (by omega) (by omega) (by omega)
    (fun v hv => ⟨cUsesVar_cMt_false (by omega) (by omega),
      cUsesVar_cMt_false (by omega) (by omega)⟩)
    (cUsesVar_cMt_false hxy (Ne.symm hux)) (t_A4f u x y hux huy)

/-! ### 4.11 Pure-membership equality `cEqMu u x y` (explicit bound variable `u`) -/

/-- `cEqMu u x y := ∀u((u ∈ x ↔ u ∈ y) ∧ (x ∈ u ↔ y ∈ u))`. -/
def cEqMu (u x y : Nat) : Nat :=
  cQ u (cAnd (cIff (cMt u x) (cMt u y)) (cIff (cMt x u) (cMt y u)))

theorem cPureMem_cEqMu (u x y : Nat) : cPureMem (cEqMu u x y) = true := by
  simp only [cEqMu, cIff, cAnd, cPureMem_cQ, cPureMem_cI, cPureMem_cMt, cPureMem_cF, Bool.and_self]

/-- Forward image implies internal equality: `Fwd(w, y, x) → cEqMu u y x`. -/
theorem t_Fwd_to_EqM (w y x u : Nat) (hyx : y ≠ x) (huy : u ≠ y) (hux : u ≠ x)
    (hwy : w ≠ y) (hwx : w ≠ x) (hwu : w ≠ u) :
    CGB2Proof (cI (tFwd w y x) (cEqMu u y x)) := by
  have a3f := t_Fwd_A3f w y x u hyx (Ne.symm huy) (Ne.symm hux) hwy hwx
  have a3r := t_Fwd_rev3 w y x u hyx huy hux hwy hwx
  have a4f := t_Fwd_A4f w y x u hyx (Ne.symm huy) (Ne.symm hux) hwy hwx
  have a4r := t_Fwd_rev4 w y x u hyx huy hux hwy hwx
  have hbody :
    cGB2ProvL [tFwd w y x] (cAnd (cIff (cMt u y) (cMt u x)) (cIff (cMt y u) (cMt x u))) := by
    have hF := cGB2ProvL_head (tFwd w y x) []
    exact gb2_cAnd_intro
      (gb2_cAnd_intro (cGB2ProvL_mp (cGB2ProvL_of_proof a3f) hF) (cGB2ProvL_mp
        (cGB2ProvL_of_proof a3r) hF))
      (gb2_cAnd_intro (cGB2ProvL_mp (cGB2ProvL_of_proof a4f) hF) (cGB2ProvL_mp
        (cGB2ProvL_of_proof a4r) hF))
  have hvac : ∀ c ∈ [tFwd w y x], CGB2Proof (cI c (cQ u c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    refine gb2_cVacQuant u _ ?_ ?_
    · simp only [tFwd, cAnd, cPureMem_cI, cPureMem_cQ, cPureMem_cMt, cPureMem_cF, Bool.and_self]
    · simp only [tFwd, cAnd, cUsesVar_cI, cUsesVar_cQ, cUsesVar_cMt, cUsesVar_cF,
        natEq_false_of_ne (Ne.symm hwu), natEq_false_of_ne huy, natEq_false_of_ne hux, Bool.or_self]
  exact cGB2ProvL_gen_vac u hvac hbody

/-- Existence of an internally equal witness: `∃ x, cEqMu u y x` as `¬∀ x, ¬cEqMu u y x`. -/
theorem t_b7 (w y x u : Nat) (hyx : y ≠ x) (huy : u ≠ y) (hux : u ≠ x)
    (hwy : w ≠ y) (hwx : w ≠ x) (hwu : w ≠ u) :
    CGB2Proof (cI (cQ x (cI (cEqMu u y x) cF)) cF) :=
  gb2_cComp (gb2_cRM x _ _ (gb2_cNegCongr (t_Fwd_to_EqM w y x u hyx huy hux hwy hwx hwu)))
    (t_exFwd w y x hwy hwx)


/-! ### 4.12 Quantifier-free instantiation for single `cMt`-holes and `cEqMu` theory -/

/-- `∀w(w ∈ p → w ∈ q) → (u ∈ p → u ∈ q)` for `p, q ∉ {w, u}`. -/
theorem t_qinst1 (w u p q : Nat) (hpw : p ≠ w) (hpu : p ≠ u) (hqw : q ≠ w) (hqu : q ≠ u) :
    CGB2Proof (cI (cQ w (cI (cMt w p) (cMt w q))) (cI (cMt u p) (cMt u q))) := by
  if hwu : w = u then
    subst hwu
    exact gb2_cT w _ (by rw [cPureMem_cI, cPureMem_cMt, cPureMem_cMt]; rfl)
  else
    let N := max (max w u) (max p q) + 1
    refine t_qf_elim w u (cMt w p) (cMt w q) (cMt u p) (cMt u q) N
      (cPureMem_cMt _ _) (cPureMem_cMt _ _) (cPureMem_cMt _ _) (cPureMem_cMt _ _)
      (by omega) (by omega) hwu ?_ (cUsesVar_cMt_false (Ne.symm hwu) (Ne.symm hqu))
      (cUsesVar_cMt_false (Ne.symm hwu) (Ne.symm hpu)) (cUsesVar_cMt_false hwu (Ne.symm hpw))
      (cUsesVar_cMt_false hwu (Ne.symm hqw)) (t_A4f p w u hpw hpu) (t_A4f q u w hqu hqw)
    intro v hv
    exact ⟨cUsesVar_cMt_false (by omega) (by omega), cUsesVar_cMt_false (by omega) (by omega),
      cUsesVar_cMt_false (by omega) (by omega), cUsesVar_cMt_false (by omega) (by omega)⟩

/-- `∀w(p ∈ w → q ∈ w) → (p ∈ u → q ∈ u)` for `p, q ∉ {w, u}`. -/
theorem t_qinst2 (w u p q : Nat) (hpw : p ≠ w) (hpu : p ≠ u) (hqw : q ≠ w) (hqu : q ≠ u) :
    CGB2Proof (cI (cQ w (cI (cMt p w) (cMt q w))) (cI (cMt p u) (cMt q u))) := by
  if hwu : w = u then
    subst hwu
    exact gb2_cT w _ (by rw [cPureMem_cI, cPureMem_cMt, cPureMem_cMt]; rfl)
  else
    let N := max (max w u) (max p q) + 1
    refine t_qf_elim w u (cMt p w) (cMt q w) (cMt p u) (cMt q u) N
      (cPureMem_cMt _ _) (cPureMem_cMt _ _) (cPureMem_cMt _ _) (cPureMem_cMt _ _)
      (by omega) (by omega) hwu ?_ (cUsesVar_cMt_false (Ne.symm hqu) (Ne.symm hwu))
      (cUsesVar_cMt_false (Ne.symm hpu) (Ne.symm hwu)) (cUsesVar_cMt_false (Ne.symm hpw) hwu)
      (cUsesVar_cMt_false (Ne.symm hqw) hwu) (t_A3f p w u hpw hpu) (t_A3f q u w hqu hqw)
    intro v hv
    exact ⟨cUsesVar_cMt_false (by omega) (by omega), cUsesVar_cMt_false (by omega) (by omega),
      cUsesVar_cMt_false (by omega) (by omega), cUsesVar_cMt_false (by omega) (by omega)⟩

/-- Body of `cEqMu`: `(u ∈ x ↔ u ∈ y) ∧ (x ∈ u ↔ y ∈ u)`. -/
abbrev cEqBody (u x y : Nat) : Nat := cAnd (cIff (cMt u x) (cMt u y)) (cIff (cMt x u) (cMt y u))

private theorem eqb_RF (u x y : Nat) : CGB2Proof (cI (cEqBody u x y) (cI (cMt u x) (cMt u y))) :=
  gb2_cComp (gb2_cAnd_elimL _ _) (gb2_cAnd_elimL _ _)
private theorem eqb_RB (u x y : Nat) : CGB2Proof (cI (cEqBody u x y) (cI (cMt u y) (cMt u x))) :=
  gb2_cComp (gb2_cAnd_elimL _ _) (gb2_cAnd_elimR _ _)
private theorem eqb_LF (u x y : Nat) : CGB2Proof (cI (cEqBody u x y) (cI (cMt x u) (cMt y u))) :=
  gb2_cComp (gb2_cAnd_elimR _ _) (gb2_cAnd_elimL _ _)
private theorem eqb_LB (u x y : Nat) : CGB2Proof (cI (cEqBody u x y) (cI (cMt y u) (cMt x u))) :=
  gb2_cComp (gb2_cAnd_elimR _ _) (gb2_cAnd_elimR _ _)

/-- Build `cEqBody` from its four implications (in any context). -/
theorem eqb_intro {L : List Nat} {u x y : Nat}
    (h1 : cGB2ProvL L (cI (cMt u x) (cMt u y))) (h2 : cGB2ProvL L (cI (cMt u y) (cMt u x)))
    (h3 : cGB2ProvL L (cI (cMt x u) (cMt y u))) (h4 : cGB2ProvL L (cI (cMt y u) (cMt x u))) :
    cGB2ProvL L (cEqBody u x y) :=
  gb2_cAnd_intro (gb2_cAnd_intro h1 h2) (gb2_cAnd_intro h3 h4)

private theorem cGB2ProvL_comp {L : List Nat} {a b c : Nat}
    (h1 : cGB2ProvL L (cI a b)) (h2 : cGB2ProvL L (cI b c)) : cGB2ProvL L (cI a c) :=
  cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_tail h2) (cGB2ProvL_mp (cGB2ProvL_tail h1)
    (cGB2ProvL_head _ _)))

theorem t_eqm_refl (u x : Nat) : CGB2Proof (cEqMu u x x) :=
  CGB2Proof.gen u (@eqb_intro [] u x x (gb2_cId _) (gb2_cId _) (gb2_cId _) (gb2_cId _))

theorem t_eqm_symm (u x y : Nat) : CGB2Proof (cI (cEqMu u x y) (cEqMu u y x)) := by
  refine gb2_cRM u _ _ ?_
  have hb := cGB2ProvL_head (cEqBody u x y) []
  exact cGB2ProvL_imp_intro (eqb_intro (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_RB u x y)) hb)
    (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_RF u x y)) hb)
    (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_LB u x y)) hb)
    (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_LF u x y)) hb))

theorem t_eqm_trans (u x y z : Nat) :
    CGB2Proof (cI (cEqMu u x y) (cI (cEqMu u y z) (cEqMu u x z))) := by
  have hbody : CGB2Proof (cI (cEqBody u x y) (cI (cEqBody u y z) (cEqBody u x z))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    have hxy := cGB2ProvL_mem (L := [cEqBody u y z,
      cEqBody u x y]) (List.Mem.tail _ (List.Mem.head _))
    have hyz := cGB2ProvL_head (cEqBody u y z) [cEqBody u x y]
    exact eqb_intro
      (cGB2ProvL_comp (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_RF u x y)) hxy)
        (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_RF u y z)) hyz))
      (cGB2ProvL_comp (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_RB u y z)) hyz)
        (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_RB u x y)) hxy))
      (cGB2ProvL_comp (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_LF u x y)) hxy)
        (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_LF u y z)) hyz))
      (cGB2ProvL_comp (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_LB u y z)) hyz)
        (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_LB u x y)) hxy))
  have h1 := gb2_cRM u _ _ hbody
  refine @cGB2ProvL_imp_intro [] _ _ ?_
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (CGB2Proof.mp (gb2_cSwap (cQ u (cEqBody u y z))
    (cQ u (cI (cEqBody u y z) (cEqBody u x z))) (cQ u (cEqBody u x z)))
    (gb2_cAxA1 (cEqBody u y z) u (cEqBody u x z))))
    (cGB2ProvL_mp (cGB2ProvL_of_proof h1) (cGB2ProvL_head _ _))

private theorem eqm_to_q (u x y : Nat) {X : Nat} (h : CGB2Proof (cI (cEqBody u x y) X)) :
    CGB2Proof (cI (cEqMu u x y) (cQ u X)) := gb2_cRM u _ _ h

/-- `x ≡ y → (z ∈ x → z ∈ y)` for `z, u ∉ {x, y}`. -/
theorem t_eqm_RF (u x y z : Nat) (hux : u ≠ x) (huy : u ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    CGB2Proof (cI (cEqMu u x y) (cI (cMt z x) (cMt z y))) :=
  gb2_cComp (eqm_to_q u x y (eqb_RF u x y)) (t_qinst1 u z x y (Ne.symm hux) (Ne.symm hzx)
    (Ne.symm huy) (Ne.symm hzy))

/-- `x ≡ y → (z ∈ y → z ∈ x)` for `z, u ∉ {x, y}`. -/
theorem t_eqm_RB (u x y z : Nat) (hux : u ≠ x) (huy : u ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    CGB2Proof (cI (cEqMu u x y) (cI (cMt z y) (cMt z x))) :=
  gb2_cComp (eqm_to_q u x y (eqb_RB u x y)) (t_qinst1 u z y x (Ne.symm huy) (Ne.symm hzy)
    (Ne.symm hux) (Ne.symm hzx))

/-- `x ≡ y → (x ∈ z → y ∈ z)` for `z, u ∉ {x, y}`. -/
theorem t_eqm_LF (u x y z : Nat) (hux : u ≠ x) (huy : u ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    CGB2Proof (cI (cEqMu u x y) (cI (cMt x z) (cMt y z))) :=
  gb2_cComp (eqm_to_q u x y (eqb_LF u x y)) (t_qinst2 u z x y (Ne.symm hux) (Ne.symm hzx)
    (Ne.symm huy) (Ne.symm hzy))

/-- `x ≡ y → (y ∈ z → x ∈ z)` for `z, u ∉ {x, y}`. -/
theorem t_eqm_LB (u x y z : Nat) (hux : u ≠ x) (huy : u ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    CGB2Proof (cI (cEqMu u x y) (cI (cMt y z) (cMt x z))) :=
  gb2_cComp (eqm_to_q u x y (eqb_LB u x y)) (t_qinst2 u z y x (Ne.symm huy) (Ne.symm hzy)
    (Ne.symm hux) (Ne.symm hzx))

theorem cUsesVar_cEqMu (v u x y : Nat) :
    cUsesVar v (cEqMu u x y) = (natEq v u || (natEq v x || natEq v u || (natEq v y || natEq v u) ||
      (natEq v u || natEq v x || (natEq v u || natEq v y)))) := by
  simp only [cEqMu, cIff, cAnd, cUsesVar_cQ, cUsesVar_cI, cUsesVar_cMt, cUsesVar_cF, Bool.or_false]
  cases natEq v u <;> cases natEq v x <;> cases natEq v y <;> rfl

theorem cUsesVar_cEqMu_false {v u x y : Nat} (hu : v ≠ u) (hx : v ≠ x) (hy : v ≠ y) :
    cUsesVar v (cEqMu u x y) = false := by
  rw [cUsesVar_cEqMu, natEq_false_of_ne hu, natEq_false_of_ne hx, natEq_false_of_ne hy]; rfl

/-- Alpha-renaming of the bound variable of `cEqMu`. -/
theorem t_eqm_rename (u u2 x y : Nat) (hux : u ≠ x) (huy : u ≠ y) (hu2x : u2 ≠ x) (hu2y : u2 ≠ y) :
    CGB2Proof (cI (cEqMu u x y) (cEqMu u2 x y)) := by
  if hu : u2 = u then
    subst hu; exact gb2_cId _
  else
    have hb : cGB2ProvL [cEqMu u x y] (cEqBody u2 x y) := by
      have he := cGB2ProvL_head (cEqMu u x y) []
      exact eqb_intro (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_RF u x y u2 hux huy hu2x hu2y)) he)
        (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_RB u x y u2 hux huy hu2x hu2y)) he)
        (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_LF u x y u2 hux huy hu2x hu2y)) he)
        (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_LB u x y u2 hux huy hu2x hu2y)) he)
    have hvac : ∀ c ∈ [cEqMu u x y], CGB2Proof (cI c (cQ u2 c)) := by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact gb2_cVacQuant u2 _ (cPureMem_cEqMu u x y) (cUsesVar_cEqMu_false hu hu2x hu2y)
    exact cGB2ProvL_imp_intro (cGB2ProvL_gen_vac u2 hvac hb)

/-! ### 4.13 Universal instantiation through `cEqMu`-existence -/

/-- `∀x.Px → Py` from a Leibniz transport `y ≡ x → (Px → Py)` (with `¬Py` vacuous in `x`). -/
theorem t_ui_eq (x y u w Px Py : Nat) (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwu : w ≠ u)
    (hvPy : CGB2Proof (cI (cI Py cF) (cQ x (cI Py cF))))
    (leib : CGB2Proof (cI (cEqMu u y x) (cI Px Py))) :
    CGB2Proof (cI (cQ x Px) Py) := by
  have hc : CGB2Proof (cI Px (cI (cI Py cF) (cI (cEqMu u y x) cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof leib) (cGB2ProvL_head _ _))
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have hq := gb2_cRM x _ _ hc
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne Py))
    (cGB2ProvL_imp_intro ?_))
  -- context [¬Py, Q_x Px]
  have h1 : cGB2ProvL [cI Py cF, cQ x Px] (cQ x (cI (cI Py cF) (cI (cEqMu u y x) cF))) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof hq) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
  have h2 : cGB2ProvL [cI Py cF, cQ x Px] (cQ x (cI Py cF)) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof hvPy) (cGB2ProvL_head _ _)
  have h3 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof
    (gb2_cAxA1 (cI Py cF) x (cI (cEqMu u y x) cF))) h2) h1
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (t_b7 w y x u (Ne.symm hxy) huy hux hwy hwx hwu)) h3


/-! ### 4.14 Diagonal-safe membership `cMemW w u a b := ∃w(w ≡_u a ∧ w ∈ b)` -/

/-- `cMemW w u a b := ¬∀w(cEqMu u w a → M'(b, w))`. -/
def cMemW (w u a b : Nat) : Nat := cI (cQ w (cI (cEqMu u w a) (cM b w))) cF

theorem cPureMem_cMemW (w u a b : Nat) : cPureMem (cMemW w u a b) = true := by
  simp only [cMemW, cPureMem_cI, cPureMem_cQ, cPureMem_cEqMu, cPureMem_cM, cPureMem_cF,
    Bool.and_self]

theorem cUsesVar_cMemW_false {v w u a b : Nat} (hw : v ≠ w) (hu : v ≠ u) (ha : v ≠ a) (hb : v ≠ b) :
    cUsesVar v (cMemW w u a b) = false := by
  simp only [cMemW, cUsesVar_cI, cUsesVar_cQ, cUsesVar_cM, cUsesVar_cF,
    cUsesVar_cEqMu_false hu hw ha,
    natEq_false_of_ne hw, natEq_false_of_ne hb, Bool.or_self]

/-- Basic renaming of `cMemW` for pairwise distinct `w, u, w', u'` outside `{a, b}`. -/
private theorem t_memW_rename_basic (w u w' u' a b : Nat)
    (hwu : w ≠ u) (hww' : w ≠ w') (hwu' : w ≠ u') (_huw' : u ≠ w') (_huu' : u ≠ u') (hw'u' : w' ≠
      u')
    (hwa : w ≠ a) (hwb : w ≠ b) (hua : u ≠ a) (_hub : u ≠ b)
    (hw'a : w' ≠ a) (hw'b : w' ≠ b) (hu'a : u' ≠ a) (_hu'b : u' ≠ b) :
    CGB2Proof (cI (cMemW w u a b) (cMemW w' u' a b)) := by
  let S := max (max (max w u) (max w' u')) (max a b) + 1
  let u0 := S
  let w0 := S + 1
  -- leib: w ≡ w' → (B(w',u') → B(w,u'))
  have hren : CGB2Proof (cI (cEqMu u0 w w') (cEqMu u' w w')) :=
    t_eqm_rename u0 u' w w' (by omega) (by omega) (Ne.symm hwu') (Ne.symm hw'u')
  have heq : CGB2Proof (cI (cEqMu u0 w w') (cI (cEqMu u' w a) (cEqMu u' w' a))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    have h1 : cGB2ProvL [cEqMu u' w a, cEqMu u0 w w'] (cEqMu u' w' w) :=
      cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_symm u' w w'))
        (cGB2ProvL_mp (cGB2ProvL_of_proof hren) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))))
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_trans u' w' w a)) h1)
      (cGB2ProvL_head _ _)
  have hm : CGB2Proof (cI (cEqMu u0 w w') (cI (cM b w') (cM b w))) :=
    gb2_cComp (t_eqm_LF u0 w w' b (by omega) (by omega) (Ne.symm hwb) (Ne.symm hw'b))
      (gb2_cContraN (cM b w) (cM b w'))
  have hleib :
    CGB2Proof (cI (cEqMu u0 w w') (cI (cI (cEqMu u' w' a) (cM b w')) (cI (cEqMu u' w a)
    (cM b w)))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    have he := cGB2ProvL_mem (L := [cEqMu u' w a, cI (cEqMu u' w' a) (cM b w'), cEqMu u0 w w'])
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have h1 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof heq) he) (cGB2ProvL_head _ _)
    have h2 := cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) h1
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hm) he) h2
  have hvPy :
    CGB2Proof (cI (cI (cI (cEqMu u' w a) (cM b w)) cF)
    (cQ w' (cI (cI (cEqMu u' w a) (cM b w)) cF))) :=
    gb2_cVacQuant_neg w' _ (by simp only [cPureMem_cI, cPureMem_cEqMu, cPureMem_cM, Bool.and_self])
      (by simp only [cUsesVar_cI, cUsesVar_cM, cUsesVar_cEqMu_false hw'u' (Ne.symm hww') hw'a,
            natEq_false_of_ne hw'b, natEq_false_of_ne (Ne.symm hww'), Bool.or_self])
  have hui : CGB2Proof (cI (cQ w' (cI (cEqMu u' w' a) (cM b w'))) (cI (cEqMu u' w a) (cM b w))) :=
    t_ui_eq w' w u0 w0 _ _ (Ne.symm hww') (by omega) (by omega) (by omega) (by omega)
      (by omega) hvPy hleib
  have hbu : CGB2Proof (cI (cI (cEqMu u' w a) (cM b w)) (cI (cEqMu u w a) (cM b w))) :=
    gb2_cImpCongr (t_eqm_rename u u' w a (Ne.symm hwu) hua (Ne.symm hwu') hu'a) (gb2_cId _)
  have hstep : CGB2Proof (cI (cQ w' (cI (cEqMu u' w' a) (cM b w'))) (cI (cEqMu u w a) (cM b w))) :=
    gb2_cComp hui hbu
  have hvac : ∀ c ∈ [cQ w' (cI (cEqMu u' w' a) (cM b w'))], CGB2Proof (cI c (cQ w c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact gb2_cVacQuant w _
      (by simp only [cPureMem_cQ, cPureMem_cI, cPureMem_cEqMu, cPureMem_cM, Bool.and_self])
      (by simp only [cUsesVar_cQ, cUsesVar_cI, cUsesVar_cM, cUsesVar_cEqMu_false hwu' hww' hwa,
            natEq_false_of_ne hww', natEq_false_of_ne hwb, Bool.or_self])
  have hgen :
    CGB2Proof (cI (cQ w' (cI (cEqMu u' w' a) (cM b w'))) (cQ w (cI (cEqMu u w a) (cM b w)))) :=
    cGB2ProvL_imp_intro (cGB2ProvL_gen_vac w hvac (cGB2ProvL_imp_elim (L := []) hstep))
  exact gb2_cNegCongr hgen

/-- General renaming of `cMemW` (bound pair `(w,u)` to `(w',u')`, all outside `{a, b}`). -/
theorem t_memW_rename (w u w' u' a b : Nat) (hwu : w ≠ u) (hw'u' : w' ≠ u')
    (hwa : w ≠ a) (hwb : w ≠ b) (hua : u ≠ a) (hub : u ≠ b)
    (hw'a : w' ≠ a) (hw'b : w' ≠ b) (hu'a : u' ≠ a) (hu'b : u' ≠ b) :
    CGB2Proof (cI (cMemW w u a b) (cMemW w' u' a b)) := by
  let S := max (max (max w u) (max w' u')) (max a b) + 1
  have h1 :=
    t_memW_rename_basic w u S (S + 1) a b hwu (by omega) (by omega) (by omega) (by omega) (by omega)
    hwa hwb hua hub (by omega) (by omega) (by omega) (by omega)
  have h2 :=
    t_memW_rename_basic S (S +
    1) w' u' a b (by omega) (by omega) (by omega) (by omega) (by omega) hw'u'
    (by omega) (by omega) (by omega) (by omega) hw'a hw'b hu'a hu'b
  exact gb2_cComp h1 h2

/-- `x ≡ y → (mem(x, t) → mem(y, t))` (any `t`). -/
theorem t_memW_cong_s (w u x y t : Nat) (hwu : w ≠ u) (hwx : w ≠ x) (hwy : w ≠ y) :
    CGB2Proof (cI (cEqMu u x y) (cI (cMemW w u x t) (cMemW w u y t))) := by
  have hb :
    CGB2Proof (cI (cEqMu u x y) (cI (cI (cEqMu u w y) (cM t w)) (cI (cEqMu u w x) (cM t w)))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_trans u w x y)) (cGB2ProvL_head _ _))
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have hvac : ∀ c ∈ [cEqMu u x y], CGB2Proof (cI c (cQ w c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact gb2_cVacQuant w _ (cPureMem_cEqMu u x y) (cUsesVar_cEqMu_false hwu hwx hwy)
  have hq :
    cGB2ProvL [cEqMu u x y] (cQ w (cI (cI (cEqMu u w y) (cM t w)) (cI (cEqMu u w x) (cM t w)))) :=
    cGB2ProvL_gen_vac w hvac (cGB2ProvL_imp_elim (L := []) hb)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
  have hqx : cGB2ProvL [cQ w (cI (cEqMu u w y) (cM t w)), cMemW w u x t, cEqMu u x y]
      (cQ w (cI (cEqMu u w x) (cM t w))) :=
    cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA1 (cI (cEqMu u w y) (cM t w)) w
      (cI (cEqMu u w x) (cM t w)))) (cGB2ProvL_head _ _)) (cGB2ProvL_tail (cGB2ProvL_tail hq))
  exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) hqx

/-- `x ≡ y → (mem(s, x) → mem(s, y))` (any `s`). -/
theorem t_memW_cong_t (w u x y s : Nat) (hwu : w ≠ u) (hwx : w ≠ x) (hwy : w ≠ y)
    (hux : u ≠ x) (huy : u ≠ y) :
    CGB2Proof (cI (cEqMu u x y) (cI (cMemW w u s x) (cMemW w u s y))) := by
  have hm : CGB2Proof (cI (cEqMu u x y) (cI (cM y w) (cM x w))) :=
    gb2_cComp (t_eqm_RF u x y w hux huy hwx hwy) (gb2_cContraN (cM x w) (cM y w))
  have hb :
    CGB2Proof (cI (cEqMu u x y) (cI (cI (cEqMu u w s) (cM y w)) (cI (cEqMu u w s) (cM x w)))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hm)
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) (cGB2ProvL_head _ _))
  have hvac : ∀ c ∈ [cEqMu u x y], CGB2Proof (cI c (cQ w c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact gb2_cVacQuant w _ (cPureMem_cEqMu u x y) (cUsesVar_cEqMu_false hwu hwx hwy)
  have hq :
    cGB2ProvL [cEqMu u x y] (cQ w (cI (cI (cEqMu u w s) (cM y w)) (cI (cEqMu u w s) (cM x w)))) :=
    cGB2ProvL_gen_vac w hvac (cGB2ProvL_imp_elim (L := []) hb)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
  have hqx : cGB2ProvL [cQ w (cI (cEqMu u w s) (cM y w)), cMemW w u s x, cEqMu u x y]
      (cQ w (cI (cEqMu u w s) (cM x w))) :=
    cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA1 (cI (cEqMu u w s) (cM y w)) w
      (cI (cEqMu u w s) (cM x w)))) (cGB2ProvL_head _ _)) (cGB2ProvL_tail (cGB2ProvL_tail hq))
  exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) hqx

/-- `mem(d, c) → d ∈ c` (plain atom `cMt d c = ¬M'(c, d)`) for `d ≠ c`. -/
theorem t_memW_to_mt (w u d c : Nat) (hdc : d ≠ c) (hwu : w ≠ u) (hwd : w ≠ d) (hwc : w ≠ c)
    (hud : u ≠ d) (_huc : u ≠ c) :
    CGB2Proof (cI (cMemW w u d c) (cMt d c)) := by
  -- M'(c,d) → ∀w(w ≡ d → M'(c,w))
  have hb : CGB2Proof (cI (cM c d) (cI (cEqMu u w d) (cM c w))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cContraN (cM c w) (cM c d)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_LF u w d c (Ne.symm hwu) hud (Ne.symm hwc)
        (Ne.symm hdc)))
        (cGB2ProvL_head _ _))) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
  have hvac : ∀ e ∈ [cM c d], CGB2Proof (cI e (cQ w e)) := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact gb2_cVacQuant w _ (cPureMem_cM c d)
      (by rw [cUsesVar_cM, natEq_false_of_ne hwc, natEq_false_of_ne hwd]; rfl)
  have hq : CGB2Proof (cI (cM c d) (cQ w (cI (cEqMu u w d) (cM c w)))) :=
    cGB2ProvL_imp_intro (cGB2ProvL_gen_vac w hvac (cGB2ProvL_imp_elim (L := []) hb))
  -- contrapose: ¬Q_w(...) → ¬M'(c,d)
  exact gb2_cNegCongr hq

/-- `d ∈ c → mem(d, c)` for `d ≠ c` (uses `cEqMu`-existence). -/
theorem t_mt_to_memW (w u d c : Nat) (hdc : d ≠ c) (hwu : w ≠ u) (hwd : w ≠ d) (hwc : w ≠ c)
    (hud : u ≠ d) (_huc : u ≠ c) :
    CGB2Proof (cI (cMt d c) (cMemW w u d c)) := by
  let w0 := max (max w u) (max d c) + 1
  -- (w ≡ d → M'(c,w)) → (¬M'(c,d) → ¬(d ≡ w))
  have hb : CGB2Proof (cI (cI (cEqMu u w d) (cM c w)) (cI (cMt d c) (cI (cEqMu u d w) cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    -- context [d ≡ w, ¬M'(c,d), (w ≡ d → M'(c,w))]
    have hwd' : cGB2ProvL [cEqMu u d w, cMt d c, cI (cEqMu u w d) (cM c w)] (cEqMu u w d) :=
      cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_symm u d w)) (cGB2ProvL_head _ _)
    have hmw :=
      cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) hwd'
    have hnmw : cGB2ProvL [cEqMu u d w, cMt d c, cI (cEqMu u w d) (cM c w)] (cMt w c) :=
      cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_LF u d w c hud (Ne.symm hwu)
        (Ne.symm hdc)
        (Ne.symm hwc))) (cGB2ProvL_head _ _)) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
    exact cGB2ProvL_mp hnmw hmw
  have hvn : CGB2Proof (cI (cMt d c) (cQ w (cMt d c))) :=
    gb2_cVacQuant w _ (cPureMem_cMt d c) (cUsesVar_cMt_false hwd hwc)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  -- context [Q_w(w ≡ d → M'(c,w)), d ∈ c]
  have h1 : cGB2ProvL [cQ w (cI (cEqMu u w d) (cM c w)),
    cMt d c] (cQ w (cI (cMt d c) (cI (cEqMu u d w) cF))) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cRM w _ _ hb)) (cGB2ProvL_head _ _)
  have h2 : cGB2ProvL [cQ w (cI (cEqMu u w d) (cM c w)), cMt d c] (cQ w (cMt d c)) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof hvn) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
  have h3 :=
    cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA1 (cMt d c) w (cI (cEqMu u d w) cF)))
    h2) h1
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (t_b7 w0 d w u (Ne.symm hwd) hud (Ne.symm hwu) (by omega)
    (by omega)
    (by omega))) h3


/-! ## 5. Constructive `FOFormula` Compilation (`toCGB2`, `nd_to_cgb2`, `CGB2Ax`) -/

/-- Pure-membership equality with canonical bound variable `max x y + 1`. -/
def cEqM (x y : Nat) : Nat := cEqMu (max x y + 1) x y

/-- Diagonal-safe membership `x ∈ y` with canonical bound variables. -/
def cMem (a b : Nat) : Nat := cMemW (max a b + 1) (max a b + 2) a b

/-- Compile any `FOFormula` to a pure-`{M'}` code (Tag 3 never emitted). -/
def toCGB2 : FOFormula → Nat
  | .bot => cF
  | .eq x y => cEqM x y
  | .mem x y => cMem x y
  | .imp φ ψ => cI (toCGB2 φ) (toCGB2 ψ)
  | .all x φ => cQ x (toCGB2 φ)

theorem cPureMem_toCGB2 : ∀ φ : FOFormula, cPureMem (toCGB2 φ) = true
  | .bot => cPureMem_cF
  | .eq x y => cPureMem_cEqMu _ x y
  | .mem x y => cPureMem_cMemW _ _ x y
  | .imp φ ψ =>
    by simp only [toCGB2, cPureMem_cI, cPureMem_toCGB2 φ, cPureMem_toCGB2 ψ, Bool.and_self]
  | .all x φ => by simp only [toCGB2, cPureMem_cQ, cPureMem_toCGB2 φ]

theorem lt_of_cUsesVar {v : Nat} : ∀ c : Nat, cUsesVar v c = true → v < c := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc h; rw [cUsesVar_lt4 v hc] at h; cases h
  · intro a b iha ihb h
    rw [cUsesVar_cI, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Nat.lt_trans (iha h) (left_lt_cI a b)
    · exact Nat.lt_trans (ihb h) (right_lt_cI a b)
  · intro x a iha h
    rw [cUsesVar_cQ, Bool.or_eq_true, natEq_eq_true] at h
    rcases h with rfl | h
    · exact right_lt_cQ v a
    · exact Nat.lt_trans (iha h) (body_lt_cQ x a)
  · intro a b h
    rw [cUsesVar_cM, Bool.or_eq_true, natEq_eq_true, natEq_eq_true] at h
    rcases h with rfl | rfl
    · exact left_lt_cM v b
    · exact right_lt_cM a v
  · intro a b h
    rw [cUsesVar_cE, Bool.or_eq_true, natEq_eq_true, natEq_eq_true] at h
    rcases h with rfl | rfl
    · exact left_lt_cE v b
    · exact right_lt_cE a v

theorem cUsesVar_toCGB2 :
    ∀ {v : Nat} (φ : FOFormula), φ.usesVar v = true → cUsesVar v (toCGB2 φ) = true
  | v, .bot, h => Bool.noConfusion h
  | v, .eq x y, h => by
    simp only [FOFormula.usesVar, Bool.or_eq_true] at h
    simp only [toCGB2, cEqM, cUsesVar_cEqMu]
    rcases h with h | h <;> simp [h]
  | v, .mem x y, h => by
    simp only [FOFormula.usesVar, Bool.or_eq_true] at h
    simp only [toCGB2, cMem, cMemW, cUsesVar_cI, cUsesVar_cQ, cUsesVar_cM, cUsesVar_cEqMu,
      cUsesVar_cF]
    rcases h with h | h <;> simp [h]
  | v, .imp φ ψ, h => by
    simp only [FOFormula.usesVar, Bool.or_eq_true] at h
    simp only [toCGB2, cUsesVar_cI, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl (cUsesVar_toCGB2 φ h)
    · exact Or.inr (cUsesVar_toCGB2 ψ h)
  | v, .all x φ, h => by
    simp only [FOFormula.usesVar, Bool.or_eq_true] at h
    simp only [toCGB2, cUsesVar_cQ, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (cUsesVar_toCGB2 φ h)

theorem lt_toCGB2_of_usesVar {v : Nat} (φ : FOFormula) (h : φ.usesVar v = true) : v < toCGB2 φ :=
  lt_of_cUsesVar _ (cUsesVar_toCGB2 φ h)

/-! ### Renaming the canonical bound variables -/

theorem t_eqM_to_u (x y U : Nat) (hUx : U ≠ x) (hUy : U ≠ y) :
    CGB2Proof (cI (cEqM x y) (cEqMu U x y)) :=
  t_eqm_rename (max x y + 1) U x y (by omega) (by omega) hUx hUy

theorem t_u_to_eqM (x y U : Nat) (hUx : U ≠ x) (hUy : U ≠ y) :
    CGB2Proof (cI (cEqMu U x y) (cEqM x y)) :=
  t_eqm_rename U (max x y + 1) x y hUx hUy (by omega) (by omega)

theorem t_mem_to_W (a b W U : Nat) (hWU : W ≠ U) (hWa : W ≠ a) (hWb : W ≠ b) (hUa : U ≠
    a) (hUb : U ≠ b) :
    CGB2Proof (cI (cMem a b) (cMemW W U a b)) :=
  t_memW_rename _ _ W U a b (by omega) hWU (by omega) (by omega) (by omega)
    (by omega) hWa hWb hUa hUb

theorem t_W_to_mem (a b W U : Nat) (hWU : W ≠ U) (hWa : W ≠ a) (hWb : W ≠ b) (hUa : U ≠
    a) (hUb : U ≠ b) :
    CGB2Proof (cI (cMemW W U a b) (cMem a b)) :=
  t_memW_rename W U _ _ a b hWU (by omega) hWa hWb hUa hUb (by omega) (by omega) (by omega)
    (by omega)

/-! ### Vacuous quantification for every compiled `FOFormula` -/

theorem gb2_vacQuant_form (v : Nat) :
    ∀ φ : FOFormula, φ.usesVar v = false → CGB2Proof (cI (toCGB2 φ) (cQ v (toCGB2 φ)))
  | .bot, _ => gb2_cExFalso (cQ v cF)
  | .eq a b, hv => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at hv
    let U := max (max a b) v + 1
    have h1 := t_eqM_to_u a b U (by omega) (by omega)
    have h2 := gb2_cVacQuant v (cEqMu U a b) (cPureMem_cEqMu U a b)
      (cUsesVar_cEqMu_false (by omega) hv.1 hv.2)
    exact gb2_cComp h1 (gb2_cComp h2 (gb2_cRM v _ _ (t_u_to_eqM a b U (by omega) (by omega))))
  | .mem a b, hv => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at hv
    let S := max (max a b) v + 1
    have h1 := t_mem_to_W a b S (S + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h2 := gb2_cVacQuant v (cMemW S (S + 1) a b) (cPureMem_cMemW _ _ a b)
      (cUsesVar_cMemW_false (by omega) (by omega) hv.1 hv.2)
    exact gb2_cComp h1 (gb2_cComp h2 (gb2_cRM v _ _
      (t_W_to_mem a b S (S + 1) (by omega) (by omega) (by omega) (by omega) (by omega))))
  | .imp φ ψ, hv => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff] at hv
    exact gb2_cImp_vacQuant v (toCGB2 φ) (toCGB2 ψ) (gb2_vacQuant_form v φ hv.1)
      (gb2_vacQuant_form v ψ hv.2)
  | .all x φ, hv => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff] at hv
    exact gb2_cComp (gb2_cRM x _ _ (gb2_vacQuant_form v φ hv.2)) (CGB2Proof.axA5' v x (toCGB2 φ))

theorem gb2_vacQuant_neg_form (v : Nat) (φ : FOFormula) (hv : φ.usesVar v = false) :
    CGB2Proof (cI (cI (toCGB2 φ) cF) (cQ v (cI (toCGB2 φ) cF))) :=
  gb2_cImp_vacQuant v (toCGB2 φ) cF (gb2_vacQuant_form v φ hv) (gb2_cExFalso (cQ v cF))

/-! ### Bidirectional Leibniz substitution through `cEqMu u y x` -/

theorem gb2_cImp_leibniz {e a₁ a₂ b₁ b₂ : Nat}
    (ha1 : CGB2Proof (cI e (cI a₁ a₂))) (ha2 : CGB2Proof (cI e (cI a₂ a₁)))
    (hb1 : CGB2Proof (cI e (cI b₁ b₂))) (hb2 : CGB2Proof (cI e (cI b₂ b₁))) :
    CGB2Proof (cI e (cI (cI a₁ b₁) (cI a₂ b₂))) ∧ CGB2Proof (cI e (cI (cI a₂ b₂) (cI a₁ b₁))) := by
  constructor
  · refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    have ha : cGB2ProvL [a₂, cI a₁ b₁, e] a₁ :=
      cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof ha2)
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (cGB2ProvL_head _ _)
    have hb : cGB2ProvL [a₂, cI a₁ b₁, e] b₁ :=
      cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) ha
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hb1)
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) hb
  · refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    have ha : cGB2ProvL [a₁, cI a₂ b₂, e] a₂ :=
      cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof ha1)
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (cGB2ProvL_head _ _)
    have hb : cGB2ProvL [a₁, cI a₂ b₂, e] b₂ :=
      cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) ha
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hb2)
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) hb

/-- From `y ≡_u x`, derive `a ≡_U a[x:=y]` and `a[x:=y] ≡_U a`. -/
private theorem t_eq_hyp (x y u U a : Nat) (hux : u ≠ x) (huy : u ≠ y) (hUx : U ≠ x) (hUy : U ≠ y)
    (_hUa : U ≠ a) :
    CGB2Proof (cI (cEqMu u y x) (cEqMu U a (if a = x then y else a))) ∧
    CGB2Proof (cI (cEqMu u y x) (cEqMu U (if a = x then y else a) a)) := by
  if hax : a = x then
    subst hax
    rw [ite_eq_left rfl]
    exact ⟨gb2_cComp (t_eqm_symm u y a) (t_eqm_rename u U a y hux huy hUx hUy),
      t_eqm_rename u U y a huy hux hUy hUx⟩
  else
    rw [ite_eq_right hax]
    exact ⟨CGB2Proof.mp (gb2_cK _ _) (t_eqm_refl U a), CGB2Proof.mp (gb2_cK _ _) (t_eqm_refl U a)⟩

private theorem ite_ne_of {a x y U : Nat} (hUa : U ≠ a) (hUy : U ≠ y) :
    U ≠ (if a = x then y else a) := by
  split <;> assumption

private theorem gb2_mem_leibniz (x y u a b : Nat) (hux : u ≠ x) (huy : u ≠ y) :
    CGB2Proof (cI (cEqMu u y x) (cI (cMem a b) (cMem (if a = x then y else a) (if b =
      x then y else b)))) ∧
    CGB2Proof (cI (cEqMu u y x) (cI (cMem (if a = x then y else a) (if b =
      x then y else b)) (cMem a b))) := by
  let a' := if a = x then y else a
  let b' := if b = x then y else b
  let S := max (max (max a b) (max x y)) u + 1
  let W := S
  let U := S + 1
  have hWa' : W ≠ a' := ite_ne_of (by omega) (by omega)
  have hWb' : W ≠ b' := ite_ne_of (by omega) (by omega)
  have hUa' : U ≠ a' := ite_ne_of (by omega) (by omega)
  have hUb' : U ≠ b' := ite_ne_of (by omega) (by omega)
  rcases t_eq_hyp x y u U a hux huy (by omega) (by omega) (by omega) with ⟨ea1, ea2⟩
  rcases t_eq_hyp x y u U b hux huy (by omega) (by omega) (by omega) with ⟨eb1, eb2⟩
  have r1 := t_mem_to_W a b W U (by omega) (by omega) (by omega) (by omega) (by omega)
  have r2 := t_W_to_mem a' b' W U (by omega) hWa' hWb' hUa' hUb'
  have r3 := t_mem_to_W a' b' W U (by omega) hWa' hWb' hUa' hUb'
  have r4 := t_W_to_mem a b W U (by omega) (by omega) (by omega) (by omega) (by omega)
  have cs1 := t_memW_cong_s W U a a' b (by omega) (by omega) hWa'
  have ct1 := t_memW_cong_t W U b b' a' (by omega) (by omega) hWb' (by omega) hUb'
  have cs2 := t_memW_cong_s W U a' a b' (by omega) hWa' (by omega)
  have ct2 := t_memW_cong_t W U b' b a (by omega) hWb' (by omega) hUb' (by omega)
  constructor
  · refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    have he := cGB2ProvL_mem (L := [cMem a b, cEqMu u y x]) (List.Mem.tail _ (List.Mem.head _))
    have m1 := cGB2ProvL_mp (cGB2ProvL_of_proof r1) (cGB2ProvL_head (cMem a b) [cEqMu u y x])
    have m2 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof cs1)
      (cGB2ProvL_mp (cGB2ProvL_of_proof ea1) he)) m1
    have m3 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof ct1)
      (cGB2ProvL_mp (cGB2ProvL_of_proof eb1) he)) m2
    exact cGB2ProvL_mp (cGB2ProvL_of_proof r2) m3
  · refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    have he := cGB2ProvL_mem (L := [cMem a' b', cEqMu u y x]) (List.Mem.tail _ (List.Mem.head _))
    have m1 := cGB2ProvL_mp (cGB2ProvL_of_proof r3) (cGB2ProvL_head (cMem a' b') [cEqMu u y x])
    have m2 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof cs2)
      (cGB2ProvL_mp (cGB2ProvL_of_proof ea2) he)) m1
    have m3 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof ct2)
      (cGB2ProvL_mp (cGB2ProvL_of_proof eb2) he)) m2
    exact cGB2ProvL_mp (cGB2ProvL_of_proof r4) m3

private theorem gb2_eq_leibniz (x y u a b : Nat) (hux : u ≠ x) (huy : u ≠ y) :
    CGB2Proof (cI (cEqMu u y x) (cI (cEqM a b) (cEqM (if a = x then y else a) (if b =
      x then y else b)))) ∧
    CGB2Proof (cI (cEqMu u y x) (cI (cEqM (if a = x then y else a) (if b =
      x then y else b)) (cEqM a b))) := by
  let a' := if a = x then y else a
  let b' := if b = x then y else b
  let U := max (max (max a b) (max x y)) u + 1
  have hUa' : U ≠ a' := ite_ne_of (by omega) (by omega)
  have hUb' : U ≠ b' := ite_ne_of (by omega) (by omega)
  rcases t_eq_hyp x y u U a hux huy (by omega) (by omega) (by omega) with ⟨ea1, ea2⟩
  rcases t_eq_hyp x y u U b hux huy (by omega) (by omega) (by omega) with ⟨eb1, eb2⟩
  constructor
  · refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    have he := cGB2ProvL_mem (L := [cEqM a b, cEqMu u y x]) (List.Mem.tail _ (List.Mem.head _))
    have hab :=
      cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqM_to_u a b U (by omega) (by omega))) (cGB2ProvL_head
      (cEqM a b) [cEqMu u y x])
    have h1 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_trans U a' a b))
      (cGB2ProvL_mp (cGB2ProvL_of_proof ea2) he)) hab
    have h2 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_trans U a' b b')) h1)
      (cGB2ProvL_mp (cGB2ProvL_of_proof eb1) he)
    exact cGB2ProvL_mp (cGB2ProvL_of_proof (t_u_to_eqM a' b' U hUa' hUb')) h2
  · refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    have he := cGB2ProvL_mem (L := [cEqM a' b', cEqMu u y x]) (List.Mem.tail _ (List.Mem.head _))
    have hab :=
      cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqM_to_u a' b' U hUa' hUb')) (cGB2ProvL_head (cEqM a' b')
      [cEqMu u y x])
    have h1 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_trans U a a' b'))
      (cGB2ProvL_mp (cGB2ProvL_of_proof ea1) he)) hab
    have h2 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_trans U a b' b)) h1)
      (cGB2ProvL_mp (cGB2ProvL_of_proof eb2) he)
    exact cGB2ProvL_mp (cGB2ProvL_of_proof (t_u_to_eqM a b U (by omega) (by omega))) h2

/-- Bidirectional Leibniz substitution `y ≡_u x → (φ ↔ φ[x:=y])` for every `FOFormula`. -/
theorem gb2_leibniz_form (x y u : Nat) (hux : u ≠ x) (huy : u ≠ y) :
    ∀ φ : FOFormula, φ.hasBound x = false → φ.hasBound y = false → φ.usesVar u = false →
      CGB2Proof (cI (cEqMu u y x) (cI (toCGB2 φ) (toCGB2 (φ.subst x y)))) ∧
      CGB2Proof (cI (cEqMu u y x) (cI (toCGB2 (φ.subst x y)) (toCGB2 φ)))
  | .bot, _, _, _ =>
    ⟨CGB2Proof.mp (gb2_cK _ _) (gb2_cId cF), CGB2Proof.mp (gb2_cK _ _) (gb2_cId cF)⟩
  | .mem a b, _, _, _ => gb2_mem_leibniz x y u a b hux huy
  | .eq a b, _, _, _ => gb2_eq_leibniz x y u a b hux huy
  | .imp φ ψ, hbx, hby, hu => by
    simp only [FOFormula.hasBound, FOFormula.usesVar, Bool.or_eq_false_iff] at hbx hby hu
    rcases gb2_leibniz_form x y u hux huy φ hbx.1 hby.1 hu.1 with ⟨ha1, ha2⟩
    rcases gb2_leibniz_form x y u hux huy ψ hbx.2 hby.2 hu.2 with ⟨hb1, hb2⟩
    exact gb2_cImp_leibniz ha1 ha2 hb1 hb2
  | .all z φ, hbx, hby, hu => by
    simp only [FOFormula.hasBound, FOFormula.usesVar, Bool.or_eq_false_iff,
      natEq_eq_false] at hbx hby hu
    simp only [FOFormula.subst, ite_eq_right (Ne.symm hbx.1), toCGB2]
    rcases gb2_leibniz_form x y u hux huy φ hbx.2 hby.2 hu.2 with ⟨ha1, ha2⟩
    have hve : CGB2Proof (cI (cEqMu u y x) (cQ z (cEqMu u y x))) :=
      gb2_cVacQuant z _ (cPureMem_cEqMu u y x)
        (cUsesVar_cEqMu_false (Ne.symm hu.1) (Ne.symm hby.1) (Ne.symm hbx.1))
    constructor
    · have h1 := cGB2ProvL_gen_list z (cGB2ProvL_imp_elim (@cGB2ProvL_imp_elim [] _ _ ha1))
      refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
      exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof h1) (cGB2ProvL_head _ _))
        (cGB2ProvL_mp (cGB2ProvL_of_proof hve) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))))
    · have h1 := cGB2ProvL_gen_list z (cGB2ProvL_imp_elim (@cGB2ProvL_imp_elim [] _ _ ha2))
      refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
      exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof h1) (cGB2ProvL_head _ _))
        (cGB2ProvL_mp (cGB2ProvL_of_proof hve) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))))

/-- Universal instantiation `∀x.φ → φ[x:=y]` for every `FOFormula`. -/
theorem gb2_allElim_form (x y : Nat) (φ : FOFormula)
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false) :
    CGB2Proof (cI (cQ x (toCGB2 φ)) (toCGB2 (φ.subst x y))) := by
  if hxy : x = y then
    subst hxy
    rw [FOFormula.subst_self]
    exact gb2_cT x _ (cPureMem_toCGB2 φ)
  else
    let u := max (max x y) φ.freshVar + 1
    have hu : φ.usesVar u = false := FOFormula.usesVar_of_ge_freshVar φ (by omega)
    have hleib := (gb2_leibniz_form x y u (by omega) (by omega) φ hbx hby hu).1
    exact t_ui_eq x y u (u + 1) _ _ hxy (by omega) (by omega) (by omega) (by omega) (by omega)
      (gb2_vacQuant_neg_form x (φ.subst x y) (FOFormula.usesVar_subst_self hxy φ hbx)) hleib

/-! ### Equality rules for `cEqM` / `cMem` -/

theorem gb2_cEqM_refl (x : Nat) : CGB2Proof (cEqM x x) := t_eqm_refl _ x

theorem gb2_cEqM_trans (x y z : Nat) : CGB2Proof (cI (cEqM x y) (cI (cEqM x z) (cEqM y z))) := by
  let U := max x (max y z) + 1
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  have hxy := cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqM_to_u x y U (by omega) (by omega)))
    (cGB2ProvL_mem (L := [cEqM x z, cEqM x y]) (List.Mem.tail _ (List.Mem.head _)))
  have hxz :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqM_to_u x z U (by omega) (by omega))) (cGB2ProvL_head
    (cEqM x z) [cEqM x y])
  have hyx := cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_symm U x y)) hxy
  have hyz := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_trans U y x z)) hyx) hxz
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (t_u_to_eqM y z U (by omega) (by omega))) hyz

theorem gb2_cEqM_memL (x y z : Nat) : CGB2Proof (cI (cEqM x y) (cI (cMem x z) (cMem y z))) := by
  let S := max x (max y z) + 1
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  have he := cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqM_to_u x y (S + 1) (by omega) (by omega)))
    (cGB2ProvL_mem (L := [cMem x z, cEqM x y]) (List.Mem.tail _ (List.Mem.head _)))
  have hm :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (t_mem_to_W x z S (S + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega))) (cGB2ProvL_head (cMem x z) [cEqM x y])
  have hm2 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof
    (t_memW_cong_s S (S + 1) x y z (by omega) (by omega) (by omega))) he) hm
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (t_W_to_mem y z S (S + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega))) hm2

theorem gb2_cEqM_memR (x y z : Nat) : CGB2Proof (cI (cEqM x y) (cI (cMem z x) (cMem z y))) := by
  let S := max x (max y z) + 1
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  have he := cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqM_to_u x y (S + 1) (by omega) (by omega)))
    (cGB2ProvL_mem (L := [cMem z x, cEqM x y]) (List.Mem.tail _ (List.Mem.head _)))
  have hm :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (t_mem_to_W z x S (S + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega))) (cGB2ProvL_head (cMem z x) [cEqM x y])
  have hm2 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof
    (t_memW_cong_t S (S + 1) x y z (by omega) (by omega) (by omega) (by omega) (by omega))) he) hm
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (t_W_to_mem z y S (S + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega))) hm2

/-! ### Constructive `ND → CGB2Proof` Compiler (`nd_to_cgb2`) -/

/-- Compile ANY `ND Ax Γ φ` proof directly to `CGB2Proof` (zero `Classical.choice`!). -/
theorem nd_to_cgb2 {Ax : FOFormula → Prop}
    (hAx : ∀ φ, Ax φ → CGB2Proof (toCGB2 φ))
    {Γ : List FOFormula} {φ : FOFormula} (d : ND Ax Γ φ) :
    cGB2ProvL (Γ.map toCGB2) (toCGB2 φ) := by
  induction d with
  | ax ha => exact cGB2ProvL_of_proof (hAx _ ha)
  | hyp hm => exact cGB2ProvL_mem (List.mem_map.mpr ⟨_, hm, rfl⟩)
  | weaken hsub _ ih =>
    exact cGB2ProvL_mono (fun x hx => by
      rcases List.mem_map.mp hx with ⟨ψ, hψ, rfl⟩
      exact List.mem_map.mpr ⟨ψ, hsub ψ hψ, rfl⟩) ih
  | impI _ ih => exact cGB2ProvL_imp_intro ih
  | impE _ _ ih1 ih2 => exact cGB2ProvL_mp ih1 ih2
  | efq => exact cGB2ProvL_of_proof (gb2_cExFalso _)
  | dne => exact cGB2ProvL_of_proof (gb2_cDne _)
  | @allI Γ x φ hfr _ ih =>
    have hgen : cGB2ProvL ((Γ.map toCGB2).map (cQ x)) (cQ x (toCGB2 φ)) := cGB2ProvL_gen_list x ih
    have hvac : ∀ c ∈ Γ.map toCGB2, CGB2Proof (cI c (cQ x c)) := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨ψ, hψ, rfl⟩
      exact gb2_vacQuant_form x ψ (hfr ψ hψ)
    exact cGB2ProvL_discharge x _ _ hvac hgen
  | @allE Γ x y φ hbx hby _ ih =>
    exact cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_allElim_form x y φ hbx hby)) ih
  | @allDist Γ x φ ψ =>
    exact cGB2ProvL_of_proof (CGB2Proof.mp (gb2_cSwap (cQ x (toCGB2 φ))
      (cQ x (cI (toCGB2 φ) (toCGB2 ψ))) (cQ x (toCGB2 ψ))) (gb2_cAxA1 (toCGB2 φ) x (toCGB2 ψ)))
  | eqRefl x => exact cGB2ProvL_of_proof (gb2_cEqM_refl x)
  | eqTrans x y z => exact cGB2ProvL_of_proof (gb2_cEqM_trans x y z)
  | eqMemL x y z => exact cGB2ProvL_of_proof (gb2_cEqM_memL x y z)
  | eqMemR x y z => exact cGB2ProvL_of_proof (gb2_cEqM_memR x y z)

/-! ### `FOFormula`-Level Hull Axiom Schema (`CGB2Ax`) -/

def foHullB (φ : FOFormula) (c d : Nat) : FOFormula :=
  .all d (.imp φ (.not (.all d (.imp φ (.not (.mem d c))))))

def foSub (c d h : Nat) : FOFormula :=
  .all c (.imp (.mem c h) (.mem c d))

def foHullS (φ : FOFormula) (c d h : Nat) : FOFormula :=
  .all h (.imp (foSub c d h) (foHullB φ c d))

def foHullP (φ : FOFormula) (c d h : Nat) : FOFormula :=
  .all d (.imp (.all h (.imp (foHullS φ c d h) (.not φ))) (.not (.mem d c)))

/-- Raw `FOFormula` axiom of the calculus: the `G_B2` hull existence. -/
inductive CGB2Ax : FOFormula → Prop where
  | hullRaw (φ : FOFormula) (d h : Nat) (had : toCGB2 φ ≠ d) (hah : toCGB2 φ ≠ h) :
      CGB2Ax (.ex (toCGB2 φ) (.and (foHullP φ (toCGB2 φ) d h) (foHullB φ (toCGB2 φ) d)))

private theorem t_mt_mem (p q : Nat) (hpq : p ≠ q) :
    CGB2Proof (cI (cMt p q) (cMem p q)) ∧ CGB2Proof (cI (cMem p q) (cMt p q)) := by
  let S := max p q + 1
  refine ⟨gb2_cComp (t_mt_to_memW S (S +
    1) p q hpq (by omega) (by omega) (by omega) (by omega) (by omega))
    (t_W_to_mem p q S (S + 1) (by omega) (by omega) (by omega) (by omega) (by omega)), ?_⟩
  exact gb2_cComp (t_mem_to_W p q S (S + 1) (by omega) (by omega) (by omega) (by omega) (by omega))
    (t_memW_to_mt S (S + 1) p q hpq (by omega) (by omega) (by omega) (by omega) (by omega))

theorem cgb2Ax_sound : ∀ ψ, CGB2Ax ψ → CGB2Proof (toCGB2 ψ)
  | _, .hullRaw φ d h had hah => by
    let a := toCGB2 φ
    have hda : d ≠ a := Ne.symm had
    have hB : CGB2Proof (cI (tB a a d) (toCGB2 (foHullB φ a d))) := by
      refine gb2_cRM d _ _ (gb2_cImpCongr (gb2_cId a) (gb2_cNegCongr ?_))
      exact gb2_cRM d _ _ (gb2_cImpCongr (gb2_cId a) (gb2_cNegCongr (t_mt_mem d a hda).1))
    have hSub : CGB2Proof (cI (toCGB2 (foSub a d h)) (tSub a d h)) :=
      gb2_cRM a _ _ (gb2_cImpCongr (t_mt_mem a h hah).1 (t_mt_mem a d had).2)
    have hS : CGB2Proof (cI (tS a a d h) (toCGB2 (foHullS φ a d h))) :=
      gb2_cRM h _ _ (gb2_cImpCongr hSub hB)
    have hP : CGB2Proof (cI (tP a a d h) (toCGB2 (foHullP φ a d h))) :=
      gb2_cRM d _ _ (gb2_cImpCongr (gb2_cRM h _ _ (gb2_cImpCongr hS (gb2_cId _)))
        (gb2_cNegCongr (t_mt_mem d a hda).2))
    have hcore : CGB2Proof (cI (cQ a (cI (cI (cI (toCGB2 (foHullP φ a d h))
        (cI (toCGB2 (foHullB φ a d)) cF)) cF) cF)) (tCore a a d h)) := by
      refine gb2_cRM a _ _ (gb2_cComp (gb2_cDne _) ?_)
      exact gb2_cImpCongr hP (gb2_cNegCongr hB)
    exact gb2_cNegCongr hcore |> fun h1 => CGB2Proof.mp h1 (t_GB2 a d h had hah)

/-- Main constructive entry point: any `ND CGB2Ax [] .bot` proof compiles to `CGB2Inconsistent`. -/
theorem cgb2Inconsistent_of_nd_bot (d : ND CGB2Ax [] .bot) : CGB2Inconsistent :=
  cgb2Inconsistent_of_cF (nd_to_cgb2 cgb2Ax_sound d)


/-- Ergonomic `G_B2` hull axiom inside `ND CGB2Ax` for ANY `φ` (which may freely use `d` and `h`,
including `d = h`!) and any fresh `c` (`φ.usesVar c = false`, `c ≠ d`, `c ≠ h`)! -/
theorem nd_gb2_hull {Γ : List FOFormula} (φ : FOFormula) (c d h : Nat)
    (hφc : φ.usesVar c = false) (hcd : c ≠ d) (hch : c ≠ h) :
    ND CGB2Ax Γ (.ex c (.and (foHullP φ c d h) (foHullB φ c d))) := by
  let φ₁ : FOFormula := .imp (.imp (.mem d h) (.mem d h)) φ
  let a := toCGB2 φ₁
  have ha_gt_d : d < a := lt_toCGB2_of_usesVar φ₁ (by simp [φ₁, FOFormula.usesVar, natEq_self])
  have ha_gt_h : h < a := lt_toCGB2_of_usesVar φ₁ (by simp [φ₁, FOFormula.usesVar, natEq_self])
  have had : a ≠ d := by omega
  have hah : a ≠ h := by omega
  let s := max (max a (max c d)) (max h φ.freshVar) + 1
  have hraw : ND CGB2Ax [] (.ex a (.and (foHullP φ₁ a d h) (foHullB φ₁ a d))) :=
    .ax (.hullRaw φ₁ d h had hah)
  have hφ_iff : ND CGB2Ax [] (.iff φ₁ φ) :=
    ND.iffI (.impI (.impE ND.hyp0 (ND.id (.mem d h)))) (.impI (.impI ND.hyp1))
  have ha_not_φ : φ.usesVar a = false := by
    cases hu : φ.usesVar a
    · rfl
    · have hlt := lt_toCGB2_of_usesVar φ hu
      have hle : toCGB2 φ ≤ a := right_le_cI _ _
      omega
  -- Step 1: Replace `φ₁` with `φ`, and rename inner bound `a → s` in `foSub` so `a` is not bound in
  -- body!
  have hB_iff : ND CGB2Ax [] (.iff (foHullB φ₁ a d) (foHullB φ a d)) :=
    ND.allCongr_nil (ND.impCongr hφ_iff (ND.notCongr (ND.allCongr_nil
      (ND.impCongr hφ_iff (ND.iffRefl _)))))
  have hSub_a_s : ND CGB2Ax [] (.iff (foSub a d h) (foSub s d h)) := by
    have hren := ND.alphaRename_nil (Ax := CGB2Ax) (x := a) (y := s)
      (φ := .imp (.mem a h) (.mem a d)) rfl (by
        simp [FOFormula.usesVar, natEq_false_of_ne (show s ≠ a by omega),
          natEq_false_of_ne (show s ≠ h by omega), natEq_false_of_ne (show s ≠ d by omega)])
    simpa [foSub, FOFormula.subst, ite_eq_right (Ne.symm hah),
      ite_eq_right (Ne.symm had)] using hren
  let S_mid (x : Nat) : FOFormula := .all h (.imp (foSub s d h) (foHullB φ x d))
  let P_mid (x : Nat) : FOFormula :=
    .all d (.imp (.all h (.imp (S_mid x) (.not φ))) (.not (.mem d x)))
  have hS1 : ND CGB2Ax [] (.iff (foHullS φ₁ a d h) (S_mid a)) :=
    ND.allCongr_nil (ND.impCongr hSub_a_s hB_iff)
  have hP1 : ND CGB2Ax [] (.iff (foHullP φ₁ a d h) (P_mid a)) :=
    ND.allCongr_nil (ND.impCongr (ND.allCongr_nil (ND.impCongr hS1 (ND.notCongr hφ_iff)))
      (ND.iffRefl _))
  have hAnd1 :
    ND CGB2Ax [] (.iff (.and (foHullP φ₁ a d h) (foHullB φ₁ a d)) (.and (P_mid a)
    (foHullB φ a d))) :=
    ND.notCongr (ND.impCongr hP1 (ND.notCongr hB_iff))
  have hex_mid_a : ND CGB2Ax [] (.ex a (.and (P_mid a) (foHullB φ a d))) :=
    .impE (ND.iffEL (ND.notCongr (ND.allCongr_nil (ND.notCongr hAnd1)))) hraw
  -- Step 2: Rename outer `∃ a` to `∃ c`!
  have hsubst_body : (FOFormula.and (P_mid a) (foHullB φ a d)).subst a c =
      FOFormula.and (P_mid c) (foHullB φ c d) := by
    simp only [FOFormula.and, FOFormula.not, P_mid, S_mid, foHullB, foSub, FOFormula.subst,
      ite_eq_right (Ne.symm had), ite_eq_right (Ne.symm hah), ite_eq_right (show s ≠ a by omega),
      ↓reduceIte, FOFormula.subst_noop φ ha_not_φ]
  have hba : (FOFormula.not (FOFormula.and (P_mid a) (foHullB φ a d))).hasBound a = false := by
    simp [FOFormula.not, P_mid, S_mid, foHullB, foSub, FOFormula.hasBound,
      natEq_false_of_ne had, natEq_false_of_ne hah, natEq_false_of_ne (show a ≠ s by omega),
      FOFormula.hasBound_eq_false_of_usesVar ha_not_φ]
  have hex_mid_c : ND CGB2Ax [] (.ex c (.and (P_mid c) (foHullB φ c d))) := by
    if hac : a = c then
      subst hac; exact hex_mid_a
    else
      have huc' : (FOFormula.not (FOFormula.and (P_mid a) (foHullB φ a d))).usesVar c = false := by
        simp [FOFormula.not, P_mid, S_mid, foHullB, foSub, FOFormula.usesVar,
          natEq_false_of_ne hcd, natEq_false_of_ne hch,
          natEq_false_of_ne (show c ≠ s by omega), natEq_false_of_ne (Ne.symm hac), hφc]
      have hren := ND.alphaRename_nil (Ax := CGB2Ax) hba huc'
      have hstep : ND CGB2Ax [] (.ex c ((FOFormula.and (P_mid a) (foHullB φ a d)).subst a c)) :=
        .impE (ND.iffEL (ND.notCongr hren)) hex_mid_a
      rwa [hsubst_body] at hstep
  -- Step 3: Rename inner `s → c` in `foSub`!
  have hSub_s_c : ND CGB2Ax [] (.iff (foSub s d h) (foSub c d h)) := by
    have hren := ND.alphaRename_nil (Ax := CGB2Ax) (x := s) (y := c)
      (φ := .imp (.mem s h) (.mem s d)) rfl (by
        simp [FOFormula.usesVar, natEq_false_of_ne (show c ≠ s by omega),
          natEq_false_of_ne hch, natEq_false_of_ne hcd])
    simpa [foSub, FOFormula.subst, ite_eq_right (show h ≠ s by omega),
      ite_eq_right (show d ≠ s by omega)] using hren
  have hS_full : ND CGB2Ax [] (.iff (S_mid c) (foHullS φ c d h)) :=
    ND.allCongr_nil (ND.impCongr hSub_s_c (ND.iffRefl _))
  have hP_full : ND CGB2Ax [] (.iff (P_mid c) (foHullP φ c d h)) :=
    ND.allCongr_nil (ND.impCongr (ND.allCongr_nil (ND.impCongr hS_full (ND.iffRefl _)))
      (ND.iffRefl _))
  have hFinal :
    ND CGB2Ax [] (.iff (.and (P_mid c) (foHullB φ c d)) (.and (foHullP φ c d h) (foHullB φ c d))) :=
    ND.notCongr (ND.impCongr hP_full (ND.iffRefl _))
  exact ND.weakenNil (.impE (ND.iffEL (ND.notCongr (ND.allCongr_nil (ND.notCongr hFinal))))
    hex_mid_c)

end ConjectureMachines.Zf173.Logic
