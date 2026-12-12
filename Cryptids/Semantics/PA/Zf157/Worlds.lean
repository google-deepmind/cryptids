/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.RawProp
public import Mathlib.Order.Zorn

/-!
# Worlds of the calculus of the 157-state machine

A world is a set of codes that contains the theorems, is closed under modus ponens, omits the
falsum and decides every code.  A code that is not a theorem is omitted by some world.
-/

@[expose] public section

noncomputable section

namespace ConjectureMachines.Semantics.PA.Zf157

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1

variable {M : Type} [PAStructure M] [PAModel M]

local notation "A" => PAM M
local notation "cI" => cIA (PAM M)
local notation "cQ" => cQA (PAM M)
local notation "cM" => cMA (PAM M)
local notation "cE" => cEA (PAM M)
local notation "cF" => cFA (PAM M)

open ConjectureMachines.Zf157.Arith (IA QA MA EA DA NA RawRules)

local notation "I" => IA
local notation "Q" => QA
local notation "F" => (DA : PAM M)
local notation "N" => NA

variable {P : PAM M → Prop}

/-- Derivations from a set of hypotheses by modus ponens over the theorems. -/
inductive Der (P : PAM M → Prop) (Γ : Set (PAM M)) : PAM M → Prop where
  | thm {p : PAM M} : P p → Der P Γ p
  | hyp {p : PAM M} : p ∈ Γ → Der P Γ p
  | mp {p q : PAM M} : Der P Γ (IA p q) → Der P Γ p → Der P Γ q

theorem Der.weaken {Γ Δ : Set (PAM M)} {p : PAM M} (h : Der P Γ p) (s : Γ ⊆ Δ) : Der P Δ p := by
  induction h with
  | thm h => exact .thm h
  | hyp h => exact .hyp (s h)
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

theorem Der.closed (r : RawRules P) {p : PAM M} (h : Der P ∅ p) : P p := by
  induction h with
  | thm h => exact h
  | hyp h => exact absurd h (Set.notMem_empty _)
  | mp _ _ ih1 ih2 => exact r.mp ih1 ih2

theorem Der.deduction (r : RawRules P) {Γ : Set (PAM M)} {p q : PAM M}
    (h : Der P (insert p Γ) q) : Der P Γ (I p q) := by
  induction h with
  | @thm a h => exact .thm (r.mp (rawK r a p) h)
  | @hyp a h =>
    rcases Set.mem_insert_iff.mp h with rfl | h
    · exact .thm (rawId r _)
    · exact .mp (.thm (rawK r a p)) (.hyp h)
  | @mp a b _ _ ih1 ih2 => exact .mp (.mp (.thm (rawS r p a b)) ih1) ih2

theorem Der.of_sUnion {C : Set (Set (PAM M))} (hc : IsChain (· ⊆ ·) C) (hne : C.Nonempty)
    {p : PAM M} (h : Der P (⋃₀ C) p) : ∃ Γ ∈ C, Der P Γ p := by
  induction h with
  | thm h =>
    obtain ⟨Γ, hΓ⟩ := hne
    exact ⟨Γ, hΓ, .thm h⟩
  | hyp h =>
    obtain ⟨Γ, hΓ, hp⟩ := Set.mem_sUnion.mp h
    exact ⟨Γ, hΓ, .hyp hp⟩
  | mp _ _ ih1 ih2 =>
    obtain ⟨Γ₁, h₁, d₁⟩ := ih1
    obtain ⟨Γ₂, h₂, d₂⟩ := ih2
    rcases hc.total h₁ h₂ with s | s
    · exact ⟨Γ₂, h₂, .mp (d₁.weaken s) d₂⟩
    · exact ⟨Γ₁, h₁, .mp d₁ (d₂.weaken s)⟩

/-- A world. -/
structure World (P : PAM M → Prop) where
  /-- The codes of the world. -/
  has : PAM M → Prop
  thm : ∀ {p : PAM M}, P p → has p
  mp : ∀ {p q : PAM M}, has (IA p q) → has p → has q
  cons : ¬ has DA
  total : ∀ p : PAM M, has p ∨ has (NA p)

/-- Every consistent set is contained in a world. -/
theorem exists_world (r : RawRules P) {Γ : Set (PAM M)} (h : ¬ Der P Γ F) :
    ∃ w : World P, ∀ q ∈ Γ, w.has q := by
  obtain ⟨Δ, hΓΔ, hΔ, hmax⟩ := zorn_subset_nonempty {Δ : Set (PAM M) | ¬ Der P Δ F}
    (fun C hC hc hne => ⟨⋃₀ C, fun d => by
      obtain ⟨Γ', hΓ', d'⟩ := Der.of_sUnion hc hne d
      exact hC hΓ' d', fun s hs => Set.subset_sUnion_of_mem hs⟩) Γ h
  refine ⟨⟨Der P Δ, .thm, .mp, hΔ, fun p => ?_⟩, fun q hq => .hyp (hΓΔ hq)⟩
  by_cases hp : Der P Δ p
  · exact .inl hp
  · refine .inr (Der.deduction r ?_)
    by_contra hc
    exact hp (.hyp (hmax hc (Set.subset_insert p Δ) (Set.mem_insert p Δ)))

/-! ## Truth of implications and negations -/

theorem tI (r : RawRules P) (w : World P) (a b : PAM M) :
    w.has (I a b) ↔ (w.has a → w.has b) := by
  refine ⟨w.mp, fun h => ?_⟩
  rcases w.total a with ha | ha
  · exact w.mp (w.thm (rawK r b a)) (h ha)
  · exact w.mp (w.mp (w.thm (rawB r a F b)) ha) (w.thm (rawExplode r b))

theorem tN (r : RawRules P) (w : World P) (p : PAM M) : w.has (N p) ↔ ¬ w.has p :=
  (tI r w p F).trans ⟨fun h hp => w.cons (h hp), fun h hp => absurd hp h⟩

/-- A code that is not derivable from `Γ` fails at a world containing `Γ`. -/
theorem falsify (r : RawRules P) {Γ : Set (PAM M)} {p : PAM M} (h : ¬ Der P Γ p) :
    ∃ w : World P, (∀ q ∈ Γ, w.has q) ∧ ¬ w.has p := by
  have hc : ¬ Der P (insert (N p) Γ) F := fun d =>
    h (.mp (.thm (rawDne r p)) (Der.deduction r d))
  obtain ⟨w, hw⟩ := exists_world r hc
  exact ⟨w, fun q hq => hw q (Set.mem_insert_of_mem _ hq),
    (tN r w p).mp (hw _ (Set.mem_insert _ _))⟩

/-- A code that holds at every world is a theorem. -/
theorem rawValid (r : RawRules P) {p : PAM M} (h : ∀ w : World P, w.has p) : P p := by
  by_contra hp
  obtain ⟨w, _, hw⟩ := falsify r (Γ := ∅) (fun d => hp (Der.closed r d))
  exact hw (h w)

end ConjectureMachines.Semantics.PA.Zf157
