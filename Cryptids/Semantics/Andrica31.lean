/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Cryptids.Andrica31
public import Cryptids.Propositions

/-!
# Semantics of `andrica_31`

Connects `ConjectureMachines.Andrica31.halts_andrica31_iff` to Andrica's Conjecture:
for all consecutive primes `p < q`, `√q - √p < 1`, equivalently `(q - p - 1)^2 < 4 * p`
(or `q ≤ p + ⌊2√p⌋ + 1`).
-/

@[expose] public section

namespace ConjectureMachines.Andrica31.Semantics

open ConjectureMachines
open ConjectureMachines.Andrica31

/-- **Andrica's Conjecture** (pure integer formulation): for every prime `p`,
    there is a prime `q` with `p < q` and `(q - p - 1) ^ 2 < 4 * p`
    (equivalently `√q - √p < 1`). -/
def AndricaConjecture : Prop :=
  ∀ p : ℕ, p.Prime → ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p - 1) ^ 2 < 4 * p

/-- Constructive equivalence: `andrica31` halts iff there exists a prime `p`
    such that every prime `q > p` satisfies `4 * p ≤ (q - p - 1) ^ 2`. -/
theorem halts_andrica31_iff_exists_counterexample :
    Halts andrica31 ↔
      ∃ p : ℕ, p.Prime ∧ ∀ q : ℕ, q.Prime → p < q → 4 * p ≤ (q - p - 1) ^ 2 := by
  rw [halts_andrica31_iff]
  constructor
  · rintro ⟨p, hp, hcomp⟩
    refine ⟨p, hp, fun q hq hpq => ?_⟩
    by_contra hlt
    push Not at hlt
    have hi2 : q - p ≤ andricaBudget p := by
      unfold andricaBudget
      have hsq : (q - p - 1) * (q - p - 1) < 4 * p := by
        simpa [sq] using hlt
      have : q - p - 1 ≤ Nat.sqrt (4 * p) :=
        Nat.le_sqrt.mpr (le_of_lt hsq)
      omega
    have hnp := hcomp q hq hpq
    unfold andricaBudget at hi2 hnp
    omega
  · rintro ⟨p, hp, hgap⟩
    refine ⟨p, hp, fun q hq hpq => ?_⟩
    have h4 := hgap q hq hpq
    intro hle
    have hle' : q - p - 1 ≤ Nat.sqrt (4 * p) := by unfold andricaBudget at hle; omega
    have hsq : (q - p - 1) * (q - p - 1) ≤ 4 * p :=
      le_trans (Nat.mul_le_mul hle' hle') (Nat.sqrt_le (4 * p))
    have hne : (q - p - 1) * (q - p - 1) ≠ 4 * p := four_mul_prime_ne_sq hp (q - p - 1)
    have : (q - p - 1) ^ 2 = (q - p - 1) * (q - p - 1) := by ring
    omega

/-- `andrica31` halts on the blank tape if and only if Andrica's Conjecture is false. -/
theorem halts_andrica31_iff_not_andrica :
    Halts andrica31 ↔ ¬ AndricaConjecture := by
  rw [halts_andrica31_iff_exists_counterexample]
  constructor
  · rintro ⟨p, hp, hgap⟩ hA
    obtain ⟨q, hq, hpq, hlt⟩ := hA p hp
    have := hgap q hq hpq
    omega
  · intro h
    by_contra hne
    exact h fun p hp => by
      by_contra hnq
      exact hne ⟨p, hp, fun q hq hpq => by
        by_contra hlt
        push_neg at hlt
        exact hnq ⟨q, hq, hpq, hlt⟩⟩

end ConjectureMachines.Andrica31.Semantics
