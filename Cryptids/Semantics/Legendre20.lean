/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Legendre20
public import Cryptids.Propositions

/-!
# Semantics of `legendre_20`

`Halts legendre20 ↔ ∃ n, 1 ≤ n ∧ ∀ p, p.Prime → ¬ (n ^ 2 < p ∧ p < (n + 1) ^ 2)`: the statement
`halts_iff_no_prime` of `Cryptids/Legendre20.lean` (`∃ w, ¬ HasPrime (w + 2)`, which uses Mathlib's
`Nat.Prime` throughout) with `n = w + 2` and `n ^ 2` for `n * n`; `n = 1` adds nothing, as `2` lies
between `1` and `4`. Hence `Halts legendre20 ↔ ¬ LegendreConjecture`.

The machine's primality core (`Cryptids/Core12.lean`) is a variant of the primality kernel of
`goldbach_19` by Teruhashisama (`Cryptids/Goldbach19.lean`).
-/

@[expose] public section

namespace ConjectureMachines.Legendre20

-- `Core12.decPrime` for `decide` on `Nat.Prime 2`, free of `Classical.choice`.
open scoped ConjectureMachines.Core12

/-- The 20-state machine halts on the blank tape if and only if some `n ≥ 1` has
no prime strictly between `n ^ 2` and `(n + 1) ^ 2`. -/
theorem halts_legendre20_iff_exists_gap :
    ConjectureMachines.Halts legendre20 ↔
      ∃ n : ℕ, 1 ≤ n ∧ ∀ p : ℕ, p.Prime → ¬ (n ^ 2 < p ∧ p < (n + 1) ^ 2) := by
  rw [halts_iff_no_prime]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w + 2, by omega, fun p hp ⟨h1, h2⟩ => hw ⟨p, ?_, ?_, hp⟩⟩
    · rwa [Nat.pow_two] at h1
    · rwa [Nat.pow_two] at h2
  · rintro ⟨n, hn, hE⟩
    have hn2 : 2 ≤ n := by
      rcases Nat.eq_or_lt_of_le hn with h | h
      · subst h
        exact (hE 2 (by decide) ⟨by decide, by decide⟩).elim
      · exact h
    obtain ⟨w, rfl⟩ : ∃ w, n = w + 2 := ⟨n - 2, by omega⟩
    refine ⟨w, fun ⟨x, hx1, hx2, hx3⟩ => hE x hx3 ⟨?_, ?_⟩⟩
    · rwa [Nat.pow_two]
    · rwa [Nat.pow_two]

/-- The 20-state machine halts on the blank tape if and only if Legendre's conjecture is false. -/
theorem halts_legendre20_iff_not_legendre :
    ConjectureMachines.Halts legendre20 ↔ ¬ LegendreConjecture := by
  rw [halts_legendre20_iff_exists_gap]
  constructor
  · rintro ⟨n, hn, hE⟩ hL
    obtain ⟨p, hp, h⟩ := hL n hn
    exact hE p hp h
  · intro h
    by_contra hne
    exact h fun n hn => by
      by_contra hnp
      exact hne ⟨n, hn, fun p hp hlt => hnp ⟨p, hp, hlt⟩⟩

end ConjectureMachines.Legendre20
