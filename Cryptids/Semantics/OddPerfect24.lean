/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.OddPerfect24
public import Cryptids.Propositions

/-!
# Semantics of `odd_perfect_24`

`halts_iff_exists_sig` of `Cryptids/OddPerfect24.lean` (`Halts oddPerfect24 ↔ ∃ n, Odd n ∧
sig n n = n`) with `sig` replaced by `divisorSumBelow` of `Cryptids/Propositions.lean` (the two
recursions are the same) is `halts_oddPerfect24_iff_exists_divisorSum`, which uses only `propext`
and `Quot.sound`. With Mathlib's `Nat.Perfect`, whose definition depends on `Classical.choice`,
the same equivalence is `halts_oddPerfect24_iff_exists_odd_perfect`, and
`halts_oddPerfect24_iff_not_oddPerfect` is `Halts oddPerfect24 ↔ ¬ OddPerfectConjecture`.

The machine was published by Pascal Ochem; `Cryptids/OddPerfect24.lean` has the credits.
-/

@[expose] public section

namespace ConjectureMachines.OddPerfect24

theorem sig_eq_divisorSumBelow (n m : ℕ) : sig n m = divisorSumBelow n m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sig_succ, ih]; rfl

/-- The 24-state machine halts on the blank tape if and only if some odd `n` has
`divisorSumBelow n n = n`: its proper divisors add up to `n`. -/
theorem halts_oddPerfect24_iff_exists_divisorSum :
    ConjectureMachines.Halts oddPerfect24 ↔ ∃ n : ℕ, Odd n ∧ divisorSumBelow n n = n := by
  rw [halts_iff_exists_sig]
  exact exists_congr fun n => and_congr_right fun _ => by rw [sig_eq_divisorSumBelow]

/-- The 24-state machine halts on the blank tape if and only if an odd perfect number exists. -/
theorem halts_oddPerfect24_iff_exists_odd_perfect :
    ConjectureMachines.Halts oddPerfect24 ↔ ∃ n : ℕ, Odd n ∧ Nat.Perfect n :=
  halts_iff_exists_odd_perfect

/-- The 24-state machine halts on the blank tape if and only if the odd perfect number
conjecture is false. -/
theorem halts_oddPerfect24_iff_not_oddPerfect :
    ConjectureMachines.Halts oddPerfect24 ↔ ¬ OddPerfectConjecture := by
  rw [halts_oddPerfect24_iff_exists_odd_perfect]
  constructor
  · rintro ⟨n, hn, hp⟩ h
    exact Nat.not_even_iff_odd.2 hn (h n hp)
  · intro h
    by_contra hne
    exact h fun n hp => by
      by_contra hev
      exact hne ⟨n, Nat.not_even_iff_odd.1 hev, hp⟩

end ConjectureMachines.OddPerfect24
