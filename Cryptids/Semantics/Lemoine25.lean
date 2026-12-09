/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Lemoine25
public import Cryptids.Semantics.Goldbach
public import Cryptids.Propositions

/-!
# Semantics of `lemoine_25`

Connects `ConjectureMachines.Lemoine25.halts_lemoine25_iff` (`Cryptids/Lemoine25.lean`) to
`Nat.Prime` via `Goldbach21.Semantics.isPrime_iff_prime` (`Cryptids/Semantics/Goldbach.lean`),
yielding:
* `halts_lemoine25_iff_exists_counterexample` (constructive, `propext` and `Quot.sound` only);
* `halts_lemoine25_iff_not_lemoine` (`Halts lemoine25 ↔ ¬ LemoineConjecture`, using
  `by_contra`).
-/

@[expose] public section

namespace ConjectureMachines.Lemoine25

open Goldbach21.Semantics (isPrime_iff_prime)

/-- The 25-state Lemoine machine halts if and only if some odd integer `n ≥ 7` is not of the
form `p + 2 * q` with `p` and `q` prime. -/
theorem halts_lemoine25_iff_exists_counterexample :
    ConjectureMachines.Halts lemoine25 ↔
      ∃ n : ℕ, 7 ≤ n ∧ Odd n ∧ ∀ p q : ℕ, p.Prime → q.Prime → n ≠ p + 2 * q := by
  rw [halts_lemoine25_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨2 * w + 7, by omega, ⟨w + 3, by omega⟩, fun p q hp hq heq => hw ?_⟩
    exact ⟨p, q, (isPrime_iff_prime p).mpr hp, (isPrime_iff_prime q).mpr hq, heq⟩
  · rintro ⟨n, hn7, ⟨k, hk⟩, hno⟩
    refine ⟨k - 3, ?_⟩
    have hnEq : 2 * (k - 3) + 7 = n := by omega
    rintro ⟨p, q, hp, hq, heq⟩
    exact hno p q ((isPrime_iff_prime p).mp hp) ((isPrime_iff_prime q).mp hq) (by omega)

/-- The 25-state Lemoine machine halts on the blank tape if and only if Lemoine's conjecture
fails. -/
theorem halts_lemoine25_iff_not_lemoine :
    ConjectureMachines.Halts lemoine25 ↔ ¬ LemoineConjecture := by
  rw [halts_lemoine25_iff_exists_counterexample]
  constructor
  · rintro ⟨n, hn7, hodd, hno⟩ hconj
    obtain ⟨p, q, hp, hq, heq⟩ := hconj n hn7 hodd
    exact hno p q hp hq heq
  · intro hnot
    by_contra hnone
    apply hnot
    intro n hn7 hodd
    by_contra hno
    exact hnone ⟨n, hn7, hodd, fun p q hp hq heq => hno ⟨p, q, hp, hq, heq⟩⟩

end ConjectureMachines.Lemoine25
