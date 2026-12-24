/-
Copyright 2026 The Cryptids contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.BrocardPrimes52
public import Cryptids.BrocardPrimes52Final
public import Cryptids.Machines
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
/-!
# Semantics of `brocard_primes_52`

The machine enumerates consecutive primes and counts the primes in the open interval
`(p ^ 2, q ^ 2)`; it halts iff it finds a pair with at most three primes in the interval.

The target theorem `halts_brocardPrimes52_iff_not_brocard_primes` is stated below; its proof uses
the stage walk in `Cryptids/BrocardPrimes52Walk.lean` and the final assembly in
`Cryptids/BrocardPrimes52Final.lean`.
`Cryptids/Challenge/BrocardPrimes52.lean` carries the same statement for `comparator`.
-/

@[expose] public section

namespace ConjectureMachines.BrocardPrimes52

/-- Brocard's (primes between squares) conjecture: at least four primes strictly between
`p ^ 2` and `q ^ 2` for consecutive primes `3 ≤ p < q`. -/
def BrocardPrimesConjecture : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p < q →
    (∀ r, p < r → r < q → ¬ r.Prime) →
    4 ≤ ((Finset.Ioo (p ^ 2) (q ^ 2)).filter Nat.Prime).card

/-- The 52-state machine `brocard_primes_52` halts on the blank tape iff the conjecture fails. -/
theorem halts_brocardPrimes52_iff_not_brocard_primes :
    ConjectureMachines.Halts brocardPrimes52 ↔ ¬ BrocardPrimesConjecture := by
  simpa only [BrocardPrimesConjecture, BrocardStatement, pow_two] using halts_iff_not_brocard

end ConjectureMachines.BrocardPrimes52
