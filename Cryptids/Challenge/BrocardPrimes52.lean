/-
Copyright 2026 The Cryptids contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Machines
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-! # Challenge statement for `brocard_primes_52` (see `Cryptids/Semantics/BrocardPrimes52.lean`)

The conjecture statement is mirrored here for `leanprover/comparator`; the proof target is the
halting-equivalence declaration below. -/

@[expose] public section

namespace ConjectureMachines.BrocardPrimes52

/-- Rows of `brocardPrimes52`. -/
def brocardPrimes52Rows : List (List (Option (Fin 2 × Dir × Fin 52))) :=
  load_machine_rows% "artifacts/brocard_primes_52/machine.txt"
/-- 52-state `brocard_primes_52` machine. -/
def brocardPrimes52 : Machine 52 2 := Machine.ofRows brocardPrimes52Rows

/-- Brocard's (primes between squares) conjecture: at least four primes strictly between
`p ^ 2` and `q ^ 2` for consecutive primes `3 ≤ p < q`. -/
def BrocardPrimesConjecture : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p < q →
    (∀ r, p < r → r < q → ¬ r.Prime) →
    4 ≤ ((Finset.Ioo (p ^ 2) (q ^ 2)).filter Nat.Prime).card

/-- Bundled form of the machine `brocard_primes_52` (`Machines.brocardPrimes52`). -/
abbrev challenge : BundledMachine 2 := Machines.brocardPrimes52.bundle

/-- The machine counts primes between consecutive prime squares and halts iff a pair has at most
three.
-/
theorem halts_brocardPrimes52_iff_not_brocard_primes :
    ConjectureMachines.Halts brocardPrimes52 ↔ ¬ BrocardPrimesConjecture := by
  sorry

end ConjectureMachines.BrocardPrimes52
