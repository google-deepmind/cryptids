/-!
# Brocard's Conjecture (primes between squares) — mathematical statement (not proved here)

Record: `brocard_primes_52`. Canonical `machine.txt` SHA-256:
`122b7ea413db7d738e2466ea412f2aaab8c7965295ab368cef98afba10e8b96c`.
States: 52 (start state 0); defined transitions: 103;
undefined (`---`) slots: 1; unique reachable HALT slot:
(40, 1).

This file is self-contained Lean 4 core: no imports, no `sorry`, no custom
axioms. The semantic equivalence is a statement to be proved downstream;
this file does not prove it.
-/
namespace Cryptids.BrocardPrimes52

def isPrime (n : Nat) : Bool :=
  2 ≤ n && (List.range (n - 1)).all (fun i => n % (i + 2) != 0)

def BrocardPrimesConjecture : Prop :=
  ∀ p q : Nat, isPrime p = true → isPrime q = true → 3 ≤ p → p < q →
    ∃ a b c d : Nat, p * p < a ∧ a < b ∧ b < c ∧ c < d ∧ d < q * q ∧
      isPrime a = true ∧ isPrime b = true ∧ isPrime c = true ∧ isPrime d = true

end Cryptids.BrocardPrimes52
