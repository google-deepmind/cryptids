/-!
# Brocard's Conjecture (primes between squares) — standalone reference (machine + statement as a definition)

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

/-! Finite 2-symbol Turing machine with a two-way tape.  State 0 is the start
state.  A `none` row entry is an undefined transition; such an entry halts the
machine when it is encountered. -/

structure Transition where
  write : Bool
  moveLeft : Bool
  next : Nat

abbrev TransitionTable := List (Option Transition × Option Transition)

def machineRows : TransitionTable :=
[
  (some { write := true, moveLeft := true, next := 43 }, some { write := true, moveLeft := false, next := 51 }),
  (some { write := false, moveLeft := true, next := 1 }, some { write := false, moveLeft := true, next := 11 }),
  (some { write := false, moveLeft := false, next := 3 }, some { write := true, moveLeft := true, next := 8 }),
  (some { write := true, moveLeft := false, next := 3 }, some { write := false, moveLeft := false, next := 4 }),
  (some { write := true, moveLeft := false, next := 5 }, some { write := true, moveLeft := false, next := 4 }),
  (some { write := false, moveLeft := true, next := 49 }, some { write := false, moveLeft := true, next := 6 }),
  (some { write := true, moveLeft := true, next := 7 }, some { write := true, moveLeft := true, next := 6 }),
  (some { write := true, moveLeft := false, next := 2 }, some { write := false, moveLeft := true, next := 7 }),
  (some { write := false, moveLeft := false, next := 2 }, some { write := false, moveLeft := true, next := 8 }),
  (some { write := true, moveLeft := true, next := 12 }, some { write := true, moveLeft := false, next := 1 }),
  (some { write := false, moveLeft := true, next := 8 }, some { write := false, moveLeft := true, next := 10 }),
  (some { write := true, moveLeft := true, next := 49 }, some { write := true, moveLeft := true, next := 10 }),
  (some { write := false, moveLeft := false, next := 13 }, some { write := false, moveLeft := false, next := 23 }),
  (some { write := false, moveLeft := false, next := 14 }, some { write := true, moveLeft := false, next := 13 }),
  (some { write := false, moveLeft := false, next := 15 }, some { write := true, moveLeft := false, next := 14 }),
  (some { write := false, moveLeft := false, next := 16 }, some { write := true, moveLeft := false, next := 15 }),
  (some { write := false, moveLeft := true, next := 17 }, some { write := true, moveLeft := false, next := 16 }),
  (some { write := true, moveLeft := true, next := 19 }, some { write := false, moveLeft := true, next := 18 }),
  (some { write := false, moveLeft := false, next := 17 }, some { write := true, moveLeft := true, next := 19 }),
  (some { write := false, moveLeft := true, next := 20 }, some { write := true, moveLeft := true, next := 19 }),
  (some { write := true, moveLeft := true, next := 21 }, some { write := true, moveLeft := true, next := 20 }),
  (some { write := true, moveLeft := false, next := 34 }, some { write := false, moveLeft := true, next := 22 }),
  (some { write := false, moveLeft := true, next := 1 }, some { write := true, moveLeft := true, next := 22 }),
  (some { write := false, moveLeft := false, next := 24 }, some { write := true, moveLeft := false, next := 23 }),
  (some { write := true, moveLeft := false, next := 30 }, some { write := true, moveLeft := false, next := 25 }),
  (some { write := true, moveLeft := true, next := 26 }, some { write := true, moveLeft := false, next := 25 }),
  (some { write := false, moveLeft := false, next := 36 }, some { write := false, moveLeft := true, next := 27 }),
  (some { write := false, moveLeft := true, next := 28 }, some { write := true, moveLeft := true, next := 27 }),
  (some { write := true, moveLeft := false, next := 29 }, some { write := true, moveLeft := true, next := 28 }),
  (some { write := false, moveLeft := true, next := 1 }, some { write := true, moveLeft := false, next := 29 }),
  (some { write := true, moveLeft := false, next := 45 }, some { write := false, moveLeft := true, next := 31 }),
  (some { write := false, moveLeft := true, next := 32 }, some { write := true, moveLeft := true, next := 31 }),
  (some { write := false, moveLeft := true, next := 33 }, some { write := true, moveLeft := true, next := 32 }),
  (some { write := false, moveLeft := false, next := 26 }, some { write := false, moveLeft := false, next := 21 }),
  (some { write := false, moveLeft := false, next := 35 }, some { write := true, moveLeft := false, next := 34 }),
  (some { write := true, moveLeft := false, next := 30 }, some { write := true, moveLeft := false, next := 35 }),
  (some { write := false, moveLeft := false, next := 37 }, some { write := true, moveLeft := false, next := 36 }),
  (some { write := true, moveLeft := false, next := 38 }, some { write := true, moveLeft := false, next := 37 }),
  (some { write := true, moveLeft := false, next := 39 }, some { write := true, moveLeft := false, next := 38 }),
  (some { write := false, moveLeft := true, next := 27 }, some { write := false, moveLeft := false, next := 40 }),
  (some { write := false, moveLeft := false, next := 41 }, none),
  (some { write := true, moveLeft := false, next := 42 }, some { write := true, moveLeft := true, next := 42 }),
  (some { write := true, moveLeft := false, next := 43 }, some { write := true, moveLeft := true, next := 0 }),
  (some { write := true, moveLeft := false, next := 44 }, some { write := true, moveLeft := false, next := 44 }),
  (some { write := true, moveLeft := false, next := 45 }, some { write := true, moveLeft := false, next := 50 }),
  (some { write := true, moveLeft := true, next := 48 }, some { write := false, moveLeft := false, next := 46 }),
  (some { write := false, moveLeft := false, next := 45 }, some { write := false, moveLeft := false, next := 47 }),
  (some { write := true, moveLeft := false, next := 45 }, some { write := true, moveLeft := false, next := 47 }),
  (some { write := false, moveLeft := true, next := 39 }, some { write := true, moveLeft := true, next := 48 }),
  (some { write := true, moveLeft := true, next := 9 }, some { write := true, moveLeft := true, next := 49 }),
  (some { write := true, moveLeft := true, next := 15 }, some { write := false, moveLeft := false, next := 0 }),
  (some { write := false, moveLeft := false, next := 23 }, some { write := true, moveLeft := false, next := 51 }),
]

def machine : TransitionTable := machineRows

structure Config where
  state : Nat
  head : Int
  tape : Int → Bool

def step (table : TransitionTable) (c : Config) : Option Config :=
  match table[c.state]? with
  | none => none
  | some row =>
      let sym : Nat := if c.tape c.head then 1 else 0
      let tr : Option Transition := if sym = 0 then row.1 else row.2
      match tr with
      | none => none
      | some t =>
          let tape' : Int → Bool := fun p => if p = c.head then t.write else c.tape p
          some { state := t.next,
                  head := if t.moveLeft then c.head - 1 else c.head + 1,
                  tape := tape' }

def run (table : TransitionTable) : Nat → Config → Config
  | 0, c => c
  | n + 1, c =>
      match step table c with
      | none => c
      | some c' => run table n c'

def blank : Config :=
  { state := 0, head := 0, tape := fun _ => false }

def Halts (table : TransitionTable) (c : Config) : Prop :=
  ∃ n : Nat, step table (run table n c) = none

theorem halts_def (c : Config) :
    Halts machine c ↔ ∃ n : Nat, step machine (run machine n c) = none := Iff.rfl

end Cryptids.BrocardPrimes52

namespace Cryptids.BrocardPrimes52

def isPrime (n : Nat) : Bool :=
  2 ≤ n && (List.range (n - 1)).all (fun i => n % (i + 2) != 0)

def BrocardPrimesConjecture : Prop :=
  ∀ p q : Nat, isPrime p = true → isPrime q = true → 3 ≤ p → p < q →
    ∃ a b c d : Nat, p * p < a ∧ a < b ∧ b < c ∧ c < d ∧ d < q * q ∧
      isPrime a = true ∧ isPrime b = true ∧ isPrime c = true ∧ isPrime d = true

/-- The claim to be proved downstream.  This is a definition of the claim, not a proof. -/
def halts_iff_not_conjecture : Prop := Halts machine blank ↔ ¬ BrocardPrimesConjecture

end Cryptids.BrocardPrimes52
