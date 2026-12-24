/-
Copyright 2026 The Cryptids contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Machines

/-!
# BrocardPrimes52

The 52-state Turing machine `brocard_primes_52` (103 defined transitions out of 104),
loaded from `artifacts/brocard_primes_52/machine.txt` (SHA-256
`122b7ea413db7d738e2466ea412f2aaab8c7965295ab368cef98afba10e8b96c`). State `0` is the start
state.

The transition table is registered in `Cryptids/Machines.lean` as `Machines.brocardPrimes52`; this
module re-exports it under its record namespace, following the upstream convention where
`Cryptids/<Name>.lean` holds the machine module and the halting-equivalence proof. The theorem
`ConjectureMachines.Halts brocardPrimes52 ↔ ¬ ...` is proved in
`Cryptids/Semantics/BrocardPrimes52.lean`, built on the helper modules
`Cryptids/BrocardPrimes52{Machinery,Composite,Square,SquareMacros,Stage,Walk,Boot,Final}.lean`.
The statement mirror for `comparator` is `Cryptids/Challenge/BrocardPrimes52.lean`.
-/

@[expose] public section

namespace ConjectureMachines.BrocardPrimes52

/-- Rows of `brocardPrimes52`. -/
def brocardPrimes52Rows : List (List (Option (Fin 2 × Dir × Fin 52))) :=
  load_machine_rows% "artifacts/brocard_primes_52/machine.txt"
/-- The 52-state machine `brocard_primes_52` (`Machines.brocardPrimes52`). -/
def brocardPrimes52 : Machine 52 2 := Machine.ofRows brocardPrimes52Rows

/-- State aliases (used by the transition lemmas of `PROOF_BLUEPRINT.md`). -/
abbrev q0 : Fin 52 := 0
abbrev q1 : Fin 52 := 1
abbrev q2 : Fin 52 := 2
abbrev q3 : Fin 52 := 3
abbrev q4 : Fin 52 := 4
abbrev q5 : Fin 52 := 5
abbrev q6 : Fin 52 := 6
abbrev q7 : Fin 52 := 7

/-- The start configuration on the blank tape: state `0`, reading `false`, with the blank
tape `Tape.mk₁ []`. -/
abbrev c0 : Cfg 52 2 := ⟨0, Tape.mk₁ []⟩

/-- The initial configuration of `brocardPrimes52` is `c0`. -/
theorem init_eq : (init : Cfg 52 2) = c0 := by
  rfl

end ConjectureMachines.BrocardPrimes52
