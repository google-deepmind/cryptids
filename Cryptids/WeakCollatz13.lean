/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.ReductionSupport.WeakCollatz13.Main
public import Cryptids.WeakCollatz15

/-!
# WeakCollatz13 (`weak_collatz_13`)

A 13-state, two-symbol machine halting on the blank tape exactly when a
nontrivial positive Collatz cycle exists. It has two fewer working states
than this repository's 15-state reference. The equivalence is proved for
the native `Machine 13 2`, `Tape`, `step`, and `Halts` definitions.

## Construction

The tape stores original value `n` as `v = n - 2`, so its arithmetic is
`v/2 - 1` on even values and `(3v+3)/2` on odd values. A round of encoded
bound `M` uses `M-1` physical cells with a single value hole. Equality is
recognized during overflow cleanup, rather than by a separate final scan.
Encoded bounds advance through multiples of six, corresponding to original
maxima `8, 14, 20, ...`. The value shift lets dispatch share the odd-entry
state; the freed state shifts even results left and aborts at original value
4. The blank tape reaches the first round in 19 instructions.

The proof searches bounded periods to find the least cycle maximum. Conversely,
a halting trace bounds the number of rounds needed to find a cycle witness.
Both directions are constructive.

## Provenance and Attribution

Tomasz Polaczyk developed the 13-state machine and its Lean proofs with
GPT-6.3-Astra in December 2026. The marker and hole arithmetic builds on
Charlie Reams's 14-state binary design in `calr3/tinycryptids`. The proof
uses this repository's native tape semantics and its public cycle-maximum
and pigeonhole lemmas.
-/

@[expose] public section

namespace ConjectureMachines.WeakCollatz13

/-- 15-state Weak Collatz reference machine (`weak_collatz_15`). -/
abbrev reference : BundledMachine 2 := Machines.weakCollatz15.bundle

/-- 13-state Weak Collatz candidate machine (`weak_collatz_13`). -/
abbrev candidate : BundledMachine 2 := Machines.weakCollatz13.bundle

/-- The 13-state candidate and 15-state reference recognize the same
    nontrivial-cycle existence statement from a blank tape. -/
theorem candidate_equivalent : Halts candidate ↔ Halts reference :=
  halts_weakCollatz13_iff_bounded_cycle.trans
    WeakCollatz15.halts_weakCollatz15_iff_bounded_cycle.symm

/-- The candidate has two fewer working states: `13 < 15`. -/
theorem candidate_fewer_states : candidate.states < reference.states := by
  decide +kernel

end ConjectureMachines.WeakCollatz13
