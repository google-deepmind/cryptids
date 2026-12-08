/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Riemann80.Program

/-!
# An 80-State Riemann Hypothesis Turing Machine (`Cryptids.Riemann80`)

Combines the verified 80-state `LeftShiftArithHW` VM and 1,769-step blank-tape boot
(`Cryptids.Riemann80.VM`) with the constructive 5-register verification of Shunia's
`ShuniaCounterexample` loop (`Cryptids.Riemann80.Program`) to establish:

1. `candidate_fewer_states : candidate.states < reference.states` (`80 < 95`, zero axioms `[]`).
2. `halts_candidate_iff_counterexample`: `Halts candidate ↔ ∃ M, ShuniaCounterexample (M + 2)`
   (constructive: `[propext, Quot.sound]`).
3. `candidate_equivalent : Halts candidate ↔ Halts reference` (against `Riemann95`, constructive:
   `[propext, Quot.sound]`).

`Cryptids.Semantics.Riemann80` then supplies the unconditional equivalence to
`¬ RiemannHypothesis`.
-/

@[expose] public section

namespace ConjectureMachines.Riemann80

/-- Complete blank-tape execution detects precisely Shunia's counterexamples
(constructive: `[propext, Quot.sound]`). -/
theorem halts_candidate_iff_counterexample :
    Halts candidate ↔ ∃ M : Nat, Riemann120.ShuniaCounterexample (M + 2) :=
  halts_candidate_iff_rmHalts.trans Program.rmHalts_stage5_iff_exists_counterexample

/-- The 80-state blank-tape machine is equivalent to the 95-state reference machine
(constructive: `[propext, Quot.sound]`). -/
theorem candidate_equivalent : Halts candidate ↔ Halts reference :=
  halts_candidate_iff_counterexample.trans
    ConjectureMachines.Riemann95.halts_candidate_iff_counterexample.symm

/-- The new machine has 15 fewer states than the 95-state reference (`80 < 95`, `[]`). -/
theorem candidate_fewer_states : candidate.states < reference.states := by
  decide +kernel

end ConjectureMachines.Riemann80
