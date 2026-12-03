/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Equiv
public import Cryptids.Semantics.Zf393

/-!
# 173-State ZF Consistency Machine (`Cryptids.Zf173`)

Main entry point for `zf_173` (`ConjectureMachines.Machines.zf173`), combining
[`Cryptids.Zf173.Equiv`](./Zf173/Equiv.lean) and
[`Cryptids.Semantics.Zf393`](./Semantics/Zf393.lean)
to establish all four [`Challenge.lean`](../Challenge.lean) targets:
1. `candidate_fewer_states : candidate.states < reference.states` (`173 < 380`, zero axioms `[]`).
2. `Semantics.halts_candidate_iff_zfInconsistent : Halts candidate ↔ ZFInconsistent`
   (constructive: `[propext, Quot.sound]`, zero `Classical.choice`, from `Equiv.lean`).
3. `Semantics.not_halts_candidate : ¬ Halts candidate` (via `not_zfInconsistent`, from
   `Equiv.lean`).
4. `candidate_equivalent : Halts candidate ↔ Halts reference` (via
   `Zf380.Semantics.halts_candidate_iff_zfInconsistent`).

See [`Cryptids/Semantics/Zf173/README.md`](./Semantics/Zf173/README.md) for the full layer guide.
-/

@[expose] public section

namespace ConjectureMachines.Zf173

open ConjectureMachines

/-- `zf_173` has `173 < 380` states (`[]`, zero axioms). -/
theorem candidate_fewer_states : candidate.states < reference.states := by
  decide

/-- Blank-tape halting equivalence against the 380-state reference machine `zf_380`. -/
theorem candidate_equivalent : Halts candidate ↔ Halts reference :=
  Semantics.halts_candidate_iff_zfInconsistent.trans
    ConjectureMachines.Zf380.Semantics.halts_candidate_iff_zfInconsistent.symm

end ConjectureMachines.Zf173
