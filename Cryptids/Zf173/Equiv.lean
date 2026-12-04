/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Bridge
public import Cryptids.Zf173.CGB2Iso
public import Cryptids.Zf173.ConstructiveEnum
public import Cryptids.Semantics.Zf173
public import Cryptids.Semantics.Zf.Soundness

/-!
# Constructive `zf_173 ↔ ZFInconsistent` & Unconditional Non-Halting (`Cryptids.Zf173.Equiv`)

Combines:
- Enumerator simulation (`ConstructiveEnum`): `Halts candidate ↔ CGB2Calc.CGB2Inconsistent`
  (`[propext, Quot.sound]`),
- Calculus isomorphism (`CGB2Iso`): `CGB2Calc.CGB2Inconsistent ↔ Logic.CGB2Inconsistent`
  (`[propext]`),
- Syntactic equiconsistency (`Semantics.Zf173`): `Logic.CGB2Inconsistent ↔ ZFInconsistent`
  (`[propext, Quot.sound]`),
to obtain:
- `ConjectureMachines.Zf173.Semantics.halts_candidate_iff_zfInconsistent : Halts candidate ↔
  ZFInconsistent`
  with **`[propext, Quot.sound]`** (zero `Classical.choice`), and
- `ConjectureMachines.Zf173.Semantics.not_halts_candidate : ¬ Halts candidate`
  from `Semantics.Zf.not_zfInconsistent`.
-/

@[expose] public section

namespace ConjectureMachines.Zf173.Semantics

open ConjectureMachines

/-- Main constructive equivalence for `zf_173` (`["propext", "Quot.sound"]`, no `Classical.choice`):
the 173-state candidate machine `ConjectureMachines.Zf173.candidate` halts on the all-blank tape
if and only if O'Rear's `zf2.nql` Hilbert system is inconsistent (`ZFInconsistent`). -/
theorem halts_candidate_iff_zfInconsistent : Halts candidate ↔ ZFInconsistent :=
  halts_candidate_iff_cGB2Inconsistent.trans
    (CGB2Iso.cGB2Inconsistent_iff.trans Semantics.Zf173.cgb2Inconsistent_iff_zfInconsistent)

/-- **Unconditional Non-Halting of `zf_173`**: since `ZFProvable` is sound in Mathlib's
`ZFSet.{0}` (`not_zfInconsistent`), `candidate` never halts on the blank tape. -/
theorem not_halts_candidate : ¬ Halts candidate := by
  rw [halts_candidate_iff_zfInconsistent]
  exact ConjectureMachines.Semantics.Zf.not_zfInconsistent

/-- info: 'ConjectureMachines.Zf173.Semantics.halts_candidate_iff_zfInconsistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms halts_candidate_iff_zfInconsistent

/-- info: 'ConjectureMachines.Zf173.Semantics.not_halts_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_halts_candidate

end ConjectureMachines.Zf173.Semantics
