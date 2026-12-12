/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157
public import Cryptids.Semantics.PA.Adequacy
public import Cryptids.Semantics.Zf.Soundness
public import Cryptids.Zf173

/-!
# 157-State ZF Consistency Machine (`Cryptids.Zf157`)

Main entry point for `zf_157` (`ConjectureMachines.Machines.zf157`), establishing all four
[`Challenge.lean`](../Challenge.lean) targets:
1. `candidate_fewer_states : candidate.states < reference.states` (`157 < 173`, zero axioms `[]`).
2. `Semantics.halts_candidate_iff_zfInconsistent : Halts candidate ↔ ZFInconsistent`: the instance
   in the standard model of
   `Semantics.PA.paProvable_halts_zf157_iff_zfInconsistent`
   ([`Cryptids.Semantics.PA.Zf157`](./Semantics/PA/Zf157.lean)), read through the adequacy of
   `paHalts` and `paZFInconsistent`.
3. `Semantics.not_halts_candidate : ¬ Halts candidate` (via `not_zfInconsistent`).
4. `candidate_equivalent : Halts candidate ↔ Halts reference` (via
   `Zf173.Semantics.halts_candidate_iff_zfInconsistent`).

See [`artifacts/zf_157/README.md`](../artifacts/zf_157/README.md) for the machine.
-/

@[expose] public section

namespace ConjectureMachines.Zf157

open ConjectureMachines ConjectureMachines.Semantics.PA

/-- 173-state ZF consistency reference machine (`zf_173`). -/
abbrev reference : BundledMachine 2 := Machines.zf173.bundle

/-- 157-state ZF consistency candidate machine (`zf_157`). -/
abbrev candidate : BundledMachine 2 := Machines.zf157.bundle

/-- `zf_157` has `157 < 173` states (`[]`, zero axioms). -/
theorem candidate_fewer_states : candidate.states < reference.states := by
  decide

namespace Semantics

/-- The 157-state candidate machine halts on the all-blank tape if and only if `ZF` is
inconsistent. -/
theorem halts_candidate_iff_zfInconsistent : Halts candidate ↔ ZFInconsistent := by
  have h := paProvable_sound_nat _ paProvable_halts_zf157_iff_zfInconsistent (fun _ => 0)
  simp only [PAFormula.Holds] at h
  change ConjectureMachines.Halts Machines.zf157 ↔ ZFInconsistent
  rw [← paHalts_holds_iff_halts Machines.zf157 (fun _ => 0),
    ← paZFInconsistent_holds_iff_zfInconsistent (fun _ => 0)]
  exact ⟨h.1, h.2⟩

/-- Since `ZF` is consistent in `ZFSet.{0}` (`not_zfInconsistent`), `candidate` never halts on
the blank tape. -/
theorem not_halts_candidate : ¬ Halts candidate := by
  rw [halts_candidate_iff_zfInconsistent]
  exact ConjectureMachines.Semantics.Zf.not_zfInconsistent

end Semantics

/-- Blank-tape halting equivalence against the 173-state reference machine `zf_173`. -/
theorem candidate_equivalent : Halts candidate ↔ Halts reference :=
  Semantics.halts_candidate_iff_zfInconsistent.trans
    ConjectureMachines.Zf173.Semantics.halts_candidate_iff_zfInconsistent.symm

/-- info: 'ConjectureMachines.Zf157.candidate_fewer_states' does not depend on any axioms -/
#guard_msgs in
#print axioms candidate_fewer_states

/-- info: 'ConjectureMachines.Zf157.candidate_equivalent' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms candidate_equivalent

/-- info: 'ConjectureMachines.Zf157.Semantics.not_halts_candidate' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Semantics.not_halts_candidate

end ConjectureMachines.Zf157
