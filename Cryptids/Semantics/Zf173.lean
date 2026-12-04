/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFToCGB2Final
public import Cryptids.Semantics.Zf173.CGB2ToZFFinal

/-!
# Constructive Equiconsistency `C_NEQ + G_B2 ↔ ZF` (`Cryptids.Semantics.Zf173`)

Top-level constructive (`permitted_axioms = ["propext", "Quot.sound"]`, zero `Classical.choice`,
zero `sorry`) bidirectional syntactic equiconsistency between the 5-axiom `{→, ∀, ∉, ≠}` coded
Hilbert
calculus `C_NEQ + G_B2` (`ConjectureMachines.Zf173.Logic.CGB2Inconsistent`) and O'Rear's `zf2.nql`
Hilbert system for Zermelo–Fraenkel set theory (`ConjectureMachines.ZFInconsistent`):
- Direction 1 (`ZFInconsistent → CGB2Inconsistent`): `ZFToCGB2Final` via Aczel bisimulation.
- Direction 2 (`CGB2Inconsistent → ZFInconsistent`): `CGB2ToZFFinal` via Foundation-free `WF`-hull.
-/

@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

/-- **Main Equiconsistency Theorem**: `C_NEQ + G_B2` is inconsistent iff O'Rear's `ZFProvable`
derives `v₀ ∈ v₀`, proved constructively (`[propext, Quot.sound]`, zero `Classical.choice`). -/
theorem cgb2Inconsistent_iff_zfInconsistent :
    ConjectureMachines.Zf173.Logic.CGB2Inconsistent ↔ ConjectureMachines.ZFInconsistent :=
  ⟨zfInconsistent_of_cgb2Inconsistent,
    ConjectureMachines.Zf173.Logic.cgb2Inconsistent_of_zfInconsistent⟩

/-- info: 'ConjectureMachines.Semantics.Zf173.cgb2Inconsistent_iff_zfInconsistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cgb2Inconsistent_iff_zfInconsistent

end ConjectureMachines.Semantics.Zf173
