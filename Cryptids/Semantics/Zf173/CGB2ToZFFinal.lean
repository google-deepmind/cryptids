/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFBasicSets3
public import Cryptids.Semantics.Zf173.ZFStages
public import Cryptids.Semantics.Zf173.ZFHull
public import Cryptids.Semantics.Zf173.CGB2ToZF

/-!
# Direction 2 Entry (`C_NEQ + G_B2`: `CGB2Inconsistent → ZFInconsistent`)
(`Cryptids.Semantics.Zf173.CGB2ToZFFinal`)

Instantiates `zfInconsistent_of_cgb2Inconsistent_of_kits` with `basicSetsKit`,
`stagesKit basicSetsKit`, and `hullWF basicSetsKit (stagesKit basicSetsKit)`.
Constructive: `permitted_axioms ⊆ ["propext", "Quot.sound"]`.
-/

@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-- **Direction 2**: `CGB2Inconsistent → ZFInconsistent`. -/
theorem zfInconsistent_of_cgb2Inconsistent :
    CGB2Inconsistent → ZFInconsistent :=
  let kS := stagesKit basicSetsKit
  zfInconsistent_of_cgb2Inconsistent_of_kits basicSetsKit kS (hullWF basicSetsKit kS)

/-- info: 'ConjectureMachines.Semantics.Zf173.zfInconsistent_of_cgb2Inconsistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms zfInconsistent_of_cgb2Inconsistent

end ConjectureMachines.Semantics.Zf173
