/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.CGB2SOps4
public import Cryptids.Semantics.Zf173.CGB2BisimKit
public import Cryptids.Semantics.Zf173.ZFToCGB2

/-!
# Direction 1 Entry (`ZFInconsistent → CGB2Inconsistent`) (`Cryptids.Semantics.Zf173.ZFToCGB2Final`)

Instantiates `cgb2Inconsistent_of_zfInconsistent_of_kits` with `SOps.sOpsKit` and
`bisimKit SOps.sOpsKit`. Constructive: `permitted_axioms ⊆ ["propext", "Quot.sound"]`.
-/

@[expose] public section

namespace ConjectureMachines.Zf173.Logic

/-- **Direction 1**: `ConjectureMachines.ZFInconsistent → CGB2Inconsistent`. -/
theorem cgb2Inconsistent_of_zfInconsistent :
    ConjectureMachines.ZFInconsistent → CGB2Inconsistent :=
  cgb2Inconsistent_of_zfInconsistent_of_kits SOps.sOpsKit (bisimKit SOps.sOpsKit)

end ConjectureMachines.Zf173.Logic
