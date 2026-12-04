/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.PAHaltsBridge
public import Cryptids.Semantics.PA.Zf173.CEnumSoundnessArith

/-!
# `zf_173` Halting ↔ Internal `C_NEQ + G_B2` Inconsistency in Every `PAModel`

Combines the machine-side bridges (`PAMBridge`: `PAM M ⊨ PA`, `PAHaltsBridge`:
`mHalts M Machines.zf173 ↔ PAM M ⊨ sigma1Halts recordMachine`, and `CEnumSoundnessArith`:
`A ⊨ sigma1Halts recordMachine ↔ CInconsistentA A` for every `A ⊨ PA`)
into the internal equivalence `mHalts M Machines.zf173 ↔ CInconsistentA (PAM M)`.
-/

@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173

open ConjectureMachines.Semantics.PA

/-- Inside every first-order model `M` of Peano Arithmetic, `Machines.zf173`
halts if and only if `C_NEQ + G_B2` is internally inconsistent in `PAM M`. -/
theorem mHalts_zf173_iff_cInconsistentA {M : Type} [PAStructure M] [PAModel M] :
    mHalts M Machines.zf173 ↔ ZfcIndependentTm.Sigma1.CInconsistentA (PAM M) :=
  mHalts_zf173_iff_sigma1Halts.trans
    (ZfcIndependentTm.Sigma1.sigma1Halts_iff_cInconsistentA (pam_models_PA (M := M)))

end ConjectureMachines.Semantics.PA.Zf173
