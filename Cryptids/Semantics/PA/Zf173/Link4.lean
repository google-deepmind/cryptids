/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Completeness
public import Cryptids.Semantics.PA.Zf173.Link123
public import Cryptids.Semantics.PA.Zf173.InternalZFToCGB2
public import Cryptids.Semantics.PA.Zf173.InternalStagesAndHull

/-!
# Internal `zf_173 ↔ ZFInconsistent` in Every `PAModel` & `PA ⊢ Halts(zf_173) ↔ ¬Con(ZF)`

Combines:
- Links 1–3 (`Link123`): `mHalts M Machines.zf173 ↔ CInconsistentA (PAM M)`,
- Forward (`InternalZFToCGB2`): `MZFInconsistent M → CInconsistentA (PAM M)` via internal Aczel
  bisimulation + `nd_to_cgb2`,
- Backward (`InternalStagesAndHull`): `CInconsistentA (PAM M) → MZFInconsistent M` via internal
  Foundation-free `WF`-hull + `nd_to_zf`,
and lifts the resulting equivalence across all first-order `PAModel`s via Gödel–Henkin completeness
(`paProvable_iff_holdsIn_all_models`) to obtain:
- `ConjectureMachines.Semantics.PA.paProvable_halts_zf173_iff_zfInconsistent`.
-/

@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173

open ConjectureMachines
open ConjectureMachines.Semantics.PA

/-- Inside every first-order model `M` of Peano Arithmetic, internal `ZF`
inconsistency (`MZFInconsistent M`) holds if and only if internal `C_NEQ + G_B2` inconsistency
(`CInconsistentA (PAM M)`) holds. -/
theorem mzfInconsistent_iff_cInconsistentA {M : Type} [PAStructure M] [PAModel M] :
    MZFInconsistent M ↔ ZfcIndependentTm.Sigma1.CInconsistentA (PAM M) :=
  ⟨mzfInconsistent_to_cInconsistentA, cInconsistentA_to_mzfInconsistent⟩

/-- **Links 1–4**: inside every first-order model `M` of Peano Arithmetic, `Machines.zf173` halts
if and only if `MZFInconsistent M` holds. -/
theorem mHalts_zf173_iff_mZfInconsistent {M : Type} [PAStructure M] [PAModel M] :
    mHalts M Machines.zf173 ↔ MZFInconsistent M :=
  mHalts_zf173_iff_cInconsistentA.trans mzfInconsistent_iff_cInconsistentA.symm

end ConjectureMachines.Semantics.PA.Zf173

namespace ConjectureMachines.Semantics.PA

open ConjectureMachines

/-- **Peano Arithmetic proves `zf_173` halts iff `ZF` is inconsistent**
($\mathrm{PA} \vdash \mathrm{Halts}(\mathtt{zf\_173}) \leftrightarrow
  \neg\mathrm{Con}(\mathrm{ZF})$). -/
theorem paProvable_halts_zf173_iff_zfInconsistent :
    PAProvable ((paHalts Machines.zf173).iff paZFInconsistent) := by
  rw [paProvable_iff_holdsIn_all_models]
  intro M _ _ v
  rw [← PAM.holdsIn_iff_raw (fun x ↦ ⟨v x⟩)]
  simp only [PAFormula.HoldsIn, paHalts_holdsIn_iff, paZFInconsistent_holdsIn_iff]
  exact ⟨(Zf173.mHalts_zf173_iff_mZfInconsistent (M := M)).mp,
    (Zf173.mHalts_zf173_iff_mZfInconsistent (M := M)).mpr⟩

end ConjectureMachines.Semantics.PA
