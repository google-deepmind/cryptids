/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.Link4
public import Cryptids.Semantics.PA.Zf393.Soundness

/-!
# First-Order `PA` Internalization of `zf_173` (`Cryptids.Semantics.PA.Zf173`)

Top-level entry point exposing both Peano Arithmetic provability targets in
`Challenge.lean`:
1. `ConjectureMachines.Semantics.PA.paProvable_halts_zf173_iff_zfInconsistent`:
   `PAProvable ((paHalts Machines.zf173).iff paZFInconsistent)` (from `Link4`).
2. `ConjectureMachines.Semantics.PA.paProvable_halts_zf173_iff_zf380`:
   `PAProvable ((paHalts Machines.zf173).iff (paHalts Machines.zf380))`
   (combining `Link4` with `PA.Zf393.Soundness.mHalts_zf380_iff_mZfInconsistent`).
-/

@[expose] public section

namespace ConjectureMachines.Semantics.PA

open ConjectureMachines

/-- **Peano Arithmetic proves `zf_173` halts iff `zf_380` halts**
($\mathrm{PA} \vdash \mathrm{Halts}(\mathtt{zf\_173}) \leftrightarrow
  \mathrm{Halts}(\mathtt{zf\_380})$). -/
theorem paProvable_halts_zf173_iff_zf380 :
    PAProvable ((paHalts Machines.zf173).iff (paHalts Machines.zf380)) := by
  rw [paProvable_iff_holdsIn_all_models]
  intro M _ _ v
  rw [← PAM.holdsIn_iff_raw (fun x ↦ ⟨v x⟩)]
  simp only [PAFormula.HoldsIn, paHalts_holdsIn_iff]
  have h := (Zf173.mHalts_zf173_iff_mZfInconsistent (M := M)).trans
    (mHalts_zf380_iff_mZfInconsistent (M := M)).symm
  exact ⟨h.mp, h.mpr⟩

end ConjectureMachines.Semantics.PA
