/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Complete
public import Cryptids.Semantics.PA.Zf157.RawSound
public import Cryptids.Semantics.PA.Zf157.Embed
public import Cryptids.Semantics.PA.Zf173

/-!
# First-Order `PA` Internalization of `zf_157` (`Cryptids.Semantics.PA.Zf157`)

Top-level entry point exposing both Peano Arithmetic provability targets in `Challenge.lean`:
1. `ConjectureMachines.Semantics.PA.paProvable_halts_zf157_iff_zfInconsistent`:
   `PAProvable ((paHalts Machines.zf157).iff paZFInconsistent)`.
2. `ConjectureMachines.Semantics.PA.paProvable_halts_zf157_iff_zf173`:
   `PAProvable ((paHalts Machines.zf157).iff (paHalts Machines.zf173))`.

Inside an arbitrary model `M` of `PA`:

* the machine halts iff the falsum of its calculus belongs to every definable set closed under
  the rules of the calculus (`ConjectureMachines.Zf157.Arith.sound`,
  `ConjectureMachines.Zf157.Arith.mHalts_of_rules`);
* that holds iff `C_NEQ + G_B2` is inconsistent inside `M`
  (`Zf157.mzfInconsistent_of_rules`, `Zf157.rules_of_mzfInconsistent`), which by `Zf173.Link4`
  is `MZFInconsistent M`.
-/

@[expose] public section

namespace ConjectureMachines.Semantics.PA

open ConjectureMachines

namespace Zf157

/-- Inside every model of `PA`, `zf_157` halts iff `ZF` is inconsistent. -/
theorem mHalts_zf157_iff_mZfInconsistent {M : Type} [PAStructure M] [PAModel M] :
    mHalts M Machines.zf157 ↔ MZFInconsistent M :=
  ⟨fun h => mzfInconsistent_of_rules fun _ r =>
      ConjectureMachines.Zf157.Arith.sound r ConjectureMachines.Zf157.Arith.bootA (.inl ⟨rfl,
          le_rfl⟩) (ConjectureMachines.Zf157.Arith.hlt_boot_iff.mp h),
    fun h => ConjectureMachines.Zf157.Arith.mHalts_of_rules M fun _ r => rules_of_mzfInconsistent r
        h⟩

end Zf157

/-- **Peano Arithmetic proves `zf_157` halts iff `ZF` is inconsistent**
($\mathrm{PA} \vdash \mathrm{Halts}(\mathtt{zf\_157}) \leftrightarrow
\neg\mathrm{Con}(\mathrm{ZF})$). -/
theorem paProvable_halts_zf157_iff_zfInconsistent :
    PAProvable ((paHalts Machines.zf157).iff paZFInconsistent) := by
  rw [paProvable_iff_holdsIn_all_models]
  intro M _ _ v
  rw [← PAM.holdsIn_iff_raw (fun x ↦ ⟨v x⟩)]
  simp only [PAFormula.HoldsIn, paHalts_holdsIn_iff, paZFInconsistent_holdsIn_iff]
  have h := Zf157.mHalts_zf157_iff_mZfInconsistent (M := M)
  exact ⟨h.mp, h.mpr⟩

/-- **Peano Arithmetic proves `zf_157` halts iff `zf_173` halts**
($\mathrm{PA} \vdash \mathrm{Halts}(\mathtt{zf\_157}) \leftrightarrow
  \mathrm{Halts}(\mathtt{zf\_173})$). -/
theorem paProvable_halts_zf157_iff_zf173 :
    PAProvable ((paHalts Machines.zf157).iff (paHalts Machines.zf173)) := by
  rw [paProvable_iff_holdsIn_all_models]
  intro M _ _ v
  rw [← PAM.holdsIn_iff_raw (fun x ↦ ⟨v x⟩)]
  simp only [PAFormula.HoldsIn, paHalts_holdsIn_iff]
  have h := (Zf157.mHalts_zf157_iff_mZfInconsistent (M := M)).trans
    (Zf173.mHalts_zf173_iff_mZfInconsistent (M := M)).symm
  exact ⟨h.mp, h.mpr⟩

end ConjectureMachines.Semantics.PA
