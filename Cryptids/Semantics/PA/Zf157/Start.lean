/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Sound
public import Cryptids.Semantics.PA.Zf157.ArithPhys

/-!
# The first clean frame of the 157-state machine inside a model of PA

The machine halts from the blank tape iff the register machine halts from its first clean
frame.
-/

@[expose] public section

noncomputable section
namespace ConjectureMachines.Zf157.Arith

open FirstOrder FirstOrder.Language
open ZfcIndependentTm ZfcIndependentTm.Bootloader ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm.Sigma1
open ConjectureMachines ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ConjectureMachines.Zf157.RM (Reg NI z157N)

variable {M : Type} [PAStructure M] [PAModel M]

/-- The state of the first clean frame. -/
def bootA : SA M := ⟨0, 2, 0, 0, 0⟩

theorem boot_eq (h18 : 18 < z157Len) :
    ArithRMState.ofNat (PAM M) bootState = st 18 h18 (RepA bootA) := by
  change (⟨bootState.pc, fun r => ofNatA (PAM M) (bootState.regs r)⟩ :
    ArithRMState (PAM M) z157NumRegs z157Len) = ⟨⟨18, h18⟩, fin8 (RepA bootA)⟩
  congr 1
  funext r
  fin_cases r <;>
    simp [bootState, z157BootRegs, fin8, RepA, bootA, mk8, ConjectureMachines.Zf157.RM.regOf,
        ofNatA_pam]

theorem hlt_boot_iff :
    mHalts M Machines.zf157 ↔ Hlt (18, RepA (bootA (M := M))) := by
  rw [mHalts_iff_rmHalts]
  have h18 : 18 < z157Len := by decide
  rw [boot_eq h18]
  exact ⟨fun h => ⟨h18, h⟩, fun ⟨_, h⟩ => h⟩

end ConjectureMachines.Zf157.Arith
