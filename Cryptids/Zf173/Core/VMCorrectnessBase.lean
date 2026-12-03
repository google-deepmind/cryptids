/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.TuringMachine
public import Cryptids.Zf173.Core.Bootloader
public import Cryptids.Zf173.Core.MachineDef
public import Cryptids.Zf173.Core.RMDefs
public import ZfThirdParty.FrameLayout
public import ZfThirdParty.RegisterProtocol
public import ZfThirdParty.Window
public import ZfThirdParty.Traversal
public import ZfThirdParty.Sites
public import ZfThirdParty.Tree
public import ZfThirdParty.TreeData

/-!
# Concrete `zf_173` Bootstrap Instantiation & Re-Export Hub
(`Cryptids.Zf173.Core.VMCorrectnessBase`)

Re-exports Google's abstract register-machine layer (`Cryptids.Zf173.Core.RMDefs`) and the
7 MIT-adapted contextual DAG VM / `TreeData` / `recordHW` modules (`ZfThirdParty.*`, isolated
under `third_party/jamesyc_busybeaver/`), and defines the concrete blank-tape bootstrap
segments (`recordBoot_*`) connecting the all-blank tape to the canonical VM configuration.
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm

section RecordInstanceBase

open ZfcIndependentTm.Bootloader

abbrev recordBase : ℤ := -8
def recordInitRho : List Bool := []
abbrev recordInitPad : ℕ := 0

def recordBootLogicalRegs : Fin recordNumRegs → ℕ :=
  fun r => [0, 2, 3, 0, 0, 0, 0, 6, 0].getD r.val 0
def recordBootPhysRegs : Fin recordNumRegs → ℕ :=
  fun r => recordBootLogicalRegs (recordInvPhysReg r)

def recordBootLogicalState : RMState recordNumRegs recordProgLen :=
  { pc := ⟨12, by decide⟩, regs := recordBootLogicalRegs }

def recordBootPhysState : RMState recordNumRegs recordProgLen :=
  { pc := ⟨12, by decide⟩, regs := recordBootPhysRegs }

def recordCanonicalState : RMState recordNumRegs recordProgLen :=
  { pc := ⟨21, by decide⟩, regs := fun r => [2, 0, 0, 0, 0, 0, 0, 0, 0].getD r.val 0 }

theorem recordHW_valid : recordHW.checkArithHW recordMachine = true := by decide +kernel

abbrev recordWindowFuel : ℕ := 169

theorem recordInitState_live : recordLive recordBootPhysState.pc = true := by decide +kernel

theorem recordBoot_frame :
    recordBootedZConfig.toConfig =
      (recordHW.frameZConfig recordSitePath recordBase recordInitRho recordBootPhysState.pc
        recordBootPhysState.regs recordInitPad).toConfig :=
  (ZConfig.toConfig_eq_iff _ _).mpr (by decide +kernel)

abbrev recordBootMergeSteps : ℕ := 762

private def recordBootRmCkpt_0 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨19, by decide⟩, regs := fun r => [0, 2, 3, 0, 0, 0, 4, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_1 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2621, by decide⟩, regs := fun r => [1, 3, 3, 0, 0, 0, 5, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_2 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨7, by decide⟩, regs := fun r => [1, 4, 3, 0, 0, 0, 0, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_3 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨29, by decide⟩, regs := fun r => [2, 4, 0, 0, 0, 2, 0, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_4 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2560, by decide⟩, regs := fun r => [2, 1, 0, 0, 0, 2, 2, 1, 0].getD r.val 0 }
private def recordBootRmCkpt_5 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2562, by decide⟩, regs := fun r => [2, 1, 0, 0, 0, 2, 1, 7, 0].getD r.val 0 }
private def recordBootRmCkpt_6 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2565, by decide⟩, regs := fun r => [2, 0, 1, 0, 0, 2, 0, 8, 0].getD r.val 0 }
private def recordBootRmCkpt_7 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2576, by decide⟩, regs := fun r => [2, 0, 7, 0, 0, 2, 1, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_8 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2574, by decide⟩, regs := fun r => [2, 0, 0, 0, 0, 2, 3, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_9 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2579, by decide⟩, regs := fun r => [2, 0, 0, 0, 0, 2, 3, 5, 0].getD r.val 0 }
private def recordBootRmCkpt_10 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2583, by decide⟩, regs := fun r => [2, 2, 0, 0, 0, 2, 0, 11, 0].getD r.val 0 }
private def recordBootRmCkpt_11 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2586, by decide⟩, regs := fun r => [2, 1, 0, 0, 0, 2, 0, 14, 0].getD r.val 0 }
private def recordBootRmCkpt_12 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2588, by decide⟩, regs := fun r => [2, 27, 0, 0, 0, 2, 0, 8, 0].getD r.val 0 }
private def recordBootRmCkpt_13 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2585, by decide⟩, regs := fun r => [2, 52, 0, 0, 0, 2, 0, 1, 0].getD r.val 0 }
private def recordBootRmCkpt_14 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2590, by decide⟩, regs := fun r => [2, 49, 0, 0, 0, 2, 11, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_15 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2590, by decide⟩, regs := fun r => [2, 33, 0, 0, 0, 2, 27, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_16 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2590, by decide⟩, regs := fun r => [2, 17, 0, 0, 0, 2, 43, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_17 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2590, by decide⟩, regs := fun r => [2, 1, 0, 0, 0, 2, 59, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_18 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2597, by decide⟩, regs := fun r => [2, 0, 0, 0, 0, 0, 50, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_19 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2600, by decide⟩, regs := fun r => [2, 0, 0, 0, 0, 0, 39, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_20 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2599, by decide⟩, regs := fun r => [2, 0, 0, 0, 0, 0, 29, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_21 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2597, by decide⟩, regs := fun r => [2, 0, 0, 0, 0, 0, 18, 0, 0].getD r.val 0 }
private def recordBootRmCkpt_22 : RMState recordNumRegs recordProgLen :=
  { pc := ⟨2600, by decide⟩, regs := fun r => [2, 0, 0, 0, 0, 0, 7, 0, 0].getD r.val 0 }
private theorem recordBoot_rmSeg_0 :
    ((rmSteps recordLogicalProg 32 recordBootLogicalState).map
      (rmStateEq · recordBootRmCkpt_0)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_1 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_0).map
      (rmStateEq · recordBootRmCkpt_1)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_2 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_1).map
      (rmStateEq · recordBootRmCkpt_2)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_3 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_2).map
      (rmStateEq · recordBootRmCkpt_3)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_4 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_3).map
      (rmStateEq · recordBootRmCkpt_4)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_5 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_4).map
      (rmStateEq · recordBootRmCkpt_5)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_6 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_5).map
      (rmStateEq · recordBootRmCkpt_6)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_7 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_6).map
      (rmStateEq · recordBootRmCkpt_7)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_8 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_7).map
      (rmStateEq · recordBootRmCkpt_8)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_9 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_8).map
      (rmStateEq · recordBootRmCkpt_9)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_10 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_9).map
      (rmStateEq · recordBootRmCkpt_10)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_11 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_10).map
      (rmStateEq · recordBootRmCkpt_11)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_12 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_11).map
      (rmStateEq · recordBootRmCkpt_12)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_13 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_12).map
      (rmStateEq · recordBootRmCkpt_13)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_14 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_13).map
      (rmStateEq · recordBootRmCkpt_14)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_15 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_14).map
      (rmStateEq · recordBootRmCkpt_15)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_16 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_15).map
      (rmStateEq · recordBootRmCkpt_16)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_17 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_16).map
      (rmStateEq · recordBootRmCkpt_17)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_18 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_17).map
      (rmStateEq · recordBootRmCkpt_18)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_19 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_18).map
      (rmStateEq · recordBootRmCkpt_19)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_20 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_19).map
      (rmStateEq · recordBootRmCkpt_20)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_21 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_20).map
      (rmStateEq · recordBootRmCkpt_21)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_22 :
    ((rmSteps recordLogicalProg 32 recordBootRmCkpt_21).map
      (rmStateEq · recordBootRmCkpt_22)).getD false = true := by
  decide +kernel
private theorem recordBoot_rmSeg_23 :
    ((rmSteps recordLogicalProg 26 recordBootRmCkpt_22).map
      (rmStateEq · recordCanonicalState)).getD false = true := by
  decide +kernel

theorem recordBoot_lift_segments {Q : RMState recordNumRegs recordProgLen → Prop}
    (hstep : ∀ {k : ℕ} {s₁ s₂ : RMState recordNumRegs recordProgLen},
      ((rmSteps recordLogicalProg k s₁).map (rmStateEq · s₂)).getD false = true → Q s₂ → Q s₁)
    (hc : Q recordCanonicalState) :
    Q recordBootLogicalState :=
  hstep recordBoot_rmSeg_0 (hstep recordBoot_rmSeg_1 (hstep recordBoot_rmSeg_2
    (hstep recordBoot_rmSeg_3 (hstep recordBoot_rmSeg_4 (hstep recordBoot_rmSeg_5
    (hstep recordBoot_rmSeg_6 (hstep recordBoot_rmSeg_7 (hstep recordBoot_rmSeg_8
    (hstep recordBoot_rmSeg_9 (hstep recordBoot_rmSeg_10 (hstep recordBoot_rmSeg_11
    (hstep recordBoot_rmSeg_12 (hstep recordBoot_rmSeg_13 (hstep recordBoot_rmSeg_14
    (hstep recordBoot_rmSeg_15 (hstep recordBoot_rmSeg_16 (hstep recordBoot_rmSeg_17
    (hstep recordBoot_rmSeg_18 (hstep recordBoot_rmSeg_19 (hstep recordBoot_rmSeg_20
    (hstep recordBoot_rmSeg_21 (hstep recordBoot_rmSeg_22 (hstep recordBoot_rmSeg_23
    (hc))))))))))))))))))))))))

theorem recordBoot_to_canonical :
    RMHalts recordLogicalProg recordBootLogicalState ↔
      RMHalts recordLogicalProg recordCanonicalState :=
  (rmHalts_of_rmStepsEq recordBoot_rmSeg_0).trans ((rmHalts_of_rmStepsEq recordBoot_rmSeg_1).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_2).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_3).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_4).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_5).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_6).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_7).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_8).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_9).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_10).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_11).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_12).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_13).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_14).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_15).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_16).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_17).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_18).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_19).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_20).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_21).trans
    ((rmHalts_of_rmStepsEq recordBoot_rmSeg_22).trans
    (rmHalts_of_rmStepsEq recordBoot_rmSeg_23)))))))))))))))))))))))

end RecordInstanceBase

end ZfcIndependentTm.VMCorrectness
