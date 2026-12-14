/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Riemann78Definition
public import Cryptids.Riemann80.VM

/-!
# 78-State Riemann Hypothesis VM Verification & Blank-Tape Boot (`Cryptids.Riemann78.VM`)

Verifies the 78-state binary Turing machine `artifacts/riemann_78/machine.txt` against the
unchanged 91-site 5-register `DAGTree 5` program of `Cryptids.Riemann80.VM` (`shuniaDAG`,
`shuniaPhysProg`, `shuniaSitePath`, `physReg`) using `ZfThirdParty`'s parametric
`LeftShiftArithHW` checkers and `Bootloader.FastBoot`:

1. `riemann78HW_valid`: kernel-checked `checkArithHW` for the 26-state backend.
2. `riemann78Sites_valid`: kernel-checked `checkTreeSite` across all 91/91 sites.
3. `riemann78TM_boot`: pure-kernel `FastBoot` (`5,104` macro-steps = `5,776` raw TM steps)
   from the all-blank tape to canonical `frameZConfigExtra` at `pc = 58`,
   `lregs = [0, 2, 1, 2, 5]`, `pad = 0`, with a 13-cell `extra` file.
4. `boot_to_stage7`: 113-step abstract RM bridge from `(pc = 58, [0, 2, 1, 2, 5])` to the stage
   boundary `(pc = 90, [0, 0, 0, 7, 0])` (`M = 7`, `n = 9`).
5. `halts_candidate_iff_rmHalts`: constructive (`[propext, Quot.sound]`, zero `Classical.choice`)
   equivalence `ConjectureMachines.Halts candidate ↔ RMHalts shuniaLogicalProg (stageState 7)`.
-/

@[expose] public section

namespace ConjectureMachines.Riemann78

open ConjectureMachines
open ZfcIndependentTm
open ZfcIndependentTm.Bootloader
open ZfcIndependentTm.VMCorrectness
open ConjectureMachines.Riemann80.ExtraFrame

/-! ## 1. Balanced-BST Machine Loader & Hardware Specification -/

abbrev numStates : ℕ := 78

instance : NeZero numStates := ⟨by decide⟩

open scoped ZfcIndependentTm.MachineLoader in
/-- 78-state Riemann Hypothesis TM loaded into a balanced `O(log 78)` BST. -/
def riemann78TM : TM numStates :=
  load_tm_bst% "artifacts/riemann_78/machine.txt"

def fin78 (n : ℕ) (h : n < 78 := by decide) : Fin numStates := ⟨n, h⟩

/-- Concrete `LeftShiftArithHW 78 5` hardware state assignment (`W = 15`, `GUARD = 01111`):
`riemann80HW` with every state index shifted down by two. -/
def riemann78HW : LeftShiftArithHW numStates Riemann80.numRegs where
  winWidth := 15
  homeGuard := [false, true, true, true, true]
  root := fin78 1
  copy0 := fin78 14
  copy1 := fin78 15
  delBegin := fin78 16
  delTest := fin78 17
  gateArith := fin78 18
  retS := fin78 75
  retZ := fin78 76
  readSuccess := fin78 73
  readZero := fin78 74
  chainI := fun j =>
    match j with
    | 0 => fin78 14
    | 1 => fin78 8
    | 2 => fin78 9
    | 3 => fin78 10
    | 4 => fin78 11
    | 5 => fin78 12
    | _ => fin78 13
  chainD := fun j =>
    match j with
    | 0 => fin78 16
    | 1 => fin78 2
    | 2 => fin78 3
    | 3 => fin78 4
    | 4 => fin78 5
    | 5 => fin78 6
    | _ => fin78 7

/-! ## 2. Kernel-Checked Hardware & All-91-Sites Verification -/

theorem riemann78HW_valid : riemann78HW.checkArithHW riemann78TM = true := by
  decide +kernel

theorem riemann78Sites_valid (pc : Fin Riemann80.progLen) :
    riemann78HW.checkTreeSite riemann78TM Riemann80.windowFuel Riemann80.shuniaPhysProg
      Riemann80.shuniaSitePath pc = true := by
  have hall : (List.finRange Riemann80.progLen).all (fun p =>
      riemann78HW.checkTreeSite riemann78TM Riemann80.windowFuel Riemann80.shuniaPhysProg
        Riemann80.shuniaSitePath p) = true := by
    decide +kernel
  exact List.all_eq_true.mp hall pc (List.mem_finRange pc)

/-! ## 3. Pure-Kernel 5,104-Macro-Step Blank-Tape Boot & 113-Step RM Warm-Up -/

abbrev bootBase : ℤ := -34
def bootRho : List Bool := [false, false, true, true, true, true, false, true, true, false, true,
  false, false, false, true, true, true, false, false, true, false, false, false, true, false,
  false, true, true, true]
def bootExtra : List ℕ := [6, 4, 2, 2, 2, 3, 2, 8, 2, 3, 2, 3, 1]
abbrev bootPad : ℕ := 0

def bootLogicalRegs : Fin Riemann80.numRegs → ℕ :=
  fun r => [0, 2, 1, 2, 5].getD r.val 0

def bootPhysRegs : Fin Riemann80.numRegs → ℕ :=
  fun r => bootLogicalRegs (Riemann80.invPhysReg r)

def bootLogicalState : RMState Riemann80.numRegs Riemann80.progLen :=
  ⟨⟨58, by decide⟩, bootLogicalRegs⟩

def bootPhysState : RMState Riemann80.numRegs Riemann80.progLen :=
  ⟨⟨58, by decide⟩, bootPhysRegs⟩

/-- Canonical Zipper frame reached by `riemann78TM` from the all-`false` tape. -/
def bootTargetZConfig : ZConfig numStates :=
  frameZConfigExtra riemann78HW Riemann80.shuniaSitePath bootBase bootRho bootExtra
    bootPhysState.pc bootPhysState.regs bootPad

private def bootCkpt0 : ZConfig numStates :=
  ⟨some ⟨21, by decide⟩, (-34 : ℤ),
    ⟨[true, true, false, false, false, false, true, true, true, true, true, true, true, true, true,
      false],
      true,
      [false, true, true, true, true, false, false, true, true, true, true, false, true, true,
        false, true, false, false, false, true, true, true, false, false, true, false, false, false,
        true, false, false, true, true, true, false]⟩⟩

private def bootCkpt1 : ZConfig numStates :=
  ⟨some ⟨8, by decide⟩, (-87 : ℤ),
    ⟨[true, true, false],
      false,
      [false, false, true, true, true, false, true, true, true, false, true, true, true, false,
        true, true, true, false, true, true, true, true, true, false, true, true, true, true, false,
        false, false, false, true, false, true, true, true, false, true, true, true, true, true,
        true, true, true, false, false, false, false, true, true, true, false, true, true, true,
        true, false, false, true, true, true, true, false, true, true, false, true, false, false,
        false, true, true, true, false, false, true, false, false, false, true, false, false, true,
        true, true, false]⟩⟩

private def bootCkpt2 : ZConfig numStates :=
  ⟨some ⟨17, by decide⟩, (-91 : ℤ),
    ⟨[true, true, true, true, true, true, true, true, false, true, true, true, false, true, true,
      true, true, false, true, true, true, false, true, true, true, true, false, true, true],
      true,
      [true, false, true, true, true, false, true, true, true, false, true, true, true, false, true,
        true, true, false, true, true, true, false, true, true, true, true, true, false, true, true,
        true, true, false, false, false, false, true, false, true, true, true, false, true, true,
        true, true, true, true, true, true, false, false, false, false, true, true, true, false,
        true, true, true, true, false, false, true, true, true, true, false, true, true, false,
        true, false, false, false, true, true, true, false, false, true, false, false, false, true,
        false, false, true, true, true, false]⟩⟩

private def bootCkpt3 : ZConfig numStates :=
  ⟨some ⟨75, by decide⟩, (-62 : ℤ),
    ⟨[false, true, true, false, true, true, true, true, true, false, true, true, true, false, true,
      true, true, false, true, true, true, false, true, true, true, false, true, true, true, false,
      true, true, true, true, true, true, true, true, true, false, true, true, true, false, true,
      true, true, true, false, true, true, true, false, true, true, true, true, false, true, true],
      true,
      [true, true, true, true, false, false, false, true, false, true, true, true, false, true,
        true, true, true, true, true, true, true, false, false, false, false, true, true, true,
        false, true, true, true, true, false, false, true, true, true, true, false, true, true,
        false, true, false, false, false, true, true, true, false, false, true, false, false, false,
        true, false, false, true, true, true, false]⟩⟩

private def bootCkpt4 : ZConfig numStates :=
  ⟨some ⟨16, by decide⟩, (-51 : ℤ),
    ⟨[true, true, false, true, false, true, true, false, true, true, true, true, true, true, true,
      false, true, true, true, true, true, false, true, true, true, false, true, true, true, false,
      true, true, true, false, true, true, true, true, false, true, true, true, false, true, true,
      true, true, true, true, true, true, true, false, true, true, true, false, true, true, true,
      true, false, true, true, true, false, true, true, true, true, false, true, true],
      true,
      [false, true, true, true, true, true, true, false, true, false, false, true, false, true,
        true, false, true, false, true, true, true, true, false, false, true, true, true, true,
        false, true, true, false, true, false, false, false, true, true, true, false, false, true,
        false, false, false, true, false, false, true, true, true, false]⟩⟩

private def bootCkpt5 : ZConfig numStates :=
  ⟨some ⟨15, by decide⟩, (-128 : ℤ),
    ⟨[],
      false,
      [true, true, false, true, true, true, true, false, true, true, true, false, true, true, true,
        true, false, true, true, true, false, true, true, true, true, true, true, true, true, true,
        false, true, true, true, false, true, true, true, true, false, true, true, true, false,
        true, true, true, false, true, true, true, false, true, true, true, true, true, false, true,
        true, true, true, true, true, true, false, true, true, false, true, true, false, true, true,
        false, true, true, true, true, true, true, true, false, true, false, false, true, true,
        true, true, true, true, false, true, false, true, true, true, true, false, false, true,
        true, true, true, false, true, true, false, true, false, false, false, true, true, true,
        false, false, true, false, false, false, true, false, false, true, true, true, false]⟩⟩

private def bootCkpt6 : ZConfig numStates :=
  ⟨some ⟨75, by decide⟩, (-116 : ℤ),
    ⟨[false, true, false, true, true, true, false, true, true, true, true, false, true, true],
      true,
      [true, true, false, true, true, true, false, true, true, true, true, true, true, true, true,
        true, false, true, true, true, false, true, true, true, true, false, true, true, true,
        false, true, true, true, false, true, true, true, false, true, true, true, true, true,
        false, true, true, true, true, true, true, true, false, true, true, false, true, true, true,
        false, true, false, true, true, true, true, true, true, true, false, true, false, false,
        true, true, true, true, false, false, true, true, false, true, false, true, true, true,
        true, false, false, true, true, true, true, false, true, true, false, true, false, false,
        false, true, true, true, false, false, true, false, false, false, true, false, false, true,
        true, true, false]⟩⟩

private def bootCkpt7 : ZConfig numStates :=
  ⟨some ⟨17, by decide⟩, (-91 : ℤ),
    ⟨[true, false, true, true, true, true, false, true, true, true, false, true, true, true, true,
      true, true, true, true, true, false, true, true, true, false, true, true, true, true, false,
      true, true, true, false, true, true, true, true, false, true, true],
      true,
      [true, true, false, true, true, true, false, true, true, true, false, true, true, true, true,
        true, false, true, true, true, true, true, true, true, false, true, true, false, true, true,
        true, false, true, false, true, true, true, true, true, true, true, true, false, true,
        false, false, true, true, true, true, true, true, true, true, true, false, true, false,
        true, true, true, true, false, false, true, true, true, true, false, true, true, false,
        true, false, false, false, true, true, true, false, false, true, false, false, false, true,
        false, false, true, true, true, false]⟩⟩

private def bootCkpt8 : ZConfig numStates :=
  ⟨some ⟨18, by decide⟩, (-91 : ℤ),
    ⟨[false, true, true, false, true, true, true, true, false, true, true, true, false, true, true,
      true, true, true, true, true, true, true, false, true, true, true, false, true, true, true,
      true, false, true, true, true, false, true, true, true, true, false, true, true],
      true,
      [false, true, true, true, false, true, true, true, false, true, true, true, true, true, false,
        true, true, true, true, true, true, true, false, true, true, false, true, true, true, false,
        true, true, false, true, true, true, true, true, true, true, false, true, false, false,
        true, true, true, true, true, true, true, true, false, false, true, false, true, false,
        true, true, true, true, false, false, true, true, true, true, false, true, true, false,
        true, false, false, false, true, true, true, false, false, true, false, false, false, true,
        false, false, true, true, true, false]⟩⟩

private def bootCkpt9 : ZConfig numStates :=
  ⟨some ⟨75, by decide⟩, (-74 : ℤ),
    ⟨[false, true, true, true, false, true, true, true, true, true, false, true, true, true, false,
      true, true, true, false, true, true, true, false, true, true, true, true, false, true, true,
      true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
      false, true, true, true, true, false, true, true, true, false, true, true, true, true, false,
      true, true],
      true,
      [true, true, true, false, true, true, false, true, true, true, false, true, true, true, false,
        true, true, true, true, true, true, false, true, false, false, true, true, true, true, true,
        true, true, true, true, true, false, false, true, false, true, false, true, true, true,
        true, false, false, true, true, true, true, false, true, true, false, true, false, false,
        false, true, true, true, false, false, true, false, false, false, true, false, false, true,
        true, true, false]⟩⟩

private theorem bootSeg0 : zstepsFast riemann78TM 500 ZConfig.init = bootCkpt0 := by
  decide +kernel

private theorem bootSeg1 : zstepsFast riemann78TM 500 bootCkpt0 = bootCkpt1 := by
  decide +kernel

private theorem bootSeg2 : zstepsFast riemann78TM 500 bootCkpt1 = bootCkpt2 := by
  decide +kernel

private theorem bootSeg3 : zstepsFast riemann78TM 500 bootCkpt2 = bootCkpt3 := by
  decide +kernel

private theorem bootSeg4 : zstepsFast riemann78TM 500 bootCkpt3 = bootCkpt4 := by
  decide +kernel

private theorem bootSeg5 : zstepsFast riemann78TM 500 bootCkpt4 = bootCkpt5 := by
  decide +kernel

private theorem bootSeg6 : zstepsFast riemann78TM 500 bootCkpt5 = bootCkpt6 := by
  decide +kernel

private theorem bootSeg7 : zstepsFast riemann78TM 500 bootCkpt6 = bootCkpt7 := by
  decide +kernel

private theorem bootSeg8 : zstepsFast riemann78TM 500 bootCkpt7 = bootCkpt8 := by
  decide +kernel

private theorem bootSeg9 : zstepsFast riemann78TM 500 bootCkpt8 = bootCkpt9 := by
  decide +kernel

private theorem bootSeg10 :
    (zstepsFast riemann78TM 104 bootCkpt9).trim = bootTargetZConfig.trim := by
  decide +kernel

/-- **Concrete Blank-Tape Boot**: from the all-`false` tape in state `0`, `riemann78TM` reaches
canonical `frameZConfigExtra` at `pc = 58`, `lregs = [0, 2, 1, 2, 5]`, `pad = 0` in `5,104`
accelerated macro-steps (`5,776` raw TM steps). -/
theorem riemann78TM_boot :
    riemann78TM.Reaches Config.init bootTargetZConfig.toConfig := by
  rw [← ZConfig.init_toConfig]
  exact (reaches_of_zstepsFast bootSeg0)
    |>.trans (reaches_of_zstepsFast bootSeg1)
    |>.trans (reaches_of_zstepsFast bootSeg2)
    |>.trans (reaches_of_zstepsFast bootSeg3)
    |>.trans (reaches_of_zstepsFast bootSeg4)
    |>.trans (reaches_of_zstepsFast bootSeg5)
    |>.trans (reaches_of_zstepsFast bootSeg6)
    |>.trans (reaches_of_zstepsFast bootSeg7)
    |>.trans (reaches_of_zstepsFast bootSeg8)
    |>.trans (reaches_of_zstepsFast bootSeg9)
    |>.trans (reaches_of_zstepsFast_trim bootSeg10)

private def bootRmCkpt0 : RMState Riemann80.numRegs Riemann80.progLen :=
  ⟨⟨64, by decide⟩, fun r => [7, 3, 1, 2, 3].getD r.val 0⟩

private def bootRmCkpt1 : RMState Riemann80.numRegs Riemann80.progLen :=
  ⟨⟨79, by decide⟩, fun r => [7, 1, 1, 1, 0].getD r.val 0⟩

private theorem bootRmSeg0 :
    ((rmSteps Riemann80.shuniaLogicalProg 40 bootLogicalState).map
      (rmStateEq · bootRmCkpt0)).getD false = true := by
  decide +kernel

private theorem bootRmSeg1 :
    ((rmSteps Riemann80.shuniaLogicalProg 40 bootRmCkpt0).map
      (rmStateEq · bootRmCkpt1)).getD false = true := by
  decide +kernel

private theorem bootRmSeg2 :
    ((rmSteps Riemann80.shuniaLogicalProg 33 bootRmCkpt1).map
      (rmStateEq · (Riemann80.stageState 7))).getD false = true := by
  decide +kernel

private theorem rmHalts_of_seg {k : ℕ} {s₁ s₂ : RMState Riemann80.numRegs Riemann80.progLen}
    (h : ((rmSteps Riemann80.shuniaLogicalProg k s₁).map (rmStateEq · s₂)).getD false = true) :
    RMHalts Riemann80.shuniaLogicalProg s₁ ↔ RMHalts Riemann80.shuniaLogicalProg s₂ := by
  cases hs : rmSteps Riemann80.shuniaLogicalProg k s₁ with
  | none => simp [hs] at h
  | some s' =>
    simp only [hs, Option.map_some, Option.getD_some] at h
    have heq : s' = s₂ := eq_of_rmStateEq h
    subst heq
    exact rmHalts_of_steps hs

/-- 113-step abstract RM bridge from `(pc = 58, [0, 2, 1, 2, 5])` to `stageState 7`. -/
theorem boot_to_stage7 :
    RMHalts Riemann80.shuniaLogicalProg bootLogicalState ↔
      RMHalts Riemann80.shuniaLogicalProg (Riemann80.stageState 7) :=
  (rmHalts_of_seg bootRmSeg0)
    |>.trans (rmHalts_of_seg bootRmSeg1)
    |>.trans (rmHalts_of_seg bootRmSeg2)

/-- Complete VM bisimulation for `riemann78TM`: halts from blank tape iff `shuniaLogicalProg`
halts from `stageState 7` (`M = 7`, `n = 9`). -/
theorem riemann78TM_halts_iff :
    riemann78TM.Halts ↔ RMHalts Riemann80.shuniaLogicalProg (Riemann80.stageState 7) := by
  have htm : riemann78TM.Halts ↔ RMHalts Riemann80.shuniaPhysProg bootPhysState := by
    rw [TM.halts_iff_haltsFrom_of_reaches riemann78TM_boot]
    exact haltsFrom_iff_terminates_extra riemann78TM riemann78HW Riemann80.windowFuel
      Riemann80.shuniaPhysProg Riemann80.shuniaSitePath bootBase bootRho bootExtra
      riemann78HW_valid riemann78Sites_valid bootPhysState bootPad
  have hperm : RMHalts Riemann80.shuniaPhysProg bootPhysState ↔
      RMHalts Riemann80.shuniaLogicalProg bootLogicalState := by
    rw [rmHalts_congr_prog Riemann80.shuniaPhysProg
      (fun pc => mapRMInstr Riemann80.physReg (Riemann80.shuniaLogicalProg pc))
      Riemann80.shuniaProg_perm_eq]
    exact rmHalts_perm_iff Riemann80.physReg Riemann80.invPhysReg Riemann80.physReg_inv1
      Riemann80.physReg_inv2 Riemann80.shuniaLogicalProg bootLogicalState
  exact htm.trans (hperm.trans boot_to_stage7)

/-! ## 5. Constructive Bridge (`ConjectureMachines.Halts candidate ↔ riemann78TM.Halts`) -/

private def checkTransEq78 (q : Fin numStates) (s : Fin 2) : Bool :=
  let t := riemann78TM.trans q (Zf173.fin2ToBool s)
  match Machines.riemann78.transition q s with
  | none => t.next.isNone
  | some (w, d, q') =>
    (t.write == Zf173.fin2ToBool w) && (t.dir == Zf173.turingToDir d) && (t.next == some q')

private theorem riemann78_trans_eq_all :
    ((List.finRange numStates).all fun q =>
      checkTransEq78 q ⟨0, by decide⟩ && checkTransEq78 q ⟨1, by decide⟩) = true := by
  decide +kernel

private theorem riemann78_trans_eq (q : Fin numStates) (s : Fin 2) :
    checkTransEq78 q s = true := by
  have hall := List.all_eq_true.mp riemann78_trans_eq_all q (List.mem_finRange q)
  simp only [Bool.and_eq_true] at hall
  rcases s with ⟨v, hv⟩
  match v with
  | 0 => exact hall.1
  | 1 => exact hall.2

private theorem listBlank_head_fin2 (l : ConjectureMachines.ListBlank (Fin 2)) :
    Zf173.fin2ToBool l.head = (l.toList.map Zf173.fin2ToBool).getD 0 false := by
  rcases l with ⟨_ | ⟨a, xs⟩, _⟩ <;> rfl

private theorem listBlank_tail_getD (l : ConjectureMachines.ListBlank (Fin 2)) (k : ℕ) :
    (l.tail.toList.map Zf173.fin2ToBool).getD k false =
      (l.toList.map Zf173.fin2ToBool).getD (k + 1) false := by
  rcases l with ⟨_ | ⟨a, xs⟩, _⟩ <;> rfl

private theorem listBlank_cons_getD (a : Fin 2) (l : ConjectureMachines.ListBlank (Fin 2))
    (k : ℕ) :
    ((l.cons a).toList.map Zf173.fin2ToBool).getD k false =
      (Zf173.fin2ToBool a :: l.toList.map Zf173.fin2ToBool).getD k false := by
  rcases l with ⟨_ | ⟨b, xs⟩, _⟩
  · rcases a with ⟨v, hv⟩
    match v with
    | 0 =>
      have h0 : (⟨0, hv⟩ : Fin 2) = default := rfl
      change ((if (⟨0, hv⟩ : Fin 2) = default then [] else [⟨0, hv⟩]).map
          Zf173.fin2ToBool).getD k false = (false :: []).getD k false
      rw [ite_eq_left h0]
      cases k <;> rfl
    | 1 =>
      have h1 : (⟨1, hv⟩ : Fin 2) ≠ default := fun h => by cases h
      change ((if (⟨1, hv⟩ : Fin 2) = default then [] else [⟨1, hv⟩]).map
          Zf173.fin2ToBool).getD k false = (true :: []).getD k false
      rw [ite_eq_right h1]
      rfl
  · rfl

private theorem tapeToZipper_write_move (T : ConjectureMachines.Tape (Fin 2))
    (w : Fin 2) (d : Turing.Dir) (pos : ℤ) :
    (Zf173.tapeToZipper ((T.write w).move d)).toTape (pos + (Zf173.turingToDir d).delta) =
      ZfcIndependentTm.Tape.write ((Zf173.tapeToZipper T).toTape pos) pos
        (Zf173.fin2ToBool w) := by
  funext i
  cases d with
  | left =>
    have hdelta : (Zf173.turingToDir Turing.Dir.left).delta = -1 := rfl
    rw [hdelta]
    unfold ZfcIndependentTm.Tape.write ZfcIndependentTm.Zipper.toTape Zf173.tapeToZipper
      ConjectureMachines.Tape.move ConjectureMachines.Tape.write
    dsimp only
    by_cases h1 : i = pos + -1
    · subst h1
      have hne : pos + -1 ≠ pos := by omega
      have hnlt : ¬ (pos < pos + -1) := by omega
      have hidx : (pos - (pos + -1) - 1).toNat = 0 := by omega
      simp only [↓reduceIte, hne, hnlt, hidx]
      exact listBlank_head_fin2 T.left
    · by_cases h2 : pos + -1 < i
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : i = pos
        · rw [h3]
          have hidx : (pos - (pos + -1) - 1).toNat = 0 := by omega
          simp only [↓reduceIte, hidx]
          simpa using listBlank_cons_getD w T.right 0
        · have hlt : pos < i := by omega
          have hidx : (i - (pos + -1) - 1).toNat = (i - pos - 1).toNat + 1 := by omega
          simp only [h3, hlt, ↓reduceIte, hidx]
          simpa using listBlank_cons_getD w T.right ((i - pos - 1).toNat + 1)
      · have hne : i ≠ pos := by omega
        have hnlt : ¬ (pos < i) := by omega
        have hidx : (pos - i - 1).toNat = (pos + -1 - i - 1).toNat + 1 := by omega
        simp only [h1, h2, hne, hnlt, ↓reduceIte, hidx]
        exact listBlank_tail_getD T.left (pos + -1 - i - 1).toNat
  | right =>
    have hdelta : (Zf173.turingToDir Turing.Dir.right).delta = 1 := rfl
    rw [hdelta]
    unfold ZfcIndependentTm.Tape.write ZfcIndependentTm.Zipper.toTape Zf173.tapeToZipper
      ConjectureMachines.Tape.move ConjectureMachines.Tape.write
    dsimp only
    by_cases h1 : i = pos + 1
    · subst h1
      have hne : pos + 1 ≠ pos := by omega
      have hlt : pos < pos + 1 := by omega
      have hidx : (pos + 1 - pos - 1).toNat = 0 := by omega
      simp only [↓reduceIte, hne, hlt, hidx]
      exact listBlank_head_fin2 T.right
    · by_cases h2 : pos + 1 < i
      · have hne : i ≠ pos := by omega
        have hlt : pos < i := by omega
        have hidx : (i - pos - 1).toNat = (i - (pos + 1) - 1).toNat + 1 := by omega
        simp only [h1, h2, hne, hlt, ↓reduceIte, hidx]
        exact listBlank_tail_getD T.right (i - (pos + 1) - 1).toNat
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : i = pos
        · rw [h3]
          have hidx : (pos + 1 - pos - 1).toNat = 0 := by omega
          simp only [↓reduceIte, hidx]
          simpa using listBlank_cons_getD w T.left 0
        · have hnlt : ¬ (pos < i) := by omega
          have hidx : (pos + 1 - i - 1).toNat = (pos - i - 1).toNat + 1 := by omega
          simp only [h3, hnlt, ↓reduceIte, hidx]
          simpa using listBlank_cons_getD w T.left ((pos - i - 1).toNat + 1)

private def CfgRep78 (c : ConjectureMachines.Cfg numStates 2)
    (cfg : ZfcIndependentTm.Config numStates) : Prop :=
  ∃ pos : ℤ,
    cfg = { state := some c.state, head := pos, tape := (Zf173.tapeToZipper c.tape).toTape pos }

theorem halts_candidate_iff_riemann78TM_halts :
    Halts candidate ↔ riemann78TM.Halts := by
  have hinit : CfgRep78 (ConjectureMachines.init : ConjectureMachines.Cfg numStates 2)
      (ZfcIndependentTm.Config.init : ZfcIndependentTm.Config numStates) := by
    refine ⟨0, ?_⟩
    change ({ state := some ⟨0, by decide⟩, head := 0, tape := ZfcIndependentTm.Tape.blank } :
        ZfcIndependentTm.Config numStates) =
      { state := some 0, head := 0,
        tape := (Zf173.tapeToZipper (ConjectureMachines.Tape.mk₁ [])).toTape 0 }
    have ht : (Zf173.tapeToZipper (ConjectureMachines.Tape.mk₁ [])).toTape 0 =
        ZfcIndependentTm.Tape.blank :=
      ZfcIndependentTm.Zipper.toTape_blank 0
    rw [ht]
    rfl
  have hsim := ZfcIndependentTm.TM.haltsFrom_iff_terminates
    riemann78TM
    (ConjectureMachines.step Machines.riemann78)
    CfgRep78
    (fun s cfg ⟨pos, hcfg⟩ => by
      subst hcfg
      simp [ZfcIndependentTm.Config.IsHalted])
    (fun s cfg ⟨pos, hcfg⟩ hnone => by
      subst hcfg
      rcases s with ⟨q, T⟩
      refine ⟨1, ?_⟩
      have htr := riemann78_trans_eq q T.head
      unfold ConjectureMachines.step at hnone
      dsimp only at hnone
      cases hq : Machines.riemann78.transition q T.head with
      | none =>
        simp only [checkTransEq78, hq, Option.isNone_iff_eq_none] at htr
        simp only [ZfcIndependentTm.TM.steps, ZfcIndependentTm.TM.step,
          ZfcIndependentTm.Config.IsHalted, ZfcIndependentTm.Zipper.toTape_self]
        exact htr
      | some val =>
        rw [hq] at hnone
        cases hnone)
    (fun s s' cfg ⟨pos, hcfg⟩ hsome => by
      subst hcfg
      rcases s with ⟨q, T⟩
      have htr := riemann78_trans_eq q T.head
      unfold ConjectureMachines.step at hsome
      dsimp only at hsome
      cases hq : Machines.riemann78.transition q T.head with
      | none => rw [hq] at hsome; cases hsome
      | some val =>
        rcases val with ⟨w, d, q'⟩
        rw [hq] at hsome
        simp only [Option.map_some, Option.some.injEq] at hsome
        subst hsome
        simp only [checkTransEq78, hq, Bool.and_eq_true, beq_iff_eq] at htr
        rcases htr with ⟨⟨hw, hd⟩, hnx⟩
        refine ⟨1, Nat.zero_lt_one, pos + (Zf173.turingToDir d).delta, ?_⟩
        simp only [ZfcIndependentTm.TM.steps, ZfcIndependentTm.TM.step,
          ZfcIndependentTm.Zipper.toTape_self]
        have hstep_eq :
            riemann78TM.trans q (Zf173.fin2ToBool T.head) =
              ⟨Zf173.fin2ToBool w, Zf173.turingToDir d, some q'⟩ := by
          cases ht : riemann78TM.trans q (Zf173.fin2ToBool T.head) with
          | mk tw td tnx =>
            rw [ht] at hw hd hnx
            dsimp only at hw hd hnx
            rw [hw, hd, hnx]
        have hcur : (Zf173.tapeToZipper T).cur = Zf173.fin2ToBool T.head := rfl
        rw [hcur, hstep_eq]
        dsimp only
        rw [tapeToZipper_write_move])
    hinit
  exact Zf173.eval_dom_iff_terminates.trans hsim.symm

/-- Constructive end-to-end VM reduction: `riemann78` halts from the blank tape iff
`shuniaLogicalProg` halts from `stageState 7` (`M = 7`, `n = 9`). -/
theorem halts_candidate_iff_rmHalts :
    Halts candidate ↔ RMHalts Riemann80.shuniaLogicalProg (Riemann80.stageState 7) :=
  halts_candidate_iff_riemann78TM_halts.trans riemann78TM_halts_iff

end ConjectureMachines.Riemann78
