/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Riemann80Definition
public import Cryptids.Riemann80.ExtraFrame
public import Cryptids.Zf173.Core.Bootloader
public import Cryptids.Zf173.Core.MachineDef
public import Cryptids.Zf173.Bridge
public import ZfThirdParty.Tree

/-!
# 80-State Riemann Hypothesis VM Verification & Blank-Tape Boot (`Cryptids.Riemann80.VM`)

Verifies the 80-state binary Turing machine `artifacts/riemann_80/machine.txt` directly against
our 91-site 5-register `DAGTree 5` (`shuniaDAG`) using `ZfThirdParty`'s parametric
`LeftShiftArithHW` checkers and `Bootloader.FastBoot`:

1. `riemann80HW_valid`: kernel-checked `checkArithHW` for the 26-state backend.
2. `riemann80Sites_valid`: kernel-checked `checkTreeSite` across all 91/91 sites.
3. `riemann80_boot`: pure-kernel `FastBoot` (`1,479` macro-steps = `1,769` raw TM steps) from the
   all-blank tape to canonical `frameZConfigExtra` at `pc = 47`, `lregs = [2, 0, 3, 4, 5]`,
   `extra = [1]`, `pad = 0`.
4. `boot_to_stage5`: 117-step abstract RM bridge from `(pc = 47, [2, 0, 3, 4, 5])` to stage
   boundary `(pc = 90, [0, 0, 0, 5, 0])` (`M = 5`, `n = 7`).
5. `halts_candidate_iff_rmHalts`: constructive (`[propext, Quot.sound]`, zero `Classical.choice`)
   equivalence `ConjectureMachines.Halts candidate ↔ RMHalts shuniaLogicalProg stage5State`.
-/

@[expose] public section

namespace ConjectureMachines.Riemann80

open ConjectureMachines
open ZfcIndependentTm
open ZfcIndependentTm.Bootloader
open ZfcIndependentTm.VMCorrectness
open ConjectureMachines.Riemann80.ExtraFrame

/-! ## 1. Balanced-BST Machine Loader & Hardware Specification -/

abbrev numStates : ℕ := 80
abbrev numRegs : ℕ := 5

instance : NeZero numStates := ⟨by decide⟩

open scoped ZfcIndependentTm.MachineLoader in
/-- 80-state Riemann Hypothesis TM loaded into a balanced `O(log 80)` BST. -/
def riemann80TM : TM numStates :=
  load_tm_bst% "artifacts/riemann_80/machine.txt"

/-- Logical-to-physical register permutation (`m=0, j=1, x=2, f=3, v=4 ↦ 0, 2, 4, 3, 1`). -/
def physReg : Fin numRegs → Fin numRegs
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨1, by decide⟩

/-- Inverse physical-to-logical register permutation (`0, 4, 1, 3, 2`). -/
def invPhysReg : Fin numRegs → Fin numRegs
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨4, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨2, by decide⟩

theorem physReg_inv1 :
    ((List.finRange numRegs).all fun r => decide (invPhysReg (physReg r) = r)) = true := by
  decide

theorem physReg_inv2 :
    ((List.finRange numRegs).all fun r => decide (physReg (invPhysReg r) = r)) = true := by
  decide

def fin80 (n : ℕ) (h : n < 80 := by decide) : Fin numStates := ⟨n, h⟩

/-- Concrete `LeftShiftArithHW 80 5` hardware state assignment (`W = 15`, `GUARD = 01111`). -/
def riemann80HW : LeftShiftArithHW numStates numRegs where
  winWidth := 15
  homeGuard := [false, true, true, true, true]
  root := fin80 3
  copy0 := fin80 16
  copy1 := fin80 17
  delBegin := fin80 18
  delTest := fin80 19
  gateArith := fin80 20
  retS := fin80 77
  retZ := fin80 78
  readSuccess := fin80 75
  readZero := fin80 76
  chainI := fun j =>
    match j with
    | 0 => fin80 16
    | 1 => fin80 10
    | 2 => fin80 11
    | 3 => fin80 12
    | 4 => fin80 13
    | 5 => fin80 14
    | _ => fin80 15
  chainD := fun j =>
    match j with
    | 0 => fin80 18
    | 1 => fin80 4
    | 2 => fin80 5
    | 3 => fin80 6
    | 4 => fin80 7
    | 5 => fin80 8
    | _ => fin80 9

/-! ## 2. 91-Site Shunia `DAGTree 5` Program -/

def mkN (l r : DAGTree numRegs) : DAGTree numRegs :=
  .node (l.size + r.size) l r

abbrev rM : Fin numRegs := ⟨0, by decide⟩
abbrev rJ : Fin numRegs := ⟨1, by decide⟩
abbrev rX : Fin numRegs := ⟨2, by decide⟩
abbrev rF : Fin numRegs := ⟨3, by decide⟩
abbrev rV : Fin numRegs := ⟨4, by decide⟩

def dagMove (a b : Fin numRegs) : DAGTree numRegs :=
  mkN (.leaf (.dec a)) (.leaf (.incContinue b 1))

/-- 91-site binary-tree DAG implementing Shunia's 5-register `ShuniaCounterexample` loop. -/
def shuniaDAG : DAGTree numRegs :=
  let move_m_f := dagMove rM rF
  let move_j_v := dagMove rJ rV
  let move_m_x := dagMove rM rX
  let move_v_j := dagMove rV rJ
  let move_v_f := dagMove rV rF
  let copy_j_mv := mkN (.leaf (.dec rJ)) (mkN (.leaf (.inc rM)) (.leaf (.incContinue rV 2)))
  let copy_and_restore_j := mkN copy_j_mv move_v_j
  let fold_loop := mkN copy_and_restore_j (mkN (.leaf (.dec rX)) (.leaf (.incContinue rM 2)))
  let fold := mkN move_m_x fold_loop
  let fold2 := mkN fold fold
  let if_prime_fold := mkN (.leaf (.dec rV)) (mkN (.leaf (.inc rV)) fold)
  let transform := mkN if_prime_fold fold2
  let div_body :=
    mkN (mkN (.leaf (.dec rV)) (.leaf (.incContinue rJ 2)))
      (mkN move_j_v (.leaf (.incContinue rM 3)))
  let divide := mkN move_j_v (mkN move_m_x (mkN (.leaf (.dec rX)) div_body))
  let prod_body := mkN (.leaf (.inc rJ)) (mkN divide transform)
  let product_s := mkN prod_body (mkN (.leaf (.dec rF)) (.leaf (.continueTo 2)))
  let seed_deficit := mkN (.leaf (.dec rJ)) (mkN (.leaf (.inc rF)) (.leaf (.incContinue rV 2)))
  let digits_loop :=
    mkN (.leaf (.dec rM)) (mkN (mkN (.leaf (.dec rF)) divide) (.leaf (.continueTo 2)))
  let digits := mkN seed_deficit (mkN digits_loop move_v_j)
  let halve_j_loop := mkN (.leaf (.dec rJ)) (mkN (.leaf (.dec rJ)) (.leaf (.incContinue rV 2)))
  let halve_j := mkN halve_j_loop move_v_j
  let halve_j2 := mkN halve_j halve_j
  let halve_f_loop := mkN (.leaf (.dec rF)) (mkN (.leaf (.dec rF)) (.leaf (.incContinue rV 2)))
  let cmp_loop := mkN (.leaf (.dec rX)) (mkN (.leaf (.dec rF)) (.leaf (.continueTo 2)))
  let final_halt := mkN (.leaf (.dec rF)) (.leaf .halt)
  let compare := mkN cmp_loop (mkN final_halt (.leaf (.clrDec rX)))
  let width_body := mkN halve_f_loop (mkN move_v_f halve_j2)
  let width_loop := mkN (.leaf (.dec rJ)) (mkN width_body (.leaf (.incContinue rX 2)))
  let all_work :=
    mkN product_s
      (mkN digits (mkN copy_and_restore_j (mkN width_loop (mkN compare move_m_f))))
  mkN all_work (.leaf (.continueTo 1))

abbrev progLen : ℕ := shuniaDAG.size

theorem progLen_eq : progLen = 91 := rfl

/-- Site paths for all 91 sites of `shuniaDAG`. -/
def shuniaSitePath : Fin progLen → List Bool :=
  shuniaDAG.sitePath

/-- Physical-register 91-site RM program (with `physReg` permutation). -/
def shuniaPhysProg : RMProg numRegs progLen :=
  shuniaDAG.toRMProg physReg

/-- Logical-register 91-site RM program (`[m, j, x, f, v]`). -/
def shuniaLogicalProg : RMProg numRegs progLen :=
  shuniaDAG.toRMProg id

theorem shuniaProg_perm_eq (pc : Fin progLen) :
    shuniaPhysProg pc = mapRMInstr physReg (shuniaLogicalProg pc) := by
  have hall : (List.finRange progLen).all (fun p =>
      shuniaPhysProg p == mapRMInstr physReg (shuniaLogicalProg p)) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hall pc (List.mem_finRange pc))

/-! ## 3. Kernel-Checked Hardware & All-91-Sites Verification -/

abbrev windowFuel : ℕ := 120

theorem riemann80HW_valid : riemann80HW.checkArithHW riemann80TM = true := by
  decide +kernel

theorem riemann80Sites_valid (pc : Fin progLen) :
    riemann80HW.checkTreeSite riemann80TM windowFuel shuniaPhysProg shuniaSitePath pc = true := by
  have hall : (List.finRange progLen).all (fun p =>
      riemann80HW.checkTreeSite riemann80TM windowFuel shuniaPhysProg shuniaSitePath p) = true := by
    decide +kernel
  exact List.all_eq_true.mp hall pc (List.mem_finRange pc)

/-! ## 4. Pure-Kernel 1,479-Macro-Step Blank-Tape Boot & 117-Step RM Warm-Up -/

abbrev bootBase : ℤ := -3
def bootRho : List Bool := []
def bootExtra : List ℕ := [1]
abbrev bootPad : ℕ := 0

def bootLogicalRegs : Fin numRegs → ℕ :=
  fun r => [2, 0, 3, 4, 5].getD r.val 0

def bootPhysRegs : Fin numRegs → ℕ :=
  fun r => bootLogicalRegs (invPhysReg r)

def bootLogicalState : RMState numRegs progLen :=
  ⟨⟨47, by decide⟩, bootLogicalRegs⟩

def bootPhysState : RMState numRegs progLen :=
  ⟨⟨47, by decide⟩, bootPhysRegs⟩

/-- Stage-boundary logical register vector `[0, 0, 0, M, 0]`. -/
def stageRegs (M : ℕ) : Fin numRegs → ℕ :=
  fun r =>
    match r with
    | ⟨3, _⟩ => M
    | _ => 0

/-- Canonical stage-boundary RM state at `pc = 90` (`jmp 0`) with `f = M`. -/
def stageState (M : ℕ) : RMState numRegs progLen :=
  ⟨⟨90, by decide⟩, stageRegs M⟩

/-- Canonical Zipper frame reached by `riemann80TM` from the all-`false` tape. -/
def bootTargetZConfig : ZConfig numStates :=
  frameZConfigExtra riemann80HW shuniaSitePath bootBase bootRho bootExtra
    bootPhysState.pc bootPhysState.regs bootPad

private def bootCkpt0 : ZConfig numStates :=
  ⟨some ⟨16, by decide⟩, (-22 : ℤ),
    ⟨[true, false, true, true, true, true, false, true, true, true, true, false, true, true],
      true,
      [false, true, true, true, true, false, true, true, true, true, false, false, true, true,
        true, true, true, false, true, false, true, true, true, true]⟩⟩

private def bootCkpt1 : ZConfig numStates :=
  ⟨some ⟨17, by decide⟩, (-23 : ℤ),
    ⟨[true, true, true, false, true, false, true, true, true, true, true, false, true, true,
        true, true, false, true, true],
      false,
      [true, true, false, true, true, true, true, false, false, true, true, true, true, true,
        true, false, true, true, false, true, false, true, true, true, true]⟩⟩

private theorem bootSeg0 : zstepsFast riemann80TM 500 ZConfig.init = bootCkpt0 := by
  decide +kernel

private theorem bootSeg1 : zstepsFast riemann80TM 500 bootCkpt0 = bootCkpt1 := by
  decide +kernel

private theorem bootSeg2 :
    (zstepsFast riemann80TM 479 bootCkpt1).trim = bootTargetZConfig.trim := by
  decide +kernel

/-- **Concrete Blank-Tape Boot**: from the all-`false` tape in state `0`, `riemann80TM` reaches
canonical `frameZConfigExtra` at `pc = 47`, `lregs = [2, 0, 3, 4, 5]`, `extra = [1]`, `pad = 0`
in `1,479` accelerated macro-steps (`1,769` raw TM steps). -/
theorem riemann80TM_boot :
    riemann80TM.Reaches Config.init bootTargetZConfig.toConfig := by
  rw [← ZConfig.init_toConfig]
  exact ((reaches_of_zstepsFast bootSeg0).trans (reaches_of_zstepsFast bootSeg1)).trans
    (reaches_of_zstepsFast_trim bootSeg2)

private def bootRmCkpt0 : RMState numRegs progLen :=
  ⟨⟨60, by decide⟩, fun r => [5, 0, 0, 4, 5].getD r.val 0⟩

private def bootRmCkpt1 : RMState numRegs progLen :=
  ⟨⟨76, by decide⟩, fun r => [5, 0, 0, 2, 1].getD r.val 0⟩

private theorem bootRmSeg0 :
    ((rmSteps shuniaLogicalProg 40 bootLogicalState).map
      (rmStateEq · bootRmCkpt0)).getD false = true := by
  decide +kernel

private theorem bootRmSeg1 :
    ((rmSteps shuniaLogicalProg 40 bootRmCkpt0).map
      (rmStateEq · bootRmCkpt1)).getD false = true := by
  decide +kernel

private theorem bootRmSeg2 :
    ((rmSteps shuniaLogicalProg 37 bootRmCkpt1).map
      (rmStateEq · (stageState 5))).getD false = true := by
  decide +kernel

private theorem rmHalts_of_seg {k : ℕ} {s₁ s₂ : RMState numRegs progLen}
    (h : ((rmSteps shuniaLogicalProg k s₁).map (rmStateEq · s₂)).getD false = true) :
    RMHalts shuniaLogicalProg s₁ ↔ RMHalts shuniaLogicalProg s₂ := by
  cases hs : rmSteps shuniaLogicalProg k s₁ with
  | none => simp [hs] at h
  | some s' =>
    simp only [hs, Option.map_some, Option.getD_some] at h
    have heq : s' = s₂ := eq_of_rmStateEq h
    subst heq
    exact rmHalts_of_steps hs

/-- 117-step abstract RM bridge from `(pc = 47, [2, 0, 3, 4, 5])` to `stageState 5`. -/
theorem boot_to_stage5 :
    RMHalts shuniaLogicalProg bootLogicalState ↔ RMHalts shuniaLogicalProg (stageState 5) :=
  ((rmHalts_of_seg bootRmSeg0).trans (rmHalts_of_seg bootRmSeg1)).trans (rmHalts_of_seg bootRmSeg2)

/-- Complete VM bisimulation for `riemann80TM`: halts from blank tape iff `shuniaLogicalProg`
halts from `stageState 5` (`M = 5`, `n = 7`). -/
theorem riemann80TM_halts_iff :
    riemann80TM.Halts ↔ RMHalts shuniaLogicalProg (stageState 5) := by
  have htm : riemann80TM.Halts ↔ RMHalts shuniaPhysProg bootPhysState := by
    rw [TM.halts_iff_haltsFrom_of_reaches riemann80TM_boot]
    exact haltsFrom_iff_terminates_extra riemann80TM riemann80HW windowFuel
      shuniaPhysProg shuniaSitePath bootBase bootRho bootExtra
      riemann80HW_valid riemann80Sites_valid bootPhysState bootPad
  have hperm : RMHalts shuniaPhysProg bootPhysState ↔
      RMHalts shuniaLogicalProg bootLogicalState := by
    rw [rmHalts_congr_prog shuniaPhysProg
      (fun pc => mapRMInstr physReg (shuniaLogicalProg pc)) shuniaProg_perm_eq]
    exact rmHalts_perm_iff physReg invPhysReg physReg_inv1 physReg_inv2
      shuniaLogicalProg bootLogicalState
  exact htm.trans (hperm.trans boot_to_stage5)

/-! ## 5. Constructive Bridge (`ConjectureMachines.Halts candidate ↔ riemann80TM.Halts`) -/

private def checkTransEq80 (q : Fin numStates) (s : Fin 2) : Bool :=
  let t := riemann80TM.trans q (Zf173.fin2ToBool s)
  match Machines.riemann80.transition q s with
  | none => t.next.isNone
  | some (w, d, q') =>
    (t.write == Zf173.fin2ToBool w) && (t.dir == Zf173.turingToDir d) && (t.next == some q')

private theorem riemann80_trans_eq_all :
    ((List.finRange numStates).all fun q =>
      checkTransEq80 q ⟨0, by decide⟩ && checkTransEq80 q ⟨1, by decide⟩) = true := by
  decide +kernel

private theorem riemann80_trans_eq (q : Fin numStates) (s : Fin 2) :
    checkTransEq80 q s = true := by
  have hall := List.all_eq_true.mp riemann80_trans_eq_all q (List.mem_finRange q)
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

private def CfgRep80 (c : ConjectureMachines.Cfg numStates 2)
    (cfg : ZfcIndependentTm.Config numStates) : Prop :=
  ∃ pos : ℤ,
    cfg = { state := some c.state, head := pos, tape := (Zf173.tapeToZipper c.tape).toTape pos }

theorem halts_candidate_iff_riemann80TM_halts :
    Halts candidate ↔ riemann80TM.Halts := by
  have hinit : CfgRep80 (ConjectureMachines.init : ConjectureMachines.Cfg numStates 2)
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
    riemann80TM
    (ConjectureMachines.step Machines.riemann80)
    CfgRep80
    (fun s cfg ⟨pos, hcfg⟩ => by
      subst hcfg
      simp [ZfcIndependentTm.Config.IsHalted])
    (fun s cfg ⟨pos, hcfg⟩ hnone => by
      subst hcfg
      rcases s with ⟨q, T⟩
      refine ⟨1, ?_⟩
      have htr := riemann80_trans_eq q T.head
      unfold ConjectureMachines.step at hnone
      dsimp only at hnone
      cases hq : Machines.riemann80.transition q T.head with
      | none =>
        simp only [checkTransEq80, hq, Option.isNone_iff_eq_none] at htr
        simp only [ZfcIndependentTm.TM.steps, ZfcIndependentTm.TM.step,
          ZfcIndependentTm.Config.IsHalted, ZfcIndependentTm.Zipper.toTape_self]
        exact htr
      | some val =>
        rw [hq] at hnone
        cases hnone)
    (fun s s' cfg ⟨pos, hcfg⟩ hsome => by
      subst hcfg
      rcases s with ⟨q, T⟩
      have htr := riemann80_trans_eq q T.head
      unfold ConjectureMachines.step at hsome
      dsimp only at hsome
      cases hq : Machines.riemann80.transition q T.head with
      | none => rw [hq] at hsome; cases hsome
      | some val =>
        rcases val with ⟨w, d, q'⟩
        rw [hq] at hsome
        simp only [Option.map_some, Option.some.injEq] at hsome
        subst hsome
        simp only [checkTransEq80, hq, Bool.and_eq_true, beq_iff_eq] at htr
        rcases htr with ⟨⟨hw, hd⟩, hnx⟩
        refine ⟨1, Nat.zero_lt_one, pos + (Zf173.turingToDir d).delta, ?_⟩
        simp only [ZfcIndependentTm.TM.steps, ZfcIndependentTm.TM.step,
          ZfcIndependentTm.Zipper.toTape_self]
        have hstep_eq :
            riemann80TM.trans q (Zf173.fin2ToBool T.head) =
              ⟨Zf173.fin2ToBool w, Zf173.turingToDir d, some q'⟩ := by
          cases ht : riemann80TM.trans q (Zf173.fin2ToBool T.head) with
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

/-- Constructive end-to-end VM reduction: `riemann80` halts from the blank tape iff
`shuniaLogicalProg` halts from `stageState 5` (`M = 5`, `n = 7`). -/
theorem halts_candidate_iff_rmHalts :
    Halts candidate ↔ RMHalts shuniaLogicalProg (stageState 5) :=
  halts_candidate_iff_riemann80TM_halts.trans riemann80TM_halts_iff

end ConjectureMachines.Riemann80
