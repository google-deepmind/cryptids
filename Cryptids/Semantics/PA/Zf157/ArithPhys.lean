/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.ArithVMSoundness
public import Cryptids.Zf157.Core.Physical
public import Cryptids.Machines
public import Cryptids.Semantics.PA.Zf173.PAHaltsBridge

/-!
# The 157-state table and its register program inside every model of PA

The site checks of `Z157Physical` are those consumed by the model-internal simulation theorems
`arith_haltsFrom_of_rmHalts` and `arith_rmHalts_of_haltsFrom`, which are stated for an arbitrary
table and hardware description.
-/

@[expose] public section

namespace ConjectureMachines.Zf157.Arith

open FirstOrder FirstOrder.Language
open ZfcIndependentTm ZfcIndependentTm.Bootloader ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm.Sigma1
open ZfcIndependentTm.VMCorrectness.LeftShiftArithHW
open ConjectureMachines ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173

section
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- The first clean frame as a state of the register program. -/
def bootState : RMState z157NumRegs z157Len := ⟨18, z157BootRegs⟩

theorem boot_arith :
    ArithReach A z157Machine (initZConfigA A) (ofNatA A (zConfigToNat z157BootedZConfig)) := by
  have hinit : initZConfigA A = ofNatA A (zConfigToNat (ZConfig.init (N := z157NumStates))) := by
    rw [zConfigToNat_init]
    simp only [initZConfigA, ← pa_ofNat_cPair hPA]
    rfl
  rw [hinit]
  exact ArithBoot.reaches_arithReachA hPA (by rw [ZConfig.init_toConfig]; exact z157Machine_boot)

theorem frame_eq :
    ofNatA A (zConfigToNat z157BootedZConfig) =
      frameCodeA A z157HW z157GhostPath z157InitRho
        (ArithRMState.ofNat A bootState) (ofNatA A z157InitPad) := by
  rw [← frameCodeA_ofNat hPA z157HW z157GhostPath z157Base z157InitRho bootState z157InitPad]
  exact congrArg (ofNatA A) (ArithBoot.zConfigToNat_of_toConfig_eq z157Boot_frame)

theorem sigma1Halts_of_rmHalts
    (hrm : ArithRMHalts A z157GhostProg (ArithRMState.ofNat A bootState)) :
    A ⊨ sigma1Halts z157Machine := by
  have hsim : ArithHaltsFrom A z157Machine
      (frameCodeA A z157HW z157GhostPath z157InitRho
        (ArithRMState.ofNat A bootState) (ofNatA A z157InitPad)) :=
    arith_haltsFrom_of_rmHalts hPA z157Machine z157HW z157WindowFuel
      z157GhostProg z157GhostPath z157GhostLive z157InitRho
      z157HW_valid z157Sites_valid _ z157StartSite_live (ofNatA A z157InitPad) hrm
  rw [← frame_eq hPA] at hsim
  rcases arithHaltsFrom_of_reach hPA (boot_arith hPA) hsim with
    ⟨zₖ, ⟨k, a, b, h0, hsteps, hk⟩, hq⟩
  exact (realize_sigma1Halts hPA z157Machine).mpr ⟨k, a, b, zₖ, ⟨h0, hsteps, hk⟩, hq⟩

theorem rmHalts_of_sigma1Halts (hsig : A ⊨ sigma1Halts z157Machine) :
    ArithRMHalts A z157GhostProg (ArithRMState.ofNat A bootState) := by
  rcases (realize_sigma1Halts hPA z157Machine).mp hsig with ⟨k, a, b, z_halt, htr, hq_halt⟩
  have hhalts_init : ArithHaltsFrom A z157Machine (initZConfigA A) :=
    ⟨z_halt, ⟨k, a, b, htr⟩, hq_halt⟩
  have hboot_reach : ArithReach A z157Machine (initZConfigA A)
      (frameCodeA A z157HW z157GhostPath z157InitRho
        (ArithRMState.ofNat A bootState) (ofNatA A z157InitPad)) := by
    rw [← frame_eq hPA]
    exact boot_arith hPA
  have hboot_live : cFstA A (frameCodeA A z157HW z157GhostPath z157InitRho
      (ArithRMState.ofNat A bootState) (ofNatA A z157InitPad)) ≠ zeroA A := by
    unfold frameCodeA winCfgA
    simp only [cFstA, pa_cUnpair_cPair hPA]
    exact pa_succ_ne_zero hPA (ofNatA A z157HW.root.val)
  have hhalts_boot := arithHaltsFrom_of_reach_bwd hPA hboot_reach hboot_live hhalts_init
  exact arith_rmHalts_of_haltsFrom hPA z157Machine z157HW z157WindowFuel
    z157GhostProg z157GhostPath z157GhostLive z157InitRho
    z157HW_valid z157Sites_valid
    (ArithRMState.ofNat A bootState) z157StartSite_live (ofNatA A z157InitPad)
    hhalts_boot

/-- Inside every model of PA the tape machine halts iff its register program halts from the first
clean frame. -/
theorem sigma1Halts_iff_rmHalts :
    (A ⊨ sigma1Halts z157Machine) ↔
      ArithRMHalts A z157GhostProg (ArithRMState.ofNat A bootState) :=
  ⟨rmHalts_of_sigma1Halts hPA, sigma1Halts_of_rmHalts hPA⟩

end

/-! ## The table in the model-internal halting predicate of `Machine` -/

def checkTMCompat {N : ℕ} (tm : ZfcIndependentTm.TM N)
    (cm : ConjectureMachines.Machine N 2) : Bool :=
  (List.finRange N).all fun q =>
    [false, true].all fun b =>
      let h : Fin 2 := if b then 1 else 0
      match cm.transition q h with
      | none => (tm.trans q b).next.isNone
      | some (w, d, q') =>
        ((tm.trans q b).next == some q') &&
        ((tm.trans q b).write == (w == 1)) &&
        ((tm.trans q b).dir == (match d with | .left => .L | .right => .R))

theorem tmCompat_of_check {N : ℕ} {tm : ZfcIndependentTm.TM N}
    {cm : ConjectureMachines.Machine N 2} (h : checkTMCompat tm cm = true) :
    TMCompat tm cm := by
  intro q b
  unfold checkTMCompat at h
  rw [List.all_eq_true] at h
  have hq := h q (List.mem_finRange q)
  rw [List.all_eq_true] at hq
  have hb : b ∈ [false, true] := by cases b <;> simp
  have hqb := hq b hb
  dsimp only at hqb ⊢
  cases htr : cm.transition q (if b then 1 else 0) with
  | none =>
    rw [htr] at hqb
    exact Option.isNone_iff_eq_none.mp hqb
  | some val =>
    rcases val with ⟨w, d, q'⟩
    rw [htr] at hqb
    simp only [Bool.and_eq_true, beq_iff_eq] at hqb
    exact ⟨hqb.1.1, hqb.1.2, hqb.2⟩

theorem compat : TMCompat ZfcIndependentTm.z157Machine Machines.zf157 :=
  tmCompat_of_check (by decide +kernel)

/-- Inside every model of PA: the 157-state machine halts iff its register program halts from
the first clean frame. -/
theorem mHalts_iff_rmHalts (M : Type) [PAStructure M] [PAModel M] :
    mHalts M Machines.zf157 ↔
      ArithRMHalts (PAM M) z157GhostProg (ArithRMState.ofNat (PAM M) bootState) :=
  (mHalts_iff_sigma1Halts compat).trans (sigma1Halts_iff_rmHalts pam_models_PA)

end ConjectureMachines.Zf157.Arith
