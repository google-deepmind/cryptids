/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.VMCorrectnessBase
public import Cryptids.Zf173.Core.VMCorrectnessPart0
public import Cryptids.Zf173.Core.VMCorrectnessPart1
public import Cryptids.Zf173.Core.VMCorrectnessPart2
public import Cryptids.Zf173.Core.VMCorrectnessPart3
public import Cryptids.Zf173.Core.VMCorrectnessPart4
public import Cryptids.Zf173.Core.VMCorrectnessPart5
public import Cryptids.Zf173.Core.VMCorrectnessPart6
public import Cryptids.Zf173.Core.VMCorrectnessPart7

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm
open ZfcIndependentTm.Bootloader

theorem recordSites_valid (pc : Fin recordProgLen) :
    recordHW.checkLiveSite recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive pc = true := by
  have _hlt : pc.val < 2626 := pc.isLt
  by_cases pc.val < 1344
  · by_cases pc.val < 640
    · by_cases pc.val < 320
      · by_cases pc.val < 128
        · by_cases pc.val < 64
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_0 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_1 pc (by omega)
              (by omega)
        · by_cases pc.val < 192
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_2 pc (by omega)
              (by omega)
          · by_cases pc.val < 256
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_3 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_4 pc (by omega)
                (by omega)
      · by_cases pc.val < 448
        · by_cases pc.val < 384
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_5 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_6 pc (by omega)
              (by omega)
        · by_cases pc.val < 512
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_7 pc (by omega)
              (by omega)
          · by_cases pc.val < 576
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_8 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_9 pc (by omega)
                (by omega)
    · by_cases pc.val < 960
      · by_cases pc.val < 768
        · by_cases pc.val < 704
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_10 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_11 pc (by omega)
              (by omega)
        · by_cases pc.val < 832
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_12 pc (by omega)
              (by omega)
          · by_cases pc.val < 896
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_13 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_14 pc (by omega)
                (by omega)
      · by_cases pc.val < 1152
        · by_cases pc.val < 1024
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_15 pc (by omega)
              (by omega)
          · by_cases pc.val < 1088
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_16 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_17 pc (by omega)
                (by omega)
        · by_cases pc.val < 1216
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_18 pc (by omega)
              (by omega)
          · by_cases pc.val < 1280
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_19 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_20 pc (by omega)
                (by omega)
  · by_cases pc.val < 1984
    · by_cases pc.val < 1664
      · by_cases pc.val < 1472
        · by_cases pc.val < 1408
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_21 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_22 pc (by omega)
              (by omega)
        · by_cases pc.val < 1536
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_23 pc (by omega)
              (by omega)
          · by_cases pc.val < 1600
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_24 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_25 pc (by omega)
                (by omega)
      · by_cases pc.val < 1792
        · by_cases pc.val < 1728
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_26 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_27 pc (by omega)
              (by omega)
        · by_cases pc.val < 1856
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_28 pc (by omega)
              (by omega)
          · by_cases pc.val < 1920
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_29 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_30 pc (by omega)
                (by omega)
    · by_cases pc.val < 2304
      · by_cases pc.val < 2112
        · by_cases pc.val < 2048
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_31 pc (by omega)
              (by omega)
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_32 pc (by omega)
              (by omega)
        · by_cases pc.val < 2176
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_33 pc (by omega)
              (by omega)
          · by_cases pc.val < 2240
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_34 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_35 pc (by omega)
                (by omega)
      · by_cases pc.val < 2496
        · by_cases pc.val < 2368
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_36 pc (by omega)
              (by omega)
          · by_cases pc.val < 2432
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_37 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_38 pc (by omega)
                (by omega)
        · by_cases pc.val < 2560
          · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_39 pc (by omega)
              (by omega)
          · by_cases pc.val < 2624
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_40 pc (by omega)
                (by omega)
            · exact LeftShiftArithHW.checkLiveSiteRange_sound recordSites_chunk_41 pc (by omega)
                (by omega)

theorem recordBypass_valid (pc : Fin recordProgLen) :
    isBypassStep recordProg recordInlineProg pc = true := by
  have _hlt : pc.val < 2626 := pc.isLt
  by_cases pc.val < 1280
  · by_cases pc.val < 512
    · by_cases pc.val < 256
      · exact checkFinRange_sound recordBypass_chunk_0 pc (by omega) (by omega)
      · exact checkFinRange_sound recordBypass_chunk_1 pc (by omega) (by omega)
    · by_cases pc.val < 768
      · exact checkFinRange_sound recordBypass_chunk_2 pc (by omega) (by omega)
      · by_cases pc.val < 1024
        · exact checkFinRange_sound recordBypass_chunk_3 pc (by omega) (by omega)
        · exact checkFinRange_sound recordBypass_chunk_4 pc (by omega) (by omega)
  · by_cases pc.val < 2048
    · by_cases pc.val < 1536
      · exact checkFinRange_sound recordBypass_chunk_5 pc (by omega) (by omega)
      · by_cases pc.val < 1792
        · exact checkFinRange_sound recordBypass_chunk_6 pc (by omega) (by omega)
        · exact checkFinRange_sound recordBypass_chunk_7 pc (by omega) (by omega)
    · by_cases pc.val < 2304
      · exact checkFinRange_sound recordBypass_chunk_8 pc (by omega) (by omega)
      · by_cases pc.val < 2560
        · exact checkFinRange_sound recordBypass_chunk_9 pc (by omega) (by omega)
        · exact checkFinRange_sound recordBypass_chunk_10 pc (by omega) (by omega)

theorem recordPermProg_eq (pc : Fin recordProgLen) :
    recordProg pc = mapRMInstr recordPhysReg (recordLogicalProg pc) := by
  have h : (recordProg pc == mapRMInstr recordPhysReg (recordLogicalProg pc)) = true := by
    have _hlt : pc.val < 2626 := pc.isLt
    by_cases pc.val < 1280
    · by_cases pc.val < 512
      · by_cases pc.val < 256
        · exact checkFinRange_sound recordPermProg_chunk_0 pc (by omega) (by omega)
        · exact checkFinRange_sound recordPermProg_chunk_1 pc (by omega) (by omega)
      · by_cases pc.val < 768
        · exact checkFinRange_sound recordPermProg_chunk_2 pc (by omega) (by omega)
        · by_cases pc.val < 1024
          · exact checkFinRange_sound recordPermProg_chunk_3 pc (by omega) (by omega)
          · exact checkFinRange_sound recordPermProg_chunk_4 pc (by omega) (by omega)
    · by_cases pc.val < 2048
      · by_cases pc.val < 1536
        · exact checkFinRange_sound recordPermProg_chunk_5 pc (by omega) (by omega)
        · by_cases pc.val < 1792
          · exact checkFinRange_sound recordPermProg_chunk_6 pc (by omega) (by omega)
          · exact checkFinRange_sound recordPermProg_chunk_7 pc (by omega) (by omega)
      · by_cases pc.val < 2304
        · exact checkFinRange_sound recordPermProg_chunk_8 pc (by omega) (by omega)
        · by_cases pc.val < 2560
          · exact checkFinRange_sound recordPermProg_chunk_9 pc (by omega) (by omega)
          · exact checkFinRange_sound recordPermProg_chunk_10 pc (by omega) (by omega)
  exact beq_iff_eq.mp h

theorem recordMachine_halts_iff :
    recordMachine.Halts ↔ RMHalts recordLogicalProg recordCanonicalState := by
  have hboot : recordMachine.Reaches Config.init
      (recordHW.frameZConfig recordSitePath recordBase recordInitRho recordBootPhysState.pc
        recordBootPhysState.regs recordInitPad).toConfig := by
    rw [← recordBoot_frame]
    exact recordMachine_boot
  have htm :
      recordMachine.Halts ↔ RMHalts recordInlineProg recordBootPhysState := by
    rw [TM.halts_iff_haltsFrom_of_reaches hboot]
    exact LeftShiftArithHW.haltsFrom_iff_terminates_live recordMachine recordHW
      recordWindowFuel recordInlineProg recordSitePath recordLive recordBase recordInitRho
      recordHW_valid recordSites_valid recordBootPhysState recordInitState_live recordInitPad
  have hbp : RMHalts recordProg recordBootPhysState ↔
    RMHalts recordInlineProg recordBootPhysState :=
    rmHalts_bypass_iff recordProg recordInlineProg recordBypass_valid recordBootPhysState
  have hperm : RMHalts recordProg recordBootPhysState ↔
    RMHalts recordLogicalProg recordBootLogicalState := by
    rw [rmHalts_congr_prog recordProg (fun pc => mapRMInstr recordPhysReg (recordLogicalProg pc))
      recordPermProg_eq]
    exact rmHalts_perm_iff recordPhysReg recordInvPhysReg recordPerm_inv1 recordPerm_inv2
      recordLogicalProg recordBootLogicalState
  exact htm.trans (hbp.symm.trans (hperm.trans recordBoot_to_canonical))

end ZfcIndependentTm.VMCorrectness
