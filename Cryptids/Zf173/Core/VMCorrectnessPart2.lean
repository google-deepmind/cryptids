/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.VMCorrectnessBase

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

theorem recordSites_chunk_2 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 128 64 = true := by decide +kernel

theorem recordSites_chunk_10 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 640 64 = true := by decide +kernel

theorem recordSites_chunk_18 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 1152 64 = true := by decide +kernel

theorem recordSites_chunk_26 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 1664 64 = true := by decide +kernel

theorem recordSites_chunk_34 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 2176 64 = true := by decide +kernel

theorem recordBypass_chunk_2 :
    checkFinRange (isBypassStep recordProg recordInlineProg) 512 256 = true := by decide +kernel

theorem recordBypass_chunk_10 :
    checkFinRange (isBypassStep recordProg recordInlineProg) 2560 66 = true := by decide +kernel

theorem recordPermProg_chunk_2 :
    checkFinRange (fun pc => recordProg pc == mapRMInstr recordPhysReg (recordLogicalProg pc))
      512 256 = true := by decide +kernel

theorem recordPermProg_chunk_10 :
    checkFinRange (fun pc => recordProg pc == mapRMInstr recordPhysReg (recordLogicalProg pc))
      2560 66 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
