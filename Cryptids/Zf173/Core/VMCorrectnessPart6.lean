/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.VMCorrectnessBase

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

theorem recordSites_chunk_6 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 384 64 = true := by decide +kernel

theorem recordSites_chunk_14 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 896 64 = true := by decide +kernel

theorem recordSites_chunk_22 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 1408 64 = true := by decide +kernel

theorem recordSites_chunk_30 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 1920 64 = true := by decide +kernel

theorem recordSites_chunk_38 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 2432 64 = true := by decide +kernel

theorem recordBypass_chunk_6 :
    checkFinRange (isBypassStep recordProg recordInlineProg) 1536 256 = true := by decide +kernel

theorem recordPermProg_chunk_6 :
    checkFinRange (fun pc => recordProg pc == mapRMInstr recordPhysReg (recordLogicalProg pc))
      1536 256 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
