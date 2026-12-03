/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.VMCorrectnessBase

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

theorem recordSites_chunk_4 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 256 64 = true := by decide +kernel

theorem recordSites_chunk_12 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 768 64 = true := by decide +kernel

theorem recordSites_chunk_20 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 1280 64 = true := by decide +kernel

theorem recordSites_chunk_28 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 1792 64 = true := by decide +kernel

theorem recordSites_chunk_36 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 2304 64 = true := by decide +kernel

theorem recordBypass_chunk_4 :
    checkFinRange (isBypassStep recordProg recordInlineProg) 1024 256 = true := by decide +kernel

theorem recordPermProg_chunk_4 :
    checkFinRange (fun pc => recordProg pc == mapRMInstr recordPhysReg (recordLogicalProg pc))
      1024 256 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
