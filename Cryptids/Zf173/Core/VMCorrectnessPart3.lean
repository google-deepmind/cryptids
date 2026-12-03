/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.VMCorrectnessBase

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

theorem recordSites_chunk_3 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 192 64 = true := by decide +kernel

theorem recordSites_chunk_11 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 704 64 = true := by decide +kernel

theorem recordSites_chunk_19 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 1216 64 = true := by decide +kernel

theorem recordSites_chunk_27 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 1728 64 = true := by decide +kernel

theorem recordSites_chunk_35 :
    recordHW.checkLiveSiteRange recordMachine recordWindowFuel recordInlineProg recordSitePath
      recordLive 2240 64 = true := by decide +kernel

theorem recordBypass_chunk_3 :
    checkFinRange (isBypassStep recordProg recordInlineProg) 768 256 = true := by decide +kernel

theorem recordPermProg_chunk_3 :
    checkFinRange (fun pc => recordProg pc == mapRMInstr recordPhysReg (recordLogicalProg pc))
      768 256 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
