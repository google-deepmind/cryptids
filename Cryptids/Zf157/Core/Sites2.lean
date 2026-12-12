/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf157.Core.PhysBase

/-!
# Site checks of `zf_157`, part 2

Kernel checks of `checkLiveSiteRange` in chunks of 64 sites.
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness
set_option maxRecDepth 8192

theorem z157Sites_chunk_14 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 896 64 = true := by decide +kernel

theorem z157Sites_chunk_15 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 960 64 = true := by decide +kernel

theorem z157Sites_chunk_16 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 1024 64 = true := by decide +kernel

theorem z157Sites_chunk_17 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 1088 64 = true := by decide +kernel

theorem z157Sites_chunk_18 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 1152 64 = true := by decide +kernel

theorem z157Sites_chunk_19 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 1216 64 = true := by decide +kernel

theorem z157Sites_chunk_20 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 1280 64 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
