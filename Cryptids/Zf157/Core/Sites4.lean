/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf157.Core.PhysBase

/-!
# Site checks of `zf_157`, part 4

Kernel checks of `checkLiveSiteRange` in chunks of 64 sites.
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness
set_option maxRecDepth 8192

theorem z157Sites_chunk_28 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 1792 64 = true := by decide +kernel

theorem z157Sites_chunk_29 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 1856 64 = true := by decide +kernel

theorem z157Sites_chunk_30 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 1920 64 = true := by decide +kernel

theorem z157Sites_chunk_31 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 1984 64 = true := by decide +kernel

theorem z157Sites_chunk_32 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 2048 64 = true := by decide +kernel

theorem z157Sites_chunk_33 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 2112 64 = true := by decide +kernel

theorem z157Sites_chunk_34 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 2176 64 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
