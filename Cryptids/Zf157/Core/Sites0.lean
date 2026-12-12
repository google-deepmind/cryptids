/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf157.Core.PhysBase

/-!
# Site checks of `zf_157`, part 0

Kernel checks of `checkLiveSiteRange` in chunks of 64 sites.
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness
set_option maxRecDepth 8192

theorem z157Sites_chunk_0 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 0 64 = true := by decide +kernel

theorem z157Sites_chunk_1 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 64 64 = true := by decide +kernel

theorem z157Sites_chunk_2 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 128 64 = true := by decide +kernel

theorem z157Sites_chunk_3 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 192 64 = true := by decide +kernel

theorem z157Sites_chunk_4 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 256 64 = true := by decide +kernel

theorem z157Sites_chunk_5 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 320 64 = true := by decide +kernel

theorem z157Sites_chunk_6 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 384 64 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
