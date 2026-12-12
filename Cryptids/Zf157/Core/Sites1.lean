/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf157.Core.PhysBase

/-!
# Site checks of `zf_157`, part 1

Kernel checks of `checkLiveSiteRange` in chunks of 64 sites.
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness
set_option maxRecDepth 8192

theorem z157Sites_chunk_7 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 448 64 = true := by decide +kernel

theorem z157Sites_chunk_8 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 512 64 = true := by decide +kernel

theorem z157Sites_chunk_9 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 576 64 = true := by decide +kernel

theorem z157Sites_chunk_10 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 640 64 = true := by decide +kernel

theorem z157Sites_chunk_11 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 704 64 = true := by decide +kernel

theorem z157Sites_chunk_12 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 768 64 = true := by decide +kernel

theorem z157Sites_chunk_13 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 832 64 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
