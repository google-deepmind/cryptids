/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf157.Core.PhysBase

/-!
# Site checks of `zf_157`, part 5

Kernel checks of `checkLiveSiteRange` in chunks of 64 sites.
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness
set_option maxRecDepth 8192

theorem z157Sites_chunk_35 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 2240 64 = true := by decide +kernel

theorem z157Sites_chunk_36 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 2304 64 = true := by decide +kernel

theorem z157Sites_chunk_37 :
    z157HW.checkLiveSiteRange z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive 2368 64 = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
