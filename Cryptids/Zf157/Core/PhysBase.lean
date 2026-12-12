/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.TuringMachine
public import Cryptids.Zf157.Core.Boot
public import Cryptids.Zf157.Core.MachineDef
public import Cryptids.Zf173.Core.RMDefs
public import ZfThirdParty.FrameLayout
public import Cryptids.Zf157.Core.Hardware
public import ZfThirdParty.Window
public import ZfThirdParty.Traversal
public import ZfThirdParty.Sites
public import Cryptids.Zf157.Core.Ghost

/-!
# Inputs of the site checks of `zf_157`

The machine, the fuel of an instruction window and the well-formedness facts shared by the site
checks.
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm
open ZfcIndependentTm.Bootloader

abbrev z157Base : ℤ := -8
def z157InitRho : List Bool := []
abbrev z157InitPad : ℕ := 91

/-- Registers `W, Y, T, L, A, D, H, X` at the first clean frame. -/
def z157BootRegs : Fin z157NumRegs → ℕ :=
  fun r => [0, 0, 0, 0, 0, 0, 2, 0].getD r.val 0

abbrev z157WindowFuel : ℕ := 160

theorem z157Boot_frame :
    z157BootedZConfig.toConfig =
      (z157HW.frameZConfig z157GhostPath z157Base z157InitRho (18 : Fin z157Len)
        z157BootRegs z157InitPad).toConfig :=
  (ZConfig.toConfig_eq_iff _ _).mpr (by decide +kernel)

theorem z157StartSite_live : z157GhostLive (18 : Fin z157Len) = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
