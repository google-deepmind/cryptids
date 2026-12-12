/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf157.Core.PhysBase
public import Cryptids.Zf157.Core.Sites0
public import Cryptids.Zf157.Core.Sites1
public import Cryptids.Zf157.Core.Sites2
public import Cryptids.Zf157.Core.Sites3
public import Cryptids.Zf157.Core.Sites4
public import Cryptids.Zf157.Core.Sites5

/-!
# Every site of `zf_157` simulates its instruction

Assembles the chunked site checks into `checkLiveSite` for every site, and with the boot run
into the simulation of the register program by the 157-state table.
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm
open ZfcIndependentTm.Bootloader

theorem z157Sites_valid (pc : Fin z157Len) :
    z157HW.checkLiveSite z157Machine z157WindowFuel z157GhostProg z157GhostPath
      z157GhostLive pc = true := by
  have _hlt : pc.val < 2423 := pc.isLt
  rcases Nat.lt_or_ge pc.val 64 with h0 | h0
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_0 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 128 with h1 | h1
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_1 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 192 with h2 | h2
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_2 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 256 with h3 | h3
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_3 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 320 with h4 | h4
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_4 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 384 with h5 | h5
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_5 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 448 with h6 | h6
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_6 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 512 with h7 | h7
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_7 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 576 with h8 | h8
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_8 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 640 with h9 | h9
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_9 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 704 with h10 | h10
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_10 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 768 with h11 | h11
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_11 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 832 with h12 | h12
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_12 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 896 with h13 | h13
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_13 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 960 with h14 | h14
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_14 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 1024 with h15 | h15
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_15 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 1088 with h16 | h16
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_16 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 1152 with h17 | h17
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_17 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 1216 with h18 | h18
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_18 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 1280 with h19 | h19
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_19 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 1344 with h20 | h20
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_20 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 1408 with h21 | h21
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_21 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 1472 with h22 | h22
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_22 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 1536 with h23 | h23
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_23 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 1600 with h24 | h24
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_24 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 1664 with h25 | h25
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_25 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 1728 with h26 | h26
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_26 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 1792 with h27 | h27
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_27 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 1856 with h28 | h28
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_28 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 1920 with h29 | h29
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_29 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 1984 with h30 | h30
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_30 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 2048 with h31 | h31
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_31 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 2112 with h32 | h32
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_32 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 2176 with h33 | h33
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_33 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 2240 with h34 | h34
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_34 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 2304 with h35 | h35
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_35 pc (by omega) (by omega)
  rcases Nat.lt_or_ge pc.val 2368 with h36 | h36
  · exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_36 pc (by omega) (by omega)
  exact LeftShiftArithHW.checkLiveSiteRange_sound z157Sites_chunk_37 pc (by omega) (by omega)

/-- The 157-state table halts from the blank tape iff the physical register program halts from
site `18` with `H = 2` and all other registers `0`. -/
theorem z157Machine_halts_iff_physical :
    z157Machine.Halts ↔ RMHalts z157GhostProg ⟨18, z157BootRegs⟩ := by
  have hboot : z157Machine.Reaches Config.init
      (z157HW.frameZConfig z157GhostPath z157Base z157InitRho (18 : Fin z157Len)
        z157BootRegs z157InitPad).toConfig := by
    rw [← z157Boot_frame]
    exact z157Machine_boot
  rw [TM.halts_iff_haltsFrom_of_reaches hboot]
  exact LeftShiftArithHW.haltsFrom_iff_terminates_live z157Machine z157HW
    z157WindowFuel z157GhostProg z157GhostPath z157GhostLive z157Base z157InitRho
    z157HW_valid z157Sites_valid ⟨18, z157BootRegs⟩ z157StartSite_live z157InitPad

end ZfcIndependentTm.VMCorrectness
