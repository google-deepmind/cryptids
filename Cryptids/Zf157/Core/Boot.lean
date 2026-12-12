/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.Bootloader
public import Cryptids.Zf157.Core.MachineDef

/-!
# Boot run of `zf_157`

The blank tape reaches the first clean frame after 42,714 steps.  The run is cut into pieces of
1,024 steps, each checked by kernel reduction of the zipper steps from the previous checkpoint.
-/

@[expose] public section
namespace ZfcIndependentTm.Bootloader
open ZfcIndependentTm

/- Each equality is checked by kernel reduction of the ordinary zipper steps from the previous
   checkpoint. -/
set_option maxRecDepth 16384

def z157BootedZConfig : ZConfig z157NumStates :=
  ⟨some ⟨87, by decide⟩, (-8 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      false, false, true, false, true, false, true, false, true, false, true, false, true, false,
      true, true, true, false, true, false], false, [false, true, true, true, true, true, true,
      false, false]⟩⟩

private def z157raw_1024 : ZConfig z157NumStates :=
  ⟨some ⟨137, by decide⟩, (-34 : ℤ), ⟨[false, true, false, true, false, true, false, true], true,
      [false, true, true, true, true, true, true, true, false, true, false, false, true, true, true,
      false, true, true, true, false, true, false, false, false, true, false, false, true, true,
      true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_1024 : z157Machine.zsteps 1024 ZConfig.init = z157raw_1024 := by
  decide +kernel

private def z157raw_2048 : ZConfig z157NumStates :=
  ⟨some ⟨5, by decide⟩, (-26 : ℤ), ⟨[false, false, true, false, true, true, true, true, true, true,
      true, true, true, true, false, true, false, true, false, true, false, true, false, true, true,
      true], false, [true, true, true, true, true, true, true, true, true, false, false, false,
      true, false, false, false, true, false, false, true, true, true, true, true, true, false,
      false]⟩⟩
private theorem z157rawStep_2048 : z157Machine.zsteps 1024 z157raw_1024 = z157raw_2048 := by
  decide +kernel

private def z157raw_3072 : ZConfig z157NumStates :=
  ⟨some ⟨6, by decide⟩, (-36 : ℤ), ⟨[false, true, true, true, true, true, true, true, true, false,
      true, true, false, true, false, true, false, true, false, true, true, true, false, true,
      true], true, [true, false, true, false, false, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, false, false, false, true, false,
      false, true, true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_3072 : z157Machine.zsteps 1024 z157raw_2048 = z157raw_3072 := by
  decide +kernel

private def z157raw_4096 : ZConfig z157NumStates :=
  ⟨some ⟨26, by decide⟩, (-18 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, false, false, true, false, true, true, true,
      true, true, true, true, true, true, true, false, true, true, true, true, false, true, false,
      true, false, true, false, true, false, true, true, true], true, [true, true, false, false,
      true, false, false, false, true, false, false, true, true, true, true, true, true, false,
      false]⟩⟩
private theorem z157rawStep_4096 : z157Machine.zsteps 1024 z157raw_3072 = z157raw_4096 := by
  decide +kernel

private def z157raw_5120 : ZConfig z157NumStates :=
  ⟨some ⟨26, by decide⟩, (-24 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, false, false, true, false, true, true, true, true, true,
      true, true, true, true, true, false, true, true, true, true, false, true, false, true, false,
      true, false, true, true, false, true, true], true, [true, true, true, true, true, true, true,
      true, true, false, false, false, false, false, true, false, false, true, true, true, true,
      true, true, false, false]⟩⟩
private theorem z157rawStep_5120 : z157Machine.zsteps 1024 z157raw_4096 = z157raw_5120 := by
  decide +kernel

private def z157raw_6144 : ZConfig z157NumStates :=
  ⟨some ⟨5, by decide⟩, (-64 : ℤ), ⟨[false, false, true, false, true, false, true, true, true, true,
      false, true, true], true, [false, true, true, true, true, false, true, true, true, true, true,
      true, true, true, true, true, false, true, false, false, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      false, true, true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_6144 : z157Machine.zsteps 1024 z157raw_5120 = z157raw_6144 := by
  decide +kernel

private def z157raw_7168 : ZConfig z157NumStates :=
  ⟨some ⟨91, by decide⟩, (-12 : ℤ), ⟨[true, true, false, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, false, false, true, false, true,
      true, true, true, true, true, true, true, true, true, false, true, true, true, true, false,
      true, false, true, false, true, false, true, true, false, true, false], false, [false, true,
      true, true, false, true, true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_7168 : z157Machine.zsteps 1024 z157raw_6144 = z157raw_7168 := by
  decide +kernel

private def z157raw_8192 : ZConfig z157NumStates :=
  ⟨some ⟨42, by decide⟩, (-68 : ℤ), ⟨[true, false, true, false, true, false, true, false, true,
      false], false, [true, true, true, false, true, true, true, true, true, true, true, true, true,
      false, true, true, false, false, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, false, true,
      false, true, false, true, true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_8192 : z157Machine.zsteps 1024 z157raw_7168 = z157raw_8192 := by
  decide +kernel

private def z157raw_9216 : ZConfig z157NumStates :=
  ⟨some ⟨131, by decide⟩, (-2 : ℤ), ⟨[true, true, true, true, false, true, false, true, false,
      false, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
      false, true, true, true, true, false, true, true, true, true, true, true, false, true, true,
      true, true, false, true, false, true, false, true, false, true, false, true], true, [true,
      false, false]⟩⟩
private theorem z157rawStep_9216 : z157Machine.zsteps 1024 z157raw_8192 = z157raw_9216 := by
  decide +kernel

private def z157raw_10240 : ZConfig z157NumStates :=
  ⟨some ⟨26, by decide⟩, (-14 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, false, false, true, true, true, true, true, true, true,
      false, true, true, true, true, false, true, true, true, true, false, true, false, true, false,
      true, false, true, false, true], true, [true, true, false, true, false, true, false, true,
      true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_10240 : z157Machine.zsteps 1024 z157raw_9216 = z157raw_10240 := by
  decide +kernel

private def z157raw_11264 : ZConfig z157NumStates :=
  ⟨some ⟨26, by decide⟩, (-48 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, false, false, true, true, true, true, true, true,
      true, true, true, false, true, false, true, true, true, true, false, true, false, true, false,
      true, false, true, false, true], true, [true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, false, false, true, false,
      true, false, true, true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_11264 : z157Machine.zsteps 1024 z157raw_10240 = z157raw_11264 := by
  decide +kernel

private def z157raw_12288 : ZConfig z157NumStates :=
  ⟨some ⟨6, by decide⟩, (-72 : ℤ), ⟨[true, true, true, true, true, true, true, true, false, true,
      false, true, true, true, true, false, true, false, true, false, true, false, true, false,
      true], false, [true, true, false, false, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
      false, true, true, true, true, false, false, true, true, true, true, true, true, false,
      false]⟩⟩
private theorem z157rawStep_12288 : z157Machine.zsteps 1024 z157raw_11264 = z157raw_12288 := by
  decide +kernel

private def z157raw_13312 : ZConfig z157NumStates :=
  ⟨some ⟨7, by decide⟩, (-76 : ℤ), ⟨[true, true, true, true, false, true, false, true, true, true,
      true, false, true, false, true, false, true, false, true, false, true, false], true, [true,
      true, true, true, true, false, false, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, false, true, false, true, false, false, true, true, true, true, true, true, false,
      false]⟩⟩
private theorem z157rawStep_13312 : z157Machine.zsteps 1024 z157raw_12288 = z157raw_13312 := by
  decide +kernel

private def z157raw_14336 : ZConfig z157NumStates :=
  ⟨some ⟨26, by decide⟩, (-32 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      false, false, true, true, true, true, true, true, true, true, true, true, false, true, false,
      true, true, false, true, false, true, false, true, false, true, false, true, true, true],
      true, [true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, false, false, true, false, false, true, true, true, true,
      true, true, false, false]⟩⟩
private theorem z157rawStep_14336 : z157Machine.zsteps 1024 z157raw_13312 = z157raw_14336 := by
  decide +kernel

private def z157raw_15360 : ZConfig z157NumStates :=
  ⟨some ⟨25, by decide⟩, (-70 : ℤ), ⟨[true, true, true, true, false, false, true, true, true, true,
      true, true, true, true, true, true, false, true, false, true, false, true, false, true, false,
      true, false, true, false, true, true, true, true], true, [true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, false, false, false, false, false, true, false, false, true, true,
      true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_15360 : z157Machine.zsteps 1024 z157raw_14336 = z157raw_15360 := by
  decide +kernel

private def z157raw_16384 : ZConfig z157NumStates :=
  ⟨some ⟨137, by decide⟩, (-10 : ℤ), ⟨[false, false, false, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
      false, true, true, true, true, true, true, true, true, true, true, false, true, false, true,
      false, true, false, true, false, true, false, true, true, true, false, true, true], false,
      [true, false, false, true, true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_16384 : z157Machine.zsteps 1024 z157raw_15360 = z157raw_16384 := by
  decide +kernel

private def z157raw_17408 : ZConfig z157NumStates :=
  ⟨some ⟨4, by decide⟩, (-88 : ℤ), ⟨[true, true, true, true, true, false, true, false, true, false,
      true, false, true, false, true, false, true, true, true, true, false, true, true], true,
      [true, true, true, true, true, false, false, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, false, true, true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_17408 : z157Machine.zsteps 1024 z157raw_16384 = z157raw_17408 := by
  decide +kernel

private def z157raw_18432 : ZConfig z157NumStates :=
  ⟨some ⟨25, by decide⟩, (-68 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, false, false, true, true, true, true, true, true, true,
      true, true, true, false, true, false, true, false, true, false, true, false, true, false,
      true, true, false, true], true, [true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
      true, false, true, true, true, false, true, true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_18432 : z157Machine.zsteps 1024 z157raw_17408 = z157raw_18432 := by
  decide +kernel

private def z157raw_19456 : ZConfig z157NumStates :=
  ⟨some ⟨24, by decide⟩, (-46 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
      false, true, true, true, true, true, true, true, true, true, true, false, true, false, true,
      false, true, false, true, false, true, false, true, false, true, false], true, [true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, false, false, false, true, true, false, true, true, true, true, true, true, false,
      false]⟩⟩
private theorem z157rawStep_19456 : z157Machine.zsteps 1024 z157raw_18432 = z157raw_19456 := by
  decide +kernel

private def z157raw_20480 : ZConfig z157NumStates :=
  ⟨some ⟨4, by decide⟩, (-90 : ℤ), ⟨[true, true, true, true, true, true, true, true, false, true,
      false, true, false, true, false, true, false, true, false, true, false, true, true], true,
      [true, false, false, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, false, true, false, true, true, true, true, true, true, false,
      false]⟩⟩
private theorem z157rawStep_20480 : z157Machine.zsteps 1024 z157raw_19456 = z157raw_20480 := by
  decide +kernel

private def z157raw_21504 : ZConfig z157NumStates :=
  ⟨some ⟨26, by decide⟩, (-26 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, false, false, true, true, true,
      true, true, true, true, false, true, true, false, true, false, true, false, true, false, true,
      false, true, false, true], true, [true, true, true, true, true, true, true, true, true, true,
      true, true, true, false, true, true, false, true, false, true, true, true, true, true, true,
      false, false]⟩⟩
private theorem z157rawStep_21504 : z157Machine.zsteps 1024 z157raw_20480 = z157raw_21504 := by
  decide +kernel

private def z157raw_22528 : ZConfig z157NumStates :=
  ⟨some ⟨129, by decide⟩, (-10 : ℤ), ⟨[true, false, false, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, false, false,
      true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
      false, true, false, true, false, true, true], true, [false, true, false, true, true, true,
      true, true, true, false, false]⟩⟩
private theorem z157rawStep_22528 : z157Machine.zsteps 1024 z157raw_21504 = z157raw_22528 := by
  decide +kernel

private def z157raw_23552 : ZConfig z157NumStates :=
  ⟨some ⟨26, by decide⟩, (-64 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, false, false, true, true, true, true, true,
      true, false, true, true, false, true, false, true, false, true, false, true, false, true,
      false, true, true], true, [true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, false, true,
      false, true, true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_23552 : z157Machine.zsteps 1024 z157raw_22528 = z157raw_23552 := by
  decide +kernel

private def z157raw_24576 : ZConfig z157NumStates :=
  ⟨some ⟨26, by decide⟩, (-52 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, false, false, true, true, true, true,
      false, true, true, true, false, true, false, true, false, true, false, true, false, true,
      false, true], true, [true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, false, true, true,
      false, true, false, true, true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_24576 : z157Machine.zsteps 1024 z157raw_23552 = z157raw_24576 := by
  decide +kernel

private def z157raw_25600 : ZConfig z157NumStates :=
  ⟨some ⟨26, by decide⟩, (-88 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, false, false, true, true, true, true, false, true, false,
      true, false, true, false, true, false, true, false, true, false, true, true], true, [true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, false, false, true, false,
      true, true, false, true, false, true, true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_25600 : z157Machine.zsteps 1024 z157raw_24576 = z157raw_25600 := by
  decide +kernel

private def z157raw_26624 : ZConfig z157NumStates :=
  ⟨some ⟨18, by decide⟩, (-90 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, false, false, true, true, true, true, false, true, false,
      true, false, true, false, true, false, true, false, true, false, true, true, true, true],
      true, [true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, false, true, true, false, true, false, true, true, true, true, true, true,
      false, false]⟩⟩
private theorem z157rawStep_26624 : z157Machine.zsteps 1024 z157raw_25600 = z157raw_26624 := by
  decide +kernel

private def z157raw_27648 : ZConfig z157NumStates :=
  ⟨some ⟨25, by decide⟩, (-50 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, false, false, true, true, false, true, true, false, true, false,
      true, false, true, false, true, false, true, false, true, true, true], true, [true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, false, true, true, false, true, true, false, true, false, true, true, true, true,
      true, true, false, false]⟩⟩
private theorem z157rawStep_27648 : z157Machine.zsteps 1024 z157raw_26624 = z157raw_27648 := by
  decide +kernel

private def z157raw_28672 : ZConfig z157NumStates :=
  ⟨some ⟨26, by decide⟩, (-64 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, false, false, true, false, true,
      true, true, false, true, false, true, false, true, false, true, false, true, false, true],
      true, [true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, false, true, true, false, true, true, false, true, false, true, true,
      true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_28672 : z157Machine.zsteps 1024 z157raw_27648 = z157raw_28672 := by
  decide +kernel

private def z157raw_29696 : ZConfig z157NumStates :=
  ⟨some ⟨4, by decide⟩, (-130 : ℤ), ⟨[true, false, true, false, true, false, true], true, [false,
      true, false, true, false, true, true, true, false, true, true, false, false, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, false, true, false,
      true, false, true, true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_29696 : z157Machine.zsteps 1024 z157raw_28672 = z157raw_29696 := by
  decide +kernel

private def z157raw_30720 : ZConfig z157NumStates :=
  ⟨some ⟨9, by decide⟩, (-32 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, false, false, true, true, true, false, true, false, true, false, true,
      false, true, false, true, false, true, false, true], true, [true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      false, true, false, true, false, true, true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_30720 : z157Machine.zsteps 1024 z157raw_29696 = z157raw_30720 := by
  decide +kernel

private def z157raw_31744 : ZConfig z157NumStates :=
  ⟨some ⟨26, by decide⟩, (-84 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, false, false,
      true, true, true, false, true, false, true, false, true, false, true, false, true, false,
      true, false, true, false], true, [true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, false, true,
      true, false, true, true, true, false, false, true, true, true, true, true, true, false,
      false]⟩⟩
private theorem z157rawStep_31744 : z157Machine.zsteps 1024 z157raw_30720 = z157raw_31744 := by
  decide +kernel

private def z157raw_32768 : ZConfig z157NumStates :=
  ⟨some ⟨131, by decide⟩, (-2 : ℤ), ⟨[true, true, true, true, false, false, true, true, false, true,
      false, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, false, false, true, true, true, true, false, true, false,
      true, false, true, false, true, false, true, false, true, false, true, false], true, [true,
      false, false]⟩⟩
private theorem z157rawStep_32768 : z157Machine.zsteps 1024 z157raw_31744 = z157raw_32768 := by
  decide +kernel

private def z157raw_33792 : ZConfig z157NumStates :=
  ⟨some ⟨3, by decide⟩, (-124 : ℤ), ⟨[false, true, true, true, true, false, true, false, true,
      false, true, false, true, false, true, false, true, false, true, false], false, [true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, false, true, false, false, true, false, false, true, true, true, true, true,
      true, false, false]⟩⟩
private theorem z157rawStep_33792 : z157Machine.zsteps 1024 z157raw_32768 = z157raw_33792 := by
  decide +kernel

private def z157raw_34816 : ZConfig z157NumStates :=
  ⟨some ⟨26, by decide⟩, (-54 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      false, false, true, true, true, true, false, true, false, true, false, true, false, true,
      false, true, false, true, false, true, true], true, [true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, false, true, true, true, true, true,
      true, false, false]⟩⟩
private theorem z157rawStep_34816 : z157Machine.zsteps 1024 z157raw_33792 = z157raw_34816 := by
  decide +kernel

private def z157raw_35840 : ZConfig z157NumStates :=
  ⟨some ⟨27, by decide⟩, (-40 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      false, false, true, true, true, true, false, true, false, true, false, true, false, true,
      false, true, false, true, false, true, false], true, [true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, false, true, true, false, false, true, true, true, false, true, true, true,
      true, true, true, false, false]⟩⟩
private theorem z157rawStep_35840 : z157Machine.zsteps 1024 z157raw_34816 = z157raw_35840 := by
  decide +kernel

private def z157raw_36864 : ZConfig z157NumStates :=
  ⟨some ⟨25, by decide⟩, (-90 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, false, false, true, true,
      true, false, true, false, true, false, true, false, true, false, true, false, true, false,
      true, false], true, [true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, false, true, true, false, true, true, false, true, false, true, true, true, true,
      true, true, false, false]⟩⟩
private theorem z157rawStep_36864 : z157Machine.zsteps 1024 z157raw_35840 = z157raw_36864 := by
  decide +kernel

private def z157raw_37888 : ZConfig z157NumStates :=
  ⟨some ⟨26, by decide⟩, (-72 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, false, false, true, true, false, true, false, true, false, true, false, true, false,
      true, false, true, false, true, true], true, [true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, false, true, true, false, true, false, true, true, true,
      true, true, true, false, false]⟩⟩
private theorem z157rawStep_37888 : z157Machine.zsteps 1024 z157raw_36864 = z157raw_37888 := by
  decide +kernel

private def z157raw_38912 : ZConfig z157NumStates :=
  ⟨some ⟨64, by decide⟩, (-10 : ℤ), ⟨[true, false, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, false, false, true, false, true, true, false, true, false,
      true, false, true, false, true, false, true, false, true], true, [false, true, false, true,
      true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_38912 : z157Machine.zsteps 1024 z157raw_37888 = z157raw_38912 := by
  decide +kernel

private def z157raw_39936 : ZConfig z157NumStates :=
  ⟨some ⟨19, by decide⟩, (-92 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, false, false, true, false, true, false, true, false, true, false, true, false, true,
      false, true, false, true, true], true, [true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, false, false, true, false, true, true, false, true,
      false, true, true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_39936 : z157Machine.zsteps 1024 z157raw_38912 = z157raw_39936 := by
  decide +kernel

private def z157raw_40960 : ZConfig z157NumStates :=
  ⟨some ⟨27, by decide⟩, (-66 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, false, false,
      true, false, true, false, true, false, true, false, true, false, true, false, true, false,
      true, true, true], true, [true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, false, false, true,
      false, true, false, true, true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_40960 : z157Machine.zsteps 1024 z157raw_39936 = z157raw_40960 := by
  decide +kernel

private def z157raw_41984 : ZConfig z157NumStates :=
  ⟨some ⟨26, by decide⟩, (-42 : ℤ), ⟨[true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, false, false, true, false, true,
      false, true, false, true, false, true, false, true, false, true, true, false, true], true,
      [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
      false, false, false, true, false, true, true, true, true, true, true, false, false]⟩⟩
private theorem z157rawStep_41984 : z157Machine.zsteps 1024 z157raw_40960 = z157raw_41984 := by
  decide +kernel

private theorem z157rawStep_42714 : z157Machine.zsteps 730 z157raw_41984 = z157BootedZConfig := by
  decide +kernel

theorem z157rawStartup : z157Machine.zsteps 42714 ZConfig.init = z157BootedZConfig := by
  rw [show 42714 = 1024 + 41690 by rfl, TM.zsteps_add, z157rawStep_1024]
  rw [show 41690 = 1024 + 40666 by rfl, TM.zsteps_add, z157rawStep_2048]
  rw [show 40666 = 1024 + 39642 by rfl, TM.zsteps_add, z157rawStep_3072]
  rw [show 39642 = 1024 + 38618 by rfl, TM.zsteps_add, z157rawStep_4096]
  rw [show 38618 = 1024 + 37594 by rfl, TM.zsteps_add, z157rawStep_5120]
  rw [show 37594 = 1024 + 36570 by rfl, TM.zsteps_add, z157rawStep_6144]
  rw [show 36570 = 1024 + 35546 by rfl, TM.zsteps_add, z157rawStep_7168]
  rw [show 35546 = 1024 + 34522 by rfl, TM.zsteps_add, z157rawStep_8192]
  rw [show 34522 = 1024 + 33498 by rfl, TM.zsteps_add, z157rawStep_9216]
  rw [show 33498 = 1024 + 32474 by rfl, TM.zsteps_add, z157rawStep_10240]
  rw [show 32474 = 1024 + 31450 by rfl, TM.zsteps_add, z157rawStep_11264]
  rw [show 31450 = 1024 + 30426 by rfl, TM.zsteps_add, z157rawStep_12288]
  rw [show 30426 = 1024 + 29402 by rfl, TM.zsteps_add, z157rawStep_13312]
  rw [show 29402 = 1024 + 28378 by rfl, TM.zsteps_add, z157rawStep_14336]
  rw [show 28378 = 1024 + 27354 by rfl, TM.zsteps_add, z157rawStep_15360]
  rw [show 27354 = 1024 + 26330 by rfl, TM.zsteps_add, z157rawStep_16384]
  rw [show 26330 = 1024 + 25306 by rfl, TM.zsteps_add, z157rawStep_17408]
  rw [show 25306 = 1024 + 24282 by rfl, TM.zsteps_add, z157rawStep_18432]
  rw [show 24282 = 1024 + 23258 by rfl, TM.zsteps_add, z157rawStep_19456]
  rw [show 23258 = 1024 + 22234 by rfl, TM.zsteps_add, z157rawStep_20480]
  rw [show 22234 = 1024 + 21210 by rfl, TM.zsteps_add, z157rawStep_21504]
  rw [show 21210 = 1024 + 20186 by rfl, TM.zsteps_add, z157rawStep_22528]
  rw [show 20186 = 1024 + 19162 by rfl, TM.zsteps_add, z157rawStep_23552]
  rw [show 19162 = 1024 + 18138 by rfl, TM.zsteps_add, z157rawStep_24576]
  rw [show 18138 = 1024 + 17114 by rfl, TM.zsteps_add, z157rawStep_25600]
  rw [show 17114 = 1024 + 16090 by rfl, TM.zsteps_add, z157rawStep_26624]
  rw [show 16090 = 1024 + 15066 by rfl, TM.zsteps_add, z157rawStep_27648]
  rw [show 15066 = 1024 + 14042 by rfl, TM.zsteps_add, z157rawStep_28672]
  rw [show 14042 = 1024 + 13018 by rfl, TM.zsteps_add, z157rawStep_29696]
  rw [show 13018 = 1024 + 11994 by rfl, TM.zsteps_add, z157rawStep_30720]
  rw [show 11994 = 1024 + 10970 by rfl, TM.zsteps_add, z157rawStep_31744]
  rw [show 10970 = 1024 + 9946 by rfl, TM.zsteps_add, z157rawStep_32768]
  rw [show 9946 = 1024 + 8922 by rfl, TM.zsteps_add, z157rawStep_33792]
  rw [show 8922 = 1024 + 7898 by rfl, TM.zsteps_add, z157rawStep_34816]
  rw [show 7898 = 1024 + 6874 by rfl, TM.zsteps_add, z157rawStep_35840]
  rw [show 6874 = 1024 + 5850 by rfl, TM.zsteps_add, z157rawStep_36864]
  rw [show 5850 = 1024 + 4826 by rfl, TM.zsteps_add, z157rawStep_37888]
  rw [show 4826 = 1024 + 3802 by rfl, TM.zsteps_add, z157rawStep_38912]
  rw [show 3802 = 1024 + 2778 by rfl, TM.zsteps_add, z157rawStep_39936]
  rw [show 2778 = 1024 + 1754 by rfl, TM.zsteps_add, z157rawStep_40960]
  rw [show 1754 = 1024 + 730 by rfl, TM.zsteps_add, z157rawStep_41984]
  exact z157rawStep_42714

theorem z157rawStartupConfig :
    z157Machine.steps 42714 Config.init = z157BootedZConfig.toConfig := by
  rw [← ZConfig.init_toConfig, ← TM.zsteps_toConfig, z157rawStartup]

theorem z157Machine_boot :
    z157Machine.Reaches Config.init z157BootedZConfig.toConfig := by
  rw [← ZConfig.init_toConfig]
  exact TM.reaches_of_zsteps z157rawStartup
end ZfcIndependentTm.Bootloader
