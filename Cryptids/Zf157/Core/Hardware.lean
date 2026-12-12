/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.TuringMachine
public import Cryptids.Zf157.Core.MachineDef
public import ZfThirdParty.FrameLayout
public import ZfThirdParty.RegisterProtocol

/-!
# Hardware map of `zf_157`

The states of the 157-state table that play the roles of `LeftShiftArithHW`: the arithmetic
core, the return gates and the selectors of the eight registers `W, Y, T, L, A, D, H, X`.
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm

abbrev z157NumRegs : ℕ := 8

/-- Hardware state map of the 157-state table: registers `W, Y, T, L, A, D, H, X`. -/
def z157HW : LeftShiftArithHW z157NumStates z157NumRegs where
  root := ⟨87, by decide⟩
  copy0 := ⟨42, by decide⟩
  copy1 := ⟨2, by decide⟩
  delBegin := ⟨3, by decide⟩
  delTest := ⟨4, by decide⟩
  retS := ⟨6, by decide⟩
  retZ := ⟨7, by decide⟩
  gateArith := ⟨5, by decide⟩
  readSuccess := ⟨26, by decide⟩
  readZero := ⟨27, by decide⟩
  chainI := fun j => match j with
    | 0 => ⟨42, by decide⟩
    | 1 => ⟨8, by decide⟩
    | 2 => ⟨9, by decide⟩
    | 3 => ⟨10, by decide⟩
    | 4 => ⟨11, by decide⟩
    | 5 => ⟨12, by decide⟩
    | 6 => ⟨13, by decide⟩
    | 7 => ⟨14, by decide⟩
    | 8 => ⟨15, by decide⟩
    | 9 => ⟨16, by decide⟩
    | _ => ⟨42, by decide⟩
  chainD := fun j => match j with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨17, by decide⟩
    | 2 => ⟨18, by decide⟩
    | 3 => ⟨19, by decide⟩
    | 4 => ⟨20, by decide⟩
    | 5 => ⟨21, by decide⟩
    | 6 => ⟨22, by decide⟩
    | 7 => ⟨23, by decide⟩
    | 8 => ⟨24, by decide⟩
    | 9 => ⟨25, by decide⟩
    | _ => ⟨3, by decide⟩
  winWidth := 39
  homeGuard := [false, true, true, true, true, true, true, false]

theorem z157HW_valid : z157HW.checkArithHW z157Machine = true := by decide +kernel

end ZfcIndependentTm.VMCorrectness
