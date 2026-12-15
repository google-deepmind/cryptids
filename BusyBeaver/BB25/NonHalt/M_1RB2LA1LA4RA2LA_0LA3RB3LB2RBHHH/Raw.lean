/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB25.NonHalt.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.Core

/-!
# `1RB2LA1LA4RA2LA_0LA3RB3LB2RB---` (`BB(2,5)` `#36`) — raw boot (`Raw`)

The first 43,002 machine steps from the blank tape, checked by `decide +kernel` in 96 chunks, and
the identification `entry_eq` of the reached configuration with the macro state
`atEnd 0 (initU ++ initW)` (`readyMed` gives its medium derivation).
-/

@[expose] public section

namespace BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix
open D Mode
def initU : W := [true,false,false,false,false,false,false,true,true,false,false,false,false,true,
    true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,false,false,false,
    false,true,true,true,true,false,false,false,false,true,true,false,false,true,true,true,true,
    true,true,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,
    false,false,true,true,false,false,false,false,false,false,true,true,true,true]
def initW : W := [false,false,true,true,false,false,true,true,false,false,false,false,false,false,
    false,false,false,false,false,false,true,true,true,true,false,false,false,false,true,true,true,
    true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,false,false,false,
    false,false,false,false,false,false,false,true,true,true,true,true,true,true,false,false,false,
    false,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,
    true,false,false,true,true,true,true,true,true,true,true,true,true,false,false,false,false,
    false,false,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,
    false,false,false,false,false,false,false,false,false,true,true,false,false,true,false,false]
private def raw1 : C := ⟨br,[t,t,t,d,d,t,t,t,d,d,t,d,d,d],[u,d,u,u,u,u,u,u,u,d,d]⟩
private theorem step1 : run blank 448 = some raw1 := by decide +kernel
private def raw2 : C := ⟨ar,[f,d,d,d],[u,u,d,u,u,d,u,d,d,u,d,d,u,u,u,d,d,u,u,u,u,u,u,u,d,d,u,u,u,d,d]⟩
private theorem step2 : run raw1 448 = some raw2 := by decide +kernel
private def raw3 : C := ⟨al,[d,d,d,d,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,u,f,t,t,u],[u,u,u,u,d,
    u,d,u,d,d,u]⟩
private theorem step3 : run raw2 448 = some raw3 := by decide +kernel
private def raw4 : C := ⟨bl,[d,t],[t,z,t,t,t,t,u,u,u,u,u,d,d,u,u,u,d,u,u,u,u,u,u,u,d,u,d,u,u,u,d,u,d,u,u,u,
    u,u,u,d,u,d,u,u,u,u,d,u,u,u]⟩
private theorem step4 : run raw3 448 = some raw4 := by decide +kernel
private def raw5 : C := ⟨bl,[t,d,d,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,u],[t,u,d,u,u,u,d,u,d,
    u,d,u,u,d,u,d,u,d,u,d,d,u,u,u,d,d,u]⟩
private theorem step5 : run raw4 448 = some raw5 := by decide +kernel
private def raw6 : C := ⟨br,[t,t,t,t,t,t,t,t,d,d,t,t,t,d,d,t,d,d,d],[u,u,u,u,u,d,u,d,u,d,u,u,u,u,u,d,u,u,u,
    d,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,d,u,u,u]⟩
private theorem step6 : run raw5 448 = some raw6 := by decide +kernel
private def raw7 : C := ⟨ar,[f,u],[u,u,u,u,u,u,d,d,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,u,u,d,u,d,u,d,u,u,u,u,
    u,u,u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,d,u,d,d,u]⟩
private theorem step7 : run raw6 448 = some raw7 := by decide +kernel
private def raw8 : C := ⟨al,[d,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,d,d,t,t,d,d,t,t,t,
    t,t,t,d,d,d,d,d,d,t,t,d,d,t,d,d,t,t,t,d,d,t,d,d,d],[u,d,u,u,u,u,d,u,u,u]⟩
private theorem step8 : run raw7 448 = some raw8 := by decide +kernel
private def raw9 : C := ⟨br,[d,u,f,t,t,u],[t,t,t,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,u,u,d,u,u,u,
    u,u,d,u,d,u,d,u,d,u,u,u,d,u,u,u,u,u,d,u,d,u,d,u,d,u,d,u,d,d,u,u,u,u,u,d,u,u,d,u,d,u,u,d]⟩
private theorem step9 : run raw8 448 = some raw9 := by decide +kernel
private def raw10 : C := ⟨al,[d,d,d,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,d,d,d,d,d,d,t,t,t,t,t,t,d,d,t,t,d,d,
    d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,d,d,t,d,d,d],[u,u,u,d,d,u,u,u,d,d]⟩
private theorem step10 : run raw9 448 = some raw10 := by decide +kernel
private def raw11 : C := ⟨ar,[f,t,t,d,d,d,d,t,d,d,d,d,d,d,t,u],[d,u,u,u,u,u,u,d,u,d,u,u,u,d,u,u,u,d,u,u,u,d,
    u,u,u,u,u,d,u,u,u,d,u,d,u,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,u,d,u,u,u,d,d,u,u,u]⟩
private theorem step11 : run raw10 448 = some raw11 := by decide +kernel
private def raw12 : C := ⟨br,[t,d,d,t,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,d,d,t,t,t,d,d,t,d,d,d],[d,u,d,
    u,d,u,d,u,d,u,d,u,u,u,d,u,d,u,d,u,u,u,d,d,u,d,u,u,u,d,u,d,u,u,u,u,u,u,d,u,d,u,u,u,d,u,d,d,u,d,d,
    u,u,u,d,u,u,d]⟩
private theorem step12 : run raw11 448 = some raw12 := by decide +kernel
private def raw13 : C := ⟨br,[d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,
    t,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,
    d,t,u],[t,t,t,u]⟩
private theorem step13 : run raw12 448 = some raw13 := by decide +kernel
private def raw14 : C := ⟨al,[f,d,d,t,t,d,d,t,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,t,d,d,d,d,t,
    t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,u,f,t,t,u],[u,d,u,d,u,d,u,u,u,u,u,d,d,u,u,u,d,u,u,u,u,
    u,u,u,u,d,u,d,u,u,u,u,d,u,u,u]⟩
private theorem step14 : run raw13 448 = some raw14 := by decide +kernel
private def raw15 : C := ⟨al,[d,d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,d,d,t,d,d,d],[u,d,
    u,d,u,u,u,d,u,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,d,u,u,u,d,u,d,u,d,u,u,
    u,u,u,u,d,u,u,u,d,u,u,d,u,d,u,u,d]⟩
private theorem step15 : run raw14 448 = some raw15 := by decide +kernel
private def raw16 : C := ⟨br,[u],[d,d,d,u,u,u,u,u,d,d,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,u,u,d,u,u,u,d,u,u,u,
    d,u,u,u,d,u,d,u,d,u,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,d,u,d,u,d,u,u,u,u,u,
    d,u,u,u,u,d,u,d,u,d,u,d,d,u,u,u,d,d,u]⟩
private theorem step16 : run raw15 448 = some raw16 := by decide +kernel
private def raw17 : C := ⟨al,[u],[d,u,u,d,u,u,u,u,d,u,u,d,u,u,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,d,u,
    d,u,d,u,d,u,d,u,d,u,u,u,u,u,d,u,u,d,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,
    d,u,u,u,d,u,d,u,d,u,u,u,u,u,u,u,u,u,d,d,u,u,u,d,d]⟩
private theorem step17 : run raw16 448 = some raw17 := by decide +kernel
private def raw18 : C := ⟨bl,[t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,u],[t,u,u,u,u,u,d,u,u,u,u,u,d,u,d,u,d,u,u,u,u,
    u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,d,u,d,u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,u,u,u,u,u,
    u,d,u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,u,d,u,u,u,d,d,u,u,u]⟩
private theorem step18 : run raw17 448 = some raw18 := by decide +kernel
private def raw19 : C := ⟨br,[t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,u,f,t,t,u],[d,u,d,u,u,u,d,u,u,u,
    u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,d,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,
    d,u,u,u,u,u,d,u,u,u,u,u,d,u,u,u,d,u,d,u,u,u,u,d,u,d,d,u,u,u,d,u,u,d]⟩
private theorem step19 : run raw18 448 = some raw19 := by decide +kernel
private def raw20 : C := ⟨bl,[t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,d,d,t,d,d,d],[t,u,d,u,d,u,u,u,d,u,d,u,d,u,
    u,u,d,u,d,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,u,d,u,d,u,
    d,u,d,u,u,u,d,u,d,u,u,u,d,u,d,u,d,u,u,u,d,u,d,u,u,u,u,u,d,u,d,u,d,d,u]⟩
private theorem step20 : run raw19 448 = some raw20 := by decide +kernel
private def raw21 : C := ⟨br,[t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,d,d,d,d,d,d,t,u],[u,u,u,u,d,u,d,u,u,u,u,u,
    d,u,d,u,u,u,d,u,u,u,u,u,u,u,u,d,u,d,u,u,u,d,u,d,u,u,u,u,u,u,u,d,u,u,u,d,u,u,u,u,u,u,u,u,d,u,u,u,
    u,u,u,u,d,u,d,u,u,u,d,u,d,u,u,u,u,u,d,u,d,u,u,u,d,u,u,d,u,u,u,u,u,u,u,d,d]⟩
private theorem step21 : run raw20 448 = some raw21 := by decide +kernel
private def raw22 : C := ⟨br,[d,u,f,t,t,u],[t,t,t,u,u,u,u,u,d,d,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,u,u,d,u,u,
    u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,u,u,u,u,u,d,u,u,u,d,u,d,u,u,u,d,u,u,u,u,u,d,u,d,u,d,u,d,u,u,u,u,u,
    u,d,u,d,u,u,u,u,u,d,u,u,u,d,u,d,u,u,u,d,u,u,u,d,u,u,u,d,u,d,u,d,d,u,d,u,u,u,u,d,u,u,u]⟩
private theorem step22 : run raw21 448 = some raw22 := by decide +kernel
private def raw23 : C := ⟨ar,[f,u],[d,u,d,u,u,u,u,d,u,u,d,u,u,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,d,u,
    d,u,d,u,d,u,d,u,d,u,u,u,u,u,d,u,u,u,u,d,u,d,u,d,u,u,u,d,u,d,u,d,u,u,u,d,u,u,u,u,u,u,u,d,u,u,u,u,
    d,u,u,u,d,u,u,u,d,u,d,u,d,u,u,u,d,u,d,u,d,u,d,u,d,d,u,u,u,u,u,u,u,u,u,d,u,u,d,u,d,u,u,d]⟩
private theorem step23 : run raw22 448 = some raw23 := by decide +kernel
private def raw24 : C := ⟨al,[t,d,d,t,t,t,d,d,t,d,d,d],[u,u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,d,u,d,u,d,u,u,u,u,u,
    u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,u,d,u,u,u,u,u,d,u,d,u,u,u,u,u,d,u,d,u,d,u,u,u,u,u,d,u,d,u,u,
    d,u,d,u,d,u,d,u,d,u,u,u,u,u,d,d,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,d,d,u,u,u,d,d,u]⟩
private theorem step24 : run raw23 448 = some raw24 := by decide +kernel
private def raw25 : C := ⟨al,[f,t,t,d,d,d,d,d,d,t,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,u],[u,
    u,u,u,u,u,u,u,u,u,u,d,u,d,u,d,u,u,u,d,d,u,d,u,u,u,d,u,u,u,d,u,u,u,d,u,u,u,u,u,d,u,u,u,d,u,u,u,d,
    d,u,u,u,u,u,u,u,u,u,d,u,u,d,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,u,u,u,d,u,u,u,u,u,d,d,u,u,u,d,d]⟩
private theorem step25 : run raw24 448 = some raw25 := by decide +kernel
private def raw26 : C := ⟨al,[d,t,t,d,d,t,t,d,d,d,d,d,d,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,
    d,t,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,u,f,t,t,u],[u,d,u,d,u,d,u,u,u,d,u,d,u,
    d,u,d,d,u,u,u,d,u,u,u,u,u,u,u,d,u,d,d,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,u,u,d,u,u,d,u,d,u,u,d,u,u,u,
    d,d,u,u,u]⟩
private theorem step26 : run raw25 448 = some raw26 := by decide +kernel
private def raw27 : C := ⟨ar,[f,d,d,t,t,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,t,t,t,t,t,d,d,t,t,d,d,d,d,d,d,d,d,d,
    d,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,
    d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,d,d,t,d,d,d],[d,d,u,d,d,u,u,u,d,d,u,d,d,
    u,u,u,d,u,u,d]⟩
private theorem step27 : run raw26 448 = some raw27 := by decide +kernel
private def raw28 : C := ⟨br,[d,d,d,d,d,d,t,d,d,d,d,d,d,d,d,d,d,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,d,d,
    d,d,d,d,t,t,t,t,t,t,t,t,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,d,d,t,t,d,d,t,d,d,d,d,t,t,t,t,t,t,
    t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,d,d,d,d,d,d,t,u],
    [d,u,u,u,d,u,u,d]⟩
private theorem step28 : run raw27 448 = some raw28 := by decide +kernel
private def raw29 : C := ⟨bl,[t,t,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,t,d,d,t,t,d,d,t,t,d,d,d,d,t,t,t,t,
    t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,d,d,d,d,u,f,t,t,u],[t,d,u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,u,u,u,u,u,d,
    u,u,u,d,u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,u,d,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,u,d,u,u,u,u,u,u,u,u,u,u,
    u,u,u,u,u,u,u,d,u,d,u,d,d,u]⟩
private theorem step29 : run raw28 448 = some raw29 := by decide +kernel
private def raw30 : C := ⟨br,[t],[t,d,u,u,d,u,u,u,u,d,u,u,d,u,u,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,d,
    u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,d,u,d,d,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,u,u,u,d,
    u,d,u,d,u,d,u,u,u,u,u,d,u,d,u,u,u,d,u,d,d,u,u,u,d,u,u,u,u,u,u,u,d,u,u,u,d,d,u,d,u,u,u,u,u,u,u,u,
    u,u,u,u,u,u,d,u,u,u,u,u,u,u,d,d]⟩
private theorem step30 : run raw29 448 = some raw30 := by decide +kernel
private def raw31 : C := ⟨ar,[f,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,t,d,d,t,t,t,t,t,t,d,d,d,d,
    d,d,t,t,d,d,t,d,d,t,t,t,d,d,t,d,d,d],[u,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,u,u,u,u,u,d,u,
    u,u,u,u,u,u,d,u,u,u,d,u,u,u,d,d,u,u,u,u,u,d,u,d,u,d,u,u,u,u,u,d,u,d,d,u,u,u,u,u,d,u,u,u,u,u,u,u,
    u,u,u,u,u,d,u,d,u,u,u,u,d,u,u,u]⟩
private theorem step31 : run raw30 448 = some raw31 := by decide +kernel
private def raw32 : C := ⟨ar,[f,d,d,d,d,t,d,d,t,t,d,d,t,t,t,t,t,t,d,d,t,t,t,t,t,d,d,d,d,t,t,t,t,t,t,t,t,t,t,
    d,d,t,t,t,t,d,d,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,t,d,d,t,t,t,t,d,
    d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,u],[d,u,u,d,u,u,u,u,u,d,u,u,d,u,u,u,u,u,d,u,u,u,d,u,d,u,u,u,u,u,
    u,u,u,u,u,d,u,u,u,d,u,u,d,u,d,u,u,d]⟩
private theorem step32 : run raw31 448 = some raw32 := by decide +kernel
private def raw33 : C := ⟨br,[d,t,d,d,t,t,t,t,d,d,t,t,d,d,t,t,d,d,d,d,d,d,d,d,d,d,t,t,t,d,d,d,d,t,t,t,d,d,t,
    t,d,d,t,t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,
    d,d,t,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,u,f,t,t,u],[t,u,u,u,u,u,d,u,u,u,d,u,
    d,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,u,d,u,d,u,u,d]⟩
private theorem step33 : run raw32 448 = some raw33 := by decide +kernel
private def raw34 : C := ⟨br,[t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,
    d,d,t,d,d,d],[u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,d,d,u,u,u,u,u,d,u,d,u,u,u,d,u,u,u,u,u,u,u,d,u,d,u,d,
    u,d,u,u,d,u,u,u,d,u,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,d,u,d,u,d,u,u,u,d,u,d,d,u,d,u,u,u,d,u,d,u,d,u,
    u,u,d,u,u,u,u,u,u,u,u,d,u,d,u,d,u,d,d,u,u,u,d,d,u]⟩
private theorem step34 : run raw33 448 = some raw34 := by decide +kernel
private def raw35 : C := ⟨ar,[f,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,d,d,t,d,d,d],[u,u,u,u,u,u,d,
    u,d,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,u,d,u,u,u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,
    u,u,d,d,u,d,u,d,u,d,d,u,d,u,u,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,d,d,u,u,u,u,u,u,u,d,u,d,u,u,u,u,u,d,
    u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,d,d,u,u,u,d,d]⟩
private theorem step35 : run raw34 448 = some raw35 := by decide +kernel
private def raw36 : C := ⟨ar,[f,t,t,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,t,t,t,d,d,t,t,t,t,d,d,d,
    d,d,d,t,t,d,d,t,t,d,d,t,t,d,d,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,t,
    d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,d,d,d,d,d,d,t,u],[d,u,u,d,u,u,u,d,u,u,u,u,u,d,u,u,u,d,u,u,u,d,
    u,u,u,u,u,d,u,u,u,d,u,d,u,u,u,u,u,u,d,u,u,u,d,d,u,u,u]⟩
private theorem step36 : run raw35 448 = some raw36 := by decide +kernel
private def raw37 : C := ⟨br,[d,d,t,t,t,t,t,d,d,d,d,t,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,
    d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,t,d,d,t,t,d,
    d,t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,d,d,d,d,u,f,t,t,u],[u,u,u,d,u,u,u,u,u,d,u,u,
    u,d,u,u,u,d,u,u,u,u,u,d,u,u,u,d,u,d,u,u,u,u,u,u,d,u,u,u,d,d,u,u,u]⟩
private theorem step37 : run raw36 448 = some raw37 := by decide +kernel
private def raw38 : C := ⟨br,[t,d,d,d,d,d,d,t,t,d,d,t,d,d,t,t,t,d,d,t,d,d,d],[u,u,u,u,u,u,d,u,u,u,d,u,d,u,d,
    u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,d,u,d,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,
    d,u,u,u,d,u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,u,u,d,u,u,u,d,u,u,u,u,d,u,d,u,d,u,d,u,u,u,d,u,d,
    u,d,u,d,u,d,u,d,u,u,u,d,u,d,u,d,u,u,u,d,u,u,u,u,d,u,d,d,u,u,u,d,u,u,d]⟩
private theorem step38 : run raw37 448 = some raw38 := by decide +kernel
private def raw39 : C := ⟨al,[d,d,d,d,d,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,t,d,d,t,t,t,t,t,
    t,d,d,d,d,d,d,t,t,d,d,t,d,d,t,t,t,d,d,t,d,d,d],[u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,d,u,u,u,u,
    u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,d,u,d,u,d,u,u,d,u,u,u,u,u,u,u,d,u,d,u,u,u,
    u,u,u,u,u,u,u,u,d,u,d,u,u,u,u,u,d,u,d,u,d,u,d,u,u,u,u,u,d,u,d,u,d,d,u]⟩
private theorem step39 : run raw38 448 = some raw39 := by decide +kernel
private def raw40 : C := ⟨al,[f,t,t,t,t,d,d,d,d,t,t,t,t,t,t,d,d,t,d,d,d,d,d,d,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,
    t,d,d,t,t,t,t,d,d,d,d,t,t,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,d,d,d,d,t,t,
    d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,
    t,u],[u,u,u,u,u,d,u,u,u,d,u,u,u,d,u,u,u,u,u,u,u,d,u,u,d,u,u,u,u,u,u,u,d,d]⟩
private theorem step40 : run raw39 448 = some raw40 := by decide +kernel
private def raw41 : C := ⟨bl,[t,t,t,d,d,t,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,d,d,d,d,d,
    d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,
    d,u,f,t,t,u],[t,u,u,u,d,u,u,u,d,u,d,u,u,u,u,u,u,u,d,u,d,u,d,u,u,u,u,u,u,u,u,u,d,d,u,d,u,u,u,u,u,
    d,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,u,u,d,u,u,u,u,u,u,u,d,u,u,d,u,u,u,u,u,u,u,d,d]⟩
private theorem step41 : run raw40 448 = some raw41 := by decide +kernel
private def raw42 : C := ⟨al,[t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,u,f,t,t,u],[u,u,u,u,d,u,d,u,d,u,u,
    u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,d,d,u,u,u,u,u,d,u,d,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,
    u,u,d,u,d,u,d,u,d,u,d,u,d,u,d,u,u,u,d,u,u,u,u,u,d,u,u,u,u,u,d,u,u,u,u,u,u,d,u,u,u,u,u,d,u,u,u,d,
    u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,d,u,d,d,u,d,u,u,u,u,d,u,u,u]⟩
private theorem step42 : run raw41 448 = some raw42 := by decide +kernel
private def raw43 : C := ⟨al,[d,t,t,t,t,t,d,d,t,t,t,t,d,d,t,t,t,t,d,d,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,t,d,
    d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,t,
    d,d,d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,d,d,t,d,d,d],[u,d,u,u,u,d,u,d,u,d,
    u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,d,u,u,d,u,u,u,u,u,u,u,d,u,u,d,u,d,u,u,d]⟩
private theorem step43 : run raw42 448 = some raw43 := by decide +kernel
private def raw44 : C := ⟨br,[t,t,t,d,d,d,d,t,t,t,d,d,d,d,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,
    t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,t,d,d,t,t,d,d,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,
    t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,d,d,d,d,d,d,t,u],[d,u,d,u,
    d,u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,d,u,u,d,u,u,u,u,u,u,u,d,u,u,d,u,d,u,u,d]⟩
private theorem step44 : run raw43 448 = some raw44 := by decide +kernel
private def raw45 : C := ⟨bl,[d,t],[t,d,u,u,u,u,u,d,d,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,u,u,d,u,u,u,d,u,u,u,
    d,u,u,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,u,u,d,d,u,d,u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,d,u,d,
    u,d,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,d,u,u,u,d,u,d,u,u,u,d,u,u,d,u,u,u,d,u,d,u,u,u,
    u,u,d,u,u,u,u,u,d,u,d,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,d,u,d,d,u,d,u,u,u,u,u,d,u,d,d,u,u,u,d,d,u]⟩
private theorem step45 : run raw44 448 = some raw45 := by decide +kernel
private def raw46 : C := ⟨ar,[f,t,d,d,t,d,d,t,t,d,d,d,d,t,t,d,d,d,d,t,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,t,t,
    d,d,d,d,d,d,t,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,
    t,d,d,t,t,d,d,t,t,d,d,t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,d,d,d,d,u,f,t,t,u],[u,u,
    u,u,d,u,u,u,d,u,d,u,u,u,d,u,u,u,d,u,d,u,u,u,d,u,u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,u,d,u,u,u,u,u,d,d,
    u,u,u,d,d]⟩
private theorem step46 : run raw45 448 = some raw46 := by decide +kernel
private def raw47 : C := ⟨bl,[t,d,d,t,t,d,d,t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,t,d,d,t,t,d,d,d,d,
    t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,
    d,t,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,d,d,t,t,t,d,d,t,d,d,d],[t,u,u,u,d,u,d,u,d,d,u,d,u,d,
    u,u,u,d,u,u,u,d,u,d,u,u,u,d,u,u,u,d,u,d,u,u,u,d,u,u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,u,d,u,u,u,u,u,d,
    d,u,u,u,d,d]⟩
private theorem step47 : run raw46 448 = some raw47 := by decide +kernel
private def raw48 : C := ⟨al,[d,d,d,d,d,d,t,t,d,d,t,d,d,t,t,t,d,d,t,d,d,d],[d,u,u,u,u,u,d,u,d,u,d,u,u,u,u,u,
    u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,d,u,u,u,d,
    u,d,u,d,u,u,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,d,u,d,u,u,u,d,d,u,u,u,u,u,u,u,u,u,u,u,
    d,u,d,u,d,u,d,u,u,u,d,u,d,u,d,u,d,u,u,u,d,u,d,u,d,u,u,u,u,d,u,d,u,u,u,u,u,d,u,d,d,u,d,u,u,d,u,u,
    u,d,d,u,u,u]⟩
private theorem step48 : run raw47 448 = some raw48 := by decide +kernel
private def raw49 : C := ⟨al,[t,t,t,t,t,t,t,t,t,d,d,d,d,t,d,d,d,d,d,d,d,d,t,t,d,d,t,t,t,t,t,t,d,d,t,t,t,t,d,
    d,t,t,d,d,d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,d,d,d,d,t,t,d,d,t,t,
    t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,u],[d,
    d,u,u,u,u,u,u,u,d,u,d,u,u,u,u,u,u,u,d,u,d,u,u,u,u,u,d,u,u,d,u,u,u,d,u,u,d,u,u,u,u,u,u,u,d,d,u,d,
    d,u,u,u,d,u,u,d]⟩
private theorem step49 : run raw48 448 = some raw49 := by decide +kernel
private def raw50 : C := ⟨bl,[t,d,d,t,t,t,t,d,d,d,d,t,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,
    t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,
    t,t,t,d,d,d,d,u,f,t,t,u],[t,u,d,u,u,u,d,u,d,u,u,u,u,u,d,u,d,u,d,u,u,u,u,u,u,u,d,d,u,u,u,d,u,u,u,
    u,u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,d,u,u,u,u,u,u,u,d,u,d,u,u,u,u,u,d,u,u,d,u,u,u,d,u,u,d,u,u,u,u,u,
    u,u,d,d,u,d,d,u,u,u,d,u,u,d]⟩
private theorem step50 : run raw49 448 = some raw50 := by decide +kernel
private def raw51 : C := ⟨al,[t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,
    t,t,t,t,t,d,d,d,d,u,f,t,t,u],[u,u,u,u,u,u,d,d,u,u,u,u,u,d,u,d,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,
    u,u,d,u,u,u,d,u,u,u,d,u,u,u,u,u,d,u,d,u,u,u,d,u,u,u,d,u,u,u,u,u,d,u,u,u,u,d,u,u,u,d,u,d,u,d,u,u,
    u,u,u,u,u,d,u,d,u,u,u,u,u,d,u,u,u,d,u,u,u,u,u,d,u,u,u,d,u,u,u,d,u,d,d,u,d,u,d,u,d,d,u,d,u,u,u,d,
    u,u,u,u,u,u,u,d,u,d,u,d,d,u]⟩
private theorem step51 : run raw50 448 = some raw51 := by decide +kernel
private def raw52 : C := ⟨bl,[t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,t,d,d,t,t,t,t,d,d,
    t,t,d,d,t,t,t,t,d,d,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,t,t,d,d,t,t,t,t,d,d,t,t,d,d,t,t,d,d,d,
    d,t,t,t,t,d,d,t,t,d,d,t,t,d,d,t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,
    d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,
    t,d,d,t,d,d,d],[t,u,d,u,d,d,u]⟩
private theorem step52 : run raw51 448 = some raw52 := by decide +kernel
private def raw53 : C := ⟨br,[t,t,t,d,d,d,d,t,d,d,d,d,d,d,t,u],[u,u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,d,u,u,u,u,u,
    d,u,d,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,u,d,u,u,u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,u,
    u,d,u,d,u,d,u,d,u,d,u,d,u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,d,u,d,u,u,u,d,u,d,u,u,d,u,d,u,d,u,u,u,u,u,
    d,u,u,u,u,u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,d,u,u,u,d,u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,
    d,u,d,u,u,u,u,d,u,u,u,u,u,u,u,d,d]⟩
private theorem step53 : run raw52 448 = some raw53 := by decide +kernel
private def raw54 : C := ⟨al,[t,d,d,d,d,d,d,d,d,d,d,t,t,d,d,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,t,d,d,t,t,t,t,
    t,t,d,d,d,d,d,d,t,t,d,d,t,t,d,d,t,t,d,d,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,
    d,t,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,d,d,d,d,d,d,t,u],[d,d,u,u,u,d,d,u,u,u,u,u,d,u,u,u,d,
    u,d,u,u,u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,
    u,u,u,d,u,u,d,u,d,u,u,u,u,d,u,u,u]⟩
private theorem step54 : run raw53 448 = some raw54 := by decide +kernel
private def raw55 : C := ⟨br,[t,d,d,t,t,t,t,t,t,t,t,d,d,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,
    t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,t,d,d,t,
    t,d,d,t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,d,d,d,d,u,f,t,t,u],[d,u,u,u,d,d,u,u,u,u,
    u,d,u,u,u,d,u,d,u,u,u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,
    u,u,u,d,u,u,u,u,u,d,u,u,d,u,d,u,u,u,u,d,u,u,u]⟩
private theorem step55 : run raw54 448 = some raw55 := by decide +kernel
private def raw56 : C := ⟨al,[f,d,d,t,t,d,d,t,t,d,d,t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,d,d,d,
    d,u,f,t,t,u],[u,d,u,u,u,u,u,d,u,u,u,u,u,d,u,d,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,u,
    u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,u,u,d,d,u,u,u,d,u,u,u,
    d,u,d,u,d,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,u,u,d,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,
    u,u,d,u,d,u,u,u,d,u,d,d,u,u,u,d,u,u,d,u,d,u,u,d]⟩
private theorem step56 : run raw55 448 = some raw56 := by decide +kernel
private def raw57 : C := ⟨al,[d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,t,t,d,d,t,t,t,t,d,d,t,t,t,t,t,
    t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,t,d,d,t,t,d,d,d,d,t,d,d,t,t,t,t,t,t,d,d,t,t,t,t,t,t,d,d,t,t,t,t,
    t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,d,
    d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,d,d,t,t,t,d,
    d,t,d,d,d],[d,d,u,u,u,u,u,d,u,d,u,d,d,u,u,u,d,d,u]⟩
private theorem step57 : run raw56 448 = some raw57 := by decide +kernel
private def raw58 : C := ⟨br,[t,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,u],[u,d,u,d,u,d,u,u,u,u,
    u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,d,u,u,u,
    d,u,d,u,d,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,u,u,u,u,d,u,d,u,u,u,u,u,d,u,d,d,u,u,u,d,u,d,u,d,
    u,d,u,u,u,u,u,d,u,d,u,u,u,d,u,u,u,u,u,u,u,d,u,d,u,u,u,d,u,d,u,d,u,d,u,d,u,u,u,d,u,u,u,u,u,u,u,u,
    u,u,u,d,u,u,u,d,d,u,u,u,u,u,d,u,d,u,d,d,u,u,u,d,d,u]⟩
private theorem step58 : run raw57 448 = some raw58 := by decide +kernel
private def raw59 : C := ⟨al,[d,t,t,d,d,d,d,d,d,t,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,d,d,t,t,d,
    d,d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,
    t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,u],[u,u,u,u,u,
    u,u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,u,u,u,u,d,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,d,u,u,u,u,u,u,u,
    u,u,d,u,d,d,u,u,u,d,u,u,d,u,u,u,u,u,u,u,d,d,u,u,u,d,d]⟩
private theorem step59 : run raw58 448 = some raw59 := by decide +kernel
private def raw60 : C := ⟨br,[t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,
    d,d,d,t,t,d,d,d,d,d,d,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,t,d,d,d,d,t,t,d,d,
    t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,u,f,t,t,u],[u,d,u,u,u,d,u,u,u,d,u,u,u,d,u,u,d,u,u,u,u,u,d,u,
    d,u,u,u,u,u,u,u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,u,u,u,u,d,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,d,u,
    u,u,u,u,u,u,u,u,d,u,d,d,u,u,u,d,u,u,d,u,u,u,u,u,u,u,d,d,u,u,u,d,d]⟩
private theorem step60 : run raw59 448 = some raw60 := by decide +kernel
private def raw61 : C := ⟨al,[f,t,t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,
    t,d,d,t,t,t,t,d,d,t,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,u,f,t,t,u],[u,d,u,d,u,
    u,u,d,u,u,u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,u,u,u,u,d,u,d,u,d,u,d,u,d,u,d,u,d,u,d,d,u,d,u,u,u,d,u,u,
    u,d,u,u,u,u,u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,d,u,u,u,d,u,d,u,d,u,u,u,d,u,u,u,u,u,u,u,d,u,u,u,u,u,d,
    u,u,u,u,u,u,d,u,u,u,u,u,d,u,d,u,d,d,u,d,u,u,u,u,d,u,u,u,d,d,u,u,u]⟩
private theorem step61 : run raw60 448 = some raw61 := by decide +kernel
private def raw62 : C := ⟨bl,[t,d,d,d,d,d,d,d,d,t,t,t,t,d,d,t,t,d,d,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,
    d,d,t,t,t,d,d,d,d,d,d,t,t,d,d,t,t,d,d,t,t,d,d,t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,
    t,d,d,d,d,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,
    t,t,t,t,d,d,t,t,t,d,d,t,d,d,d],[t,u,u,u,u,u,d,u,u,u,d,u,d,u,d,u,u,u,d,u,u,u,u,u,u,u,d,u,u,u,u,u,
    d,u,u,u,u,u,u,d,u,u,u,u,u,d,u,d,u,d,d,u,d,u,u,u,u,d,u,u,u,d,d,u,u,u]⟩
private theorem step62 : run raw61 448 = some raw62 := by decide +kernel
private def raw63 : C := ⟨al,[f,d,d,d,d,t,t,d,d,d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,d,
    d,t,d,d,d],[u,u,u,u,u,u,u,u,u,d,u,d,u,u,d,u,u,u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,u,u,
    d,u,d,u,d,u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,d,u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,d,
    u,d,u,d,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,d,u,u,u,u,u,d,u,d,u,d,u,u,u,u,u,d,u,d,u,u,u,d,
    u,d,u,u,u,u,d,u,d,u,u,d,u,u,u,u,u,u,u,u,u,d,u,u,d,u,d,d,u,u,u,d,u,u,d]⟩
private theorem step63 : run raw62 448 = some raw63 := by decide +kernel
private def raw64 : C := ⟨al,[t,t,t,t,t,t,t,t,d,d,t,d,d,d,d,t,t,t,d,d,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,d,d,t,
    t,t,t,d,d,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,
    t,t,t,t,t,d,d,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,
    d,d,t,t,d,d,t,t,d,d,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,t,d,d,t,t,t,
    t,t,t,t,t,t,t,d,d,d,d,t,d,d,d,d,d,d,t,u],[u,u,u,u,u,u,u,u,d,u,d,u,d,d,u]⟩
private theorem step64 : run raw63 448 = some raw64 := by decide +kernel
private def raw65 : C := ⟨br,[t,u],[u,u,z,t,t,t,t,u,u,u,u,u,d,d,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,u,u,d,u,u,
    u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,u,u,d,d,u,d,u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,d,u,u,u,
    u,u,d,u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,d,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,
    u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,d,u,d,u,u,u,u,u,d,u,u,u,d,u,u,u,u,u,d,u,u,u,d,
    u,u,u,d,u,d,u,u,u,d,u,u,d,u,u,u,d,d,u,d,u,u,u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,d,u,d,d,u]⟩
private theorem step65 : run raw64 448 = some raw65 := by decide +kernel
private def raw66 : C := ⟨al,[f,d,d,t,t,t,t,d,d,t,t,d,d,t,t,t,t,d,d,d,d,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,t,
    t,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,d,d,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,
    d,d,d,d,d,t,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,
    d,d,t,t,d,d,t,t,d,d,t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,d,d,d,d,u,f,t,t,u],[u,d,u,
    d,u,d,u,u,u,d,u,d,u,d,d,u,d,d,u,u,u,u,u,d,u,u,u,u,u,d,u,d,u,u,u,u,d,u,u,u,u,u,u,u,d,d]⟩
private theorem step66 : run raw65 448 = some raw66 := by decide +kernel
private def raw67 : C := ⟨br,[d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,d,d,t,
    t,t,d,d,t,d,d,d],[t,u,u,u,u,u,d,u,u,u,u,u,d,u,d,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,
    u,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,d,u,u,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,
    u,d,u,d,u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,u,u,u,u,d,u,u,u,u,u,d,u,u,u,d,u,d,u,d,u,d,u,u,u,d,u,d,u,d,
    u,d,u,d,u,u,u,d,u,d,u,d,d,u,d,d,u,u,u,u,u,d,u,u,u,u,u,d,u,d,u,u,u,u,d,u,u,u,u,u,u,u,d,d]⟩
private theorem step67 : run raw66 448 = some raw67 := by decide +kernel
private def raw68 : C := ⟨ar,[f,t,t,d,d,t,t,t,t,t,t,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,t,t,d,d,
    d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,
    d,d,d,d,d,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,
    d,d,t,d,d,t,t,t,d,d,t,d,d,d],[d,d,u,d,u,u,u,d,u,d,u,u,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,d,u,u,u,u,u,
    u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,u,u,d,u,u,u,d,u,u,d,u,d,u,u,u,u,d,u,u,u]⟩
private theorem step68 : run raw67 448 = some raw68 := by decide +kernel
private def raw69 : C := ⟨br,[t,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,d,d,d,d,t,t,d,d,t,t,t,t,t,
    t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,u],[d,u,u,u,
    d,u,d,u,d,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,u,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,u,
    u,d,u,u,u,d,u,u,u,u,u,d,u,d,u,u,u,d,u,d,u,u,u,d,u,d,u,u,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,d,u,u,u,u,
    u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,u,u,d,u,u,u,d,u,u,d,u,d,u,u,u,u,d,u,u,u]⟩
private theorem step69 : run raw68 448 = some raw69 := by decide +kernel
private def raw70 : C := ⟨al,[t,t,t,d,d,t,t,t,t,d,d,t,t,t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,t,d,d,d,d,d,
    d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,
    d,d,t,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,u],[d,d,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,
    d,u,d,u,d,u,d,u,u,u,d,u,u,u,d,u,d,u,u,u,d,u,d,u,u,u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,d,u,u,u,d,u,u,u,
    u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,d,u,u,u,d,u,d,u,d,u,d,u,d,d,u,u,u,d,u,u,d,u,d,u,u,d]⟩
private theorem step70 : run raw69 448 = some raw70 := by decide +kernel
private def raw71 : C := ⟨br,[d,t,t,d,d,d,d,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,t,d,d,t,t,t,
    t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,t,
    d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,u,f,t,t,u],[t,u,d,u,u,u,d,u,u,u,d,u,u,u,u,u,
    u,u,u,u,u,u,d,u,d,u,d,u,d,u,u,u,d,u,u,u,d,u,d,u,u,u,d,u,d,u,u,u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,d,u,
    u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,d,u,u,u,d,u,d,u,d,u,d,u,d,d,u,u,u,d,u,u,d,u,
    d,u,u,d]⟩
private theorem step71 : run raw70 448 = some raw71 := by decide +kernel
private def raw72 : C := ⟨al,[f,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,
    t,t,d,d,d,d,d,d,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,t,d,d,d,d,t,t,d,d,t,t,t,
    t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,u,f,t,t,u],[u,u,u,u,d,u,u,u,d,u,d,u,u,u,d,u,d,u,d,u,d,u,d,u,u,u,u,
    u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,d,u,d,u,d,u,u,u,d,u,d,u,u,u,d,u,d,u,u,u,d,u,u,u,d,u,d,u,u,u,d,u,d,
    u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,d,d,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,d,d,u,u,
    u,d,d,u]⟩
private theorem step72 : run raw71 448 = some raw72 := by decide +kernel
private def raw73 : C := ⟨br,[t,t,d,d,t,t,t,t,t,t,t,t,d,d,d,d,d,d,d,d,d,d,t,t,d,d,d,d,t,t,d,d,t,t,t,t,t,d,d,
    d,d,d,d,t,t,d,d,t,t,d,d,t,t,d,d,t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,
    t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,
    t,t,d,d,t,d,d,d],[u,u,u,u,u,d,u,d,u,d,u,d,u,u,u,d,u,d,u,u,u,d,u,d,u,u,u,d,u,u,u,d,u,d,u,u,u,d,u,
    d,u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,d,d,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,d,d,u,
    u,u,d,d,u]⟩
private theorem step73 : run raw72 448 = some raw73 := by decide +kernel
private def raw74 : C := ⟨al,[t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,d,d,t,t,t,t,
    t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,d,d,t,d,d,
    d],[u,u,d,u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,d,u,u,u,u,d,u,d,u,d,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,d,u,u,
    u,u,u,u,u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,d,u,u,u,d,u,d,u,u,u,d,u,d,u,d,u,d,u,u,u,d,u,d,u,u,
    u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,u,d,u,u,u,d,u,u,u,u,u,u,u,u,d,u,u,u,u,u,u,u,d,
    d,u,u,u,d,d]⟩
private theorem step74 : run raw73 448 = some raw74 := by decide +kernel
private def raw75 : C := ⟨br,[d,d,d,t,t,d,d,d,d,t,t,d,d,d,d,t,t,t,t,t,t,d,d,t,t,t,t,d,d,d,d,t,t,t,t,t,t,d,d,
    t,t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,t,d,
    d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,t,d,d,t,t,d,d,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,
    t,t,d,d,d,d,t,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,d,d,d,d,d,d,t,u],[t,u,d,u,d,u,u,u,d,u,d,u,
    u,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,u,d,u,u,u,d,u,u,u,u,u,u,u,u,d,u,u,u,u,u,u,u,
    d,d,u,u,u,d,d]⟩
private theorem step75 : run raw74 448 = some raw75 := by decide +kernel
private def raw76 : C := ⟨al,[t,d,d,t,t,d,d,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,
    t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,d,d,d,d,d,d,t,u],[d,d,u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,d,u,d,u,
    d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,u,d,u,u,u,u,u,d,u,d,u,u,u,d,u,u,u,u,u,u,u,d,u,d,
    u,u,u,u,u,d,u,u,u,d,u,u,u,d,u,d,u,u,u,u,u,d,u,u,u,d,u,d,u,u,u,d,u,d,u,u,u,u,u,u,u,d,u,d,u,u,u,d,
    u,u,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,d,u,d,u,d,u,d,u,u,u,u,u,u,d,u,d,u,u,u,u,d,u,
    u,u,d,d,u,u,u]⟩
private theorem step76 : run raw75 448 = some raw76 := by decide +kernel
private def raw77 : C := ⟨bl,[t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,d,t,t,d,d,t,t,t,t,d,d,d,d,t,t,d,d,t,t,d,d,t,t,
    t,t,d,d,d,d,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,
    t,d,d,d,d,d,d,t,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,
    t,t,d,d,t,t,d,d,t,t,d,d,t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,d,d,d,d,u,f,t,t,u],[t,
    u,d,u,u,u,d,u,u,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,d,u,d,u,d,u,d,u,u,u,u,u,u,d,u,d,
    u,u,u,u,d,u,u,u,d,d,u,u,u]⟩
private theorem step77 : run raw76 448 = some raw77 := by decide +kernel
private def raw78 : C := ⟨ar,[f,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,t,d,
    d,t,t,d,d,t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,d,d,d,d,u,f,t,t,u],[d,u,u,d,u,d,u,u,
    u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,d,u,u,u,d,d,u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,u,u,
    u,u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,d,u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,u,u,d,u,d,u,u,u,d,u,u,u,u,u,d,u,
    u,u,d,u,d,u,d,u,u,u,d,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,d,u,d,d,u,u,u,u,u,u,u,u,u,d,u,u,u,u,d,u,u,u,
    d,u,u,d,u,d,d,u,u,u,d,u,u,d]⟩
private theorem step78 : run raw77 448 = some raw78 := by decide +kernel
private def raw79 : C := ⟨br,[t,d,d,d,d,t,t,d,d,t,t,t,t,d,d,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,t,d,d,t,t,d,d,d,d,
    d,d,d,d,d,d,t,t,d,d,t,t,d,d,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,t,d,d,d,d,d,d,t,d,d,d,d,d,d,t,t,t,t,t,
    t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,
    d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,d,d,t,t,t,
    d,d,t,d,d,d],[d,u,u,u,d,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,d,u,d,d,u,u,u,u,u,u,u,u,u,d,u,u,u,u,d,u,u,
    u,d,u,u,d,u,d,d,u,u,u,d,u,u,d]⟩
private theorem step79 : run raw78 448 = some raw79 := by decide +kernel
private def raw80 : C := ⟨al,[t,t,t,t,t,d,d,d,d,d,d,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,t,d,
    d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,d,d,t,t,t,d,d,t,d,d,d],[d,u,u,u,u,u,u,u,u,d,u,d,u,d,u,u,u,d,
    u,d,u,d,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,d,d,u,u,u,u,u,d,u,d,u,d,u,d,u,u,u,u,u,d,u,
    u,u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,d,u,d,u,u,u,u,u,d,u,d,u,u,u,d,u,d,u,d,u,u,u,d,u,
    d,u,d,u,u,u,u,u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,d,u,u,d,u,d,u,
    d,u,u,u,u,u,u,u,d,u,d,u,d,d,u]⟩
private theorem step80 : run raw79 448 = some raw80 := by decide +kernel
private def raw81 : C := ⟨br,[d,d,d,d,d,d,d,d,d,d,t,t,t,t,d,d,d,d,d,d,t,t,d,d,d,d,d,d,t,t,d,d,d,d,t,t,t,t,d,
    d,d,d,d,d,d,d,t,t,t,t,t,t,t,t,d,d,d,d,d,d,d,d,d,d,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,t,t,t,t,d,d,d,
    d,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,
    d,d,t,t,t,t,d,d,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,t,d,d,t,t,t,t,d,
    d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,u],[u,u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,d,u,u,d,u,d,
    u,d,u,u,u,u,u,u,u,d,u,d,u,d,d,u]⟩
private theorem step81 : run raw80 448 = some raw81 := by decide +kernel
private def raw82 : C := ⟨al,[f,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,t,d,d,t,t,t,t,
    d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,u],[d,u,d,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,d,
    u,u,u,u,u,d,u,d,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,u,d,u,u,u,d,u,u,u,d,u,u,u,u,u,u,u,d,u,u,u,d,u,
    d,u,d,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,u,u,d,u,u,u,d,u,d,u,u,u,u,u,d,u,d,u,
    u,u,u,u,d,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,u,d,u,d,u,u,u,d,u,d,u,u,u,u,u,d,u,u,u,d,d,u,u,u,
    u,u,d,u,u,u,u,d,u,u,u,u,u,u,u,d,d]⟩
private theorem step82 : run raw81 448 = some raw82 := by decide +kernel
private def raw83 : C := ⟨bl,[t,d,d,t,t,t,t,t,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,t,t,t,t,d,d,d,d,t,t,t,t,d,d,d,
    d,t,t,d,d,t,t,d,d,t,t,t,t,t,t,d,d,t,t,t,t,t,t,d,d,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,t,t,t,t,
    t,d,d,t,t,d,d,t,t,d,d,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,t,d,d,t,t,
    t,t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,
    t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,u,f,t,t,u],[t,u,u,u,d,u,d,u,u,u,u,u,d,u,u,
    u,d,d,u,u,u,u,u,d,u,u,u,u,d,u,u,u,u,u,u,u,d,d]⟩
private theorem step83 : run raw82 448 = some raw83 := by decide +kernel
private def raw84 : C := ⟨al,[f,t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,
    t,t,t,d,d,t,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,u,f,t,t,u],[u,u,u,u,u,d,u,d,u,
    u,u,d,u,u,u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,u,u,d,d,u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,d,
    u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,d,u,u,u,u,u,d,u,d,u,u,u,u,u,d,u,d,u,d,u,d,u,d,u,u,u,d,u,u,
    u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,d,u,u,u,u,d,u,u,u,d,u,d,u,u,u,d,u,u,u,d,u,d,d,
    u,u,u,d,u,u,u,d,u,d,u,u,d,u,d,u,u,u,u,d,u,u,u]⟩
private theorem step84 : run raw83 448 = some raw84 := by decide +kernel
private def raw85 : C := ⟨bl,[t,t,t,d,d,d,d,d,d,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,t,t,t,d,d,t,t,
    t,t,d,d,d,d,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,t,d,
    d,t,t,d,d,t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,d,d,t,t,t,t,t,t,t,t,
    t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,d,d,t,d,d,d],[t,u,
    u,u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,d,u,u,u,u,d,u,u,u,d,u,d,u,u,u,d,u,u,u,d,u,d,
    d,u,u,u,d,u,u,u,d,u,d,u,u,d,u,d,u,u,u,u,d,u,u,u]⟩
private theorem step85 : run raw84 448 = some raw85 := by decide +kernel
private def raw86 : C := ⟨al,[f,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,
    d,d,t,t,d,d,d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,d,d,t,d,d,d],[u,u,d,u,u,u,
    d,u,d,u,d,u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,d,u,d,d,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,
    u,u,u,u,u,d,u,u,u,d,u,d,u,u,u,u,u,d,u,u,u,d,u,u,u,d,u,u,u,d,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,d,
    u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,u,u,d,u,u,d,u,d,u,d,u,u,u,d,u,d,u,d,d,u,u,u,u,
    u,d,u,d,u,d,u,d,u,u,u,d,d,u,u,u,d,u,u,d,u,d,u,u,d]⟩
private theorem step86 : run raw85 448 = some raw86 := by decide +kernel
private def raw87 : C := ⟨br,[d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,t,t,d,d,t,t,d,d,t,t,d,d,t,t,t,t,d,d,d,d,t,t,
    d,d,t,t,t,t,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,
    d,d,d,d,d,d,d,t,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,t,d,d,t,t,d,d,t,d,d,d,d,t,t,t,t,t,t,t,t,
    d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,d,d,d,d,d,d,t,u],[t,u,
    d,u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,u,u,d,u,u,d,u,d,u,d,u,u,u,d,u,d,u,d,d,u,u,u,
    u,u,d,u,d,u,d,u,d,u,u,u,d,d,u,u,u,d,u,u,d,u,d,u,u,d]⟩
private theorem step87 : run raw86 448 = some raw87 := by decide +kernel
private def raw88 : C := ⟨al,[d,d,d,d,d,d,d,t,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,t,d,d,t,t,d,d,t,d,d,d,
    d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,d,d,
    d,d,d,d,t,u],[u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,d,
    u,d,u,u,u,d,u,d,u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,d,u,d,u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,u,u,d,u,u,u,u,
    u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,d,u,u,u,d,u,d,u,d,u,d,d,u,u,u,u,u,d,d,u,u,u,u,u,u,u,d,u,u,
    u,d,u,u,u,u,u,u,u,d,d,u,u,u,d,u,d,u,d,d,u,u,u,d,d,u]⟩
private theorem step88 : run raw87 448 = some raw88 := by decide +kernel
private def raw89 : C := ⟨bl,[t,d,d,t,t,d,d,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,d,d,d,d,t,t,d,
    d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,
    d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,t,d,d,t,t,d,d,t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,
    t,t,t,d,d,d,d,u,f,t,t,u],[t,u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,d,u,d,u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,u,
    u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,d,u,d,u,u,u,d,u,d,u,d,u,d,d,u,u,u,u,u,d,d,u,u,u,u,
    u,u,u,d,u,u,u,d,u,u,u,u,u,u,u,d,d,u,u,u,d,u,d,u,d,d,u,u,u,d,d,u]⟩
private theorem step89 : run raw88 448 = some raw89 := by decide +kernel
private def raw90 : C := ⟨al,[d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,
    t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,d,d,t,t,t,t,t,t,
    d,d,d,d,d,d,t,t,d,d,t,t,d,d,t,t,d,d,t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,d,d,d,d,u,
    f,t,t,u],[u,u,u,d,u,d,u,u,u,u,u,d,u,d,u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,
    d,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,u,u,d,u,u,u,d,d,u,u,u,u,u,u,u,u,u,d,u,u,d,u,u,u,d,u,u,u,
    u,u,d,u,d,u,d,u,d,u,u,u,u,d,u,u,u,d,d,u,u,u,u,u,u,u,d,d,u,u,u,d,d]⟩
private theorem step90 : run raw89 448 = some raw90 := by decide +kernel
private def raw91 : C := ⟨bl,[t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,
    t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,t,d,d,t,t,t,t,t,t,d,
    d,d,d,d,d,t,t,d,d,t,d,d,t,t,t,d,d,t,d,d,d],[t,u,d,u,d,u,u,u,d,d,u,d,u,u,u,d,u,d,u,u,u,u,u,u,u,u,
    u,d,u,u,u,u,u,u,u,d,u,d,u,u,u,u,u,d,u,d,u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,
    u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,u,u,d,u,u,u,d,d,u,u,u,u,u,u,u,u,u,d,u,u,d,u,u,u,d,u,u,
    u,u,u,d,u,d,u,d,u,d,u,u,u,u,d,u,u,u,d,d,u,u,u,u,u,u,u,d,d,u,u,u,d,d]⟩
private theorem step91 : run raw90 448 = some raw91 := by decide +kernel
private def raw92 : C := ⟨ar,[f,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,t,t,t,d,d,t,t,t,t,
    t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,t,d,d,d,
    d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,
    d,d,t,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,d,d,t,t,t,d,d,t,d,d,d],[d,u,u,u,u,u,u,d,u,d,u,u,u,
    d,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,d,d,u,u,u,d,u,u,u,u,u,u,u,d,u,d,d,u,d,u,d,u,d,u,
    u,u,d,u,u,u,u,u,u,u,d,u,u,d,u,d,d,u,u,u,d,u,u,u,u,d,u,u,u,d,d,u,u,u]⟩
private theorem step92 : run raw91 448 = some raw92 := by decide +kernel
private def raw93 : C := ⟨br,[t,d,d,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,t,d,d,t,
    t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,u],[u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,d,u,u,u,
    d,u,d,u,d,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,d,d,u,u,u,u,u,d,u,d,u,u,u,d,u,u,u,u,u,u,
    u,d,u,d,u,u,u,u,u,d,u,u,u,d,u,u,u,d,u,u,u,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,u,
    u,d,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,d,d,u,u,u,d,u,u,u,u,u,u,u,d,u,d,d,u,d,u,d,u,d,
    u,u,u,d,u,u,u,u,u,u,u,d,u,u,d,u,d,d,u,u,u,d,u,u,u,u,d,u,u,u,d,d,u,u,u]⟩
private theorem step93 : run raw92 448 = some raw93 := by decide +kernel
private def raw94 : C := ⟨al,[t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,t,t,d,d,t,t,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,
    t,t,d,d,t,t,t,t,t,t,d,d,t,t,d,d,t,t,d,d,t,t,t,t,d,d,d,d,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,
    d,d,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,
    t,d,d,t,t,t,t,d,d,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,t,d,d,t,t,t,t,
    d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,u],[u,u,u,u,u,u,u,u,d,u,d,u,d,u,u,u,u,d,u,u,u,u,u,u,u,u,u,u,u,
    d,u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,d,u,d,u,u,d,u,d,d,u,u,u,d,u,u,d]⟩
private theorem step94 : run raw93 448 = some raw94 := by decide +kernel
private def raw95 : C := ⟨br,[u],[z,t,t,t,t,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,d,u,d,u,u,u,d,u,u,u,u,u,d,
    u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,d,u,d,u,u,u,d,d,u,d,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,d,u,u,u,u,u,
    d,u,d,u,u,u,u,u,d,u,d,u,u,u,d,u,u,u,u,u,u,u,u,u,d,u,d,u,u,d,u,u,u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,u,
    u,u,u,d,u,u,u,d,u,u,u,d,u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,d,u,d,u,u,u,u,u,u,u,u,u,u,u,u,u,u,u,d,u,u,
    u,d,u,d,u,d,u,d,u,d,u,u,u,u,u,u,u,u,u,d,u,d,d,u,u,u,u,u,u,u,d,u,d,u,d,u,u,u,u,d,u,u,u,u,u,u,u,u,
    u,u,u,d,u,d,u,d,u,u,u,u,u,d,u,u,u,u,u,u,u,d,u,d,u,d,u,u,d,u,d,d,u,u,u,d,u,u,d]⟩
private theorem step95 : run raw94 448 = some raw95 := by decide +kernel
private def raw96 : C := ⟨br,[d,d,t,d,d,t,t,d,d,d,d,d,d,d,d,d,d,d,d,t,t,t,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,t,t,
    t,t,t,t,t,t,t,t,d,d,t,t,t,d,d,d,d,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,d,d,d,d,d,d,d,d,d,d,
    t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,t,t,d,d,t,t,d,d,t,t,
    t,t,d,d,d,d,d,d,t,t,d,d,t,t,d,d,t,t,d,d,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,
    d,t,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,
    d,d,t,t,t,t,d,d,t,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,u,f,t,t,u],[]⟩
private theorem step96 : run raw95 442 = some raw96 := by decide +kernel
private theorem raw_entry : Pos blank raw96 :=
  (Pos.trans (Pos.trans (Pos.trans (Pos.trans (Pos.trans (Pos.trans (from_run (k := 447) step1)
      (Pos.trans (from_run (k := 447) step2) (from_run (k := 447) step3))) (Pos.trans (from_run
      (k := 447) step4) (Pos.trans (from_run (k := 447) step5) (from_run (k := 447) step6))))
      (Pos.trans (Pos.trans (from_run (k := 447) step7) (Pos.trans (from_run (k := 447) step8)
      (from_run (k := 447) step9))) (Pos.trans (from_run (k := 447) step10) (Pos.trans (from_run
      (k := 447) step11) (from_run (k := 447) step12))))) (Pos.trans (Pos.trans (Pos.trans (from_run
      (k := 447) step13) (Pos.trans (from_run (k := 447) step14) (from_run (k := 447) step15)))
      (Pos.trans (from_run (k := 447) step16) (Pos.trans (from_run (k := 447) step17) (from_run
      (k := 447) step18)))) (Pos.trans (Pos.trans (from_run (k := 447) step19) (Pos.trans (from_run
      (k := 447) step20) (from_run (k := 447) step21))) (Pos.trans (from_run (k := 447) step22)
      (Pos.trans (from_run (k := 447) step23) (from_run (k := 447) step24)))))) (Pos.trans
      (Pos.trans (Pos.trans (Pos.trans (from_run (k := 447) step25) (Pos.trans (from_run (k := 447)
      step26) (from_run (k := 447) step27))) (Pos.trans (from_run (k := 447) step28) (Pos.trans
      (from_run (k := 447) step29) (from_run (k := 447) step30)))) (Pos.trans (Pos.trans (from_run
      (k := 447) step31) (Pos.trans (from_run (k := 447) step32) (from_run (k := 447) step33)))
      (Pos.trans (from_run (k := 447) step34) (Pos.trans (from_run (k := 447) step35) (from_run
      (k := 447) step36))))) (Pos.trans (Pos.trans (Pos.trans (from_run (k := 447) step37)
      (Pos.trans (from_run (k := 447) step38) (from_run (k := 447) step39))) (Pos.trans (from_run
      (k := 447) step40) (Pos.trans (from_run (k := 447) step41) (from_run (k := 447) step42))))
      (Pos.trans (Pos.trans (from_run (k := 447) step43) (Pos.trans (from_run (k := 447) step44)
      (from_run (k := 447) step45))) (Pos.trans (from_run (k := 447) step46) (Pos.trans (from_run
      (k := 447) step47) (from_run (k := 447) step48))))))) (Pos.trans (Pos.trans (Pos.trans
      (Pos.trans (Pos.trans (from_run (k := 447) step49) (Pos.trans (from_run (k := 447) step50)
      (from_run (k := 447) step51))) (Pos.trans (from_run (k := 447) step52) (Pos.trans (from_run
      (k := 447) step53) (from_run (k := 447) step54)))) (Pos.trans (Pos.trans (from_run (k := 447)
      step55) (Pos.trans (from_run (k := 447) step56) (from_run (k := 447) step57))) (Pos.trans
      (from_run (k := 447) step58) (Pos.trans (from_run (k := 447) step59) (from_run (k := 447)
      step60))))) (Pos.trans (Pos.trans (Pos.trans (from_run (k := 447) step61) (Pos.trans (from_run
      (k := 447) step62) (from_run (k := 447) step63))) (Pos.trans (from_run (k := 447) step64)
      (Pos.trans (from_run (k := 447) step65) (from_run (k := 447) step66)))) (Pos.trans (Pos.trans
      (from_run (k := 447) step67) (Pos.trans (from_run (k := 447) step68) (from_run (k := 447)
      step69))) (Pos.trans (from_run (k := 447) step70) (Pos.trans (from_run (k := 447) step71)
      (from_run (k := 447) step72)))))) (Pos.trans (Pos.trans (Pos.trans (Pos.trans (from_run (k :=
      447) step73) (Pos.trans (from_run (k := 447) step74) (from_run (k := 447) step75))) (Pos.trans
      (from_run (k := 447) step76) (Pos.trans (from_run (k := 447) step77) (from_run (k := 447)
      step78)))) (Pos.trans (Pos.trans (from_run (k := 447) step79) (Pos.trans (from_run (k := 447)
      step80) (from_run (k := 447) step81))) (Pos.trans (from_run (k := 447) step82) (Pos.trans
      (from_run (k := 447) step83) (from_run (k := 447) step84))))) (Pos.trans (Pos.trans (Pos.trans
      (from_run (k := 447) step85) (Pos.trans (from_run (k := 447) step86) (from_run (k := 447)
      step87))) (Pos.trans (from_run (k := 447) step88) (Pos.trans (from_run (k := 447) step89)
      (from_run (k := 447) step90)))) (Pos.trans (Pos.trans (from_run (k := 447) step91) (Pos.trans
      (from_run (k := 447) step92) (from_run (k := 447) step93))) (Pos.trans (from_run (k := 447)
      step94) (Pos.trans (from_run (k := 447) step95) (from_run (k := 441) step96))))))))
private theorem entry_eq : raw96 = atEnd 0 (initU ++ initW) := by decide +kernel
theorem entry : Pos blank (atEnd 0 (initU ++ initW)) := entry_eq ▸ raw_entry
theorem readyMed : Medium (start 0) 41 2 54 initU := by
  have m0 : Medium (start 0) 0 0 (start 0) [] := .nil
  have m1 := m0.short (by decide +kernel)
  have m2 := fill m1 27
  have m3 := m2.short (by decide +kernel)
  have m4 := fill m3 10
  exact m4
end BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix
