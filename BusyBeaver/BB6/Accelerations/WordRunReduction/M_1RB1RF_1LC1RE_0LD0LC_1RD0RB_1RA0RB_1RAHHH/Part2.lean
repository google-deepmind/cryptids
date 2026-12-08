/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Defs.WordRun
public import BusyBeaver.WordRunStack
public import BusyBeaver.BB6.Accelerations.WordRunReduction.Common
public import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH.Part0
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Shared Proof Module `Part2` for `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---`
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver
open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

namespace BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH


-- ============================================================================
-- Part 2: Orbit Witnesses, Infinite-Depth Family, and Unbounded Run-Drain Family
-- ============================================================================

def s0 : Sys := mkSys .BR [(.O01, 2), (.O1, 0)] [(.W001, 0)]

theorem valid_s0 : ValidState s0 := by
  have hmL : MergedRunFrames specL [(.O01, 2), (.O1, 0)] :=
    ⟨fun h => by simp [specL] at h, fun _ => by decide, fun h => by simp [specL] at h⟩
  have hmR : MergedRunFrames specR [(.W001, 0)] := fun h => by simp [specR] at h
  have haR : AnchoredFrames specR [(.W001, 0)] :=
    anchoredFrames_cons_nonzero (spec := specR) (t := TokR.W001) ⟨(1 : Fin 2), by decide, by
      decide⟩ 0 (xs := []) trivial
  refine ⟨hmL, hmR, haR, hmL, mrgR_toOldR _, ancR_toOldR haR, ?_⟩
  change validStateBool .BR [(.O01, 2), (.O1, 0)] [(.W001, 0)] = true
  have h1 : validStateBool .BR [(.O01, 2), (.O1, 0)] [(.W001, 0)] =
      okBrNormal 7 7 [(.W001, 0)] 2 := rfl
  rw [h1]
  unfold okBrNormal
  change okEr 0 5 7 [(.W01, 0)] 2 = true
  unfold okEr
  change okFr 2 5 7 [] 2 = true
  unfold okFr
  decide

theorem init_reaches_s0_tm : ((init ([] : List (Fin 2))) [tm]⊢^{59} evalCfg s0) :=
  chkLR 59 0 1 [] [] [0, 1, 0, 1, 0, 1, 1] [0, 0, 1] rfl
    (by
      simp only [s0, evalCfg, mkSys, encHalf, encRegs, encRegsAux, specL, specR,
        ← append_assoc_blank]
      rfl)
    (by decide)

def s1 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 0)] [(.W01, 0)]
def s2 : Sys := mkSys .FR [(.O1, 2), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 0)] []
def s4 : Sys := mkSys .CL [(.O01, 0), (.O1, 1), (.O01, 0), (.O1, 0)] [(.Z00, 0), (.Z00, 0),
    (.W01, 0)]
def s8 : Sys := mkSys .CL [(.O01, 2), (.O1, 0)] [(.Z00, 0), (.D011, 0), (.W01, 0)]
def s9 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 2)] [(.D0011, 0), (.W01, 0)]
def s16 : Sys := mkSys .BR [(.O1, 5), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 2)] []
def s20 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 0), (.O1, 4)] [(.W001, 1)]
def s32 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 3), (.O01, 3), (.O1, 0)] [(.W001, 0),
    (.W01, 0), (.W001, 0)]
def s48 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 1),
    (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0), (.W01, 0)]
def s64 : Sys := mkSys .CL [(.O01, 0), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s80 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1),
    (.O1, 2)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W01, 0)]
def s96 : Sys := mkSys .CL [(.O01, 0), (.O1, 1), (.O01, 2), (.O1, 4)] [(.Z00, 0), (.W01, 0),
    (.W001, 2), (.W01, 0)]
def s112 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 8)] [(.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s127 : Sys := mkSys .FR [(.O1, 2), (.O01, 3), (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 2),
    (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s128 : Sys := mkSys .BR [(.O1, 4), (.O01, 3), (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 2),
    (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0)]
def s144 : Sys := mkSys .ER [(.O1, 0), (.O01, 2), (.O1, 1), (.O01, 0), (.O1, 5), (.O01, 2),
    (.O1, 0)] [(.W001, 1), (.W01, 0), (.W01, 0)]
def s160 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 11), (.O01, 2), (.O1, 0)] [(.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.W01, 0)]
def s176 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 2), (.O1, 1),
    (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.D011, 0)]
def s192 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 3), (.O1, 1), (.O01, 1),
    (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.W001, 0)]
def s208 : Sys := mkSys .CL [(.O01, 2), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 1),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0),
      (.W001, 1)]
def s224 : Sys := mkSys .CL [(.O01, 3), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.W001, 0)]
def s240 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 1), (.O1, 3), (.O01, 1), (.O1, 1),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)]
def s256 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 5), (.O01, 1),
    (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1)]
def s272 : Sys := mkSys .ER [(.O1, 15), (.O01, 1), (.O1, 11), (.O01, 1), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] []
def s288 : Sys := mkSys .ER [(.O1, 3), (.O01, 1), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 2),
    (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)]
def s304 : Sys := mkSys .CL [(.O01, 1), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1),
    (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0), (.Z00, 0),
        (.Z00, 0), (.W01, 0)]
def s320 : Sys := mkSys .ER [(.O1, 0), (.O01, 2), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1)]
def s336 : Sys := mkSys .CL [(.O01, 4), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W001, 2)]
def s352 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 9), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.W001, 5)]
def s353 : Sys := mkSys .ER [(.O1, 18), (.O01, 1), (.O1, 9), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] []
def s368 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1),
    (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s384 : Sys := mkSys .ER [(.O1, 6), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)]
def s400 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 2), (.O1, 5), (.O01, 0), (.O1, 1),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s416 : Sys := mkSys .ER [(.O1, 0), (.O01, 4), (.O1, 7), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s432 : Sys := mkSys .CL [(.O01, 2), (.O1, 11), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.W001, 3), (.Z00, 0),
      (.Z00, 0), (.W01, 0)]
def s448 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 3),
    (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.W001, 1)]
def s464 : Sys := mkSys .ER [(.O1, 6), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 2),
    (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0)]
def s480 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 1), (.O1, 3),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 2)]
def s496 : Sys := mkSys .ER [(.O1, 0), (.O01, 4), (.O1, 3), (.O01, 1), (.O1, 3), (.O01, 0),
    (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.W001, 2)]
def s512 : Sys := mkSys .CL [(.O01, 2), (.O1, 7), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 1),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.W001, 5)]
def s528 : Sys := mkSys .CL [(.O01, 3), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 0), (.O1, 3),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.W001, 0)]
def s544 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 1), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s560 : Sys := mkSys .ER [(.O1, 3), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 3), (.O01, 0),
    (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
        (.Z00, 0), (.Z00, 0), (.W001, 0)]
def s576 : Sys := mkSys .CL [(.O01, 1), (.O1, 5), (.O01, 0), (.O1, 3), (.O01, 0), (.O1, 3),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W001, 1), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)]
def s592 : Sys := mkSys .ER [(.O1, 0), (.O01, 2), (.O1, 9), (.O01, 0), (.O1, 3), (.O01, 0),
    (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0),
      (.W001, 2), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)]
def s608 : Sys := mkSys .CL [(.O01, 3), (.O1, 1), (.O01, 2), (.O1, 5), (.O01, 0), (.O1, 1),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0),
      (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s624 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 1),
    (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 1), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0),
        (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s640 : Sys := mkSys .ER [(.O1, 3), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 0),
    (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0),
        (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s656 : Sys := mkSys .CL [(.O01, 1), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 5),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W001, 2), (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s672 : Sys := mkSys .ER [(.O1, 0), (.O01, 2), (.O1, 7), (.O01, 0), (.O1, 5), (.O01, 0),
    (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0),
      (.W001, 3), (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s688 : Sys := mkSys .CL [(.O01, 3), (.O1, 1), (.O01, 1), (.O1, 7), (.O01, 0), (.O1, 1),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0),
      (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0)]
def s704 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 7), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 1), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.W001, 1)]
def s720 : Sys := mkSys .ER [(.O1, 3), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 9), (.O01, 0),
    (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0)]
def s736 : Sys := mkSys .CL [(.O01, 1), (.O1, 5), (.O01, 0), (.O1, 9), (.O01, 0), (.O1, 1),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.W001, 1), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0)]
def s752 : Sys := mkSys .ER [(.O1, 0), (.O01, 2), (.O1, 15), (.O01, 0), (.O1, 1), (.O01, 1),
    (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 2), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.W001, 0)]
def s768 : Sys := mkSys .CL [(.O01, 3), (.O1, 1), (.O01, 5), (.O1, 3), (.O01, 1), (.O1, 1),
    (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W001, 2)]
def s784 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 4),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.W001, 1), (.Z00, 0), (.Z00, 0),
      (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 1)]
def s800 : Sys := mkSys .ER [(.O1, 3), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 3),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.W001, 2)]
def s816 : Sys := mkSys .CL [(.O01, 1), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 3), (.O1, 3),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.W001, 4)]
def s832 : Sys := mkSys .ER [(.O1, 0), (.O01, 2), (.O1, 7), (.O01, 3), (.O1, 3), (.O01, 1),
    (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 5)]
def s836 : Sys := mkSys .BR [(.O1, 26), (.O01, 1), (.O1, 9), (.O01, 3), (.O1, 3), (.O01, 1),
    (.O1, 1), (.O01, 1), (.O1, 0)] []
def s837 : Sys := mkSys .CL [(.O01, 1), (.O1, 9), (.O01, 3), (.O1, 3), (.O01, 1), (.O1, 1),
    (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s848 : Sys := mkSys .ER [(.O1, 0), (.O01, 3), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 2),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.Z00, 0), (.W01, 0)]
def s864 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1),
    (.O01, 2), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.Z00, 0), (.Z00, 0), (.W001, 0)]
def s880 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 3), (.O01, 2),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.Z00, 0), (.W01, 0)]
def s896 : Sys := mkSys .ER [(.O1, 9), (.O01, 1), (.O1, 5), (.O01, 0), (.O1, 3), (.O01, 2),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s912 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 7), (.O01, 2), (.O1, 3),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W001, 3), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s928 : Sys := mkSys .ER [(.O1, 0), (.O01, 3), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 1),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.W001, 0)]
def s944 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1),
    (.O01, 1), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
        (.Z00, 0), (.Z00, 0), (.W001, 0)]
def s960 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 1), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0),
        (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)]
def s976 : Sys := mkSys .ER [(.O1, 9), (.O01, 1), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 1), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.W001, 0)]
def s992 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 5), (.O01, 0), (.O1, 1),
    (.O01, 1), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0),
      (.W001, 4), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)]
def s1008 : Sys := mkSys .ER [(.O1, 0), (.O01, 3), (.O1, 1), (.O01, 1), (.O1, 3), (.O01, 1),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
        (.Z00, 0), (.W01, 0)]
def s1024 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 3),
    (.O01, 1), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0),
        (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s1040 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 5), (.O01, 1),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
        (.Z00, 0), (.W01, 0)]
def s1056 : Sys := mkSys .ER [(.O1, 9), (.O01, 1), (.O1, 5), (.O01, 0), (.O1, 5), (.O01, 1),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s1072 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 9), (.O01, 1), (.O1, 3),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W001, 3), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s1088 : Sys := mkSys .ER [(.O1, 0), (.O01, 3), (.O1, 1), (.O01, 3), (.O1, 1), (.O01, 0),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1), (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s1104 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 2), (.O1, 1),
    (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0),
        (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s1120 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 1),
    (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0),
        (.W001, 1), (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s1136 : Sys := mkSys .ER [(.O1, 9), (.O01, 1), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 1),
    (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 1), (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s1152 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 5), (.O01, 1), (.O1, 1),
    (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0),
      (.W001, 5), (.Z00, 0), (.Z00, 0), (.W01, 0)]
def s1168 : Sys := mkSys .ER [(.O1, 0), (.O01, 3), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1)]
def s1184 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1),
    (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.W01, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
        (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0)]
def s1200 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 3), (.O01, 0),
    (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0),
        (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1)]
def s1216 : Sys := mkSys .ER [(.O1, 9), (.O01, 1), (.O1, 5), (.O01, 0), (.O1, 3), (.O01, 0),
    (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1)]
def s1232 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 7), (.O01, 0), (.O1, 1),
    (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0),
      (.W001, 3), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1)]
def s1248 : Sys := mkSys .ER [(.O1, 0), (.O01, 3), (.O1, 1), (.O01, 2), (.O1, 3), (.O01, 0),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0),
        (.W001, 0)]
def s1264 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 3),
    (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
        (.Z00, 0), (.W01, 0), (.W001, 0)]
def s1280 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 0),
    (.O1, 3), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0),
        (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0)]
def s1296 : Sys := mkSys .ER [(.O1, 9), (.O01, 1), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 3), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0),
        (.W001, 0)]
def s1312 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 5), (.O01, 0), (.O1, 3),
    (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0),
      (.W001, 4), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0)]
def s1328 : Sys := mkSys .ER [(.O1, 0), (.O01, 3), (.O1, 1), (.O01, 1), (.O1, 5), (.O01, 0),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 1)]
def s1344 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 5),
    (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 2)]
def s1360 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 7), (.O01, 0),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 1)]
def s1376 : Sys := mkSys .ER [(.O1, 9), (.O01, 1), (.O1, 5), (.O01, 0), (.O1, 7), (.O01, 0),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.W001, 1)]
def s1392 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 11), (.O01, 0), (.O1, 3),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W001, 3), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.W001, 1)]
def s1408 : Sys := mkSys .ER [(.O1, 0), (.O01, 3), (.O1, 1), (.O01, 4), (.O1, 5), (.O01, 1),
    (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W001, 3)]
def s1424 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 3), (.O1, 5),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.W001, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 2)]
def s1440 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 2),
    (.O1, 5), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 3)]
def s1456 : Sys := mkSys .ER [(.O1, 9), (.O01, 1), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 2),
    (.O1, 5), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0),
      (.W001, 3)]
def s1472 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 5), (.O01, 2), (.O1, 5),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W001, 7)]
def s1477 : Sys := mkSys .BR [(.O1, 29), (.O01, 1), (.O1, 9), (.O01, 2), (.O1, 5), (.O01, 1),
    (.O1, 1), (.O01, 1), (.O1, 0)] []
def s1478 : Sys := mkSys .CL [(.O01, 1), (.O1, 9), (.O01, 2), (.O1, 5), (.O01, 1), (.O1, 1),
    (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.W001, 0)]

private theorem reach_step {k d : ℕ} {a b c : Sys}
    (h1 : iterWordMacro stepMacro k a = some b)
    (h2 : iterWordMacro stepMacro d b = some c) :
    iterWordMacro stepMacro (k + d) a = some c := by
  rw [iterWordMacro_add, h1]; exact h2

theorem reach_s1 : iterWordMacro stepMacro 1 s0 = some s1 := rfl
theorem reach_s2 : iterWordMacro stepMacro 2 s0 = some s2 :=
  reach_step reach_s1 (rfl : iterWordMacro stepMacro 1 s1 = some s2)
theorem reach_s4 : iterWordMacro stepMacro 4 s0 = some s4 :=
  reach_step reach_s2 (rfl : iterWordMacro stepMacro 2 s2 = some s4)
theorem reach_s8 : iterWordMacro stepMacro 8 s0 = some s8 :=
  reach_step reach_s4 (rfl : iterWordMacro stepMacro 4 s4 = some s8)
theorem reach_s9 : iterWordMacro stepMacro 9 s0 = some s9 :=
  reach_step reach_s8 (rfl : iterWordMacro stepMacro 1 s8 = some s9)
theorem reach_s16 : iterWordMacro stepMacro 16 s0 = some s16 :=
  reach_step reach_s9 (rfl : iterWordMacro stepMacro 7 s9 = some s16)
theorem reach_s20 : iterWordMacro stepMacro 20 s0 = some s20 :=
  reach_step reach_s16 (rfl : iterWordMacro stepMacro 4 s16 = some s20)
theorem reach_s32 : iterWordMacro stepMacro 32 s0 = some s32 :=
  reach_step reach_s20 (rfl : iterWordMacro stepMacro 12 s20 = some s32)
theorem reach_s48 : iterWordMacro stepMacro 48 s0 = some s48 :=
  reach_step reach_s32 (rfl : iterWordMacro stepMacro 16 s32 = some s48)
theorem reach_s64 : iterWordMacro stepMacro 64 s0 = some s64 :=
  reach_step reach_s48 (rfl : iterWordMacro stepMacro 16 s48 = some s64)
theorem reach_s80 : iterWordMacro stepMacro 80 s0 = some s80 :=
  reach_step reach_s64 (rfl : iterWordMacro stepMacro 16 s64 = some s80)
theorem reach_s96 : iterWordMacro stepMacro 96 s0 = some s96 :=
  reach_step reach_s80 (rfl : iterWordMacro stepMacro 16 s80 = some s96)
theorem reach_s112 : iterWordMacro stepMacro 112 s0 = some s112 :=
  reach_step reach_s96 (rfl : iterWordMacro stepMacro 16 s96 = some s112)
theorem reach_s127 : iterWordMacro stepMacro 127 s0 = some s127 :=
  reach_step reach_s112 (rfl : iterWordMacro stepMacro 15 s112 = some s127)
theorem reach_s128 : iterWordMacro stepMacro 128 s0 = some s128 :=
  reach_step reach_s127 (rfl : iterWordMacro stepMacro 1 s127 = some s128)
theorem reach_s144 : iterWordMacro stepMacro 144 s0 = some s144 :=
  reach_step reach_s128 (rfl : iterWordMacro stepMacro 16 s128 = some s144)
theorem reach_s160 : iterWordMacro stepMacro 160 s0 = some s160 :=
  reach_step reach_s144 (rfl : iterWordMacro stepMacro 16 s144 = some s160)
theorem reach_s176 : iterWordMacro stepMacro 176 s0 = some s176 :=
  reach_step reach_s160 (rfl : iterWordMacro stepMacro 16 s160 = some s176)
set_option maxRecDepth 200000 in
section
theorem reach_s192 : iterWordMacro stepMacro 192 s0 = some s192 :=
  reach_step reach_s176 (rfl : iterWordMacro stepMacro 16 s176 = some s192)
theorem reach_s208 : iterWordMacro stepMacro 208 s0 = some s208 :=
  reach_step reach_s192 (rfl : iterWordMacro stepMacro 16 s192 = some s208)
theorem reach_s224 : iterWordMacro stepMacro 224 s0 = some s224 :=
  reach_step reach_s208 (rfl : iterWordMacro stepMacro 16 s208 = some s224)
theorem reach_s240 : iterWordMacro stepMacro 240 s0 = some s240 :=
  reach_step reach_s224 (rfl : iterWordMacro stepMacro 16 s224 = some s240)
theorem reach_s256 : iterWordMacro stepMacro 256 s0 = some s256 :=
  reach_step reach_s240 (rfl : iterWordMacro stepMacro 16 s240 = some s256)
theorem reach_s272 : iterWordMacro stepMacro 272 s0 = some s272 :=
  reach_step reach_s256 (rfl : iterWordMacro stepMacro 16 s256 = some s272)
theorem reach_s288 : iterWordMacro stepMacro 288 s0 = some s288 :=
  reach_step reach_s272 (rfl : iterWordMacro stepMacro 16 s272 = some s288)
theorem reach_s304 : iterWordMacro stepMacro 304 s0 = some s304 :=
  reach_step reach_s288 (rfl : iterWordMacro stepMacro 16 s288 = some s304)
theorem reach_s320 : iterWordMacro stepMacro 320 s0 = some s320 :=
  reach_step reach_s304 (rfl : iterWordMacro stepMacro 16 s304 = some s320)
theorem reach_s336 : iterWordMacro stepMacro 336 s0 = some s336 :=
  reach_step reach_s320 (rfl : iterWordMacro stepMacro 16 s320 = some s336)
theorem reach_s352 : iterWordMacro stepMacro 352 s0 = some s352 :=
  reach_step reach_s336 (rfl : iterWordMacro stepMacro 16 s336 = some s352)
theorem reach_s353 : iterWordMacro stepMacro 353 s0 = some s353 :=
  reach_step reach_s352 (rfl : iterWordMacro stepMacro 1 s352 = some s353)
theorem reach_s368 : iterWordMacro stepMacro 368 s0 = some s368 :=
  reach_step reach_s353 (rfl : iterWordMacro stepMacro 15 s353 = some s368)
theorem reach_s384 : iterWordMacro stepMacro 384 s0 = some s384 :=
  reach_step reach_s368 (rfl : iterWordMacro stepMacro 16 s368 = some s384)
theorem reach_s400 : iterWordMacro stepMacro 400 s0 = some s400 :=
  reach_step reach_s384 (rfl : iterWordMacro stepMacro 16 s384 = some s400)
theorem reach_s416 : iterWordMacro stepMacro 416 s0 = some s416 :=
  reach_step reach_s400 (rfl : iterWordMacro stepMacro 16 s400 = some s416)
theorem reach_s432 : iterWordMacro stepMacro 432 s0 = some s432 :=
  reach_step reach_s416 (rfl : iterWordMacro stepMacro 16 s416 = some s432)
theorem reach_s448 : iterWordMacro stepMacro 448 s0 = some s448 :=
  reach_step reach_s432 (rfl : iterWordMacro stepMacro 16 s432 = some s448)
theorem reach_s464 : iterWordMacro stepMacro 464 s0 = some s464 :=
  reach_step reach_s448 (rfl : iterWordMacro stepMacro 16 s448 = some s464)
theorem reach_s480 : iterWordMacro stepMacro 480 s0 = some s480 :=
  reach_step reach_s464 (rfl : iterWordMacro stepMacro 16 s464 = some s480)
theorem reach_s496 : iterWordMacro stepMacro 496 s0 = some s496 :=
  reach_step reach_s480 (rfl : iterWordMacro stepMacro 16 s480 = some s496)
theorem reach_s512 : iterWordMacro stepMacro 512 s0 = some s512 :=
  reach_step reach_s496 (rfl : iterWordMacro stepMacro 16 s496 = some s512)
theorem reach_s528 : iterWordMacro stepMacro 528 s0 = some s528 :=
  reach_step reach_s512 (rfl : iterWordMacro stepMacro 16 s512 = some s528)
theorem reach_s544 : iterWordMacro stepMacro 544 s0 = some s544 :=
  reach_step reach_s528 (rfl : iterWordMacro stepMacro 16 s528 = some s544)
theorem reach_s560 : iterWordMacro stepMacro 560 s0 = some s560 :=
  reach_step reach_s544 (rfl : iterWordMacro stepMacro 16 s544 = some s560)
theorem reach_s576 : iterWordMacro stepMacro 576 s0 = some s576 :=
  reach_step reach_s560 (rfl : iterWordMacro stepMacro 16 s560 = some s576)
theorem reach_s592 : iterWordMacro stepMacro 592 s0 = some s592 :=
  reach_step reach_s576 (rfl : iterWordMacro stepMacro 16 s576 = some s592)
theorem reach_s608 : iterWordMacro stepMacro 608 s0 = some s608 :=
  reach_step reach_s592 (rfl : iterWordMacro stepMacro 16 s592 = some s608)
theorem reach_s624 : iterWordMacro stepMacro 624 s0 = some s624 :=
  reach_step reach_s608 (rfl : iterWordMacro stepMacro 16 s608 = some s624)
theorem reach_s640 : iterWordMacro stepMacro 640 s0 = some s640 :=
  reach_step reach_s624 (rfl : iterWordMacro stepMacro 16 s624 = some s640)
theorem reach_s656 : iterWordMacro stepMacro 656 s0 = some s656 :=
  reach_step reach_s640 (rfl : iterWordMacro stepMacro 16 s640 = some s656)
theorem reach_s672 : iterWordMacro stepMacro 672 s0 = some s672 :=
  reach_step reach_s656 (rfl : iterWordMacro stepMacro 16 s656 = some s672)
theorem reach_s688 : iterWordMacro stepMacro 688 s0 = some s688 :=
  reach_step reach_s672 (rfl : iterWordMacro stepMacro 16 s672 = some s688)
theorem reach_s704 : iterWordMacro stepMacro 704 s0 = some s704 :=
  reach_step reach_s688 (rfl : iterWordMacro stepMacro 16 s688 = some s704)
theorem reach_s720 : iterWordMacro stepMacro 720 s0 = some s720 :=
  reach_step reach_s704 (rfl : iterWordMacro stepMacro 16 s704 = some s720)
theorem reach_s736 : iterWordMacro stepMacro 736 s0 = some s736 :=
  reach_step reach_s720 (rfl : iterWordMacro stepMacro 16 s720 = some s736)
theorem reach_s752 : iterWordMacro stepMacro 752 s0 = some s752 :=
  reach_step reach_s736 (rfl : iterWordMacro stepMacro 16 s736 = some s752)
theorem reach_s768 : iterWordMacro stepMacro 768 s0 = some s768 :=
  reach_step reach_s752 (rfl : iterWordMacro stepMacro 16 s752 = some s768)
theorem reach_s784 : iterWordMacro stepMacro 784 s0 = some s784 :=
  reach_step reach_s768 (rfl : iterWordMacro stepMacro 16 s768 = some s784)
theorem reach_s800 : iterWordMacro stepMacro 800 s0 = some s800 :=
  reach_step reach_s784 (rfl : iterWordMacro stepMacro 16 s784 = some s800)
theorem reach_s816 : iterWordMacro stepMacro 816 s0 = some s816 :=
  reach_step reach_s800 (rfl : iterWordMacro stepMacro 16 s800 = some s816)
theorem reach_s832 : iterWordMacro stepMacro 832 s0 = some s832 :=
  reach_step reach_s816 (rfl : iterWordMacro stepMacro 16 s816 = some s832)
theorem reach_s836 : iterWordMacro stepMacro 836 s0 = some s836 :=
  reach_step reach_s832 (rfl : iterWordMacro stepMacro 4 s832 = some s836)
theorem reach_s837 : iterWordMacro stepMacro 837 s0 = some s837 :=
  reach_step reach_s836 (rfl : iterWordMacro stepMacro 1 s836 = some s837)
theorem reach_s848 : iterWordMacro stepMacro 848 s0 = some s848 :=
  reach_step reach_s837 (rfl : iterWordMacro stepMacro 11 s837 = some s848)
theorem reach_s864 : iterWordMacro stepMacro 864 s0 = some s864 :=
  reach_step reach_s848 (rfl : iterWordMacro stepMacro 16 s848 = some s864)
theorem reach_s880 : iterWordMacro stepMacro 880 s0 = some s880 :=
  reach_step reach_s864 (rfl : iterWordMacro stepMacro 16 s864 = some s880)
theorem reach_s896 : iterWordMacro stepMacro 896 s0 = some s896 :=
  reach_step reach_s880 (rfl : iterWordMacro stepMacro 16 s880 = some s896)
theorem reach_s912 : iterWordMacro stepMacro 912 s0 = some s912 :=
  reach_step reach_s896 (rfl : iterWordMacro stepMacro 16 s896 = some s912)
theorem reach_s928 : iterWordMacro stepMacro 928 s0 = some s928 :=
  reach_step reach_s912 (rfl : iterWordMacro stepMacro 16 s912 = some s928)
theorem reach_s944 : iterWordMacro stepMacro 944 s0 = some s944 :=
  reach_step reach_s928 (rfl : iterWordMacro stepMacro 16 s928 = some s944)
theorem reach_s960 : iterWordMacro stepMacro 960 s0 = some s960 :=
  reach_step reach_s944 (rfl : iterWordMacro stepMacro 16 s944 = some s960)
theorem reach_s976 : iterWordMacro stepMacro 976 s0 = some s976 :=
  reach_step reach_s960 (rfl : iterWordMacro stepMacro 16 s960 = some s976)
theorem reach_s992 : iterWordMacro stepMacro 992 s0 = some s992 :=
  reach_step reach_s976 (rfl : iterWordMacro stepMacro 16 s976 = some s992)
theorem reach_s1008 : iterWordMacro stepMacro 1008 s0 = some s1008 :=
  reach_step reach_s992 (rfl : iterWordMacro stepMacro 16 s992 = some s1008)
theorem reach_s1024 : iterWordMacro stepMacro 1024 s0 = some s1024 :=
  reach_step reach_s1008 (rfl : iterWordMacro stepMacro 16 s1008 = some s1024)
theorem reach_s1040 : iterWordMacro stepMacro 1040 s0 = some s1040 :=
  reach_step reach_s1024 (rfl : iterWordMacro stepMacro 16 s1024 = some s1040)
theorem reach_s1056 : iterWordMacro stepMacro 1056 s0 = some s1056 :=
  reach_step reach_s1040 (rfl : iterWordMacro stepMacro 16 s1040 = some s1056)
theorem reach_s1072 : iterWordMacro stepMacro 1072 s0 = some s1072 :=
  reach_step reach_s1056 (rfl : iterWordMacro stepMacro 16 s1056 = some s1072)
theorem reach_s1088 : iterWordMacro stepMacro 1088 s0 = some s1088 :=
  reach_step reach_s1072 (rfl : iterWordMacro stepMacro 16 s1072 = some s1088)
theorem reach_s1104 : iterWordMacro stepMacro 1104 s0 = some s1104 :=
  reach_step reach_s1088 (rfl : iterWordMacro stepMacro 16 s1088 = some s1104)
theorem reach_s1120 : iterWordMacro stepMacro 1120 s0 = some s1120 :=
  reach_step reach_s1104 (rfl : iterWordMacro stepMacro 16 s1104 = some s1120)
theorem reach_s1136 : iterWordMacro stepMacro 1136 s0 = some s1136 :=
  reach_step reach_s1120 (rfl : iterWordMacro stepMacro 16 s1120 = some s1136)
theorem reach_s1152 : iterWordMacro stepMacro 1152 s0 = some s1152 :=
  reach_step reach_s1136 (rfl : iterWordMacro stepMacro 16 s1136 = some s1152)
theorem reach_s1168 : iterWordMacro stepMacro 1168 s0 = some s1168 :=
  reach_step reach_s1152 (rfl : iterWordMacro stepMacro 16 s1152 = some s1168)
theorem reach_s1184 : iterWordMacro stepMacro 1184 s0 = some s1184 :=
  reach_step reach_s1168 (rfl : iterWordMacro stepMacro 16 s1168 = some s1184)
theorem reach_s1200 : iterWordMacro stepMacro 1200 s0 = some s1200 :=
  reach_step reach_s1184 (rfl : iterWordMacro stepMacro 16 s1184 = some s1200)
theorem reach_s1216 : iterWordMacro stepMacro 1216 s0 = some s1216 :=
  reach_step reach_s1200 (rfl : iterWordMacro stepMacro 16 s1200 = some s1216)
theorem reach_s1232 : iterWordMacro stepMacro 1232 s0 = some s1232 :=
  reach_step reach_s1216 (rfl : iterWordMacro stepMacro 16 s1216 = some s1232)
theorem reach_s1248 : iterWordMacro stepMacro 1248 s0 = some s1248 :=
  reach_step reach_s1232 (rfl : iterWordMacro stepMacro 16 s1232 = some s1248)
theorem reach_s1264 : iterWordMacro stepMacro 1264 s0 = some s1264 :=
  reach_step reach_s1248 (rfl : iterWordMacro stepMacro 16 s1248 = some s1264)
theorem reach_s1280 : iterWordMacro stepMacro 1280 s0 = some s1280 :=
  reach_step reach_s1264 (rfl : iterWordMacro stepMacro 16 s1264 = some s1280)
theorem reach_s1296 : iterWordMacro stepMacro 1296 s0 = some s1296 :=
  reach_step reach_s1280 (rfl : iterWordMacro stepMacro 16 s1280 = some s1296)
theorem reach_s1312 : iterWordMacro stepMacro 1312 s0 = some s1312 :=
  reach_step reach_s1296 (rfl : iterWordMacro stepMacro 16 s1296 = some s1312)
theorem reach_s1328 : iterWordMacro stepMacro 1328 s0 = some s1328 :=
  reach_step reach_s1312 (rfl : iterWordMacro stepMacro 16 s1312 = some s1328)
theorem reach_s1344 : iterWordMacro stepMacro 1344 s0 = some s1344 :=
  reach_step reach_s1328 (rfl : iterWordMacro stepMacro 16 s1328 = some s1344)
theorem reach_s1360 : iterWordMacro stepMacro 1360 s0 = some s1360 :=
  reach_step reach_s1344 (rfl : iterWordMacro stepMacro 16 s1344 = some s1360)
theorem reach_s1376 : iterWordMacro stepMacro 1376 s0 = some s1376 :=
  reach_step reach_s1360 (rfl : iterWordMacro stepMacro 16 s1360 = some s1376)
theorem reach_s1392 : iterWordMacro stepMacro 1392 s0 = some s1392 :=
  reach_step reach_s1376 (rfl : iterWordMacro stepMacro 16 s1376 = some s1392)
theorem reach_s1408 : iterWordMacro stepMacro 1408 s0 = some s1408 :=
  reach_step reach_s1392 (rfl : iterWordMacro stepMacro 16 s1392 = some s1408)
theorem reach_s1424 : iterWordMacro stepMacro 1424 s0 = some s1424 :=
  reach_step reach_s1408 (rfl : iterWordMacro stepMacro 16 s1408 = some s1424)
theorem reach_s1440 : iterWordMacro stepMacro 1440 s0 = some s1440 :=
  reach_step reach_s1424 (rfl : iterWordMacro stepMacro 16 s1424 = some s1440)
theorem reach_s1456 : iterWordMacro stepMacro 1456 s0 = some s1456 :=
  reach_step reach_s1440 (rfl : iterWordMacro stepMacro 16 s1440 = some s1456)
theorem reach_s1472 : iterWordMacro stepMacro 1472 s0 = some s1472 :=
  reach_step reach_s1456 (rfl : iterWordMacro stepMacro 16 s1456 = some s1472)
theorem reach_s1477 : iterWordMacro stepMacro 1477 s0 = some s1477 :=
  reach_step reach_s1472 (rfl : iterWordMacro stepMacro 5 s1472 = some s1477)
theorem reach_s1478 : iterWordMacro stepMacro 1478 s0 = some s1478 :=
  reach_step reach_s1477 (rfl : iterWordMacro stepMacro 1 s1477 = some s1478)
end

theorem step_s352 : stepMacro s352 = some s353 := rfl
theorem step_s836 : stepMacro s836 = some s837 := rfl
theorem step_s1477 : stepMacro s1477 = some s1478 := rfl

def altFrames : ℕ → List (TokL × ℕ)
  | 0 => [(.O01, 2), (.O1, 0)]
  | n + 1 => (.O01, 0) :: (.O1, 1) :: altFrames n

private theorem altFrames_props : ∀ n : ℕ,
    MergedRunFrames specL ((.O1, 0) :: altFrames n) ∧
    validSlStruct (altFrames n) = true ∧
    isEpL (altFrames n) = false ∧
    7 ≤ stackBitLen specL (altFrames n) ∧
    1 ≤ compSl (altFrames n) ∧
    2 * n + 2 ≤ (altFrames n).length
  | 0 => by
      refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
      exact ⟨fun h => by simp [specL] at h, fun _ => by decide,
        fun h => by simp [specL] at h, fun _ => by decide,
        fun h => by simp [specL] at h⟩
  | n + 1 => by
      rcases altFrames_props n with ⟨hm, hv0, _, hb7, hc1, hlen⟩
      have hm_tail : MergedRunFrames specL (altFrames n) := mergedRunFrames_tail hm
      have hhead : ∃ d r, altFrames n = (.O01, d) :: r ∧ validSlTail r = true := by
        cases n with
        | zero => exact ⟨2, [(.O1, 0)], rfl, rfl⟩
        | succ k =>
            refine ⟨0, (.O1, 1) :: altFrames k, rfl, ?_⟩
            dsimp only [altFrames, validSlStruct] at hv0
            exact (Bool.and_eq_true _ _).mp hv0 |>.1
      rcases hhead with ⟨d, r, heq, hvtr⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [altFrames, heq]
        rw [heq] at hm_tail
        exact ⟨fun h => by simp [specL] at h, fun _ => by decide,
          fun h => by simp [specL] at h, fun _ => by decide,
          fun h => by simp [specL] at h, fun _ => by decide, hm_tail⟩
      · dsimp only [altFrames, validSlStruct]
        rw [heq]
        simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨by decide, ?_⟩, ?_⟩
        · cases r with
          | nil => nomatch hvtr
          | cons _ _ => exact hvtr
        · rw [← heq, bitLenL_O01, bitLenL_O1]; omega
      · rw [altFrames, heq]; simp [isEpL]
      · rw [altFrames, bitLenL_O01, bitLenL_O1]; omega
      · rw [altFrames, heq]
        dsimp only [compSl]
        omega
      · simp only [altFrames, List.length_cons]; omega

private theorem vsb_normal_er {d0 : ℕ} {xs : List (TokL × ℕ)} {R : List (OldTokR × ℕ)}
    (hv : validSlStruct xs = true) (hep : isEpL xs = false)
    (hnz : noZ00BeforeO1 R = true) (hco : countO1 R ≤ 2)
    (hok : okEr d0 (compSl xs) (stackBitLen specL xs) R 2 = true) :
    validStateBool .ER ((.O1, d0) :: xs) R = true := by
  have hnotgt : ¬ (2 < countO1 R) := by omega
  cases xs with
  | nil => nomatch hv
  | cons f1 r1 =>
      dsimp only [validStateBool]
      rw [hnz, decide_eq_false hnotgt]
      simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hep, hv]
      exact hok

theorem valid_s_depth (D : ℕ) :
    ValidState (mkSys .ER ((.O1, 0) :: altFrames D) []) ∧
      D ≤ (mkSys .ER ((.O1, 0) :: altFrames D) []).L.length +
        (mkSys .ER ((.O1, 0) :: altFrames D) []).R.length := by
  rcases altFrames_props D with ⟨hm, hv0, hep, hb7, hc1, hlen⟩
  refine ⟨⟨hm, trivial, trivial, hm, trivial, trivial, ?_⟩,
    by simp only [List.length_cons, List.length_nil]; omega⟩
  dsimp only [toOld, mkOldSys, toOldR]
  apply vsb_normal_er hv0 hep rfl (by simp [countO1])
  unfold okEr
  simp only [countO1, okBase, decide_eq_true_eq, Bool.and_eq_true, Nat.zero_le, true_and]
  exact ⟨⟨hb7, hc1⟩, hb7, by simp only [ite_true]; omega⟩

def s_fam (d : ℕ) : Sys :=
  mkSys .ER [(.O1, 0), (.O01, d + 2), (.O1, 0)] [(.W001, d)]

theorem valid_s_fam (d : ℕ) : ValidState (s_fam d) := by
  have hmL : MergedRunFrames specL [(.O1, 0), (.O01, d + 2), (.O1, 0)] :=
    ⟨fun h => by simp [specL] at h, fun _ => by decide,
     fun h => by simp [specL] at h, fun _ => by decide,
     fun h => by simp [specL] at h⟩
  have hmR : MergedRunFrames specR [(.W001, d)] := fun h => by simp [specR] at h
  have haR : AnchoredFrames specR [(.W001, d)] :=
    anchoredFrames_cons_nonzero (spec := specR) (t := TokR.W001) ⟨(1 : Fin 2), by decide, by
      decide⟩ d (xs := []) trivial
  refine ⟨hmL, hmR, haR, hmL, mrgR_toOldR _, ancR_toOldR haR, ?_⟩
  dsimp only [s_fam, toOld, toOldR, pushW001, pushRun, mkOldSys]
  have hb : stackBitLen specL [(.O01, d + 2), (.O1, 0)] = 2 * d + 7 := by
    simp [stackBitLen, frameBitLen, specL]; omega
  have hc : 1 ≤ compSl [(.O01, d + 2), (.O1, 0)] := by
    simp only [compSl, Nat.zero_add, Nat.mul_one]
    have h1 : 1 ≤ 2 ^ (d + 2) := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega
  have hv0 : validSlStruct [(.O01, d + 2), (.O1, 0)] = true := by
    simp only [validSlStruct, validSlTail, hb, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by decide, by omega⟩
  have hep : isEpL [(.O01, d + 2), (.O1, 0)] = false := rfl
  apply vsb_normal_er hv0 hep rfl (by simp [countO1])
  rw [hb]
  unfold okEr
  simp only [countO1, decide_eq_true_eq, Bool.and_eq_true, Nat.zero_add, Nat.zero_le, true_and]
  refine ⟨⟨by omega, hc⟩, ?_⟩
  unfold okEr
  simp only [countO1, okBase, decide_eq_true_eq, Bool.and_eq_true, Nat.zero_le, true_and]
  refine ⟨⟨by omega, hc⟩, by omega, ?_⟩
  have hm3 : (3 * d + 3) % 3 = 0 := by omega
  rw [ite_eq_left hm3]; omega

theorem step_s_fam (d : ℕ) :
    stepMacro (s_fam d) = some (mkSys .ER [(.O1, 3 * d + 3), (.O01, d + 2), (.O1, 0)] []) := by
  simp only [s_fam, stepMacro, stepUntil, toOld, toOldR, pushW001, pushRun, mkOldSys,
    oldStepMacro, stepErBody, pushO1, fromOld, fromOldR, Option.map, ↓reduceIte,
    show 0 + (3 * d + 2) + 1 = 3 * d + 3 by omega]

theorem bitlen_s_fam (d : ℕ) :
    topFrameBitLen specR (s_fam d).R ≤
      totalSystemBitLen specL specR (mkSys .ER [(.O1, 3 * d + 3), (.O01, d + 2), (.O1, 0)] [])
        + 8 := by
  simp [s_fam, topFrameBitLen, totalSystemBitLen, stackBitLen, frameBitLen, regsBitLenAux, specL,
    specR]
  omega

end BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH
