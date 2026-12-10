/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB25.NonHalt.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH.SolutionPart0


/-!
# Worker Shard 1: Prefix, Part-B, Primitive, Sout & Edge-Mask Kernel Checks (`SolutionPart1`)
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH

namespace Solution


theorem ok_s0_to_b0 :
    checkExecLoc 3315 true true s₀ (.lB, 0, cpPref0L, repBR21 2 ++ rWall 0) = true := by
  decide +kernel

theorem ok_pref0 :
    checkPrefixChunk schedChunk0 cpPref0L 2 0
      cpPref1L 34 1 = true := by
  decide +kernel

theorem ok_pref1 :
    checkPrefixChunk schedChunk1 cpPref1L 34 1
      cpPref2L 67 2 = true := by
  decide +kernel

theorem ok_pref2 :
    checkPrefixChunk schedChunk2 cpPref2L 67 2
      cpPref3L 101 0 = true := by
  decide +kernel

theorem ok_pref3 :
    checkPrefixChunk schedChunk3 cpPref3L 101 0
      cpPref4L 133 1 = true := by
  decide +kernel

theorem reach_b397 : SegStar s₀ (.lB, 0, cpPref4L, repBR21 133 ++ rWall 1) :=
  segStar_trans (checkExecLoc_tt_star ok_s0_to_b0)
    (segStar_trans (checkPrefixChunk_sound (by decide) ok_pref0)
      (segStar_trans (checkPrefixChunk_sound (by decide) ok_pref1)
        (segStar_trans (checkPrefixChunk_sound (by decide) ok_pref2)
          (checkPrefixChunk_sound (by decide) ok_pref3))))


private theorem ok_primTTbl_LL : ntAll checkPrimTEntry primTTbl_LL = true := by decide +kernel
private theorem ok_primTTbl_LR : ntAll checkPrimTEntry primTTbl_LR = true := by decide +kernel
private theorem ok_primTTbl_RL : ntAll checkPrimTEntry primTTbl_RL = true := by decide +kernel
private theorem ok_primTTbl_RR : ntAll checkPrimTEntry primTTbl_RR = true := by decide +kernel
theorem ok_primT : ntAll checkPrimTEntry primTTbl = true := by
  simp only [primTTbl, ntAll, ok_primTTbl_LL, ok_primTTbl_LR, ok_primTTbl_RL, ok_primTTbl_RR,
      Bool.and_true]
  decide +kernel
theorem ok_primCTurn : ntAll checkPrimCTurnEntry primCTurnTbl = true := by decide +kernel
theorem ok_primP1 : ntAll checkPrimP1Entry primP1Tbl = true := by decide +kernel
theorem ok_primMidW : ntAll checkPrimMidWEntry primMidWTbl = true := by decide +kernel
theorem ok_primCP2 : ntAll checkPrimCP2Entry primCP2Tbl = true := by decide +kernel
theorem ok_primHTurn : ntAll checkPrimHTurnEntry primHTurnTbl = true := by decide +kernel
theorem ok_primHP2 : ntAll checkPrimHP2Entry primHP2Tbl = true := by decide +kernel


theorem ok_sout : ntAll checkSoutEntry soutTbl = true := by decide +kernel
theorem ok_cedges : ntAll checkCEdgeMaskEntry cEdgeMaskTbl = true := by decide +kernel
theorem ok_init : checkInitInv = true := by decide +kernel

end Solution

end BusyBeaver.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH
