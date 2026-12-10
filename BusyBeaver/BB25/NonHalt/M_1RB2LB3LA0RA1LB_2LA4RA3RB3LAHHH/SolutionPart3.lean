/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB25.NonHalt.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH.SolutionPart0


/-!
# Worker Shard 3: Base-1296 Head Odometer Table Kernel Checks (`SolutionPart3`)
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH

namespace Solution


private theorem ok_hTbl_LLL : ntAll checkHNode hTbl_LLL = true := by decide +kernel
private theorem ok_hTbl_LLR : ntAll checkHNode hTbl_LLR = true := by decide +kernel
private theorem ok_hTbl_LRL : ntAll checkHNode hTbl_LRL = true := by decide +kernel
private theorem ok_hTbl_LRR : ntAll checkHNode hTbl_LRR = true := by decide +kernel
private theorem ok_hTbl_RLL : ntAll checkHNode hTbl_RLL = true := by decide +kernel
private theorem ok_hTbl_RLR : ntAll checkHNode hTbl_RLR = true := by decide +kernel
private theorem ok_hTbl_RRL : ntAll checkHNode hTbl_RRL = true := by decide +kernel
private theorem ok_hTbl_RRR : ntAll checkHNode hTbl_RRR = true := by decide +kernel
theorem ok_hnodes : ntAll checkHNode hTbl = true := by
  simp only [hTbl, ntAll, ok_hTbl_LLL, ok_hTbl_LLR, ok_hTbl_LRL, ok_hTbl_LRR, ok_hTbl_RLL,
      ok_hTbl_RLR, ok_hTbl_RRL, ok_hTbl_RRR, Bool.and_true]
  decide +kernel


end Solution

end BusyBeaver.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH
