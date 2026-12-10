/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB25.NonHalt.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH.SolutionPart0


/-!
# Worker Shard 2: Chain Slot Table Kernel Checks (`SolutionPart2`)
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH

namespace Solution


private theorem ok_slotTbl_LL : ntAll checkSlotEntry slotTbl_LL = true := by decide +kernel
private theorem ok_slotTbl_LR : ntAll checkSlotEntry slotTbl_LR = true := by decide +kernel
private theorem ok_slotTbl_RL : ntAll checkSlotEntry slotTbl_RL = true := by decide +kernel
private theorem ok_slotTbl_RR : ntAll checkSlotEntry slotTbl_RR = true := by decide +kernel
theorem ok_slots : ntAll checkSlotEntry slotTbl = true := by
  simp only [slotTbl, ntAll, ok_slotTbl_LL, ok_slotTbl_LR, ok_slotTbl_RL, ok_slotTbl_RR,
      Bool.and_true]
  decide +kernel


end Solution

end BusyBeaver.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH
