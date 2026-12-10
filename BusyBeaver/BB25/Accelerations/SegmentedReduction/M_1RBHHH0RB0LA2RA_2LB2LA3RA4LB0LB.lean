/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Bridge
import BusyBeaver.BB25.Accelerations.SegmentedReduction.M_1RBHHH0RB0LA2RA_2LB2LA3RA4LB0LB.Proof

/-!
# Busy Beaver Machine `1RB---0RB0LA2RA_2LB2LA3RA4LB0LB` — `IsSegmentedCryptid`
-/

@[expose] public section

open Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH0RB0LA2RA_2LB2LA3RA4LB0LB

/-- The `(2, 5)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB---0RB0LA2RA_2LB2LA3RA4LB0LB"

/-- The `(2, 5)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

/-- `1RB---0RB0LA2RA_2LB2LA3RA4LB0LB` admits a verified `IsSegmentedCryptid`. -/
theorem is_segmented_cryptid : IsSegmentedCryptid target :=
  target_eq_target_tm ▸ is_segmented_cryptid_tm

end BusyBeaver.M_1RBHHH0RB0LA2RA_2LB2LA3RA4LB0LB
