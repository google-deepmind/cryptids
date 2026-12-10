/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Bridge
import BusyBeaver.BB25.Accelerations.SegmentedReduction.M_1RB2RA3LA4LA2RB_2LA3RAHHH0RA1LA.Proof

/-!
# Busy Beaver Machine `1RB2RA3LA4LA2RB_2LA3RA---0RA1LA` — `HasSegmentedReduction`
-/

@[expose] public section

open Turing BusyBeaver

namespace BusyBeaver.M_1RB2RA3LA4LA2RB_2LA3RAHHH0RA1LA

/-- The `(2, 5)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2RA3LA4LA2RB_2LA3RA---0RA1LA"

/-- The `(2, 5)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

/-- `1RB2RA3LA4LA2RB_2LA3RA---0RA1LA` admits a verified `HasSegmentedReduction`. -/
theorem has_segmented_reduction : HasSegmentedReduction target :=
  target_eq_target_tm ▸ has_segmented_reduction_tm

end BusyBeaver.M_1RB2RA3LA4LA2RB_2LA3RAHHH0RA1LA
