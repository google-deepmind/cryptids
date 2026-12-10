/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Bridge
import BusyBeaver.BB25.Accelerations.SegmentedReduction.M_1RBHHH3LB4RB0LA_2LB3LA3RB4RA0RA.Proof

/-!
# Busy Beaver Machine `1RB---3LB4RB0LA_2LB3LA3RB4RA0RA` — `HasSegmentedReduction`
-/

@[expose] public section

open Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH3LB4RB0LA_2LB3LA3RB4RA0RA

/-- The `(2, 5)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB---3LB4RB0LA_2LB3LA3RB4RA0RA"

/-- The `(2, 5)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

/-- `1RB---3LB4RB0LA_2LB3LA3RB4RA0RA` admits a verified `HasSegmentedReduction`. -/
theorem has_segmented_reduction : HasSegmentedReduction target :=
  target_eq_target_tm ▸ has_segmented_reduction_tm

end BusyBeaver.M_1RBHHH3LB4RB0LA_2LB3LA3RB4RA0RA
