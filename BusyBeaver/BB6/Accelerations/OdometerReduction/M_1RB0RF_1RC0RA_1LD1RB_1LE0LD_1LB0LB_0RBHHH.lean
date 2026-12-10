/- 
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Bridge
import BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RBHHH.Proof

/-!
# Busy Beaver Machine `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` — `HasOdometerReduction`
-/

@[expose] public section

open Turing BusyBeaver

namespace BusyBeaver.M_1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RBHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` admits a verified `HasOdometerReduction`. -/
theorem has_odometer_reduction : HasOdometerReduction target :=
  target_eq_target_tm ▸ has_odometer_reduction_tm

end BusyBeaver.M_1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RBHHH
