/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Bridge
import BusyBeaver.BB25.NonHalt.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH.Proof

/-!
# Busy Beaver Machine `1RB2LB3LA0RA1LB_2LA4RA3RB3LA---` — `IsNotHalt`
-/

@[expose] public section

open Turing BusyBeaver

namespace BusyBeaver.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH

/-- The `(2, 5)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2LB3LA0RA1LB_2LA4RA3RB3LA---"

/-- The `(2, 5)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

/-- `1RB2LB3LA0RA1LB_2LA4RA3RB3LA---` does not halt from the blank tape. -/
theorem is_not_halt : IsNotHalt target :=
  target_eq_target_tm ▸ is_does_not_halt

end BusyBeaver.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH
