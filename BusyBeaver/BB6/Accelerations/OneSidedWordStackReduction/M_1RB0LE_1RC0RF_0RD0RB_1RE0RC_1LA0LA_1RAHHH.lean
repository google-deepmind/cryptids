/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Bridge
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RAHHH.Proof

/-!
# Busy Beaver Machine `1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---` — `HasOneSidedWordStackReduction`
-/

@[expose] public section

open Turing BusyBeaver

namespace BusyBeaver.M_1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RAHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- `1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---` admits a verified `HasOneSidedWordStackReduction`. -/
theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target :=
  target_eq_target_tm ▸ has_one_sided_word_stack_reduction_tm

end BusyBeaver.M_1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RAHHH
