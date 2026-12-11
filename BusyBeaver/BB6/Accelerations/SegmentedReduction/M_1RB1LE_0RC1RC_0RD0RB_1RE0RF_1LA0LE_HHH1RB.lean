/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Bridge
import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_HHH1RB.Proof

/-!
# Busy Beaver Machine `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` — `HasSegmentedReduction`
-/

@[expose] public section

open Turing BusyBeaver

namespace BusyBeaver.M_1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_HHH1RB

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` admits a verified
`HasSegmentedReduction`. -/
theorem has_segmented_reduction : HasSegmentedReduction target :=
  target_eq_target_tm ▸ has_segmented_reduction_tm

end BusyBeaver.M_1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_HHH1RB
