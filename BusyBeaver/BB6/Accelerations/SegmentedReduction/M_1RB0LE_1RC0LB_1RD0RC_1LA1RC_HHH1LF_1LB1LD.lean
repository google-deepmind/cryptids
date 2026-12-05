/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Bridge
public import BusyBeaver.BB6.NonHalt.M_1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD
import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD.Proof

/-!
# Busy Beaver Machine `1RB0LE_1RC0LB_1RD0RC_1LA1RC_---1LF_1LB1LD` — `IsSegmentedCryptid`
-/

@[expose] public section

open Turing BusyBeaver

namespace BusyBeaver.M_1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- `1RB0LE_1RC0LB_1RD0RC_1LA1RC_---1LF_1LB1LD` admits a verified
`IsSegmentedCryptid`. -/
theorem is_segmented_cryptid : IsSegmentedCryptid target :=
  target_eq_target_tm ▸ is_segmented_cryptid_tm

end BusyBeaver.M_1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD
