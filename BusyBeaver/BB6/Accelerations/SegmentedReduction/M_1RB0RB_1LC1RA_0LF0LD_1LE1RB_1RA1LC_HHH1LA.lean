/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Bridge
public import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA
import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA.Proof

/-!
# Busy Beaver Machine `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA` — `HasSegmentedReduction`
-/

@[expose] public section

open Turing BusyBeaver

namespace BusyBeaver.M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA` admits a verified
`HasSegmentedReduction`. -/
theorem has_segmented_reduction : HasSegmentedReduction target :=
  target_eq_target_tm ▸ has_segmented_reduction_tm

end BusyBeaver.M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA
