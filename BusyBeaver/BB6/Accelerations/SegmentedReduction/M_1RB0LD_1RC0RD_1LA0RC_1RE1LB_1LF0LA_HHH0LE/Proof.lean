/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE.SolutionPart0
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE.SolutionPart1
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE.SolutionPart2
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE.SolutionPart3
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE.SolutionPart4

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE

theorem segmented_step_sound (m : SegMode) (L : List ℕ) (R : List RTok)
    (hV : ValidSeg (m, L, R)) :
    ∃ cfg', ((evalCfg (m, L, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mBR => exact step_sound_mBR L R hV
  | mCR => exact step_sound_mCR L R hV
  | mBL => exact step_sound_mBL L R hV
  | mFL => exact step_sound_mFL L R hV

theorem segmented_system_closed (s : SegState) (hV : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2 hV

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState
    SegMode
    ValidSeg
    modeOf
    segsL
    segsR
    evalCfg
    ⟨[.mBR, .mCR, .mBL, .mFL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE
