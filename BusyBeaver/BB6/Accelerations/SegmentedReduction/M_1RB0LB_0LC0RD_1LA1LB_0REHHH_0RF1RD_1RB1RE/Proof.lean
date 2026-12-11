/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LB_0LC0RD_1LA1LB_0REHHH_0RF1RD_1RB1RE.SolutionPart0

/-!
# Busy Beaver Machine `1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LB_0LC0RD_1LA1LB_0REHHH_0RF1RD_1RB1RE

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 1 => none
  | 4, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 4, Stmt.write 1 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

private theorem tm192_eq_target : tm192 = target_tm := by
  funext q h
  match q, h with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- Two nullary extremity modes of `E1=180`: left extremity `mL` (`(D, 0, [0, 1], r)`) and
    right extremity `mR` (`(B, 0, l, [])`). -/
inductive SegMode where
  | mL
  | mR
  deriving DecidableEq

/-- Segmented extremity state `(mode, payloadBits)`. -/
abbrev SegState := SegMode × List Bool

def toHState : SegState → HState192
  | (.mL, r) => mkML r
  | (.mR, l) => mkMR l

def ValidSeg (s : SegState) : Prop := ValidExt (toHState s)

def modeOf (s : SegState) : SegMode := s.1

def bitsL : SegState → List Bool
  | (.mL, _) => []
  | (.mR, l) => l

def bitsR : SegState → List Bool
  | (.mL, r) => r
  | (.mR, _) => []

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  bitsToSegs (bitsL s)

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  bitsToSegs (bitsR s)

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  enc192 (toHState s)

private theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 :=
  ⟨bitsToSegs_len_le_three _, bitsToSegs_len_le_three _⟩

private theorem valid_seg_modes :
    ∀ m : SegMode, ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨(0 : Fin 2),
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  intro m
  cases m with
  | mL =>
    refine ⟨3, .id [0, 1], .id [], by decide, by decide, fun s _ hm => ?_⟩
    rcases s with ⟨sm, r⟩; cases hm
    exact Or.inl (by
      simp only [evalCfg, toHState, mkML, enc192, modeToState, toBit, segsL, segsR, bitsL, bitsR,
        applyView, evalSegmentedHalf_bitsToSegs, encodeBits, pushBits, ListBlank.append])
  | mR =>
    refine ⟨1, .id [], .id [], by decide, by decide, fun s _ hm => ?_⟩
    rcases s with ⟨sm, l⟩; cases hm
    exact Or.inl (by
      simp only [evalCfg, toHState, mkMR, enc192, modeToState, toBit, segsL, segsR, bitsL, bitsR,
        applyView, evalSegmentedHalf_bitsToSegs, encodeBits, pushBits, ListBlank.append])

private theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL := by
  refine isNowhereDenseHalf_of_bits_density ValidSeg bitsL ?_
  intro s hs
  rcases s with ⟨sm, bs⟩
  cases sm with
  | mL => simp [bitsL, ones]
  | mR => exact validExt_l_density hs

private theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR := by
  refine isNowhereDenseHalf_of_bits_density ValidSeg bitsR ?_
  intro s hs
  rcases s with ⟨sm, bs⟩
  cases sm with
  | mL => exact validExt_r_density hs
  | mR => simp [bitsR, ones]

def s₀ : SegState := (.mR, [true, false, false, true, false, false, true])

private theorem valid_s₀ : ValidSeg s₀ := valid_s0_192

theorem init_reaches_segmented_system :
    (init ([] : List (Fin 2))) [target_tm]⊢⁺ evalCfg s₀ := by
  rw [← tm192_eq_target]
  exact entry_192

theorem segmented_step_sound (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rw [← tm192_eq_target]
  obtain ⟨cfg', hplus, hres⟩ := extremity_closed_tm192 (toHState s) hs
  refine ⟨cfg', hplus, ?_⟩
  rcases hres with ⟨h', hh', rfl⟩ | hhalt
  · rcases hh'.2.2 with ⟨r', rfl⟩ | ⟨l', rfl⟩
    · exact Or.inl ⟨(.mL, r'), hh', rfl⟩
    · exact Or.inl ⟨(.mR, l'), hh', rfl⟩
  · exact Or.inr hhalt

theorem segmented_system_closed (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s hs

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
    ⟨[.mL, .mR], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LB_0LC0RD_1LA1LB_0REHHH_0RF1RD_1RB1RE
