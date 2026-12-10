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
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD.SolutionPart0
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD.SolutionPart1
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD.SolutionPart2
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD.SolutionPart3

/-!
# Busy Beaver Machine `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 3, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

private theorem tm324_eq_target : tm324 = target_tm := by
  funext q h
  match q, h with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

private theorem mapCfg_evalCfg200 (s : SegState) :
    mapCfg200To324 (evalCfg200 s) = evalCfg s := rfl

private theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  rw [← tm324_eq_target]
  exact init_reaches_segmented_system_tm324

private theorem tm_multiStep_to_target (n : ℕ) (c₁ c₂ : Cfg (Fin 2) (Fin 6))
    (h1_5 : c₁.q ≠ some 5) (h2_4 : c₂.q ≠ some 4) (h2_5 : c₂.q ≠ some 5)
    (hms : multiStep tm c₁ n = some c₂) :
    multiStep target_tm (mapCfg200To324 c₁) n = some (mapCfg200To324 c₂) := by
  rw [← tm324_eq_target]
  exact tm_multiStep_to_tm324 n c₁ c₂ h1_5 h2_4 h2_5 hms

private theorem tm_halt_to_target (n : ℕ) (c₁ ch : Cfg (Fin 2) (Fin 6))
    (hpos : 0 < n) (h1_5 : c₁.q ≠ some 5)
    (hms : multiStep tm c₁ n = some ch) (hnone : (step tm ch).isNone) :
    ∃ ch', ((mapCfg200To324 c₁) [target_tm]⊢⁺ ch') ∧ (step target_tm ch').isNone := by
  rw [← tm324_eq_target]
  exact tm_halt_to_tm324 n c₁ ch hpos h1_5 hms hnone

/-- Every valid segmented state on `#324` advances in `≥ 1` steps to a valid segmented state or halts,
transferred from `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE`'s `wall_bounce_sound` via `tm_multiStep_to_target` and `tm_halt_to_target`. -/
theorem segmented_step_sound (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  have h10 : 10 ≤ wallLen s := by
    simp only [ValidSeg] at hv; omega
  have h200 : ∃ cfg', ((evalCfg200 s) [tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg200 s') ∨ (step tm cfg').isNone) := by
    rw [evalCfg200_eq_cfgHub0 s]
    rcases wall_bounce_sound (wallLen s) s.2.2 h10 with
      ⟨cfg', hstep, ⟨a', tail', hdom, hcfg⟩ | hhalt⟩
    · have htail_mk : (mkSegState a' tail').2.2 = tail' := by
        unfold mkSegState
        split <;> rfl
      refine ⟨cfg', hstep, Or.inl ⟨mkSegState a' tail', ?_, ?_⟩⟩
      · simp only [ValidSeg, wallLen_mkSegState, htail_mk] at hv ⊢
        rcases hdom with ⟨ha', ht'⟩ | ⟨ha', ht'⟩ <;> omega
      · rw [hcfg, evalCfg200_eq_cfgHub0, wallLen_mkSegState, htail_mk]
    · exact ⟨cfg', hstep, Or.inr hhalt⟩
  rcases h200 with ⟨cfg200, ⟨n, hn, hms⟩, hres200⟩
  rcases hres200 with ⟨s', hv', rfl⟩ | hhalt200
  · refine ⟨evalCfg s', ⟨n, hn, ?_⟩, Or.inl ⟨s', hv', rfl⟩⟩
    have htr := tm_multiStep_to_target n (evalCfg200 s) (evalCfg200 s')
      (by simp [evalCfg200]) (by simp [evalCfg200]) (by simp [evalCfg200]) hms
    rw [mapCfg_evalCfg200 s, mapCfg_evalCfg200 s'] at htr
    exact htr
  · obtain ⟨ch', hch', hnone⟩ :=
      tm_halt_to_target n (evalCfg200 s) cfg200 hn (by simp [evalCfg200]) hms hhalt200
    rw [mapCfg_evalCfg200 s] at hch'
    exact ⟨ch', hch', Or.inr hnone⟩

/-- Closure of the canonical segmented system under `⊢⁺`. -/
theorem segmented_system_closed :
    ∀ s, ValidSeg s →
      ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
        ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound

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
    ⟨[.even, .odd], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD
