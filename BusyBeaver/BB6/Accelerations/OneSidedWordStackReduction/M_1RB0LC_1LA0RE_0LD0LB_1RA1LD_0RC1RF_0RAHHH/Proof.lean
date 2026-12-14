/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack
public import BusyBeaver.WordRunStack
public import BusyBeaver.Calculi.Compat
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH.SolutionPart0
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH.SolutionPart1
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH.SolutionPart2
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH.SolutionPart3
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH.SolutionPart4
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH.SolutionPart5
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH.SolutionPart6

/-!
# Busy Beaver Machine `1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

private theorem tm339_eq_target : tm339 = target_tm := by
  funext q b
  match q, b with
  | 0, 0 => rfl | 0, 1 => rfl
  | 1, 0 => rfl | 1, 1 => rfl
  | 2, 0 => rfl | 2, 1 => rfl
  | 3, 0 => rfl | 3, 1 => rfl
  | 4, 0 => rfl | 4, 1 => rfl
  | 5, 0 => rfl | 5, 1 => rfl

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

private theorem step_sound_canon
    (s s' : GuardedStackState StackMode TokL TokR)
    (hs : evalOneSidedValid guardSpec s = true)
    (hst : stepStack s = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L)
        (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir tm735 (evalStackCfg735 s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir tm735 (evalStackCfg735 s) n Dir.right) ∧
      ((evalStackCfg735 s) [tm735]⊢^{n} evalStackCfg735 s') := by
  obtain ⟨hvL, hvR, hdir0⟩ := (evalOneSidedValid_iff_dirInv s).mp hs
  rcases s with ⟨m, L, R⟩; dsimp only at hvL hvR hdir0
  cases hm : modeIsRight m with
  | false =>
      obtain ⟨⟨hvL', hvR'⟩, n, ⟨huj, hdir⟩, hms⟩ := step_sim_left_modes_dir m hm L R s' hvL hvR hst
      have hdir' : dirInvCfg (modeIsRight s'.mode) (evalStackCfg735 s') := by
        have hmp := multiStep_preserves_dirInv hdir0 huj.1 hms hdir
        cases hm' : modeIsRight s'.mode <;> simpa [hm'] using hmp
      refine ⟨(evalOneSidedValid_iff_dirInv s').mpr ⟨hvL', hvR', hdir'⟩, n, by simpa [hm] using huj, ?_, ?_, hms⟩
      · intro h; cases h
      · intro _ hm'; simpa [hm'] using hdir
  | true =>
      obtain ⟨⟨hvL', hvR'⟩, n, ⟨huj, hdir⟩, hms⟩ := step_sim_right_modes m hm L R s' hvL hvR hst
      have hdir' : dirInvCfg (modeIsRight s'.mode) (evalStackCfg735 s') := by
        have hmp := multiStep_preserves_dirInv hdir0 huj.1 hms hdir
        cases hm' : modeIsRight s'.mode <;> simpa [hm'] using hmp
      refine ⟨(evalOneSidedValid_iff_dirInv s').mpr ⟨hvL', hvR', hdir'⟩, n, by simpa [hm] using huj, ?_, ?_, hms⟩
      · intro _ hm'; simpa [hm'] using hdir
      · intro h; cases h

private theorem halt_sound_canon
    (s : GuardedStackState StackMode TokL TokR)
    (hs : evalOneSidedValid guardSpec s = true)
    (hnone : stepStack s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      n_h ≤ 64 ∧ ((evalStackCfg735 s) [tm735]⊢^{n_h} cfg_h) ∧ (step tm735 cfg_h).isNone := by
  obtain ⟨hvL, hvR, _⟩ := (evalOneSidedValid_iff_dirInv s).mp hs
  exact step_none_halts_of_validLR s hvL hvR hnone

private def altL_depth : ℕ → List (TokL × ℕ)
  | 0 => [(.L01, 0), (.L011, 0), (.L01, 0), (.L011, 0)]
  | k + 1 => (.L01, 0) :: (.L011, 0) :: altL_depth k

private lemma altL_depth_valid : ∀ k : ℕ, validL (altL_depth k) = true
  | 0 => rfl
  | k + 1 => by
      have ih := altL_depth_valid k
      cases k with
      | zero => rfl
      | succ k' => simpa [altL_depth, validL] using ih

private lemma altL_depth_len : ∀ k : ℕ, (altL_depth k).length = 2 * k + 4
  | 0 => rfl
  | k + 1 => by simp [altL_depth, altL_depth_len k]; omega

private lemma altL_depth_take4 : ∀ k : ℕ,
    (altL_depth k).take 4 = [(.L01, 0), (.L011, 0), (.L01, 0), (.L011, 0)]
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

private theorem s_depth_witness_canon :
    ∃ s_depth : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_depth D) = true ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨fun D => ⟨.mER, altL_depth D, []⟩, fun D => ⟨?_, ?_⟩⟩
  · rw [OneSidedWordStack.evalOneSidedValid_iff_parts]
    have ⟨hwL, htL⟩ := (validL_iff_local (altL_depth D)).mp (altL_depth_valid D)
    refine ⟨rfl, rfl, hwL, rfl, htL, rfl, ?_⟩
    simp only [guardSpec, evalOneSidedDfa, dfaSpecR, Bool.false_eq_true, ↓reduceIte,
      altL_depth_take4, List.foldr_nil, dfaSeed, leafOfTagL]
    decide
  · simp [altL_depth_len]; omega

private theorem s_sweep_valid_canon (D : ℕ) :
    evalOneSidedValid guardSpec ⟨.mER, [], [(.R001, D)]⟩ = true := by
  rw [OneSidedWordStack.evalOneSidedValid_iff_parts]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [guardSpec, evalOneSidedDfa, dfaSpecR, Bool.false_eq_true, ↓reduceIte,
    List.foldr_cons, List.foldr_nil]
  have hst : dfaStep 0 (.R001, tagWordStackCount D) = 3 := by
    rcases htag : tagWordStackCount D with ⟨⟨i, hi⟩, b⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl|rfl|rfl|rfl|rfl <;>
      cases b <;> rfl
  erw [hst]
  decide

private theorem s_sweep_witness_canon :
    ∃ s_sweep : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_sweep D) = true ∧
        ∃ s' n,
          stepStack (s_sweep D) = some s' ∧
          D + 1 ≤ n ∧
          UnifiedJBLU specL specR (modeIsRight (s_sweep D).mode) (modeIsRight s'.mode)
            (gsEffCushionLen specL (modePfxL (s_sweep D).mode) (s_sweep D).L)
            (gsEffCushionLen specR (modePfxR (s_sweep D).mode) (s_sweep D).R)
            (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
            (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
            (s_sweep D).L s'.L (s_sweep D).R s'.R n ∧
          (modeIsRight (s_sweep D).mode = true → modeIsRight s'.mode = false →
            GSFinalStepDir tm735 (evalStackCfg735 (s_sweep D)) n Dir.left) ∧
          (modeIsRight (s_sweep D).mode = false → modeIsRight s'.mode = true →
            GSFinalStepDir tm735 (evalStackCfg735 (s_sweep D)) n Dir.right) ∧
          ((evalStackCfg735 (s_sweep D)) [tm735]⊢^{n} evalStackCfg735 s') ∧
          ((∃ u pfx rest,
              (s_sweep D).L = u ++ rest ∧ s'.L = pfx ++ rest ∧
              D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
           (∃ u pfx rest,
              (s_sweep D).R = u ++ rest ∧ s'.R = pfx ++ rest ∧
              D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u)) := by
  refine ⟨fun D => ⟨.mER, [], [(.R001, D)]⟩, fun D =>
    ⟨s_sweep_valid_canon D, ⟨.mER, [(.L011, D)], []⟩, 5 * (D + 1), rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨by omega, 0, 3 * (D + 1), 3 * (D + 1), 0, false, false, ?_, ?_,
      by omega, by omega, by simp, by intro _; simp [modeIsRight, gsEffCushionLen, modePfxL, guardedStackBitLen_nil, guardedStackBitLen_cons], by simp, by simp⟩
    · simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011] using chu_A specL [] [(.L011, D)] []
    · simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R001] using chu_A specR [(.R001, D)] [] []
  · intro _ h; cases h
  · intro h; cases h
  · simpa [evalStackCfg735, encL_nil, encR_nil, encL_L011, encR_R001] using
      sweep_E_001 (D + 1) default default
  · exact Or.inr ⟨[(.R001, D)], [], [], rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R001]; omega⟩


theorem one_sided_word_stack_step_sound
    (s s' : GuardedStackState StackMode TokL TokR)
    (hs : evalOneSidedValid guardSpec s = true)
    (hst : stepStack s = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L)
        (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') := by
  rw [← tm339_eq_target]
  obtain ⟨hs', n, huj, hdirRL, hdirLR, hms⟩ := step_sound_canon s s' hs hst
  exact ⟨hs', n, huj,
    fun h1 h2 => finalStepDir_perm339 (hdirRL h1 h2),
    fun h1 h2 => finalStepDir_perm339 (hdirLR h1 h2),
    multiStep_perm339 n _ _ hms⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm := by
  refine ⟨StackMode, TokL, TokR, 47, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem,
    modeIsRight, modePfxL, modePfxR, .L011, .R001,
    by decide, by decide, by decide, audit_specL_word_inj, audit_specR_word_inj,
    audit_modes, audit_toks, audit_valid_modes_339, ?_,
    fun _ => Iff.rfl, valid_frames_all, active_R_trulyNowhereDense,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩, coalesced_word_L_all⟩,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩, coalesced_word_R_all⟩,
    ?_, one_sided_word_stack_step_sound, ?_, s_depth_witness_canon, ?_,
    ⟨s339_0, init_valid_339, init_compact_339, ?_,
      orbit_growth_witness_339, orbit_nd_growth_witness_339,
      orbit_word_sweep_L_witness_339, orbit_word_sweep_R_witness_339,
      orbit_modes_visited_339⟩⟩
  · intro s₁ s₂ h1 h2 heq
    exact evalStackCfg_inj s₁ s₂ h1 h2 (permCfg339_inj heq)
  · obtain ⟨q_elim, hq⟩ := audit_state_eliminated_339
    exact ⟨q_elim, fun s _ => hq s⟩
  · rw [← tm339_eq_target]
    intro s hs hnone
    obtain ⟨nh, ch, hle, hms, hstop⟩ := halt_sound_canon s hs hnone
    exact ⟨nh, permCfg339 ch, hle, multiStep_perm339 nh _ _ hms, step_isNone_perm339 hstop⟩
  · rw [← tm339_eq_target]
    obtain ⟨s_sweep, hsw⟩ := s_sweep_witness_canon
    refine ⟨s_sweep, fun D => ?_⟩
    obtain ⟨hv, s', n, hst, hge, huj, hdirRL, hdirLR, hms, hpop⟩ := hsw D
    exact ⟨hv, s', n, hst, hge, huj,
      fun h1 h2 => finalStepDir_perm339 (hdirRL h1 h2),
      fun h1 h2 => finalStepDir_perm339 (hdirLR h1 h2),
      multiStep_perm339 n _ _ hms, hpop⟩
  · rw [← tm339_eq_target]; exact init_reaches_339

end BusyBeaver.M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH
