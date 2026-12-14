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
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH.SolutionPart0
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH.SolutionPart1
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH.SolutionPart2
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH.SolutionPart3
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH.SolutionPart4
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH.SolutionPart5
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH.SolutionPart6

/-!
# Busy Beaver Machine `1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

private theorem tm587_eq_target : tm587 = target_tm := by
  funext q b
  match q, b with
  | 0, 0 => rfl | 0, 1 => rfl
  | 1, 0 => rfl | 1, 1 => rfl
  | 2, 0 => rfl | 2, 1 => rfl
  | 3, 0 => rfl | 3, 1 => rfl
  | 4, 0 => rfl | 4, 1 => rfl
  | 5, 0 => rfl | 5, 1 => rfl

/-- Canonical `#735` soundness of `stepStack735` with `UnifiedJBLU`, `GSFinalStepDir`,
and one-sided guard preservation via `dirInv`. -/
private theorem step_sound_canon
    (s s' : GuardedStackState StackMode TokR TokL)
    (hs : evalOneSidedValid guardSpec735 s = true)
    (hstep : stepStack735 s = some s') :
    evalOneSidedValid guardSpec735 s' = true ∧ ∃ n,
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
  have ⟨hvL, hvR, hdirInv⟩ := (evalOneSidedValid_iff_dirInv s).mp hs
  rcases s with ⟨m, L, R⟩
  dsimp only at hvL hvR hdirInv hstep
  have hsim : (validL s'.L = true ∧ validR s'.R = true) ∧ ∃ n,
      (UnifiedJBLU specL specR (modeIsRight m) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL m) L)
        (gsEffCushionLen specR (modePfxR m) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n ∧
       GSFinalStepDir tm735 (evalStackCfg735 ⟨m, L, R⟩) n
         (if modeIsRight s'.mode then Dir.right else Dir.left)) ∧
      ((evalStackCfg735 ⟨m, L, R⟩) [tm735]⊢^{n} evalStackCfg735 s') := by
    by_cases hm : modeIsRight m = true
    · exact step_sim_right_modes m hm L R s' hvL hvR hstep
    · exact step_sim_left_modes_dir m (Bool.eq_false_iff.mpr hm) L R s' hvL hvR hstep
  obtain ⟨⟨hvL', hvR'⟩, n, ⟨huj, hfinal⟩, hms⟩ := hsim
  have hdirInv' : dirInvCfg (modeIsRight s'.mode) (evalStackCfg735 s') := by
    have hpres := multiStep_preserves_dirInv hdirInv huj.1 hms hfinal
    cases hm' : modeIsRight s'.mode <;> simpa [hm'] using hpres
  have hs' : evalOneSidedValid guardSpec735 s' = true :=
    (evalOneSidedValid_iff_dirInv s').mpr ⟨hvL', hvR', hdirInv'⟩
  refine ⟨hs', n, huj, ?_, ?_, hms⟩
  · intro _ hm'; simpa [hm'] using hfinal
  · intro _ hm'; simpa [hm'] using hfinal

/-- Mirror-transported step soundness on `target_tm` (`#587`). -/
theorem one_sided_word_stack_step_sound
    (s s' : GuardedStackState StackMode TokL TokR)
    (hs : evalOneSidedValid guardSpec s = true)
    (hstep : stepStack s = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specR specL (modeIsRight587 s.mode) (modeIsRight587 s'.mode)
        (gsEffCushionLen specR (modePfxR s.mode) s.L)
        (gsEffCushionLen specL (modePfxL s.mode) s.R)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.L)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight587 s.mode = true → modeIsRight587 s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
      (modeIsRight587 s.mode = false → modeIsRight587 s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') := by
  rw [← tm587_eq_target]
  simp only [stepStack, Option.map_eq_some_iff] at hstep
  rcases hstep with ⟨c', hc', rfl⟩
  obtain ⟨hc'_val, n, huj, hdirRL, hdirLR, hms⟩ :=
    step_sound_canon (swapLR s) c' (by rwa [← evalOneSidedValid_587]) hc'
  refine ⟨by simpa [evalOneSidedValid_587, swapLR, unswapLR] using hc'_val, n,
    unifiedJBLU_flip huj, ?_, ?_, multiStep_flip587 n _ _ hms⟩
  · intro h1 h2
    have hb1 : modeIsRight (swapLR s).mode = false := by
      simpa [modeIsRight587, swapLR] using h1
    have hb2 : modeIsRight c'.mode = true := by
      simpa [modeIsRight587, unswapLR] using h2
    exact finalStepDir_flip587 (hdirLR hb1 hb2)
  · intro h1 h2
    have hb1 : modeIsRight (swapLR s).mode = true := by
      simpa [modeIsRight587, swapLR] using h1
    have hb2 : modeIsRight c'.mode = false := by
      simpa [modeIsRight587, unswapLR] using h2
    exact finalStepDir_flip587 (hdirRL hb1 hb2)

private theorem step_none_halts_canon
    (s : GuardedStackState StackMode TokR TokL)
    (hs : evalOneSidedValid guardSpec735 s = true)
    (hnone : stepStack735 s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      n_h ≤ 64 ∧ ((evalStackCfg735 s) [tm735]⊢^{n_h} cfg_h) ∧ (step tm735 cfg_h).isNone := by
  have ⟨hvL, hvR, _⟩ := (evalOneSidedValid_iff_dirInv s).mp hs
  exact step_none_halts_of_validLR s hvL hvR hnone

private def altL : ℕ → List (TokR × ℕ)
  | 0 => []
  | k + 1 => (.L0, 0) :: (.L011, 0) :: altL k

private lemma altL_valid : ∀ k : ℕ, validL (altL k) = true
  | 0 => rfl
  | k + 1 => by
      have ih := altL_valid k
      cases k with
      | zero => rfl
      | succ k' => simpa [altL, validL] using ih

private lemma altL_len : ∀ k : ℕ, (altL k).length = 2 * k
  | 0 => rfl
  | k + 1 => by simp [altL, altL_len k]; omega

private def s_depth (D : ℕ) : GuardedStackState StackMode TokR TokL :=
  ⟨.mER, (.L0, 0) :: (.L011, 0) :: (.L0, 0) :: (.L011, 0) :: altL D, []⟩

private lemma s_depth_validL (D : ℕ) : validL (s_depth D).L = true := by
  have h := altL_valid D
  cases D with
  | zero => rfl
  | succ k => simpa [s_depth, altL, validL] using h

private lemma s_depth_ok (D : ℕ) :
    evalOneSidedValid guardSpec735 (s_depth D) = true ∧
      D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨?_, ?_⟩
  · rw [OneSidedWordStack.evalOneSidedValid_iff_parts]
    have ⟨hwL, htL⟩ := (validL_iff_local (s_depth D).L).mp (s_depth_validL D)
    simp only [guardSpec735, headOkL, headOkR, true_and]
    refine ⟨hwL, rfl, htL, rfl, ?_⟩
    simp [evalOneSidedDfa, dfaSpecR, s_depth, dfaSeed, dfaAcc, toFin48, leafOfTagL,
      seedOfModeLeaf, maskHasBit46, accMaskLo, pow2_23, tagWordStackCount]
    decide
  · simp [s_depth, altL_len D]; omega

private def s_sweep (D : ℕ) : GuardedStackState StackMode TokR TokL :=
  ⟨.mER, [], [(.R001, D)]⟩

private lemma s_sweep_valid (D : ℕ) : evalOneSidedValid guardSpec735 (s_sweep D) = true := by
  rw [OneSidedWordStack.evalOneSidedValid_iff_parts]
  simp only [guardSpec735, headOkL, headOkR, true_and, s_sweep]
  have ⟨hwR, htR⟩ := (validR_iff_local [(.R001, D)]).mp rfl
  refine ⟨rfl, hwR, rfl, htR, ?_⟩
  have hstep : dfaStep 0 (.R001, tagWordStackCount D) = ⟨3, by decide⟩ := by
    unfold dfaStep dfaStepNat tagWordStackCount
    dsimp only
    by_cases hD : D < 4
    · have hm : min D 4 = D := Nat.min_eq_left (by omega)
      simp only [hm, hD, ↓reduceIte]
      rcases (show D = 0 ∨ D = 1 ∨ D = 2 ∨ D = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
    · have hm : min D 4 = 4 := Nat.min_eq_right (by omega)
      simp only [hm, show ¬(4 < 4) by omega, ↓reduceIte]
      cases decide (D % 2 = 0) <;> rfl
  simp [evalOneSidedDfa, dfaSpecR, hstep, dfaSeed, dfaAcc, toFin48, leafOfTagL,
    seedOfModeLeaf, maskHasBit46, accMaskLo, pow2_23]
  decide

private lemma s_sweep_ok (D : ℕ) :
    evalOneSidedValid guardSpec735 (s_sweep D) = true ∧
      ∃ s' n,
        stepStack735 (s_sweep D) = some s' ∧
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
  let s' : GuardedStackState StackMode TokR TokL := ⟨.mER, [(.L011, D)], []⟩
  have hreach : (evalStackCfg735 (s_sweep D)) [tm735]⊢^{5 * (D + 1)} evalStackCfg735 s' := by
    simpa [s_sweep, s', evalStackCfg735, encL_L011, encR_R001, encL_nil, encR_nil] using
      sweep_E_001 (D + 1) default default
  refine ⟨s_sweep_valid D, s', 5 * (D + 1), rfl, by omega, ?_,
    (fun _ h => by cases h), (fun h => by cases h), hreach,
    Or.inr ⟨[(.R001, D)], [], [], rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega⟩⟩
  refine ⟨by omega, 0, 3 * (D + 1), 3 * (D + 1), 0, false, false, ?_, ?_,
    by omega, by omega, by simp [s_sweep, s'],
    fun _ => ⟨Or.inr (by simp [s_sweep, s', gsEffCushionLen, modePfxL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]), rfl⟩,
    by simp, by simp⟩
  · simpa [s_sweep, s', guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
      chu_A specL [] [(.L011, D)] []
  · simpa [s_sweep, s', guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] using
      chu_A specR [(.R001, D)] [] []

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm := by
  refine ⟨StackMode, TokL, TokR, 47, specR, specL, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem,
    modeIsRight587, modePfxR, modePfxL, .R001, .L011,
    by decide, by decide, by decide, audit_specR_word_inj, audit_specL_word_inj,
    audit_modes, ?_,
    audit_valid_modes_587, ?_, fun _ => Iff.rfl, ?_, ?_,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩,
      fun s hs => coalesced_word_R_all (swapLR s) (by rwa [← evalOneSidedValid_587])⟩,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩,
      fun s hs => coalesced_word_L_all (swapLR s) (by rwa [← evalOneSidedValid_587])⟩,
    ?_, one_sided_word_stack_step_sound, ?_, ?_, ?_,
    ⟨s₀_587, init_valid_587, init_compact_587, ?_,
      orbit_growth_witness_587, orbit_nd_growth_witness_587,
      orbit_word_sweep_L_witness_587, orbit_word_sweep_R_witness_587,
      orbit_modes_visited_587⟩⟩
  · obtain ⟨tL, tR, ndL, ndR, lL1, lL5, lR1, lR5, lsum, htL, htR⟩ := audit_toks
    exact ⟨tR, tL, ndR, ndL, lR1, lR5, lL1, lL5, by omega, htR, htL⟩
  · intro s₁ s₂ h1 h2 heq
    have hsw := evalStackCfg_inj (swapLR s₁) (swapLR s₂)
      (by rwa [← evalOneSidedValid_587]) (by rwa [← evalOneSidedValid_587]) (flipCfg587_inj heq)
    rcases s₁ with ⟨m1, r1, l1⟩; rcases s₂ with ⟨m2, r2, l2⟩
    simp only [swapLR, GuardedStackState.mk.injEq] at hsw
    rcases hsw with ⟨rfl, rfl, rfl⟩; rfl
  · intro s hs
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ :=
      valid_frames_all (swapLR s) (by rwa [← evalOneSidedValid_587])
    exact ⟨a2, a1, a4, a3, a6, a5, a8, a7, a10, a9, a12, a11⟩
  · intro s hs n
    have hs_sw : evalOneSidedValid guardSpec735 (swapLR s) = true := by
      rw [← evalOneSidedValid_587]; exact hs
    obtain ⟨ext, hne, hforb⟩ := active_R_trulyNowhereDense (swapLR s) hs_sw n
    refine ⟨ext, hne, fun s' hs' hmatch => ?_⟩
    have hs'_sw : evalOneSidedValid guardSpec735 (swapLR s') = true := by
      rw [← evalOneSidedValid_587]; exact hs'
    exact hforb (swapLR s') hs'_sw hmatch
  · obtain ⟨q_elim, hq⟩ := audit_state_eliminated_587
    exact ⟨q_elim, fun s _ => hq s⟩
  · rw [← tm587_eq_target]
    intro s hs hnone
    have hnone' : stepStack735 (swapLR s) = none := by
      simp only [stepStack, Option.map_eq_none_iff] at hnone; exact hnone
    obtain ⟨nh, ch, hle, hms, hstop⟩ :=
      step_none_halts_canon (swapLR s) (by rwa [← evalOneSidedValid_587]) hnone'
    exact ⟨nh, flipCfg587 ch, hle, multiStep_flip587 nh _ _ hms, step_isNone_flip587 hstop⟩
  · refine ⟨fun D => unswapLR (s_depth D), fun D => ?_⟩
    obtain ⟨hv, hlen⟩ := s_depth_ok D
    exact ⟨by simpa [evalOneSidedValid_587, swapLR, unswapLR] using hv, by simp [unswapLR]; omega⟩
  · rw [← tm587_eq_target]
    refine ⟨fun D => unswapLR (s_sweep D), fun D => ?_⟩
    obtain ⟨hv, s', n, hst, hge, huj, hdirRL, hdirLR, hms, hpop⟩ := s_sweep_ok D
    refine ⟨by simpa [evalOneSidedValid_587, swapLR, unswapLR] using hv,
      unswapLR s', n, by simp [stepStack, swapLR, unswapLR, hst], hge,
      unifiedJBLU_flip huj, ?_, ?_, multiStep_flip587 n _ _ hms, ?_⟩
    · intro h1 h2
      have hb1 : modeIsRight (s_sweep D).mode = false := by
        simpa [modeIsRight587, unswapLR] using h1
      have hb2 : modeIsRight s'.mode = true := by
        simpa [modeIsRight587, unswapLR] using h2
      exact finalStepDir_flip587 (hdirLR hb1 hb2)
    · intro h1 h2
      have hb1 : modeIsRight (s_sweep D).mode = true := by
        simpa [modeIsRight587, unswapLR] using h1
      have hb2 : modeIsRight s'.mode = false := by
        simpa [modeIsRight587, unswapLR] using h2
      exact finalStepDir_flip587 (hdirRL hb1 hb2)
    · rcases hpop with hL | hR
      · exact Or.inr hL
      · exact Or.inl hR
  · rw [← tm587_eq_target]; exact init_reaches_587

end BusyBeaver.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH
