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
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0RF_1LC1LF_1RD1LC_HHH1RE_0RC1RF_1RA0LB.SolutionPart0
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0RF_1LC1LF_1RD1LC_HHH1RE_0RC1RF_1RA0LB.SolutionPart1
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0RF_1LC1LF_1RD1LC_HHH1RE_0RC1RF_1RA0LB.SolutionPart2

/-!
# Busy Beaver Machine `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RF_1LC1LF_1RD1LC_HHH1RE_0RC1RF_1RA0LB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 0 => none
  | 3, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

private theorem target_tm_eq_204 : target_tm = target_tm_204 := by
  funext q b
  rcases q with ⟨qv, hq⟩; rcases b with ⟨bv, hb⟩
  match qv, hq, bv, hb with
  | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ | 2, _, 0, _ | 2, _, 1, _
  | 3, _, 0, _ | 3, _, 1, _ | 4, _, 0, _ | 4, _, 1, _ | 5, _, 0, _ | 5, _, 1, _ => rfl

private def start204 : GuardedStackState StackMode TokL TokR := ⟨.mCL, [(.w10, 0)], [(.t1, 0)]⟩

private def s204_1 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.o1, 0), (.w10, 0)], [(.t1, 0)]⟩
private def s204_2 : GuardedStackState StackMode TokL TokR := ⟨.mAR, [(.o1, 2), (.w10, 0)], []⟩
private def s204_6 : GuardedStackState StackMode TokL TokR := ⟨.mBL, [(.o1, 1), (.w10, 0)], [(.t01, 0), (.t1, 1)]⟩
private def s204_14 : GuardedStackState StackMode TokL TokR := ⟨.mCL, [(.o1, 0), (.w10, 0), (.o1, 3), (.w10, 1)], [(.t1, 0)]⟩
private def s204_20 : GuardedStackState StackMode TokL TokR := ⟨.mAR, [(.w10, 3), (.o1, 2), (.w10, 0)], []⟩
private def s204_55 : GuardedStackState StackMode TokL TokR := ⟨.mCL, [(.w10, 3)], [(.t1, 8), (.t01, 1)]⟩
private def s204_56 : GuardedStackState StackMode TokL TokR := ⟨.mCL, [], [(.t1, 0), (.t01, 4), (.t1, 1), (.t01, 0), (.t1, 1), (.t01, 1)]⟩
private def s204_57 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.o1, 0), (.w10, 0)], [(.t01, 4), (.t1, 1), (.t01, 0), (.t1, 1), (.t01, 1)]⟩
private def s204_58 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.o1, 10), (.w10, 0)], [(.t1, 1), (.t01, 0), (.t1, 1), (.t01, 1)]⟩
private def s204_61 : GuardedStackState StackMode TokL TokR := ⟨.mAR, [(.w10, 0)], [(.t1, 0), (.t01, 5), (.t0, 0), (.t01, 0), (.t1, 1), (.t01, 1)]⟩
private def s204_69 : GuardedStackState StackMode TokL TokR := ⟨.mAR, [(.w10, 2), (.o1, 4), (.w10, 6)], []⟩

private theorem iter_204_1 : iterGuardedStack stepStack 1 start204 = some s204_1 := rfl
private theorem iter_204_2 : iterGuardedStack stepStack 2 start204 = some s204_2 := rfl
private theorem iter_204_6 : iterGuardedStack stepStack 6 start204 = some s204_6 := rfl
private theorem iter_204_14 : iterGuardedStack stepStack 14 start204 = some s204_14 := rfl
private theorem iter_204_20 : iterGuardedStack stepStack 20 start204 = some s204_20 := rfl
private theorem iter_204_55 : iterGuardedStack stepStack 55 start204 = some s204_55 := rfl
private theorem step_204_55 : stepStack s204_55 = some s204_56 := rfl
private theorem iter_204_57 : iterGuardedStack stepStack 57 start204 = some s204_57 := rfl
private theorem step_204_57 : stepStack s204_57 = some s204_58 := rfl
private theorem iter_204_61 : iterGuardedStack stepStack 61 start204 = some s204_61 := rfl
private theorem iter_204_69 : iterGuardedStack stepStack 69 start204 = some s204_69 := rfl

private def mkDepthL : ℕ → List (TokL × ℕ)
  | 0 => []
  | 1 => [(.w10, 0)]
  | n + 2 =>
      match mkDepthL n with
      | [] => [(.o1, 0), (.w10, 0)]
      | (.o1, d) :: xs => (.o1, 0) :: (.w10, 0) :: (.o1, d) :: xs
      | (.w10, d) :: xs => (.w10, 0) :: (.o1, 0) :: (.w10, d) :: xs

private theorem mkDepthL_ok : ∀ n : ℕ, validL (mkDepthL n) = true ∧ n ≤ (mkDepthL n).length
  | 0 => ⟨rfl, Nat.le_refl 0⟩
  | 1 => ⟨rfl, by decide⟩
  | n + 2 => by
      rcases mkDepthL_ok n with ⟨hv, hlen⟩
      unfold mkDepthL
      cases hm : mkDepthL n with
      | nil =>
          rw [hm] at hlen; simp at hlen ⊢; exact ⟨rfl, by omega⟩
      | cons x xs =>
          rw [hm] at hv hlen
          rcases x with ⟨t, d⟩
          cases t with
          | o1 => exact ⟨hv, by simp at hlen ⊢; omega⟩
          | w10 => exact ⟨hv, by simp at hlen ⊢; omega⟩

private theorem init_blank_eq : (init [] : Cfg (Fin 2) (Fin 6)) =
    ⟨some 0, ⟨0, default, default⟩⟩ := rfl

private theorem init_reaches_204 : (init []) [target_tm]⊢⁺ evalCfg204 start204 := by
  refine ⟨2, by omega, ?_⟩
  rw [init_blank_eq]
  change multiStep target_tm ⟨some 0, ⟨0, default, default⟩⟩ 2 =
    some (((1 : Fin 2) >> (0 : Fin 2) >> default) <{{(2 : Fin 6)}} ((1 : Fin 2) >> default))
  rw [zero_cons_default_fin2]
  simp [multiStep, Function.iterate_succ_apply',
    step, target_tm, Tape.write, Tape.move, head_default_fin2, tail_default_fin2]

private theorem sweep_unbounded_204 (D : ℕ) :
    evalOneSidedValid guardSpec ⟨.mER, [], [(.t01, D)]⟩ = true ∧
    ∃ s' n,
      stepStack ⟨.mER, [], [(.t01, D)]⟩ = some s' ∧
      D + 1 ≤ n ∧
      UnifiedJBLU specL specR (modeIsRight .mER) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mER) [])
        (gsEffCushionLen specR (modePfxR .mER) [(.t01, D)])
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        [] s'.L [(.t01, D)] s'.R n ∧
      (modeIsRight .mER = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalCfg204 ⟨.mER, [], [(.t01, D)]⟩) n Dir.left) ∧
      (modeIsRight .mER = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalCfg204 ⟨.mER, [], [(.t01, D)]⟩) n Dir.right) ∧
      ((evalCfg204 ⟨.mER, [], [(.t01, D)]⟩) [target_tm]⊢^{n} evalCfg204 s') ∧
      ((∃ u pfx rest,
          ([] : List (TokL × ℕ)) = u ++ rest ∧ s'.L = pfx ++ rest ∧
          D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
       (∃ u pfx rest,
          [(.t01, D)] = u ++ rest ∧ s'.R = pfx ++ rest ∧
          D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u)) := by
  refine ⟨rfl, ⟨.mER, bumpL (2 * (D + 1)) [], []⟩, 4 * (D + 1), rfl, by omega, ?_,
    fun _ h => Bool.noConfusion h, fun h => Bool.noConfusion h, ?_, ?_⟩
  · have hL := half_bumpL (2 * (D + 1)) []
    rcases hL with ⟨wrL, hwrL, hhL⟩
    have hbL := bitLen_bumpL (2 * (D + 1)) []
    have hhR : HalfUpdate specR [(.t01, D)] [] (2 * (D + 1)) 0 false := by
      refine Or.inl ⟨[(.t01, D)], [], [], rfl, rfl, ?_, rfl, rfl⟩
      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t01]
    exact ⟨by omega, 0, wrL, 2 * (D + 1), 0, false, false, half_to_live hhL, hhR,
      by omega, by omega, fun ⟨⟨hc, _⟩, _⟩ => Bool.noConfusion hc,
      fun _ => ⟨Or.inr (by simp only [gsEffCushionLen_L_zero]; omega), rfl⟩,
      Bool.noConfusion, Bool.noConfusion⟩
  · rw [target_tm_eq_204]
    change multiStep target_tm_204
      (default {{(4 : Fin 6)}}> encGuardedHalf specR [(.t01, D)]) (4 * (D + 1)) =
      some (encGuardedHalf specL (bumpL (2 * (D + 1)) []) {{(4 : Fin 6)}}> default)
    rw [encR_t01, encL_bumpL]
    exact (phase_mER_sweep1_dir D default default).2.1
  · refine Or.inr ⟨[(.t01, D)], [], [], rfl, rfl, ?_⟩
    simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t01]; omega

theorem one_sided_word_stack_step_sound
    (s s' : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) (hs : stepStack s = some s') :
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
  rw [target_tm_eq_204]
  exact step_sound_204 s s' hv hs

private def witness204 : OneSidedWordStack.OneSidedWordStackWitness target_tm where
  StackMode := StackMode
  TokL := TokL
  TokR := TokR
  ndDfaStates := 0
  specL := specL
  specR := specR
  guard := guardSpec
  evalStackCfg := evalStackCfg
  stepStack := stepStack
  IsInOneSidedWordStackSystem := IsInOneSidedWordStackSystem
  modeIsRight := modeIsRight
  modePfxL := modePfxL
  modePfxR := modePfxR
  tL := .w10
  tR := .t01
  ndDfaStates_le := by decide
  baseL_le := by decide
  baseR_le := by decide
  wordL_inj := fun a b h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  wordR_inj := fun a b h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  modes := [.mCL, .mBL, .mAR, .mER]
  modes_nodup := by decide
  modes_pos := by decide
  modes_le := by decide
  modes_mem := fun m => by cases m <;> decide
  toksL := [.o1, .w10]
  toksR := [.t1, .t01, .t0]
  toksL_nodup := by decide
  toksR_nodup := by decide
  toksL_pos := by decide
  toksL_le := by decide
  toksR_pos := by decide
  toksR_le := by decide
  toks_sum_ge := by decide
  toksL_wf := fun t => by
    cases t with
    | o1 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun h => by simp [specL] at h⟩
    | w10 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun _ => ⟨1, by decide, 0, by decide, by decide⟩⟩
  toksR_wf := fun t => by
    cases t with
    | t1 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun h => by simp [specR] at h⟩
    | t01 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
    | t0 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun h => by simp [specR] at h⟩
  valid_modes := fun m => by
    cases m with
    | mCL => exact ⟨2, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
    | mBL => exact ⟨1, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
    | mAR => exact ⟨0, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
    | mER => exact ⟨4, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  eval_injective := fun s₁ s₂ h1 h2 heq => by
    rw [evalOneSidedValid_iff_validState] at h1 h2
    exact evalCfg204_inj s₁ s₂ h1 h2 heq
  in_system_iff := fun _ => Iff.rfl
  valid_frames := fun s hv => by
    rw [evalOneSidedValid_iff_validState] at hv
    simp only [validState, Bool.and_eq_true] at hv
    have hL := validL_frames_live s.L hv.1
    have hR := validR_frames_live s.R hv.2
    exact ⟨hL.1, hR.1, hL.2.1, hR.2.1, hL.2.2.1, hR.2.2.1, hL.2.2.2.1, hR.2.2.2.1,
      hL.2.2.2.2.1, hR.2.2.2.2.1, hL.2.2.2.2.2, hR.2.2.2.2.2⟩
  nowhere_dense_nd := active_L_truly_nowhere_dense
  coalesced_word_L := ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩,
    fun s _ => validL_coalesced_live s.L⟩
  coalesced_word_R := ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩,
    fun s hv => by
      rw [evalOneSidedValid_iff_validState] at hv
      simp only [validState, Bool.and_eq_true] at hv
      exact validR_coalesced_live s.R hv.2⟩
  state_eliminated := ⟨3, fun s _ => by
    rcases s with ⟨m, L, R⟩; cases m <;> simp [evalStackCfg, evalCfg204]⟩
  step_sound := one_sided_word_stack_step_sound
  step_none_halts := fun s hv hn => by
    rw [target_tm_eq_204]
    exact step_none_halts_204 s hv hn
  s_depth := fun D => ⟨.mCL, mkDepthL D, []⟩
  depth_unbounded := fun D => by
    rcases mkDepthL_ok D with ⟨hv, hlen⟩
    refine ⟨?_, by simp; omega⟩
    rw [evalOneSidedValid_iff_validState]
    simp [validState, hv, validR]
  s_sweep := fun D => ⟨.mER, [], [(.t01, D)]⟩
  sweep_unbounded := sweep_unbounded_204
  s₀ := start204
  init_valid := rfl
  init_compact := by decide
  init_reaches := init_reaches_204
  orbit_growth := ⟨14, 61, s204_14, s204_61, by decide, by decide, by decide,
    iter_204_14, iter_204_61, by decide, by decide, by decide⟩
  orbit_nd_growth := ⟨20, 69, s204_20, s204_69, by decide, by decide, by decide,
    iter_204_20, iter_204_69, by decide, by decide, by decide⟩
  orbit_word_sweep_L := ⟨55, s204_55, s204_56, by decide, iter_204_55, step_204_55,
    3, [], rfl, by decide, ⟨(.w10, 3), rfl⟩⟩
  orbit_word_sweep_R := ⟨57, s204_57, s204_58, by decide, iter_204_57, step_204_57,
    4, [(.t1, 1), (.t01, 0), (.t1, 1), (.t01, 1)], rfl, by decide, ⟨(.t01, 4), rfl⟩⟩
  modes_visited := fun m => by
    cases m with
    | mCL => exact ⟨0, start204, by decide, rfl, rfl⟩
    | mER => exact ⟨1, s204_1, by decide, iter_204_1, rfl⟩
    | mAR => exact ⟨2, s204_2, by decide, iter_204_2, rfl⟩
    | mBL => exact ⟨6, s204_6, by decide, iter_204_6, rfl⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm :=
  witness204.toHasOneSidedWordStackReduction

end BusyBeaver.M_1RB0RF_1LC1LF_1RD1LC_HHH1RE_0RC1RF_1RA0LB
