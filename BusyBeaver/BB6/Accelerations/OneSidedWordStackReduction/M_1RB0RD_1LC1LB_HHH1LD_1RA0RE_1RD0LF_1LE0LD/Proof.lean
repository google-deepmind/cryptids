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
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD.SolutionPart0
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD.SolutionPart1
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD.SolutionPart2
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD.SolutionPart3
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD.SolutionPart4

/-!
# Busy Beaver Machine `1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 2, 0 => none
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 3, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

private lemma tm794_eq_target_tm : tm794 = target_tm := by
  funext q b
  match q, b with
  | 0, 0 => rfl | 0, 1 => rfl | 1, 0 => rfl | 1, 1 => rfl
  | 2, 0 => rfl | 2, 1 => rfl | 3, 0 => rfl | 3, 1 => rfl
  | 4, 0 => rfl | 4, 1 => rfl | 5, 0 => rfl | 5, 1 => rfl

private lemma pack_step_sound {s s' : GuardedStackState StackMode TokL TokR}
    (hv : evalOneSidedValid guardSpec s = true)
    (hvL' : validCanonL s'.L = true) (hvR' : validCanonR s'.R = true)
    (hhL' : headOkL s'.mode ((s'.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true)
    (hhR' : headOkR s'.mode ((s'.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true)
    {k : ℕ}
    (hjblu : UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
      (gsEffCushionLen specL (modePfxL s.mode) s.L)
      (gsEffCushionLen specR (modePfxR s.mode) s.R)
      (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
      (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
      s.L s'.L s.R s'.R k)
    (hdir : GSFinalStepDir tm794 (evalStackCfg s) k (if modeIsRight s'.mode then Dir.right else Dir.left))
    (hms : multiStep tm794 (evalStackCfg s) k = some (evalStackCfg s')) :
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
  have hv' : evalOneSidedValid guardSpec s' = true :=
    evalOneSidedValid_of_step hv hjblu.1 hms hdir hvL' hvR' hhL' hhR'
  refine ⟨hv', k, hjblu, ?_, ?_, ?_⟩
  · intro _ hm'
    rw [← tm794_eq_target_tm]
    simpa only [hm', Bool.false_eq_true, ↓reduceIte] using hdir
  · intro _ hm'
    rw [← tm794_eq_target_tm]
    simpa only [hm', ↓reduceIte] using hdir
  · rw [← tm794_eq_target_tm]; exact hms

theorem one_sided_word_stack_step_sound :
    ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' →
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
  rintro ⟨m, L, R⟩ s' hv hs
  have hvL := validCanonL_of_evalOneSidedValid hv
  have hvR := validCanonR_of_evalOneSidedValid hv
  cases m with
  | mDR0 =>
      rcases step_tm_mDR0 L R s' hvL hvR (headOkL_of_evalOneSidedValid hv) hs with
        ⟨hvL', hvR', hhL', hhR', k, hprog, hms⟩
      exact pack_step_sound hv hvL' hvR' hhL' hhR' hprog.1 hprog.2 hms
  | mDR1 =>
      rcases step_tm_mDR1 L R s' hvL hvR hs with
        ⟨hvL', hvR', hhL', hhR', k, hprog, hms⟩
      exact pack_step_sound hv hvL' hvR' hhL' hhR' hprog.1 hprog.2 hms
  | mER =>
      rcases step_tm_mER L R s' hvL hvR hs with
        ⟨hvL', hvR', hhL', hhR', k, hprog, hms⟩
      exact pack_step_sound hv hvL' hvR' hhL' hhR' hprog.1 hprog.2 hms
  | mBL =>
      rcases step_tm_mBL L R s' hvL hvR hs with
        ⟨hvL', hvR', hhL', hhR', k, hprog, hms⟩
      exact pack_step_sound hv hvL' hvR' hhL' hhR' hprog.1 hprog.2 hms
  | mCL =>
      rcases step_tm_mCL L R s' hvL hvR hs with
        ⟨hvL', hvR', hhL', hhR', k, hprog, hms⟩
      exact pack_step_sound hv hvL' hvR' hhL' hhR' hprog.1 hprog.2 hms
  | mFL =>
      have hRne : ∀ d Ls, L = (.L1, d + 1) :: Ls → R ≠ [] := by
        intro d Ls hL; subst hL; exact mFL_R_ne_nil_of_L1_succ hv
      have hR_not_R1 : ∀ d Rs, R ≠ (.R1, d) :: Rs := by
        intro d Rs hR; subst hR; exact mFL_R_ne_R1 hv
      rcases step_tm_mFL L R s' hvL hvR hRne hR_not_R1 hs with
        ⟨hvL', hvR', hhL', hhR', k, hprog, hms⟩
      exact pack_step_sound hv hvL' hvR' hhL' hhR' hprog.1 hprog.2 hms

theorem one_sided_word_stack_halt_sound :
    ∀ s : GuardedStackState StackMode TokL TokR,
      evalOneSidedValid guardSpec s = true → stepStack s = none →
      ∃ n_h cfg_h, n_h ≤ 64 ∧
        ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧
        (step target_tm cfg_h).isNone = true := by
  intro s hv hnone
  rw [← tm794_eq_target_tm]
  refine one_sided_word_stack_halt_sound_core s
    (validCanonL_of_evalOneSidedValid hv)
    (validCanonR_of_evalOneSidedValid hv)
    ?_ hnone
  intro hm d Rs hR
  rcases s with ⟨m, L, R⟩
  dsimp at hm hR
  subst hm; subst hR
  exact mFL_R_ne_R1 hv

theorem init_reaches_one_sided_word_stack_system :
    (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  rw [← tm794_eq_target_tm]
  exact init_reaches_tm794

theorem audit_unbounded_sweep :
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
            GSFinalStepDir target_tm (evalStackCfg (s_sweep D)) n Dir.left) ∧
          (modeIsRight (s_sweep D).mode = false → modeIsRight s'.mode = true →
            GSFinalStepDir target_tm (evalStackCfg (s_sweep D)) n Dir.right) ∧
          ((evalStackCfg (s_sweep D)) [target_tm]⊢^{n} evalStackCfg s') ∧
          ((∃ u pfx rest,
              (s_sweep D).L = u ++ rest ∧ s'.L = pfx ++ rest ∧
              D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
           (∃ u pfx rest,
              (s_sweep D).R = u ++ rest ∧ s'.R = pfx ++ rest ∧
              D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u)) := by
  refine ⟨sSweep, fun D => ?_⟩
  let s' : GuardedStackState StackMode TokL TokR := ⟨.mDR0, [(.L01, D + 1)], []⟩
  have hms_tm : (evalStackCfg (sSweep D)) [tm794]⊢^{2 * (D + 1)} evalStackCfg s' := by
    have hsw := sweep_mDR_01 (D + 1) (encGuardedHalf specL [(.L01, 0)]) (default : ListBlank (Fin 2))
    have hpow : (([0, 1] : List (Fin 2)) ^ (D + 1)) +> encGuardedHalf specL [(.L01, 0)] =
        encGuardedHalf specL [(.L01, D + 1)] := by
      simp only [encL_L01, encL_nil, ← append_assoc_lb, ← list_pow_add]
    simpa only [evalStackCfg, sSweep, s', encR_R01, encR_nil, hpow] using hsw
  have hdir_tm : GSFinalStepDir tm794 (evalStackCfg (sSweep D)) (2 * (D + 1)) Dir.right := by
    simpa only [evalStackCfg, sSweep, encR_R01, encR_nil] using
      sweep_mDR_01_dir D (encGuardedHalf specL [(.L01, 0)]) (default : ListBlank (Fin 2))
  have huL : HalfUpdate specL [(.L01, 0)] [(.L01, D + 1)] 2 (2 * (D + 2)) false :=
    Or.inl ⟨[(.L01, 0)], [(.L01, D + 1)], [], rfl, rfl,
      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01],
      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01],
      rfl⟩
  have huR : HalfUpdate specR [(.R01, D)] [] (2 * (D + 1)) 0 false :=
    Or.inl ⟨[(.R01, D)], [], [], rfl, rfl,
      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01],
      rfl, rfl⟩
  have hprog : StepProgress794 (sSweep D) s' (2 * (D + 1)) :=
    jblu_same_R (s := sSweep D) (s' := s') rfl rfl (by omega) huL huR
      (Or.inr (by simp [sSweep, s', effCushionL_eq, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01]))
      (fun h => by cases h) (by omega) (by omega) hdir_tm
  refine ⟨sSweep_valid D, s', 2 * (D + 1), sSweep_step D, by omega, hprog.1,
    fun _ h => by simp [s', modeIsRight] at h,
    fun h _ => by simp [sSweep, modeIsRight] at h,
    ?_, Or.inr (sSweep_popR D)⟩
  rw [← tm794_eq_target_tm]; exact hms_tm

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm :=
  ⟨StackMode, TokL, TokR, 38, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .L01, .R01,
    by decide, by decide, by decide, specL_word_inj, specR_word_inj,
    audit_modes, audit_toks, audit_modes_valid, evalStackCfg_inj,
    fun _ => Iff.rfl, audit_frame_hygiene,
    left_truly_nowhere_dense,
    coalesced_word_L_valid, coalesced_word_R_valid,
    audit_state_eliminated,
    one_sided_word_stack_step_sound,
    one_sided_word_stack_halt_sound,
    audit_unbounded_depth,
    audit_unbounded_sweep,
    s₀, valid_s₀, by decide,
    init_reaches_one_sided_word_stack_system,
    orbit_growth_witness,
    orbit_nd_growth_L_witness,
    orbit_word_sweep_L_witness,
    orbit_word_sweep_R_witness,
    orbit_modes_visited⟩

end BusyBeaver.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD
