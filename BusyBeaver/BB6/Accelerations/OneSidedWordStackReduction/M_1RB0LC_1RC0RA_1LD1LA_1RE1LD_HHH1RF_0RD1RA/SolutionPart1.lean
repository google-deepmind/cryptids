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
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA.SolutionPart0

/-!
# Holdout `797:#626 / 608:#472` (`1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA`): `SolutionPart1` (`part1_sweep`)

Disjoint inductive sweep shard lifting:
1. Active-side `IsTrulyNowhereDenseFamily` (`NoFactor [0, 0, 1]` on `.leftSide`).
2. All 4 mode soundness theorems (`step_sound_mCL/mBL/mAR/mER`) + 12-step fused `mCL (w10, 3)` sweep.
3. Complete `evalOneSidedValid` preservation, `UnifiedJBLU`, `GSFinalStepDir`, `step_sound_204/626`, and `step_none_halts_204/626`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA

/-! ### Active-side `IsTrulyNowhereDenseFamily` on `L` (`NoFactor [0, 0, 1]` for ALL `L`!) -/
private theorem no_001_rep1 (t : ListBlank (Fin 2))
    (ht : ∀ i, ¬ (t.nth i = 0 ∧ t.nth (i + 1) = 0 ∧ t.nth (i + 2) = 1)) :
    ∀ k i, ¬ ((rep1 k t).nth i = 0 ∧ (rep1 k t).nth (i + 1) = 0 ∧ (rep1 k t).nth (i + 2) = 1) := by
  intro k
  induction k with
  | zero => exact ht
  | succ m ih =>
      intro i
      match i with
      | 0 =>
          rintro ⟨h0, _, _⟩
          rw [rep1, nth_cons_zero] at h0; exact absurd h0 (by decide)
      | j + 1 =>
          rintro ⟨h0, h1, h2⟩
          rw [rep1, nth_cons_succ] at h0 h1 h2
          exact ih j ⟨h0, h1, h2⟩
private theorem no_001_rep10 (t : ListBlank (Fin 2))
    (ht : ∀ i, ¬ (t.nth i = 0 ∧ t.nth (i + 1) = 0 ∧ t.nth (i + 2) = 1)) :
    (t.nth 0 = 0 → t.nth 1 ≠ 1) →
    ∀ k i, ¬ ((rep10 k t).nth i = 0 ∧ (rep10 k t).nth (i + 1) = 0 ∧ (rep10 k t).nth (i + 2) = 1) := by
  intro hbd k
  induction k with
  | zero => exact ht
  | succ m ih =>
      intro i
      match i with
      | 0 =>
          rintro ⟨h0, _, _⟩
          rw [rep10, nth_cons_zero] at h0; exact absurd h0 (by decide)
      | 1 =>
          rintro ⟨_, h1, h2⟩
          rw [rep10, nth_cons_succ, nth_cons_succ] at h1 h2
          cases m with
          | zero => exact hbd h1 h2
          | succ m' =>
              rw [rep10, nth_cons_zero] at h1
              exact absurd h1 (by decide)
      | j + 2 =>
          rintro ⟨h0, h1, h2⟩
          rw [rep10, nth_cons_succ, nth_cons_succ] at h0 h1 h2
          exact ih j ⟨h0, h1, h2⟩
private theorem encL_head_if_nonempty : ∀ (L : List (TokL × ℕ)),
    L ≠ [] → (encGuardedHalf specL L).nth 0 = 1
  | [], h => absurd rfl h
  | (.o1, d) :: r, _ => by rw [encL_o1, rep1, nth_cons_zero]
  | (.w10, d) :: r, _ => by rw [encL_w10, rep10, nth_cons_zero]
private theorem encL_no_001 : ∀ (L : List (TokL × ℕ)) (i : ℕ),
    ¬ ((encGuardedHalf specL L).nth i = 0 ∧
       (encGuardedHalf specL L).nth (i + 1) = 0 ∧
       (encGuardedHalf specL L).nth (i + 2) = 1)
  | [], i => by
      rintro ⟨_, _, h2⟩
      change (default : ListBlank (Fin 2)).nth (i + 2) = 1 at h2
      rw [nth_default] at h2; exact absurd h2 (by decide)
  | (.o1, d) :: r, i => by
      rw [encL_o1]
      exact no_001_rep1 (encGuardedHalf specL r) (encL_no_001 r) (d + 1) i
  | (.w10, d) :: r, i => by
      rw [encL_w10]
      refine no_001_rep10 (encGuardedHalf specL r) (encL_no_001 r) ?_ (d + 1) i
      cases r with
        | nil =>
            intro _ h1
            change (default : ListBlank (Fin 2)).nth 1 = 1 at h1
            rw [nth_default] at h1; exact absurd h1 (by decide)
        | cons x xs =>
            intro h0
            have h1 := encL_head_if_nonempty (x :: xs) (List.cons_ne_nil _ _)
            rw [h1] at h0; exact absurd h0 (by decide)
theorem active_L_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s : GuardedStackState StackMode TokL TokR => evalOneSidedValid guardSpec s = true)
      (fun s => encGuardedHalf specL s.L) := by
  intro _ _ n
  refine ⟨[0, 0, 1], by decide, fun s' _ ⟨_, hext⟩ => ?_⟩
  exact encL_no_001 s'.L n ⟨hext 0 (by decide), hext 1 (by decide), hext 2 (by decide)⟩
/-! ## Section 7: Per-StackMode `step_sound` (`validState` + `SignedDirectedUnifiedJBLUGLC` + `ReachesInLastDir`) & `step_none_halts` -/
private theorem fused_mCL_nil_3 (_l_unused : Unit := ()) (r : ListBlank (Fin 2)) :
    ReachesInLastDir 8 Dir.right
      ((default : ListBlank (Fin 2)) <{{(2 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r))
      (((1 : Fin 2) >> (0 : Fin 2) >> default) {{(0 : Fin 6)}}>
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  have h1 := (step_mCL_nil_zero ((1 : Fin 2) >> (1 : Fin 2) >> r)).2.1
  have h2 := (step_mER_11 ((1 : Fin 2) >> (1 : Fin 2) >> default) r).2.1
  have h3 := (step_mBL_two ((1 : Fin 2) >> default) ((0 : Fin 2) >> r)).2.1
  have h4 := step_mBL_zero default ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)
  have h12 := multiStep_add target_tm_204 2 2 _ _ _ h1 h2
  have h123 : multiStep target_tm_204
      ((default : ListBlank (Fin 2)) <{{(2 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) 6 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> default) <{{(1 : Fin 6)}}
        ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
    have ht := multiStep_add target_tm_204 4 2 _ _ _ h12 h3
    rw [zero_cons_default_fin2]
    exact ht
  have hres := rld_trans h123 h4
  rw [zero_cons_default_fin2]
  exact hres
private theorem mk_jblu_flip_L_to_R {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {rdL wrL rdR wrR n : ℕ} {peelL peelR : Bool}
    (hn : 1 ≤ n)
    (hL : HalfUpdateGLC specL L L' rdL wrL peelL)
    (hR : HalfUpdateGLC specR R R' rdR wrR peelR)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hnp : ¬ (peelL = true ∧ peelR = true))
    (hpL : peelL = true → guardedStackBitLen specL L + guardedStackBitLen specR R ≤
        guardedStackBitLen specL L' + guardedStackBitLen specR R')
    (hpR : peelR = true → guardedStackBitLen specR R < guardedStackBitLen specR R') :
    SignedDirectedUnifiedJBLUGLC specL specR false true 0 0 0 0 L L' R R' n := by
  refine ⟨hn, rdL, wrL, rdR, wrR, peelL, peelR, hL, hR, hrd, hwr, hnp,
    Bool.noConfusion, ?_, ?_⟩
  · intro h; right; refine ⟨rfl, rfl, ?_⟩; simpa using hpL h
  · intro h; left; simpa using hpR h
private theorem mk_jblu_flip_R_to_L {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {rdL wrL rdR wrR n : ℕ} {peelL peelR : Bool}
    (hn : 1 ≤ n)
    (hL : HalfUpdateGLC specL L L' rdL wrL peelL)
    (hR : HalfUpdateGLC specR R R' rdR wrR peelR)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hnp : ¬ (peelL = true ∧ peelR = true))
    (hpL : peelL = true → guardedStackBitLen specL L < guardedStackBitLen specL L')
    (hpR : peelR = true → guardedStackBitLen specL L + guardedStackBitLen specR R ≤
        guardedStackBitLen specL L' + guardedStackBitLen specR R') :
    SignedDirectedUnifiedJBLUGLC specL specR true false 0 0 0 0 L L' R R' n := by
  refine ⟨hn, rdL, wrL, rdR, wrR, peelL, peelR, hL, hR, hrd, hwr, hnp,
    Bool.noConfusion, ?_, ?_⟩
  · intro h; left; simpa using hpL h
  · intro h; right; refine ⟨rfl, rfl, ?_⟩; simpa using hpR h
private theorem mk_jblu_same_L {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {rdL wrL rdR wrR n : ℕ}
    (hn : 1 ≤ n)
    (hL : HalfUpdateGLC specL L L' rdL wrL false)
    (hR : HalfUpdateGLC specR R R' rdR wrR false)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hmono : guardedStackBitLen specR R ≤ guardedStackBitLen specR R') :
    SignedDirectedUnifiedJBLUGLC specL specR false false 0 0 0 0 L L' R R' n :=
  ⟨hn, rdL, wrL, rdR, wrR, false, false, hL, hR, hrd, hwr, by decide,
    fun _ => ⟨by simpa using hmono, rfl⟩, Bool.noConfusion, Bool.noConfusion⟩
private theorem mk_jblu_same_R {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {rdL wrL rdR wrR n : ℕ}
    (hn : 1 ≤ n)
    (hL : HalfUpdateGLC specL L L' rdL wrL false)
    (hR : HalfUpdateGLC specR R R' rdR wrR false)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hmono : guardedStackBitLen specL L ≤ guardedStackBitLen specL L') :
    SignedDirectedUnifiedJBLUGLC specL specR true true 0 0 0 0 L L' R R' n :=
  ⟨hn, rdL, wrL, rdR, wrR, false, false, hL, hR, hrd, hwr, by decide,
    fun _ => ⟨by simpa using hmono, rfl⟩, Bool.noConfusion, Bool.noConfusion⟩
private theorem pack_sound {m m' : StackMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)} {k : ℕ}
    (hv' : validState ⟨m', L', R'⟩ = true)
    (hj : SignedDirectedUnifiedJBLUGLC specL specR
      (modeIsRight m) (modeIsRight m') 0 0 0 0 L L' R R' k)
    (hr : ReachesInLastDir k (if modeIsRight m' then Dir.right else Dir.left)
      (evalCfg204 ⟨m, L, R⟩) (evalCfg204 ⟨m', L', R'⟩)) :
    validState ⟨m', L', R'⟩ = true ∧ ∃ k_step,
      SignedDirectedUnifiedJBLUGLC specL specR
        (modeIsRight m) (modeIsRight m') 0 0 0 0 L L' R R' k_step ∧
      multiStep target_tm_204 (evalCfg204 ⟨m, L, R⟩) k_step = some (evalCfg204 ⟨m', L', R'⟩) ∧
      GSFinalStepDir target_tm_204 (evalCfg204 ⟨m, L, R⟩) k_step
        (if modeIsRight m' then Dir.right else Dir.left) :=
  ⟨hv', k, hj, hr.2.1, hr.2.2⟩
private theorem step_sound_mCL (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvL : validL L = true) (hvR : validR R = true)
    (hs : stepMacroOrig ⟨.mCL, L, R⟩ = some s') :
    validState s' = true ∧ ∃ k_step,
      SignedDirectedUnifiedJBLUGLC specL specR (modeIsRight .mCL) (modeIsRight s'.mode)
        0 0 0 0 L s'.L R s'.R k_step ∧
      multiStep target_tm_204 (evalCfg204 ⟨.mCL, L, R⟩) k_step = some (evalCfg204 s') ∧
      GSFinalStepDir target_tm_204 (evalCfg204 ⟨.mCL, L, R⟩) k_step
        (if modeIsRight s'.mode then Dir.right else Dir.left) := by
  match L with
  | [] =>
      match R with
      | [] => simp [stepMacroOrig] at hs
      | (.t01, _) :: _ => simp [stepMacroOrig] at hs
      | (.t0, _) :: _ => simp [stepMacroOrig] at hs
      | (.t1, 0) :: rR =>
          simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
          have hvr : validR rR = true := validR_tail hvR
          refine pack_sound (k := 2) ?_ ?_ ?_
          · simp [validState, validL, hvr]
          · exact mk_jblu_flip_L_to_R (by omega)
              (Or.inl ⟨[], [(.o1, 0), (.w10, 0)], [], rfl, rfl, by simp, (rfl : 0 = _),
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1, guardedFrameBitLen_L_w10]; rfl, rfl⟩)
              (Or.inl ⟨[(.t1, 0)], [], rR, rfl, rfl, by simp,
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; rfl, (rfl : 0 = _), rfl⟩)
              (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
          · change ReachesInLastDir 2 Dir.right
              ((default : ListBlank (Fin 2)) <{{(2 : Fin 6)}} encGuardedHalf specR ((.t1, 0) :: rR))
              (encGuardedHalf specL [(.o1, 0), (.w10, 0)] {{(4 : Fin 6)}}> encGuardedHalf specR rR)
            rw [encR_t1, rep1, rep1, encL_o1, rep1, rep1, encL_w10, rep10, rep10]
            simpa [encL_nil, zero_cons_default_fin2] using step_mCL_nil_zero (encGuardedHalf specR rR)
      | (.t1, 1) :: rR =>
          simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
          have hvr : validR ((.t1, 0) :: rR) = true := by
            cases rR with | nil => rfl | cons x xs => rcases x with ⟨t, _⟩; cases t <;> (simp only [validR] at hvR ⊢; first | cases hvR | exact hvR)
          refine pack_sound (k := 2) ?_ ?_ ?_
          · simp [validState, validL, hvr]
          · exact mk_jblu_flip_L_to_R (by omega)
              (Or.inl ⟨[], [(.o1, 0), (.w10, 0)], [], rfl, rfl, by simp, (rfl : 0 = _),
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1, guardedFrameBitLen_L_w10]; rfl, rfl⟩)
              (Or.inl ⟨[(.t1, 1)], [(.t1, 0)], rR, rfl, rfl, by simp,
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; rfl,
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; rfl, rfl⟩)
              (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
          · change ReachesInLastDir 2 Dir.right
              ((default : ListBlank (Fin 2)) <{{(2 : Fin 6)}} encGuardedHalf specR ((.t1, 1) :: rR))
              (encGuardedHalf specL [(.o1, 0), (.w10, 0)] {{(4 : Fin 6)}}> encGuardedHalf specR ((.t1, 0) :: rR))
            rw [encR_t1, encR_t1, encL_o1, encL_w10]
            simpa [rep1, rep10, encL_nil, zero_cons_default_fin2] using
              step_mCL_nil_zero ((1 : Fin 2) >> encGuardedHalf specR rR)
      | (.t1, 2) :: rR =>
          simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
          have hvr : validR rR = true := validR_tail hvR
          have hvr0 : validR (push0R rR) = true := validR_push0R hvr
          have hv_t01 : validR (pushT01 1 (push0R rR)) = true := validR_pushT01 1 hvr0
          have hvR' : validR ((.t1, 0) :: pushT01 1 (push0R rR)) = true := by
            rw [show push0R rR = push0R rR from rfl] at hv_t01 ⊢
            cases hp : push0R rR with
            | nil => rfl
            | cons x xs =>
                rw [hp] at hv_t01
                rcases x with ⟨t, d⟩
                cases t <;> exact hv_t01
          have hv1r : validR ((.t1, 0) :: rR) = true := by
            cases rR with | nil => rfl | cons x xs => rcases x with ⟨t, _⟩; cases t <;> (simp only [validR] at hvR ⊢; first | cases hvR | exact hvR)
          refine pack_sound (k := 8) ?_ ?_ ?_
          · simp [validState, validL, hvR']
          · rcases half_push0R_after_t1 hv1r with ⟨wr0, hwr0, hh0⟩
            have hR : ∃ wrR, wrR ≤ 4 ∧
                HalfUpdateGLC specR ((.t1, 2) :: rR) ((.t1, 0) :: pushT01 1 (push0R rR)) 3 wrR false := by
              cases rR with
              | nil =>
                  refine ⟨3, by omega, Or.inl ⟨[(.t1, 2)], [(.t1, 0), (.t01, 0)], [], rfl, rfl, by simp,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01], rfl⟩⟩
              | cons x xs =>
                  rcases x with ⟨t, dm⟩
                  cases t with
                  | t1 => simp [validR] at hvR
                  | t01 =>
                      refine ⟨4, by omega, Or.inl ⟨[(.t1, 2)], [(.t1, 0), (.t01, 0), (.t0, 0)],
                        (.t01, dm) :: xs, rfl, rfl, by simp,
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01, guardedFrameBitLen_R_t0], rfl⟩⟩
                  | t0 =>
                      refine ⟨4, by omega, Or.inr ⟨[(.t1, 2)], [(.t1, 0), (.t01, 0)], .t0, dm, dm + 1, xs,
                        rfl, rfl, by decide, by simp,
                        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; simp [specR],
                        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01]; simp [specR],
                        by simp⟩⟩
            rcases hR with ⟨wrR, hwrR, hhR⟩
            exact mk_jblu_flip_L_to_R (by omega)
              (Or.inl ⟨[], [(.w10, 0)], [], rfl, rfl, by simp, (rfl : 0 = _),
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_w10]; rfl, rfl⟩)
              hhR (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
          · change ReachesInLastDir 8 Dir.right
              ((default : ListBlank (Fin 2)) <{{(2 : Fin 6)}} encGuardedHalf specR ((.t1, 2) :: rR))
              (encGuardedHalf specL [(.w10, 0)] {{(0 : Fin 6)}}>
                encGuardedHalf specR ((.t1, 0) :: pushT01 1 (push0R rR)))
            rw [encR_t1, encL_w10, encR_t1, encR_pushT01, encR_push0R]
            simpa [rep1, rep10, rep01, encL_nil] using fused_mCL_nil_3 () (encGuardedHalf specR rR)
      | (.t1, 3) :: rR =>
          simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
          have hvr : validR rR = true := validR_tail hvR
          have hv_t01 : validR (pushT01 2 rR) = true := validR_pushT01 2 hvr
          have hvR' : validR ((.t1, 0) :: pushT01 2 rR) = true := by
            cases rR with
            | nil => rfl
            | cons x xs => rcases x with ⟨t, d⟩; cases t <;> simp [pushT01, validR] at hv_t01 ⊢ <;> exact hv_t01
          refine pack_sound (k := 8) ?_ ?_ ?_
          · simp [validState, validL, hvR']
          · have hR : HalfUpdateGLC specR ((.t1, 3) :: rR) ((.t1, 0) :: pushT01 2 rR) 4 5 false := by
              have hp := (half_pushT01 2 rR).2
              cases rR with
              | nil =>
                  exact Or.inl ⟨[(.t1, 3)], [(.t1, 0), (.t01, 1)], [], rfl, rfl, by simp,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01], rfl⟩
              | cons x xs =>
                  rcases x with ⟨t, dm⟩
                  cases t with
                  | t01 =>
                      exact Or.inr ⟨[(.t1, 3)], [(.t1, 0)], .t01, dm, dm + 2, xs, rfl, rfl, by decide, by simp,
                        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; simp [specR],
                        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; simp [specR], by simp⟩
                  | t1 => simp [validR] at hvR
                  | t0 =>
                      exact Or.inl ⟨[(.t1, 3)], [(.t1, 0), (.t01, 1)], (.t0, dm) :: xs, rfl, rfl, by simp,
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01], rfl⟩
            exact mk_jblu_flip_L_to_R (by omega)
              (Or.inl ⟨[], [(.w10, 0)], [], rfl, rfl, by simp, (rfl : 0 = _),
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_w10]; rfl, rfl⟩)
              hR (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
          · change ReachesInLastDir 8 Dir.right
              ((default : ListBlank (Fin 2)) <{{(2 : Fin 6)}} encGuardedHalf specR ((.t1, 3) :: rR))
              (encGuardedHalf specL [(.w10, 0)] {{(0 : Fin 6)}}>
                encGuardedHalf specR ((.t1, 0) :: pushT01 2 rR))
            rw [encR_t1, encL_w10, encR_t1, encR_pushT01]
            simpa [rep1, rep10, rep01, encL_nil] using
              fused_mCL_nil_3 () ((1 : Fin 2) >> encGuardedHalf specR rR)
      | (.t1, d + 4) :: rR =>
          simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
          have hvR' : validR ((.t1, 0) :: (.t01, 1) :: (.t1, d) :: rR) = true := by
            cases rR with | nil => rfl | cons x xs => rcases x with ⟨t, _⟩; cases t <;> (simp only [validR] at hvR ⊢; first | cases hvR | exact hvR)
          refine pack_sound (k := 8) ?_ ?_ ?_
          · simp [validState, validL, hvR']
          · refine mk_jblu_flip_L_to_R (by omega)
              (Or.inl ⟨[], [(.w10, 0)], [], rfl, rfl, by simp, (rfl : 0 = _),
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_w10]; rfl, rfl⟩)
              (Or.inr ⟨[], [(.t1, 0), (.t01, 1)], .t1, d + 4, d, rR, rfl, rfl, by decide, by simp,
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01]; simp [specR]; rfl,
                rfl⟩)
              (by omega) (by omega) (by simp) Bool.noConfusion ?_
            intro _
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01]; omega
          · change ReachesInLastDir 8 Dir.right
              ((default : ListBlank (Fin 2)) <{{(2 : Fin 6)}} encGuardedHalf specR ((.t1, d + 4) :: rR))
              (encGuardedHalf specL [(.w10, 0)] {{(0 : Fin 6)}}>
                encGuardedHalf specR ((.t1, 0) :: (.t01, 1) :: (.t1, d) :: rR))
            rw [encR_t1, encL_w10, encR_t1, encR_t01, encR_t1]
            have h1 : rep1 (d + 4 + 1) (encGuardedHalf specR rR) =
                (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                  rep1 (d + 1) (encGuardedHalf specR rR) := by
              rw [show d + 4 + 1 = 4 + (d + 1) by omega, rep1_add]; rfl
            rw [h1]
            simpa [rep1, rep10, rep01, encL_nil] using
              fused_mCL_nil_3 () ((1 : Fin 2) >> rep1 (d + 1) (encGuardedHalf specR rR))
  | (.o1, d) :: rL =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      refine pack_sound (k := d + 1) ?_ ?_ ?_
      · simp [validState, validL_tail hvL, validR_pushT1 (d + 1) hvR]
      · have hR := half_pushT1 (d + 1) R
        exact mk_jblu_same_L (by omega)
          (Or.inl ⟨[(.o1, d)], [], rL, rfl, rfl, by simp,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1]; rfl, (rfl : 0 = _), rfl⟩)
          hR.2 (by omega) (by omega) (by omega)
      · change ReachesInLastDir (d + 1) Dir.left
          (encGuardedHalf specL ((.o1, d) :: rL) <{{(2 : Fin 6)}} encGuardedHalf specR R)
          (encGuardedHalf specL rL <{{(2 : Fin 6)}} encGuardedHalf specR (pushT1 (d + 1) R))
        rw [encL_o1, encR_pushT1]
        exact phase_mCL_drain_dir d (encGuardedHalf specL rL) (encGuardedHalf specR R)
  | (.w10, 0) :: rL =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      refine pack_sound (k := 3) ?_ ?_ ?_
      · simp [validState, validL_bumpL 2 (validL_tail hvL), hvR]
      · rcases half_bumpL 2 rL with ⟨wrL, hwrL, hhL⟩
        have hL := half_prepend_u specL [(.w10, 0)] hhL
        simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_w10, Nat.add_zero] at hL
        exact mk_jblu_flip_L_to_R (by omega) hL (half_refl specR R)
          (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
      · change ReachesInLastDir 3 Dir.right
          (encGuardedHalf specL ((.w10, 0) :: rL) <{{(2 : Fin 6)}} encGuardedHalf specR R)
          (encGuardedHalf specL (bumpL 2 rL) {{(4 : Fin 6)}}> encGuardedHalf specR R)
        rw [encL_w10, encL_bumpL]
        simpa [rep10, rep1] using step_mCL_zero (encGuardedHalf specL rL) (encGuardedHalf specR R)
  | (.w10, d + 1) :: rL =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvL' : validL ((.o1, 1) :: (.w10, d) :: rL) = true := by
        cases rL with | nil => rfl | cons x xs => rcases x with ⟨t, _⟩; cases t <;> (simp only [validL] at hvL ⊢; first | cases hvL | exact hvL)
      refine pack_sound (k := 3) ?_ ?_ ?_
      · simp [validState, hvL', hvR]
      · refine mk_jblu_flip_L_to_R (by omega)
          (Or.inr ⟨[], [(.o1, 1)], .w10, d + 1, d, rL, rfl, rfl, by decide, by simp,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1]; simp [specL]; rfl, rfl⟩)
          (half_refl specR R)
          (by omega) (by omega) (by simp) ?_ Bool.noConfusion
        intro _
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1, guardedFrameBitLen_L_w10]; omega
      · change ReachesInLastDir 3 Dir.right
          (encGuardedHalf specL ((.w10, d + 1) :: rL) <{{(2 : Fin 6)}} encGuardedHalf specR R)
          (encGuardedHalf specL ((.o1, 1) :: (.w10, d) :: rL) {{(4 : Fin 6)}}> encGuardedHalf specR R)
        rw [encL_w10, encL_o1, encL_w10]
        simpa [rep10, rep1] using step_mCL_zero (rep10 (d + 1) (encGuardedHalf specL rL)) (encGuardedHalf specR R)
private theorem step_sound_mBL (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvL : validL L = true) (hvR : validR R = true)
    (hs : stepMacroOrig ⟨.mBL, L, R⟩ = some s') :
    validState s' = true ∧ ∃ k_step,
      SignedDirectedUnifiedJBLUGLC specL specR (modeIsRight .mBL) (modeIsRight s'.mode)
        0 0 0 0 L s'.L R s'.R k_step ∧
      multiStep target_tm_204 (evalCfg204 ⟨.mBL, L, R⟩) k_step = some (evalCfg204 s') ∧
      GSFinalStepDir target_tm_204 (evalCfg204 ⟨.mBL, L, R⟩) k_step
        (if modeIsRight s'.mode then Dir.right else Dir.left) := by
  match L with
  | [] =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      refine pack_sound (k := 1) ?_ ?_ ?_
      · simp [validState, validL, validR_pushT1 1 hvR]
      · have hR := half_pushT1 1 R
        exact mk_jblu_same_L (by omega) (half_refl specL []) hR.2 (by omega) (by omega) (by omega)
      · change ReachesInLastDir 1 Dir.left
          ((default : ListBlank (Fin 2)) <{{(1 : Fin 6)}} encGuardedHalf specR R)
          ((default : ListBlank (Fin 2)) <{{(2 : Fin 6)}} encGuardedHalf specR (pushT1 1 R))
        rw [encR_pushT1]; exact step_mBL_nil (encGuardedHalf specR R)
  | (.w10, 0) :: rL =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      refine pack_sound (k := 2) ?_ ?_ ?_
      · simp [validState, validL_bumpL 1 (validL_tail hvL), validR_pushT1 1 hvR]
      · rcases half_bumpL 1 rL with ⟨wrL, hwrL, hhL⟩
        have hL := half_prepend_u specL [(.w10, 0)] hhL
        simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_w10, Nat.add_zero] at hL
        exact mk_jblu_flip_L_to_R (by omega) hL (half_pushT1 1 R).2
          (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
      · change ReachesInLastDir 2 Dir.right
          (encGuardedHalf specL ((.w10, 0) :: rL) <{{(1 : Fin 6)}} encGuardedHalf specR R)
          (encGuardedHalf specL (bumpL 1 rL) {{(0 : Fin 6)}}> encGuardedHalf specR (pushT1 1 R))
        rw [encL_w10, encL_bumpL, encR_pushT1]
        simpa [rep10, rep1] using step_mBL_zero (encGuardedHalf specL rL) (encGuardedHalf specR R)
  | (.w10, d + 1) :: rL =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvL' : validL ((.o1, 0) :: (.w10, d) :: rL) = true := by
        cases rL with | nil => rfl | cons x xs => rcases x with ⟨t, _⟩; cases t <;> (simp only [validL] at hvL ⊢; first | cases hvL | exact hvL)
      refine pack_sound (k := 2) ?_ ?_ ?_
      · simp [validState, hvL', validR_pushT1 1 hvR]
      · have hR := half_pushT1 1 R
        refine mk_jblu_flip_L_to_R (by omega)
          (Or.inr ⟨[], [(.o1, 0)], .w10, d + 1, d, rL, rfl, rfl, by decide, by simp,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1]; simp [specL]; rfl, rfl⟩)
          hR.2 (by omega) (by omega) (by simp) ?_ Bool.noConfusion
        intro _
        rw [hR.1]
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1, guardedFrameBitLen_L_w10]; omega
      · change ReachesInLastDir 2 Dir.right
          (encGuardedHalf specL ((.w10, d + 1) :: rL) <{{(1 : Fin 6)}} encGuardedHalf specR R)
          (encGuardedHalf specL ((.o1, 0) :: (.w10, d) :: rL) {{(0 : Fin 6)}}> encGuardedHalf specR (pushT1 1 R))
        rw [encL_w10, encL_o1, encL_w10, encR_pushT1]
        simpa [rep10, rep1] using step_mBL_zero (rep10 (d + 1) (encGuardedHalf specL rL)) (encGuardedHalf specR R)
  | (.o1, d) :: rL =>
      by_cases hodd : d % 2 == 1
      · simp only [stepMacroOrig, hodd, ↓reduceIte, Option.some.injEq] at hs; subst hs
        have hmod : d % 2 = 1 := by simpa using hodd
        set q := d / 2
        have hd : d + 1 = 2 * (q + 1) := by omega
        refine pack_sound (k := 2 * (q + 1)) ?_ ?_ ?_
        · simp [validState, validL_tail hvL, validR_pushT01 (q + 1) hvR]
        · have hR := half_pushT01 (q + 1) R
          exact mk_jblu_same_L (by omega)
            (Or.inl ⟨[(.o1, d)], [], rL, rfl, rfl, by simp,
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1, hd]; rfl, (rfl : 0 = _), rfl⟩)
            hR.2 (by omega) (by omega) (by omega)
        · change ReachesInLastDir (2 * (q + 1)) Dir.left
            (encGuardedHalf specL ((.o1, d) :: rL) <{{(1 : Fin 6)}} encGuardedHalf specR R)
            (encGuardedHalf specL rL <{{(1 : Fin 6)}} encGuardedHalf specR (pushT01 (q + 1) R))
          rw [encL_o1, hd, encR_pushT01]
          exact phase_mBL_drain_dir q (encGuardedHalf specL rL) (encGuardedHalf specR R)
      · simp only [stepMacroOrig, hodd, Bool.false_eq_true, ↓reduceIte] at hs
        have hmod : d % 2 = 0 := by
          have : d % 2 ≠ 1 := by intro hm; exact hodd (by simpa using hm)
          omega
        set q := d / 2
        have hd : d = 2 * q := by omega
        match rL with
        | [] => simp [validL] at hvL
        | (.o1, _) :: _ => simp [validL] at hvL
        | (.w10, 0) :: r2 =>
            simp only [Option.some.injEq] at hs; subst hs
            have hvr2 : validL r2 = true := validL_tail (validL_tail hvL)
            refine pack_sound (k := 2 * q + 3) ?_ ?_ ?_
            · simp [validState, hvr2, validR_pushT1 1 (validR_pushT01 (q + 1) hvR)]
            · have hR := half_pushT1_pushT01 q R
              exact mk_jblu_same_L (by omega)
                (Or.inl ⟨[(.o1, d), (.w10, 0)], [], r2, rfl, rfl, by simp,
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1, guardedFrameBitLen_L_w10, hd]; rfl, (rfl : 0 = _), rfl⟩)
                hR.2 (by omega) (by omega) (by omega)
            · change ReachesInLastDir (2 * q + 3) Dir.left
                (encGuardedHalf specL ((.o1, d) :: (.w10, 0) :: r2) <{{(1 : Fin 6)}} encGuardedHalf specR R)
                (encGuardedHalf specL r2 <{{(2 : Fin 6)}} encGuardedHalf specR (pushT1 1 (pushT01 (q + 1) R)))
              rw [encL_o1, encL_w10, encR_pushT1, encR_pushT01, hd]
              have hl : rep1 (2 * q + 1) (rep10 1 (encGuardedHalf specL r2)) =
                  rep1 (2 * q) ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL r2) := by
                rw [rep1_add]; rfl
              rw [hl]
              have h1 := phase_mBL_drain q
                ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL r2)
                (encGuardedHalf specR R)
              have h2 := step_mBL_one (encGuardedHalf specL r2) (rep01 q (encGuardedHalf specR R))
              exact rld_cast (rld_trans h1 h2) (by omega)
        | (.w10, 1) :: r2 =>
            simp only [Option.some.injEq] at hs; subst hs
            have hvr2 : validL r2 = true := validL_tail (validL_tail hvL)
            refine pack_sound (k := 2 * q + 6) ?_ ?_ ?_
            · simp [validState, validL_bumpL 2 hvr2, validR_pushT1 1 (validR_pushT01 (q + 1) hvR)]
            · rcases half_bumpL 2 r2 with ⟨wrL, hwrL, hhL⟩
              have hL := half_prepend_u specL [(.o1, d), (.w10, 1)] hhL
              simp only [List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
                guardedFrameBitLen_L_o1, guardedFrameBitLen_L_w10, Nat.add_zero] at hL
              have hR := half_pushT1_pushT01 q R
              exact mk_jblu_flip_L_to_R (by omega) hL hR.2
                (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
            · change ReachesInLastDir (2 * q + 6) Dir.right
                (encGuardedHalf specL ((.o1, d) :: (.w10, 1) :: r2) <{{(1 : Fin 6)}} encGuardedHalf specR R)
                (encGuardedHalf specL (bumpL 2 r2) {{(4 : Fin 6)}}>
                  encGuardedHalf specR (pushT1 1 (pushT01 (q + 1) R)))
              rw [encL_o1, encL_w10, encL_bumpL, encR_pushT1, encR_pushT01, hd]
              have hl : rep1 (2 * q + 1) (rep10 2 (encGuardedHalf specL r2)) =
                  rep1 (2 * q) ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                    (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL r2) := by
                rw [rep1_add]; rfl
              rw [hl]
              have h1 := phase_mBL_drain q
                ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                  (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL r2)
                (encGuardedHalf specR R)
              have h2 := (step_mBL_one ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL r2)
                (rep01 q (encGuardedHalf specR R))).2.1
              have h3 := step_mCL_zero (encGuardedHalf specL r2)
                ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> rep01 q (encGuardedHalf specR R))
              have h12 := multiStep_add target_tm_204 (2 * q) 3 _ _ _ h1 h2
              exact rld_cast (rld_trans h12 h3) (by omega)
        | (.w10, r + 2) :: r2 =>
            simp only [Option.some.injEq] at hs; subst hs
            have hvL' : validL ((.o1, 1) :: (.w10, r) :: r2) = true := by
              have hw : validL ((.w10, r + 2) :: r2) = true := validL_tail hvL
              cases r2 with | nil => rfl | cons x xs => rcases x with ⟨t, _⟩; cases t <;> (simp only [validL] at hw ⊢; first | cases hw | exact hw)
            refine pack_sound (k := 2 * q + 6) ?_ ?_ ?_
            · simp [validState, hvL', validR_pushT1 1 (validR_pushT01 (q + 1) hvR)]
            · have hR := half_pushT1_pushT01 q R
              refine mk_jblu_flip_L_to_R (rdL := 2 * q + 5) (wrL := 2) (peelL := true) (by omega)
                (Or.inr ⟨[(.o1, d)], [(.o1, 1)], .w10, r + 2, r, r2, rfl, rfl, by decide, by simp,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1, hd]; simp [specL],
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1]; simp [specL],
                  by simp⟩)
                hR.2 (by omega) (by omega) (by simp) ?_ Bool.noConfusion
              intro _
              rw [hR.1]
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1, guardedFrameBitLen_L_w10, hd]; omega
            · change ReachesInLastDir (2 * q + 6) Dir.right
                (encGuardedHalf specL ((.o1, d) :: (.w10, r + 2) :: r2) <{{(1 : Fin 6)}} encGuardedHalf specR R)
                (encGuardedHalf specL ((.o1, 1) :: (.w10, r) :: r2) {{(4 : Fin 6)}}>
                  encGuardedHalf specR (pushT1 1 (pushT01 (q + 1) R)))
              rw [encL_o1, encL_w10, encL_o1, encL_w10, encR_pushT1, encR_pushT01, hd]
              have hl : rep1 (2 * q + 1) (rep10 (r + 2 + 1) (encGuardedHalf specL r2)) =
                  rep1 (2 * q) ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                    (1 : Fin 2) >> (0 : Fin 2) >> rep10 (r + 1) (encGuardedHalf specL r2)) := by
                rw [rep1_add, show r + 2 + 1 = 2 + (r + 1) by omega, rep10_add]; rfl
              rw [hl]
              have h1 := phase_mBL_drain q
                ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                  (1 : Fin 2) >> (0 : Fin 2) >> rep10 (r + 1) (encGuardedHalf specL r2))
                (encGuardedHalf specR R)
              have h2 := (step_mBL_one ((1 : Fin 2) >> (0 : Fin 2) >> rep10 (r + 1) (encGuardedHalf specL r2))
                (rep01 q (encGuardedHalf specR R))).2.1
              have h3 := step_mCL_zero (rep10 (r + 1) (encGuardedHalf specL r2))
                ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> rep01 q (encGuardedHalf specR R))
              have h12 := multiStep_add target_tm_204 (2 * q) 3 _ _ _ h1 h2
              exact rld_cast (rld_trans h12 h3) (by omega)
private theorem step_sound_mAR (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvL : validL L = true) (hvR : validR R = true)
    (hs : stepMacroOrig ⟨.mAR, L, R⟩ = some s') :
    validState s' = true ∧ ∃ k_step,
      SignedDirectedUnifiedJBLUGLC specL specR (modeIsRight .mAR) (modeIsRight s'.mode)
        0 0 0 0 L s'.L R s'.R k_step ∧
      multiStep target_tm_204 (evalCfg204 ⟨.mAR, L, R⟩) k_step = some (evalCfg204 s') ∧
      GSFinalStepDir target_tm_204 (evalCfg204 ⟨.mAR, L, R⟩) k_step
        (if modeIsRight s'.mode then Dir.right else Dir.left) := by
  match R with
  | [] =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      refine pack_sound (k := 2) ?_ ?_ ?_
      · simp [validState, validL_bumpL 1 hvL, validR]
      · rcases half_bumpL 1 L with ⟨wrL, hwrL, hhL⟩
        exact mk_jblu_flip_R_to_L (by omega) hhL
          (Or.inl ⟨[], [(.t1, 0)], [], rfl, rfl, by simp, (rfl : 0 = _),
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; rfl, rfl⟩)
          (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
      · change ReachesInLastDir 2 Dir.left
          (encGuardedHalf specL L {{(0 : Fin 6)}}> (default : ListBlank (Fin 2)))
          (encGuardedHalf specL (bumpL 1 L) <{{(2 : Fin 6)}} encGuardedHalf specR [(.t1, 0)])
        rw [encL_bumpL, encR_t1]; exact step_mAR_nil (encGuardedHalf specL L)
  | [(.t1, 0)] =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      refine pack_sound (k := 2) ?_ ?_ ?_
      · simp [validState, validL_pushW10 1 hvL, validR]
      · have hL := half_pushW10 1 L
        exact mk_jblu_same_R (by omega) hL.2
          (Or.inl ⟨[(.t1, 0)], [], [], rfl, rfl, by simp,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; rfl, (rfl : 0 = _), rfl⟩)
          (by omega) (by omega) (by omega)
      · change ReachesInLastDir 2 Dir.right
          (encGuardedHalf specL L {{(0 : Fin 6)}}> encGuardedHalf specR [(.t1, 0)])
          (encGuardedHalf specL (pushW10 1 L) {{(0 : Fin 6)}}> default)
        rw [encR_t1, encL_pushW10]
        simpa [rep1, rep10, encR_nil, zero_cons_default_fin2] using
          step_mAR_10 (encGuardedHalf specL L) default
  | (.t1, 0) :: (.t01, m) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvrR : validR rR = true := validR_tail (validR_tail hvR)
      refine pack_sound (k := 2 * (m + 1)) ?_ ?_ ?_
      · simp [validState, validL_pushW10 (m + 1) hvL, validR_pushT1 1 hvrR]
      · have hL := half_pushW10 (m + 1) L
        have hR := half_prepend_u specR [(.t1, 0), (.t01, m)] (half_pushT1 1 rR).2
        simp only [List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
          guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01, Nat.add_zero] at hR
        exact mk_jblu_same_R (by omega) hL.2 hR (by omega) (by omega) (by omega)
      · change ReachesInLastDir (2 * (m + 1)) Dir.right
          (encGuardedHalf specL L {{(0 : Fin 6)}}> encGuardedHalf specR ((.t1, 0) :: (.t01, m) :: rR))
          (encGuardedHalf specL (pushW10 (m + 1) L) {{(0 : Fin 6)}}> encGuardedHalf specR (pushT1 1 rR))
        rw [encR_t1, encR_t01, encL_pushW10, encR_pushT1]
        exact phase_mAR_sweep01_dir m (encGuardedHalf specL L) (encGuardedHalf specR rR)
  | (.t1, 0) :: (.t0, 0) :: (.t01, m) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvm : validR ((.t01, m) :: rR) = true := validR_tail (validR_tail hvR)
      refine pack_sound (k := 5) ?_ ?_ ?_
      · simp [validState, validL_pushW10 1 hvL, hvm]
      · have hL := half_pushW10 1 L
        exact mk_jblu_flip_R_to_L (by omega) hL.2
          (Or.inl ⟨[(.t1, 0), (.t0, 0)], [], (.t01, m) :: rR, rfl, rfl, by simp,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t0]; rfl, (rfl : 0 = _), rfl⟩)
          (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
      · change ReachesInLastDir 5 Dir.left
          (encGuardedHalf specL L {{(0 : Fin 6)}}>
            encGuardedHalf specR ((.t1, 0) :: (.t0, 0) :: (.t01, m) :: rR))
          (encGuardedHalf specL (pushW10 1 L) <{{(1 : Fin 6)}} encGuardedHalf specR ((.t01, m) :: rR))
        rw [encR_t1, encR_t0, encR_t01, encL_pushW10]
        have h1 := (step_mAR_10 (encGuardedHalf specL L)
          (rep01 (m + 1) (encGuardedHalf specR rR))).2.1
        have h2 := step_mAR_01 (rep10 1 (encGuardedHalf specL L))
          (rep01 m (encGuardedHalf specR rR))
        exact rld_cast (rld_trans h1 h2) (by omega)
  | (.t1, 0) :: (.t0, 1) :: (.t01, 0) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvr : validR rR = true := validR_tail (validR_tail (validR_tail hvR))
      refine pack_sound (k := 4) ?_ ?_ ?_
      · simp [validState, validL_bumpL 1 (validL_pushW10 1 hvL), validR_pushT1 2 hvr]
      · have hL := half_bump_pushW10 0 L
        have hR := half_prepend_u specR [(.t1, 0), (.t0, 1), (.t01, 0)] (half_pushT1 2 rR).2
        simp only [List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
          guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t0, guardedFrameBitLen_R_t01, Nat.add_zero] at hR
        exact mk_jblu_flip_R_to_L (by omega) hL.2 hR
          (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
      · change ReachesInLastDir 4 Dir.left
          (encGuardedHalf specL L {{(0 : Fin 6)}}>
            encGuardedHalf specR ((.t1, 0) :: (.t0, 1) :: (.t01, 0) :: rR))
          (encGuardedHalf specL (bumpL 1 (pushW10 1 L)) <{{(2 : Fin 6)}}
            encGuardedHalf specR (pushT1 2 rR))
        rw [encR_t1, encR_t0, encR_t01, encL_bumpL, encL_pushW10, encR_pushT1]
        have h1 := (step_mAR_10 (encGuardedHalf specL L)
          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rR)).2.1
        have h2 := step_mAR_00 (rep10 1 (encGuardedHalf specL L))
          ((1 : Fin 2) >> encGuardedHalf specR rR)
        exact rld_cast (rld_trans h1 h2) (by omega)
  | (.t1, 0) :: (.t0, 1) :: (.t01, m + 1) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvm : validR ((.t01, m) :: rR) = true := by
        have ht := validR_tail (validR_tail hvR)
        cases rR with | nil => rfl | cons x xs => rcases x with ⟨t, _⟩; cases t <;> (simp only [validR] at ht ⊢; first | cases ht | exact ht)
      refine pack_sound (k := 4) ?_ ?_ ?_
      · simp [validState, validL_bumpL 1 (validL_pushW10 1 hvL), validR, hvm]
      · have hL := half_bump_pushW10 0 L
        refine mk_jblu_flip_R_to_L (by omega) hL.2
          (Or.inr ⟨[(.t1, 0), (.t0, 1)], [(.t1, 1)], .t01, m + 1, m, rR, rfl, rfl, by decide, by simp,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t0]; simp [specR]; rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; simp [specR]; rfl, rfl⟩)
          (by omega) (by omega) (by simp) Bool.noConfusion ?_
        intro _
        rw [hL.1]
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t0, guardedFrameBitLen_R_t01]; omega
      · change ReachesInLastDir 4 Dir.left
          (encGuardedHalf specL L {{(0 : Fin 6)}}>
            encGuardedHalf specR ((.t1, 0) :: (.t0, 1) :: (.t01, m + 1) :: rR))
          (encGuardedHalf specL (bumpL 1 (pushW10 1 L)) <{{(2 : Fin 6)}}
            encGuardedHalf specR ((.t1, 1) :: (.t01, m) :: rR))
        rw [encR_t1, encR_t0, encR_t01, encL_bumpL, encL_pushW10, encR_t1, encR_t01]
        have h1 := (step_mAR_10 (encGuardedHalf specL L)
          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> rep01 (m + 1) (encGuardedHalf specR rR))).2.1
        have h2 := step_mAR_00 (rep10 1 (encGuardedHalf specL L))
          ((1 : Fin 2) >> rep01 (m + 1) (encGuardedHalf specR rR))
        exact rld_cast (rld_trans h1 h2) (by omega)
  | (.t1, 0) :: (.t0, 2) :: (.t01, m) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvm : validR ((.t01, m) :: rR) = true := validR_tail (validR_tail hvR)
      refine pack_sound (k := 4) ?_ ?_ ?_
      · simp [validState, validL_bumpL 1 (validL_pushW10 1 hvL), validR, hvm]
      · have hL := half_bump_pushW10 0 L
        exact mk_jblu_flip_R_to_L (by omega) hL.2
          (Or.inl ⟨[(.t1, 0), (.t0, 2)], [(.t1, 0)], (.t01, m) :: rR, rfl, rfl, by simp,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t0]; rfl,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; rfl, rfl⟩)
          (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
      · change ReachesInLastDir 4 Dir.left
          (encGuardedHalf specL L {{(0 : Fin 6)}}>
            encGuardedHalf specR ((.t1, 0) :: (.t0, 2) :: (.t01, m) :: rR))
          (encGuardedHalf specL (bumpL 1 (pushW10 1 L)) <{{(2 : Fin 6)}}
            encGuardedHalf specR ((.t1, 0) :: (.t01, m) :: rR))
        rw [encR_t1, encR_t0, encR_t01, encL_bumpL, encL_pushW10, encR_t1, encR_t01]
        have h1 := (step_mAR_10 (encGuardedHalf specL L)
          ((0 : Fin 2) >> (0 : Fin 2) >> rep01 (m + 1) (encGuardedHalf specR rR))).2.1
        have h2 := step_mAR_00 (rep10 1 (encGuardedHalf specL L))
          (rep01 (m + 1) (encGuardedHalf specR rR))
        exact rld_cast (rld_trans h1 h2) (by omega)
  | (.t1, 0) :: (.t0, k + 3) :: (.t01, m) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvm : validR ((.t01, m) :: rR) = true := validR_tail (validR_tail hvR)
      refine pack_sound (k := 4) ?_ ?_ ?_
      · simp [validState, validL_bumpL 1 (validL_pushW10 1 hvL), validR, hvm]
      · have hL := half_bump_pushW10 0 L
        refine mk_jblu_flip_R_to_L (by omega) hL.2
          (Or.inr ⟨[(.t1, 0)], [(.t1, 0)], .t0, k + 3, k, (.t01, m) :: rR, rfl, rfl,
            by decide, by simp,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; simp [specR]; rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; simp [specR]; rfl, rfl⟩)
          (by omega) (by omega) (by simp) Bool.noConfusion ?_
        intro _
        rw [hL.1]
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t0]; omega
      · change ReachesInLastDir 4 Dir.left
          (encGuardedHalf specL L {{(0 : Fin 6)}}>
            encGuardedHalf specR ((.t1, 0) :: (.t0, k + 3) :: (.t01, m) :: rR))
          (encGuardedHalf specL (bumpL 1 (pushW10 1 L)) <{{(2 : Fin 6)}}
            encGuardedHalf specR ((.t1, 0) :: (.t0, k) :: (.t01, m) :: rR))
        rw [encR_t1, encR_t0, encR_t01, encL_bumpL, encL_pushW10, encR_t1, encR_t0, encR_t01]
        have hr0 : rep0 (k + 3 + 1) (rep01 (m + 1) (encGuardedHalf specR rR)) =
            (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
              rep0 (k + 1) (rep01 (m + 1) (encGuardedHalf specR rR)) := by
          rw [show k + 3 + 1 = 3 + (k + 1) by omega, rep0_add]; rfl
        rw [hr0]
        have h1 := (step_mAR_10 (encGuardedHalf specL L)
          ((0 : Fin 2) >> (0 : Fin 2) >> rep0 (k + 1) (rep01 (m + 1) (encGuardedHalf specR rR)))).2.1
        have h2 := step_mAR_00 (rep10 1 (encGuardedHalf specL L))
          (rep0 (k + 1) (rep01 (m + 1) (encGuardedHalf specR rR)))
        exact rld_cast (rld_trans h1 h2) (by omega)
  | (.t1, 0) :: (.t1, _) :: _ => simp [validR] at hvR
  | (.t1, 0) :: [(.t0, _)] => simp [validR] at hvR
  | (.t1, 0) :: (.t0, _) :: (.t0, _) :: _ => simp [validR] at hvR
  | (.t1, 0) :: (.t0, _) :: (.t1, _) :: _ => simp [validR] at hvR
  | (.t1, 1) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hv1r : validR ((.t1, 0) :: rR) = true := by
        cases rR with | nil => rfl | cons x xs => rcases x with ⟨t, _⟩; cases t <;> (simp only [validR] at hvR ⊢; first | cases hvR | exact hvR)
      refine pack_sound (k := 3) ?_ ?_ ?_
      · simp [validState, hvL, validR_pushT1 1 (validR_push0R (validR_tail hvR))]
      · have hR : ∃ wrR, wrR ≤ 2 ∧
            HalfUpdateGLC specR ((.t1, 1) :: rR) (pushT1 1 (push0R rR)) 2 wrR false := by
          cases rR with
          | nil =>
              refine ⟨1, by omega, Or.inl ⟨[(.t1, 1)], [(.t1, 0)], [], rfl, rfl, by simp,
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1],
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1], rfl⟩⟩
          | cons x xs =>
              rcases x with ⟨t, dm⟩
              cases t with
              | t1 => simp [validR] at hvR
              | t01 =>
                  refine ⟨2, by omega, Or.inl ⟨[(.t1, 1)], [(.t1, 0), (.t0, 0)], (.t01, dm) :: xs,
                    rfl, rfl, by simp,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t0], rfl⟩⟩
              | t0 =>
                  refine ⟨2, by omega, Or.inr ⟨[(.t1, 1)], [(.t1, 0)], .t0, dm, dm + 1, xs,
                    rfl, rfl, by decide, by simp,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; simp [specR],
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; simp [specR], by simp⟩⟩
        rcases hR with ⟨wrR, hwrR, hhR⟩
        exact mk_jblu_flip_R_to_L (by omega) (half_refl specL L) hhR
          (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
      · change ReachesInLastDir 3 Dir.left
          (encGuardedHalf specL L {{(0 : Fin 6)}}> encGuardedHalf specR ((.t1, 1) :: rR))
          (encGuardedHalf specL L <{{(2 : Fin 6)}} encGuardedHalf specR (pushT1 1 (push0R rR)))
        rw [encR_t1, encR_pushT1, encR_push0R]
        simpa [rep1] using step_mAR_11 (encGuardedHalf specL L) (encGuardedHalf specR rR)
  | (.t1, 2) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvr : validR rR = true := validR_tail hvR
      have hv_t01 : validR (pushT01 1 rR) = true := validR_pushT01 1 hvr
      have hvR' : validR ((.t1, 0) :: pushT01 1 rR) = true := by
        cases rR with | nil => rfl | cons x xs => rcases x with ⟨t, _⟩; cases t <;> simp [pushT01, validR] at hv_t01 ⊢ <;> exact hv_t01
      refine pack_sound (k := 3) ?_ ?_ ?_
      · simp [validState, hvL, hvR']
      · have hR : HalfUpdateGLC specR ((.t1, 2) :: rR) ((.t1, 0) :: pushT01 1 rR) 3 3 false := by
          cases rR with
          | nil =>
              exact Or.inl ⟨[(.t1, 2)], [(.t1, 0), (.t01, 0)], [], rfl, rfl, by simp,
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1],
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01], rfl⟩
          | cons x xs =>
              rcases x with ⟨t, dm⟩
              cases t with
              | t1 => simp [validR] at hvR
              | t0 =>
                  exact Or.inl ⟨[(.t1, 2)], [(.t1, 0), (.t01, 0)], (.t0, dm) :: xs, rfl, rfl, by simp,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01], rfl⟩
              | t01 =>
                  exact Or.inr ⟨[(.t1, 2)], [(.t1, 0)], .t01, dm, dm + 1, xs, rfl, rfl, by decide, by simp,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; simp [specR],
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; simp [specR], by simp⟩
        exact mk_jblu_flip_R_to_L (by omega) (half_refl specL L) hR
          (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
      · change ReachesInLastDir 3 Dir.left
          (encGuardedHalf specL L {{(0 : Fin 6)}}> encGuardedHalf specR ((.t1, 2) :: rR))
          (encGuardedHalf specL L <{{(2 : Fin 6)}} encGuardedHalf specR ((.t1, 0) :: pushT01 1 rR))
        rw [encR_t1, encR_t1, encR_pushT01]
        simpa [rep1, rep01] using step_mAR_11 (encGuardedHalf specL L) ((1 : Fin 2) >> encGuardedHalf specR rR)
  | (.t1, d + 3) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvR' : validR ((.t1, 0) :: (.t01, 0) :: (.t1, d) :: rR) = true := by
        cases rR with | nil => rfl | cons x xs => rcases x with ⟨t, _⟩; cases t <;> (simp only [validR] at hvR ⊢; first | cases hvR | exact hvR)
      refine pack_sound (k := 3) ?_ ?_ ?_
      · simp [validState, hvL, hvR']
      · refine mk_jblu_flip_R_to_L (by omega) (half_refl specL L)
          (Or.inr ⟨[], [(.t1, 0), (.t01, 0)], .t1, d + 3, d, rR, rfl, rfl, by decide, by simp,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01]; simp [specR]; rfl, rfl⟩)
          (by omega) (by omega) (by simp) Bool.noConfusion ?_
        intro _
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01]; omega
      · change ReachesInLastDir 3 Dir.left
          (encGuardedHalf specL L {{(0 : Fin 6)}}> encGuardedHalf specR ((.t1, d + 3) :: rR))
          (encGuardedHalf specL L <{{(2 : Fin 6)}}
            encGuardedHalf specR ((.t1, 0) :: (.t01, 0) :: (.t1, d) :: rR))
        rw [encR_t1, encR_t1, encR_t01, encR_t1]
        have hr1 : rep1 (d + 3 + 1) (encGuardedHalf specR rR) =
            (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> rep1 (d + 1) (encGuardedHalf specR rR) := by
          rw [show d + 3 + 1 = 3 + (d + 1) by omega, rep1_add]; rfl
        rw [hr1]
        simpa [rep1, rep01] using step_mAR_11 (encGuardedHalf specL L)
          ((1 : Fin 2) >> rep1 (d + 1) (encGuardedHalf specR rR))
  | (.t01, m) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      refine pack_sound (k := 3) ?_ ?_ ?_
      · simp [validState, hvL, hvR]
      · exact mk_jblu_flip_R_to_L (by omega) (half_refl specL L) (half_refl specR _)
          (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
      · change ReachesInLastDir 3 Dir.left
          (encGuardedHalf specL L {{(0 : Fin 6)}}> encGuardedHalf specR ((.t01, m) :: rR))
          (encGuardedHalf specL L <{{(1 : Fin 6)}} encGuardedHalf specR ((.t01, m) :: rR))
        rw [encR_t01]
        simpa [rep01] using step_mAR_01 (encGuardedHalf specL L) (rep01 m (encGuardedHalf specR rR))
  | (.t0, 0) :: (.t01, 0) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvr : validR rR = true := validR_tail (validR_tail hvR)
      refine pack_sound (k := 2) ?_ ?_ ?_
      · simp [validState, validL_bumpL 1 hvL, validR_pushT1 2 hvr]
      · rcases half_bumpL 1 L with ⟨wrL, hwrL, hhL⟩
        have hR := half_prepend_u specR [(.t0, 0), (.t01, 0)] (half_pushT1 2 rR).2
        simp only [List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
          guardedFrameBitLen_R_t0, guardedFrameBitLen_R_t01, Nat.add_zero] at hR
        exact mk_jblu_flip_R_to_L (by omega) hhL hR
          (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
      · change ReachesInLastDir 2 Dir.left
          (encGuardedHalf specL L {{(0 : Fin 6)}}> encGuardedHalf specR ((.t0, 0) :: (.t01, 0) :: rR))
          (encGuardedHalf specL (bumpL 1 L) <{{(2 : Fin 6)}} encGuardedHalf specR (pushT1 2 rR))
        rw [encR_t0, encR_t01, encL_bumpL, encR_pushT1]
        simpa [rep0, rep01, rep1] using step_mAR_00 (encGuardedHalf specL L)
          ((1 : Fin 2) >> encGuardedHalf specR rR)
  | (.t0, 0) :: (.t01, m + 1) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvm : validR ((.t01, m) :: rR) = true := by
        have ht := validR_tail hvR
        cases rR with | nil => rfl | cons x xs => rcases x with ⟨t, _⟩; cases t <;> (simp only [validR] at ht ⊢; first | cases ht | exact ht)
      refine pack_sound (k := 2) ?_ ?_ ?_
      · simp [validState, validL_bumpL 1 hvL, validR, hvm]
      · rcases half_bumpL 1 L with ⟨wrL, hwrL, hhL⟩
        have hbL := (bitLen_bumpL 1 L).1
        refine mk_jblu_flip_R_to_L (by omega) hhL
          (Or.inr ⟨[(.t0, 0)], [(.t1, 1)], .t01, m + 1, m, rR, rfl, rfl, by decide, by simp,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t0]; simp [specR]; rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; simp [specR]; rfl, rfl⟩)
          (by omega) (by omega) (by simp) Bool.noConfusion ?_
        intro _
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t0, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01]; omega
      · change ReachesInLastDir 2 Dir.left
          (encGuardedHalf specL L {{(0 : Fin 6)}}> encGuardedHalf specR ((.t0, 0) :: (.t01, m + 1) :: rR))
          (encGuardedHalf specL (bumpL 1 L) <{{(2 : Fin 6)}} encGuardedHalf specR ((.t1, 1) :: (.t01, m) :: rR))
        rw [encR_t0, encR_t01, encL_bumpL, encR_t1, encR_t01]
        simpa [rep0, rep01, rep1] using step_mAR_00 (encGuardedHalf specL L)
          ((1 : Fin 2) >> rep01 (m + 1) (encGuardedHalf specR rR))
  | (.t0, 1) :: (.t01, m) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvm : validR ((.t01, m) :: rR) = true := validR_tail hvR
      refine pack_sound (k := 2) ?_ ?_ ?_
      · simp [validState, validL_bumpL 1 hvL, validR, hvm]
      · rcases half_bumpL 1 L with ⟨wrL, hwrL, hhL⟩
        exact mk_jblu_flip_R_to_L (by omega) hhL
          (Or.inl ⟨[(.t0, 1)], [(.t1, 0)], (.t01, m) :: rR, rfl, rfl, by simp,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t0]; rfl,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; rfl, rfl⟩)
          (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
      · change ReachesInLastDir 2 Dir.left
          (encGuardedHalf specL L {{(0 : Fin 6)}}> encGuardedHalf specR ((.t0, 1) :: (.t01, m) :: rR))
          (encGuardedHalf specL (bumpL 1 L) <{{(2 : Fin 6)}} encGuardedHalf specR ((.t1, 0) :: (.t01, m) :: rR))
        rw [encR_t0, encR_t01, encL_bumpL, encR_t1, encR_t01]
        simpa [rep0, rep1] using step_mAR_00 (encGuardedHalf specL L)
          (rep01 (m + 1) (encGuardedHalf specR rR))
  | (.t0, k + 2) :: (.t01, m) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvm : validR ((.t01, m) :: rR) = true := validR_tail hvR
      refine pack_sound (k := 2) ?_ ?_ ?_
      · simp [validState, validL_bumpL 1 hvL, validR, hvm]
      · rcases half_bumpL 1 L with ⟨wrL, hwrL, hhL⟩
        have hbL := (bitLen_bumpL 1 L).1
        refine mk_jblu_flip_R_to_L (by omega) hhL
          (Or.inr ⟨[], [(.t1, 0)], .t0, k + 2, k, (.t01, m) :: rR, rfl, rfl, by decide, by simp,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; simp [specR]; rfl, rfl⟩)
          (by omega) (by omega) (by simp) Bool.noConfusion ?_
        intro _
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t0]; omega
      · change ReachesInLastDir 2 Dir.left
          (encGuardedHalf specL L {{(0 : Fin 6)}}> encGuardedHalf specR ((.t0, k + 2) :: (.t01, m) :: rR))
          (encGuardedHalf specL (bumpL 1 L) <{{(2 : Fin 6)}}
            encGuardedHalf specR ((.t1, 0) :: (.t0, k) :: (.t01, m) :: rR))
        rw [encR_t0, encR_t01, encL_bumpL, encR_t1, encR_t0, encR_t01]
        have hr0 : rep0 (k + 2 + 1) (rep01 (m + 1) (encGuardedHalf specR rR)) =
            (0 : Fin 2) >> (0 : Fin 2) >> rep0 (k + 1) (rep01 (m + 1) (encGuardedHalf specR rR)) := by
          rw [show k + 2 + 1 = 2 + (k + 1) by omega, rep0_add]; rfl
        rw [hr0]
        simpa [rep1] using step_mAR_00 (encGuardedHalf specL L)
          (rep0 (k + 1) (rep01 (m + 1) (encGuardedHalf specR rR)))
  | [(.t0, _)] => simp [validR] at hvR
  | (.t0, _) :: (.t0, _) :: _ => simp [validR] at hvR
  | (.t0, _) :: (.t1, _) :: _ => simp [validR] at hvR
private theorem step_sound_mER (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvL : validL L = true) (hvR : validR R = true)
    (hs : stepMacroOrig ⟨.mER, L, R⟩ = some s') :
    validState s' = true ∧ ∃ k_step,
      SignedDirectedUnifiedJBLUGLC specL specR (modeIsRight .mER) (modeIsRight s'.mode)
        0 0 0 0 L s'.L R s'.R k_step ∧
      multiStep target_tm_204 (evalCfg204 ⟨.mER, L, R⟩) k_step = some (evalCfg204 s') ∧
      GSFinalStepDir target_tm_204 (evalCfg204 ⟨.mER, L, R⟩) k_step
        (if modeIsRight s'.mode then Dir.right else Dir.left) := by
  match R with
  | [] => simp [stepMacroOrig] at hs
  | [(.t1, 0)] =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      refine pack_sound (k := 2) ?_ ?_ ?_
      · simp [validState, validL_bumpL 2 hvL, validR]
      · rcases half_bumpL 2 L with ⟨wrL, hwrL, hhL⟩
        have hbL := (bitLen_bumpL 2 L).1
        exact mk_jblu_same_R (by omega) hhL
          (Or.inl ⟨[(.t1, 0)], [], [], rfl, rfl, by simp,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; rfl, (rfl : 0 = _), rfl⟩)
          (by omega) (by omega) (by omega)
      · change ReachesInLastDir 2 Dir.right
          (encGuardedHalf specL L {{(4 : Fin 6)}}> encGuardedHalf specR [(.t1, 0)])
          (encGuardedHalf specL (bumpL 2 L) {{(0 : Fin 6)}}> default)
        rw [encR_t1, encL_bumpL]
        simpa [rep1, encR_nil, zero_cons_default_fin2] using
          step_mER_10 (encGuardedHalf specL L) default
  | (.t1, 0) :: (.t01, m) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvr : validR rR = true := validR_tail (validR_tail hvR)
      refine pack_sound (k := 2 * (m + 1)) ?_ ?_ ?_
      · simp [validState, validL_pushW10 m (validL_bumpL 2 hvL), validR_pushT1 1 hvr]
      · rcases half_pushW10_bumpL2 m L with ⟨hmono, wrL, hwrL, hhL⟩
        have hR := half_prepend_u specR [(.t1, 0), (.t01, m)] (half_pushT1 1 rR).2
        simp only [List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
          guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01, Nat.add_zero] at hR
        exact mk_jblu_same_R (by omega) hhL hR (by omega) (by omega) (by omega)
      · change ReachesInLastDir (2 * (m + 1)) Dir.right
          (encGuardedHalf specL L {{(4 : Fin 6)}}> encGuardedHalf specR ((.t1, 0) :: (.t01, m) :: rR))
          (encGuardedHalf specL (pushW10 m (bumpL 2 L)) {{(0 : Fin 6)}}> encGuardedHalf specR (pushT1 1 rR))
        rw [encR_t1, encR_t01, encL_pushW10, encL_bumpL, encR_pushT1]
        cases m with
        | zero =>
            simpa [rep1, rep01, rep10] using
              step_mER_10 (encGuardedHalf specL L) ((1 : Fin 2) >> encGuardedHalf specR rR)
        | succ m' =>
            have h1 := (step_mER_10 (encGuardedHalf specL L)
              ((1 : Fin 2) >> rep01 (m' + 1) (encGuardedHalf specR rR))).2.1
            have h2 := phase_mAR_sweep01_dir m' ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L)
              (encGuardedHalf specR rR)
            exact rld_cast (rld_trans h1 h2) (by omega)
  | (.t1, 0) :: (.t0, 0) :: (.t01, m) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvm : validR ((.t01, m) :: rR) = true := validR_tail (validR_tail hvR)
      refine pack_sound (k := 5) ?_ ?_ ?_
      · simp [validState, validL_bumpL 2 hvL, hvm]
      · rcases half_bumpL 2 L with ⟨wrL, hwrL, hhL⟩
        exact mk_jblu_flip_R_to_L (by omega) hhL
          (Or.inl ⟨[(.t1, 0), (.t0, 0)], [], (.t01, m) :: rR, rfl, rfl, by simp,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t0]; rfl, (rfl : 0 = _), rfl⟩)
          (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
      · change ReachesInLastDir 5 Dir.left
          (encGuardedHalf specL L {{(4 : Fin 6)}}>
            encGuardedHalf specR ((.t1, 0) :: (.t0, 0) :: (.t01, m) :: rR))
          (encGuardedHalf specL (bumpL 2 L) <{{(1 : Fin 6)}} encGuardedHalf specR ((.t01, m) :: rR))
        rw [encR_t1, encR_t0, encR_t01, encL_bumpL]
        have h1 := (step_mER_10 (encGuardedHalf specL L) (rep01 (m + 1) (encGuardedHalf specR rR))).2.1
        have h2 := step_mAR_01 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L)
          (rep01 m (encGuardedHalf specR rR))
        exact rld_cast (rld_trans h1 h2) (by omega)
  | (.t1, 0) :: (.t0, 1) :: (.t01, 0) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvr : validR rR = true := validR_tail (validR_tail (validR_tail hvR))
      refine pack_sound (k := 4) ?_ ?_ ?_
      · simp [validState, validL_bumpL 3 hvL, validR_pushT1 2 hvr]
      · rcases half_bumpL 3 L with ⟨wrL, hwrL, hhL⟩
        have hR := half_prepend_u specR [(.t1, 0), (.t0, 1), (.t01, 0)] (half_pushT1 2 rR).2
        simp only [List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
          guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t0, guardedFrameBitLen_R_t01, Nat.add_zero] at hR
        exact mk_jblu_flip_R_to_L (by omega) hhL hR
          (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
      · change ReachesInLastDir 4 Dir.left
          (encGuardedHalf specL L {{(4 : Fin 6)}}>
            encGuardedHalf specR ((.t1, 0) :: (.t0, 1) :: (.t01, 0) :: rR))
          (encGuardedHalf specL (bumpL 3 L) <{{(2 : Fin 6)}} encGuardedHalf specR (pushT1 2 rR))
        rw [encR_t1, encR_t0, encR_t01, encL_bumpL, encR_pushT1]
        have h1 := (step_mER_10 (encGuardedHalf specL L)
          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rR)).2.1
        have h2 := step_mAR_00 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L)
          ((1 : Fin 2) >> encGuardedHalf specR rR)
        exact rld_cast (rld_trans h1 h2) (by omega)
  | (.t1, 0) :: (.t0, 1) :: (.t01, m + 1) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvm : validR ((.t01, m) :: rR) = true := by
        have ht := validR_tail (validR_tail hvR)
        cases rR with | nil => rfl | cons x xs => rcases x with ⟨t, _⟩; cases t <;> (simp only [validR] at ht ⊢; first | cases ht | exact ht)
      refine pack_sound (k := 4) ?_ ?_ ?_
      · simp [validState, validL_bumpL 3 hvL, validR, hvm]
      · rcases half_bumpL 3 L with ⟨wrL, hwrL, hhL⟩
        have hbL := (bitLen_bumpL 3 L).1
        refine mk_jblu_flip_R_to_L (by omega) hhL
          (Or.inr ⟨[(.t1, 0), (.t0, 1)], [(.t1, 1)], .t01, m + 1, m, rR, rfl, rfl, by decide, by simp,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t0]; simp [specR]; rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; simp [specR]; rfl, rfl⟩)
          (by omega) (by omega) (by simp) Bool.noConfusion ?_
        intro _
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t0, guardedFrameBitLen_R_t01]; omega
      · change ReachesInLastDir 4 Dir.left
          (encGuardedHalf specL L {{(4 : Fin 6)}}>
            encGuardedHalf specR ((.t1, 0) :: (.t0, 1) :: (.t01, m + 1) :: rR))
          (encGuardedHalf specL (bumpL 3 L) <{{(2 : Fin 6)}}
            encGuardedHalf specR ((.t1, 1) :: (.t01, m) :: rR))
        rw [encR_t1, encR_t0, encR_t01, encL_bumpL, encR_t1, encR_t01]
        have h1 := (step_mER_10 (encGuardedHalf specL L)
          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> rep01 (m + 1) (encGuardedHalf specR rR))).2.1
        have h2 := step_mAR_00 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L)
          ((1 : Fin 2) >> rep01 (m + 1) (encGuardedHalf specR rR))
        exact rld_cast (rld_trans h1 h2) (by omega)
  | (.t1, 0) :: (.t0, 2) :: (.t01, m) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvm : validR ((.t01, m) :: rR) = true := validR_tail (validR_tail hvR)
      refine pack_sound (k := 4) ?_ ?_ ?_
      · simp [validState, validL_bumpL 3 hvL, validR, hvm]
      · rcases half_bumpL 3 L with ⟨wrL, hwrL, hhL⟩
        exact mk_jblu_flip_R_to_L (by omega) hhL
          (Or.inl ⟨[(.t1, 0), (.t0, 2)], [(.t1, 0)], (.t01, m) :: rR, rfl, rfl, by simp,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t0]; rfl,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; rfl, rfl⟩)
          (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
      · change ReachesInLastDir 4 Dir.left
          (encGuardedHalf specL L {{(4 : Fin 6)}}>
            encGuardedHalf specR ((.t1, 0) :: (.t0, 2) :: (.t01, m) :: rR))
          (encGuardedHalf specL (bumpL 3 L) <{{(2 : Fin 6)}}
            encGuardedHalf specR ((.t1, 0) :: (.t01, m) :: rR))
        rw [encR_t1, encR_t0, encR_t01, encL_bumpL, encR_t1, encR_t01]
        have h1 := (step_mER_10 (encGuardedHalf specL L)
          ((0 : Fin 2) >> (0 : Fin 2) >> rep01 (m + 1) (encGuardedHalf specR rR))).2.1
        have h2 := step_mAR_00 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L)
          (rep01 (m + 1) (encGuardedHalf specR rR))
        exact rld_cast (rld_trans h1 h2) (by omega)
  | (.t1, 0) :: (.t0, k + 3) :: (.t01, m) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvm : validR ((.t01, m) :: rR) = true := validR_tail (validR_tail hvR)
      refine pack_sound (k := 4) ?_ ?_ ?_
      · simp [validState, validL_bumpL 3 hvL, validR, hvm]
      · rcases half_bumpL 3 L with ⟨wrL, hwrL, hhL⟩
        have hbL := (bitLen_bumpL 3 L).1
        refine mk_jblu_flip_R_to_L (by omega) hhL
          (Or.inr ⟨[(.t1, 0)], [(.t1, 0)], .t0, k + 3, k, (.t01, m) :: rR, rfl, rfl,
            by decide, by simp,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; simp [specR]; rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; simp [specR]; rfl, rfl⟩)
          (by omega) (by omega) (by simp) Bool.noConfusion ?_
        intro _
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t0]; omega
      · change ReachesInLastDir 4 Dir.left
          (encGuardedHalf specL L {{(4 : Fin 6)}}>
            encGuardedHalf specR ((.t1, 0) :: (.t0, k + 3) :: (.t01, m) :: rR))
          (encGuardedHalf specL (bumpL 3 L) <{{(2 : Fin 6)}}
            encGuardedHalf specR ((.t1, 0) :: (.t0, k) :: (.t01, m) :: rR))
        rw [encR_t1, encR_t0, encR_t01, encL_bumpL, encR_t1, encR_t0, encR_t01]
        have hr0 : rep0 (k + 3 + 1) (rep01 (m + 1) (encGuardedHalf specR rR)) =
            (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
              rep0 (k + 1) (rep01 (m + 1) (encGuardedHalf specR rR)) := by
          rw [show k + 3 + 1 = 3 + (k + 1) by omega, rep0_add]; rfl
        rw [hr0]
        have h1 := (step_mER_10 (encGuardedHalf specL L)
          ((0 : Fin 2) >> (0 : Fin 2) >> rep0 (k + 1) (rep01 (m + 1) (encGuardedHalf specR rR)))).2.1
        have h2 := step_mAR_00 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L)
          (rep0 (k + 1) (rep01 (m + 1) (encGuardedHalf specR rR)))
        exact rld_cast (rld_trans h1 h2) (by omega)
  | (.t1, 0) :: (.t1, _) :: _ => simp [validR] at hvR
  | (.t1, 0) :: [(.t0, _)] => simp [validR] at hvR
  | (.t1, 0) :: (.t0, _) :: (.t0, _) :: _ => simp [validR] at hvR
  | (.t1, 0) :: (.t0, _) :: (.t1, _) :: _ => simp [validR] at hvR
  | (.t1, 1) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hv1r : validR ((.t1, 0) :: rR) = true := by
        cases rR with | nil => rfl | cons x xs => rcases x with ⟨t, _⟩; cases t <;> (simp only [validR] at hvR ⊢; first | cases hvR | exact hvR)
      refine pack_sound (k := 2) ?_ ?_ ?_
      · simp [validState, validL_bumpL 1 hvL, validR_push0R (validR_tail hvR)]
      · rcases half_bumpL 1 L with ⟨wrL, hwrL, hhL⟩
        rcases half_push0R_after_t1 hv1r with ⟨wr0, hwr0, hh0⟩
        have hR := half_prepend_u specR [(.t1, 1)] hh0
        simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, Nat.add_zero] at hR
        exact mk_jblu_flip_R_to_L (by omega) hhL hR
          (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
      · change ReachesInLastDir 2 Dir.left
          (encGuardedHalf specL L {{(4 : Fin 6)}}> encGuardedHalf specR ((.t1, 1) :: rR))
          (encGuardedHalf specL (bumpL 1 L) <{{(1 : Fin 6)}} encGuardedHalf specR (push0R rR))
        rw [encR_t1, encL_bumpL, encR_push0R]
        simpa [rep1] using step_mER_11 (encGuardedHalf specL L) (encGuardedHalf specR rR)
  | (.t1, 2) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      refine pack_sound (k := 2) ?_ ?_ ?_
      · simp [validState, validL_bumpL 1 hvL, validR_pushT01 1 (validR_tail hvR)]
      · rcases half_bumpL 1 L with ⟨wrL, hwrL, hhL⟩
        have hR := half_prepend_u specR [(.t1, 2)] (half_pushT01 1 rR).2
        simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, Nat.add_zero] at hR
        exact mk_jblu_flip_R_to_L (by omega) hhL hR
          (by omega) (by omega) (by decide) Bool.noConfusion Bool.noConfusion
      · change ReachesInLastDir 2 Dir.left
          (encGuardedHalf specL L {{(4 : Fin 6)}}> encGuardedHalf specR ((.t1, 2) :: rR))
          (encGuardedHalf specL (bumpL 1 L) <{{(1 : Fin 6)}} encGuardedHalf specR (pushT01 1 rR))
        rw [encR_t1, encL_bumpL, encR_pushT01]
        simpa [rep1, rep01] using step_mER_11 (encGuardedHalf specL L)
          ((1 : Fin 2) >> encGuardedHalf specR rR)
  | (.t1, d + 3) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvR' : validR ((.t01, 0) :: (.t1, d) :: rR) = true := by
        cases rR with | nil => rfl | cons x xs => rcases x with ⟨t, _⟩; cases t <;> (simp only [validR] at hvR ⊢; first | cases hvR | exact hvR)
      refine pack_sound (k := 2) ?_ ?_ ?_
      · simp [validState, validL_bumpL 1 hvL, hvR']
      · rcases half_bumpL 1 L with ⟨wrL, hwrL, hhL⟩
        have hbL := (bitLen_bumpL 1 L).1
        refine mk_jblu_flip_R_to_L (by omega) hhL
          (Or.inr ⟨[], [(.t01, 0)], .t1, d + 3, d, rR, rfl, rfl, by decide, by simp,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t01]; simp [specR]; rfl, rfl⟩)
          (by omega) (by omega) (by simp) Bool.noConfusion ?_
        intro _
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01]; omega
      · change ReachesInLastDir 2 Dir.left
          (encGuardedHalf specL L {{(4 : Fin 6)}}> encGuardedHalf specR ((.t1, d + 3) :: rR))
          (encGuardedHalf specL (bumpL 1 L) <{{(1 : Fin 6)}}
            encGuardedHalf specR ((.t01, 0) :: (.t1, d) :: rR))
        rw [encR_t1, encL_bumpL, encR_t01, encR_t1]
        have hr1 : rep1 (d + 3 + 1) (encGuardedHalf specR rR) =
            (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> rep1 (d + 1) (encGuardedHalf specR rR) := by
          rw [show d + 3 + 1 = 3 + (d + 1) by omega, rep1_add]; rfl
        rw [hr1]
        simpa [rep1, rep01] using step_mER_11 (encGuardedHalf specL L)
          ((1 : Fin 2) >> rep1 (d + 1) (encGuardedHalf specR rR))
  | (.t01, m) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      refine pack_sound (k := 4 * (m + 1)) ?_ ?_ ?_
      · simp [validState, validL_bumpL (2 * (m + 1)) hvL, validR_tail hvR]
      · rcases half_bumpL (2 * (m + 1)) L with ⟨wrL, hwrL, hhL⟩
        have hbL := (bitLen_bumpL (2 * (m + 1)) L).1
        exact mk_jblu_same_R (by omega) hhL
          (Or.inl ⟨[(.t01, m)], [], rR, rfl, rfl, by simp,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t01]; rfl, (rfl : 0 = _), rfl⟩)
          (by omega) (by omega) (by omega)
      · change ReachesInLastDir (4 * (m + 1)) Dir.right
          (encGuardedHalf specL L {{(4 : Fin 6)}}> encGuardedHalf specR ((.t01, m) :: rR))
          (encGuardedHalf specL (bumpL (2 * (m + 1)) L) {{(4 : Fin 6)}}> encGuardedHalf specR rR)
        rw [encR_t01, encL_bumpL]
        exact phase_mER_sweep1_dir m (encGuardedHalf specL L) (encGuardedHalf specR rR)
  | (.t0, 0) :: (.t01, m) :: rR =>
      simp only [stepMacroOrig, Option.some.injEq] at hs; subst hs
      have hvr : validR rR = true := validR_tail (validR_tail hvR)
      refine pack_sound (k := 3 + 4 * m) ?_ ?_ ?_
      · simp [validState, validL_bumpL (2 * m + 1) (validL_pushW10 1 hvL), hvr]
      · have hL := half_bump_pushW10 (2 * m) L
        exact mk_jblu_same_R (by omega) hL.2
          (Or.inl ⟨[(.t0, 0), (.t01, m)], [], rR, rfl, rfl, by simp,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t0, guardedFrameBitLen_R_t01]; rfl, (rfl : 0 = _), rfl⟩)
          (by omega) (by omega) (by omega)
      · change ReachesInLastDir (3 + 4 * m) Dir.right
          (encGuardedHalf specL L {{(4 : Fin 6)}}> encGuardedHalf specR ((.t0, 0) :: (.t01, m) :: rR))
          (encGuardedHalf specL (bumpL (2 * m + 1) (pushW10 1 L)) {{(4 : Fin 6)}}> encGuardedHalf specR rR)
        rw [encR_t0, encR_t01, encL_bumpL, encL_pushW10]
        cases m with
        | zero =>
            simpa [rep0, rep01, rep1, rep10] using
              step_mER_001 (encGuardedHalf specL L) (encGuardedHalf specR rR)
        | succ m' =>
            have h1 := (step_mER_001 (encGuardedHalf specL L)
              (rep01 (m' + 1) (encGuardedHalf specR rR))).2.1
            have h2 := phase_mER_sweep1_dir m'
              ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL L)
              (encGuardedHalf specR rR)
            have hl : rep1 (2 * (m' + 1)) ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL L) =
                rep1 (2 * (m' + 1) + 1) (rep10 1 (encGuardedHalf specL L)) := by
              rw [show 2 * (m' + 1) + 1 = 2 * (m' + 1) + 1 by rfl, rep1_add]; rfl
            rw [hl] at h2
            exact rld_cast (rld_trans h1 h2) (by omega)
  | [(.t0, _)] => simp [validR] at hvR
  | (.t0, _) :: (.t0, _) :: _ => simp [validR] at hvR
  | (.t0, _) :: (.t1, _) :: _ => simp [validR] at hvR
  | (.t0, _ + 1) :: (.t01, _) :: _ => simp [stepMacroOrig] at hs
theorem step_sound_orig_204 (s s' : GuardedStackState StackMode TokL TokR)
    (hv : validState s = true) (hs : stepMacroOrig s = some s') :
    validState s' = true ∧ ∃ k_step,
      SignedDirectedUnifiedJBLUGLC specL specR
        (modeIsRight s.mode) (modeIsRight s'.mode) 0 0 0 0 s.L s'.L s.R s'.R k_step ∧
      multiStep target_tm_204 (evalCfg204 s) k_step = some (evalCfg204 s') ∧
      GSFinalStepDir target_tm_204 (evalCfg204 s) k_step
        (if modeIsRight s'.mode then Dir.right else Dir.left) := by
  simp only [validState, Bool.and_eq_true] at hv
  rcases s with ⟨m, L, R⟩
  cases m with
  | mCL => exact step_sound_mCL L R s' hv.1 hv.2 hs
  | mBL => exact step_sound_mBL L R s' hv.1 hv.2 hs
  | mAR => exact step_sound_mAR L R s' hv.1 hv.2 hs
  | mER => exact step_sound_mER L R s' hv.1 hv.2 hs
/-- Every genuine `stepMacroOrig s = none` under `validState s = true` halts in **AT MOST `2` RAW STEPS** (`≤ 64`)! -/
theorem step_none_halts_orig_204 (s : GuardedStackState StackMode TokL TokR)
    (hv : validState s = true) (hnone : stepMacroOrig s = none) :
    ∃ k_halt cfg_h, k_halt ≤ 64 ∧
      multiStep target_tm_204 (evalCfg204 s) k_halt = some cfg_h ∧
      (step target_tm_204 cfg_h).isNone := by
  simp only [validState, Bool.and_eq_true] at hv
  rcases s with ⟨m, L, R⟩
  cases m with
  | mCL =>
      match L, R with
      | [], [] =>
          rcases halt_mCL_zero default with ⟨ch, hms, hn⟩
          refine ⟨1, ch, by omega, ?_, hn⟩
          simpa [evalCfg204, encL_nil, encR_nil, zero_cons_default_fin2] using hms
      | [], (.t01, dm) :: rR =>
          rcases halt_mCL_zero ((1 : Fin 2) >> rep01 dm (encGuardedHalf specR rR)) with ⟨ch, hms, hn⟩
          refine ⟨1, ch, by omega, ?_, hn⟩
          change multiStep target_tm_204
            ((default : ListBlank (Fin 2)) <{{(2 : Fin 6)}} encGuardedHalf specR ((.t01, dm) :: rR)) 1 = some ch
          rw [encR_t01]; exact hms
      | [], (.t0, d) :: rR =>
          rcases halt_mCL_zero (rep0 d (encGuardedHalf specR rR)) with ⟨ch, hms, hn⟩
          refine ⟨1, ch, by omega, ?_, hn⟩
          change multiStep target_tm_204
            ((default : ListBlank (Fin 2)) <{{(2 : Fin 6)}} encGuardedHalf specR ((.t0, d) :: rR)) 1 = some ch
          rw [encR_t0]; exact hms
      | [], (.t1, 0) :: _ | [], (.t1, 1) :: _ | [], (.t1, 2) :: _ | [], (.t1, 3) :: _
      | [], (.t1, _ + 4) :: _
      | (.o1, _) :: _, _ | (.w10, 0) :: _, _ | (.w10, _ + 1) :: _, _ =>
          simp [stepMacroOrig] at hnone
  | mBL =>
      match L with
      | [] | (.w10, 0) :: _ | (.w10, _ + 1) :: _ => simp [stepMacroOrig] at hnone
      | (.o1, d) :: rL =>
          by_cases hodd : d % 2 == 1
          · simp [stepMacroOrig, hodd] at hnone
          · match rL with
            | [] => simp [validL] at hv
            | (.o1, _) :: _ => simp [validL] at hv
            | (.w10, 0) :: _ | (.w10, 1) :: _ | (.w10, _ + 2) :: _ =>
                simp [stepMacroOrig, hodd] at hnone
  | mAR =>
      match R with
      | [] | [(.t1, 0)] | (.t1, 0) :: (.t01, _) :: _
      | (.t1, 0) :: (.t0, 0) :: (.t01, _) :: _
      | (.t1, 0) :: (.t0, 1) :: (.t01, 0) :: _
      | (.t1, 0) :: (.t0, 1) :: (.t01, _ + 1) :: _
      | (.t1, 0) :: (.t0, 2) :: (.t01, _) :: _
      | (.t1, 0) :: (.t0, _ + 3) :: (.t01, _) :: _
      | (.t1, 1) :: _ | (.t1, 2) :: _ | (.t1, _ + 3) :: _
      | (.t01, _) :: _
      | (.t0, 0) :: (.t01, 0) :: _ | (.t0, 0) :: (.t01, _ + 1) :: _
      | (.t0, 1) :: (.t01, _) :: _ | (.t0, _ + 2) :: (.t01, _) :: _ =>
          simp [stepMacroOrig] at hnone
      | (.t1, 0) :: (.t1, _) :: _ | (.t1, 0) :: [(.t0, _)]
      | (.t1, 0) :: (.t0, _) :: (.t0, _) :: _ | (.t1, 0) :: (.t0, _) :: (.t1, _) :: _
      | [(.t0, _)] | (.t0, _) :: (.t0, _) :: _ | (.t0, _) :: (.t1, _) :: _ =>
          simp [validR] at hv
  | mER =>
      match R with
      | [] =>
          rcases halt_mER_000 (encGuardedHalf specL L) default with ⟨ch, hms, hn⟩
          refine ⟨2, ch, by omega, ?_, hn⟩
          simpa [evalCfg204, encR_nil, zero_cons_default_fin2] using hms
      | (.t0, k + 1) :: (.t01, m) :: rR =>
          have hr : encGuardedHalf specR ((.t0, k + 1) :: (.t01, m) :: rR) =
              (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                (rep0 k ((1 : Fin 2) >> rep01 m (encGuardedHalf specR rR))) := by
            rw [encR_t0, encR_t01]
            have hcomm : ∀ (n : ℕ) (x : ListBlank (Fin 2)),
                rep0 n ((0 : Fin 2) >> x) = (0 : Fin 2) >> rep0 n x := by
              intro n x
              have h1 := rep0_add n 1 x
              have h2 := rep0_add 1 n x
              rw [Nat.add_comm n 1] at h1
              exact h1.symm.trans h2
            change rep0 (k + 2) ((0 : Fin 2) >> (1 : Fin 2) >> rep01 m (encGuardedHalf specR rR)) = _
            have hsh : rep0 (k + 2) ((0 : Fin 2) >> (1 : Fin 2) >> rep01 m (encGuardedHalf specR rR)) =
                (0 : Fin 2) >> (0 : Fin 2) >> rep0 k ((0 : Fin 2) >> (1 : Fin 2) >>
                  rep01 m (encGuardedHalf specR rR)) := by
              rw [show k + 2 = 2 + k by omega, rep0_add]; rfl
            rw [hsh, hcomm]
          rcases halt_mER_000 (encGuardedHalf specL L)
            (rep0 k ((1 : Fin 2) >> rep01 m (encGuardedHalf specR rR))) with ⟨ch, hms, hn⟩
          refine ⟨2, ch, by omega, ?_, hn⟩
          change multiStep target_tm_204 (encGuardedHalf specL L {{(4 : Fin 6)}}>
            encGuardedHalf specR ((.t0, k + 1) :: (.t01, m) :: rR)) 2 = some ch
          rw [hr]; exact hms
      | [(.t1, 0)] | (.t1, 0) :: (.t01, _) :: _
      | (.t1, 0) :: (.t0, 0) :: (.t01, _) :: _
      | (.t1, 0) :: (.t0, 1) :: (.t01, 0) :: _
      | (.t1, 0) :: (.t0, 1) :: (.t01, _ + 1) :: _
      | (.t1, 0) :: (.t0, 2) :: (.t01, _) :: _
      | (.t1, 0) :: (.t0, _ + 3) :: (.t01, _) :: _
      | (.t1, 1) :: _ | (.t1, 2) :: _ | (.t1, _ + 3) :: _
      | (.t01, _) :: _ | (.t0, 0) :: (.t01, _) :: _ =>
          simp [stepMacroOrig] at hnone
      | (.t1, 0) :: (.t1, _) :: _ | (.t1, 0) :: [(.t0, _)]
      | (.t1, 0) :: (.t0, _) :: (.t0, _) :: _ | (.t1, 0) :: (.t0, _) :: (.t1, _) :: _
      | [(.t0, _)] | (.t0, _) :: (.t0, _) :: _ | (.t0, _) :: (.t1, _) :: _ =>
          simp [validR] at hv
/-! ### 12-Step Fused `mCL` `(.w10, 3)` Sweep & Final `stepStack` Soundness (`#204` & `#626`) -/
private theorem step_sound_mCL_fused_w10_3 (e : ℕ)
    (rL : List (TokL × ℕ)) (rR : List (TokR × ℕ))
    (hv : validState ⟨.mCL, (.w10, 3) :: rL, (.t1, e + 7) :: rR⟩ = true) :
    validState ⟨.mCL, rL, (.t1, 0) :: (.t01, 4) :: (.t1, 1) :: (.t01, 0) :: (.t1, e) :: rR⟩ = true ∧
    ∃ k_step,
      UnifiedJBLU specL specR false false 0 0 0 0
        ((.w10, 3) :: rL) rL
        ((.t1, e + 7) :: rR) ((.t1, 0) :: (.t01, 4) :: (.t1, 1) :: (.t01, 0) :: (.t1, e) :: rR)
        k_step ∧
      multiStep target_tm_204
        (evalCfg204 ⟨.mCL, (.w10, 3) :: rL, (.t1, e + 7) :: rR⟩) k_step =
        some (evalCfg204 ⟨.mCL, rL, (.t1, 0) :: (.t01, 4) :: (.t1, 1) :: (.t01, 0) :: (.t1, e) :: rR⟩) := by
  let s0  : GuardedStackState StackMode TokL TokR := ⟨.mCL, (.w10, 3) :: rL, (.t1, e + 7) :: rR⟩
  let s1  : GuardedStackState StackMode TokL TokR := ⟨.mER, (.o1, 1) :: (.w10, 2) :: rL, (.t1, e + 7) :: rR⟩
  let s2  : GuardedStackState StackMode TokL TokR := ⟨.mBL, (.o1, 2) :: (.w10, 2) :: rL, (.t01, 0) :: (.t1, e + 4) :: rR⟩
  let s3  : GuardedStackState StackMode TokL TokR := ⟨.mER, (.o1, 1) :: (.w10, 0) :: rL, (.t1, 0) :: (.t01, 2) :: (.t1, e + 4) :: rR⟩
  let s4  : GuardedStackState StackMode TokL TokR := ⟨.mAR, (.w10, 1) :: (.o1, 3) :: (.w10, 0) :: rL, (.t1, e + 5) :: rR⟩
  let s5  : GuardedStackState StackMode TokL TokR := ⟨.mCL, (.w10, 1) :: (.o1, 3) :: (.w10, 0) :: rL, (.t1, 0) :: (.t01, 0) :: (.t1, e + 2) :: rR⟩
  let s6  : GuardedStackState StackMode TokL TokR := ⟨.mER, (.o1, 1) :: (.w10, 0) :: (.o1, 3) :: (.w10, 0) :: rL, (.t1, 0) :: (.t01, 0) :: (.t1, e + 2) :: rR⟩
  let s7  : GuardedStackState StackMode TokL TokR := ⟨.mAR, (.o1, 3) :: (.w10, 0) :: (.o1, 3) :: (.w10, 0) :: rL, (.t1, e + 3) :: rR⟩
  let s8  : GuardedStackState StackMode TokL TokR := ⟨.mCL, (.o1, 3) :: (.w10, 0) :: (.o1, 3) :: (.w10, 0) :: rL, (.t1, 0) :: (.t01, 0) :: (.t1, e) :: rR⟩
  let s9  : GuardedStackState StackMode TokL TokR := ⟨.mCL, (.w10, 0) :: (.o1, 3) :: (.w10, 0) :: rL, (.t1, 4) :: (.t01, 0) :: (.t1, e) :: rR⟩
  let s10 : GuardedStackState StackMode TokL TokR := ⟨.mER, (.o1, 5) :: (.w10, 0) :: rL, (.t1, 4) :: (.t01, 0) :: (.t1, e) :: rR⟩
  let s11 : GuardedStackState StackMode TokL TokR := ⟨.mBL, (.o1, 6) :: (.w10, 0) :: rL, (.t01, 0) :: (.t1, 1) :: (.t01, 0) :: (.t1, e) :: rR⟩
  let s12 : GuardedStackState StackMode TokL TokR := ⟨.mCL, rL, (.t1, 0) :: (.t01, 4) :: (.t1, 1) :: (.t01, 0) :: (.t1, e) :: rR⟩
  rcases step_sound_orig_204 s0  s1  hv  rfl with ⟨hv1,  k1,  hj1,  hm1,  _⟩
  rcases step_sound_orig_204 s1  s2  hv1 rfl with ⟨hv2,  k2,  hj2,  hm2,  _⟩
  rcases step_sound_orig_204 s2  s3  hv2 rfl with ⟨hv3,  k3,  hj3,  hm3,  _⟩
  rcases step_sound_orig_204 s3  s4  hv3 rfl with ⟨hv4,  k4,  hj4,  hm4,  _⟩
  rcases step_sound_orig_204 s4  s5  hv4 rfl with ⟨hv5,  k5,  hj5,  hm5,  _⟩
  rcases step_sound_orig_204 s5  s6  hv5 rfl with ⟨hv6,  k6,  hj6,  hm6,  _⟩
  rcases step_sound_orig_204 s6  s7  hv6 rfl with ⟨hv7,  k7,  hj7,  hm7,  _⟩
  rcases step_sound_orig_204 s7  s8  hv7 rfl with ⟨hv8,  k8,  hj8,  hm8,  _⟩
  rcases step_sound_orig_204 s8  s9  hv8 rfl with ⟨hv9,  k9,  hj9,  hm9,  _⟩
  rcases step_sound_orig_204 s9  s10 hv9 rfl with ⟨hv10, k10, hj10, hm10, _⟩
  rcases step_sound_orig_204 s10 s11 hv10 rfl with ⟨hv11, k11, hj11, hm11, _⟩
  rcases step_sound_orig_204 s11 s12 hv11 rfl with ⟨hv12, k12, hj12, hm12, _⟩
  have h1c := multiStep_add target_tm_204 _ _ _ _ _ (multiStep_add target_tm_204 _ _ _ _ _
    (multiStep_add target_tm_204 _ _ _ _ _ (multiStep_add target_tm_204 _ _ _ _ _
    (multiStep_add target_tm_204 _ _ _ _ _ (multiStep_add target_tm_204 _ _ _ _ _
    (multiStep_add target_tm_204 _ _ _ _ _ (multiStep_add target_tm_204 _ _ _ _ _
    (multiStep_add target_tm_204 _ _ _ _ _ (multiStep_add target_tm_204 _ _ _ _ _
    (multiStep_add target_tm_204 _ _ _ _ _ hm1 hm2) hm3) hm4) hm5) hm6) hm7) hm8) hm9) hm10) hm11) hm12
  have hk1 : 1 ≤ k1 := hj1.1
  have hHalfL : HalfUpdate specL ((.w10, 3) :: rL) rL 8 0 false := by
    refine Or.inl ⟨[(.w10, 3)], [], rL, rfl, rfl, ?_, rfl, rfl⟩
    simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_w10]
  have hHalfR : HalfUpdate specR ((.t1, e + 7) :: rR)
      ((.t1, 0) :: (.t01, 4) :: (.t1, 1) :: (.t01, 0) :: (.t1, e) :: rR) 7 15 true := by
    refine Or.inr ⟨[], [(.t1, 0), (.t01, 4), (.t1, 1), (.t01, 0)], .t1, e + 7, e, rR,
      rfl, rfl, by decide, ?_, ?_, ?_⟩
    · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]
    · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
    · have h1 : e < e + 7 := by omega
      have h2 : 2 ≤ e + 7 := by omega
      simp [h1, h2]
  have hGrowR : guardedStackBitLen specR ((.t1, e + 7) :: rR) <
      guardedStackBitLen specR ((.t1, 0) :: (.t01, 4) :: (.t1, 1) :: (.t01, 0) :: (.t1, e) :: rR) := by
    simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01]
    omega
  refine ⟨hv12, k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12, ?_, h1c⟩
  refine ⟨by omega, 8, 0, 7, 15, false, true, hHalfL, hHalfR, by omega, by omega,
    by intro ⟨⟨hc, _⟩, _⟩; exact Bool.noConfusion hc,
    fun _ => ⟨Or.inr (by omega), rfl⟩,
    Bool.noConfusion,
    fun _ => Or.inl (by omega)⟩
theorem step_sound_204 (s s' : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) (hs : stepStack s = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L)
        (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm_204 (evalCfg204 s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm_204 (evalCfg204 s) n Dir.right) ∧
      multiStep target_tm_204 (evalCfg204 s) n = some (evalCfg204 s') := by
  rw [evalOneSidedValid_iff_validState] at hv ⊢
  rcases s with ⟨m, L, R⟩
  have hfromOrig : stepMacroOrig ⟨m, L, R⟩ = some s' →
      validState s' = true ∧ ∃ n,
        UnifiedJBLU specL specR (modeIsRight m) (modeIsRight s'.mode)
          (gsEffCushionLen specL (modePfxL m) L)
          (gsEffCushionLen specR (modePfxR m) R)
          (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
          (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
          L s'.L R s'.R n ∧
        (modeIsRight m = true → modeIsRight s'.mode = false →
          GSFinalStepDir target_tm_204 (evalCfg204 ⟨m, L, R⟩) n Dir.left) ∧
        (modeIsRight m = false → modeIsRight s'.mode = true →
          GSFinalStepDir target_tm_204 (evalCfg204 ⟨m, L, R⟩) n Dir.right) ∧
        multiStep target_tm_204 (evalCfg204 ⟨m, L, R⟩) n = some (evalCfg204 s') := by
    intro hso
    rcases step_sound_orig_204 ⟨m, L, R⟩ s' hv hso with ⟨hv', k, hj, hms, hdir⟩
    refine ⟨hv', k, jblu_to_live hj, ?_, ?_, hms⟩
    · intro _ h2; rw [h2] at hdir; exact hdir
    · intro _ h2; rw [h2] at hdir; exact hdir
  cases m with
  | mBL => exact hfromOrig hs
  | mAR => exact hfromOrig hs
  | mER => exact hfromOrig hs
  | mCL =>
      match L, R with
      | (.w10, 3) :: rL, (.t1, e + 7) :: rR =>
          simp only [stepStack, Option.some.injEq] at hs
          subst hs
          rcases step_sound_mCL_fused_w10_3 e rL rR hv with ⟨hv', k, hj, hms⟩
          exact ⟨hv', k, hj, fun h => Bool.noConfusion h, fun _ h => Bool.noConfusion h, hms⟩
      | [], _ | (.o1, _) :: _, _ | (.w10, 0) :: _, _ | (.w10, 1) :: _, _ | (.w10, 2) :: _, _
      | (.w10, _ + 4) :: _, _ | (.w10, 3) :: _, [] | (.w10, 3) :: _, (.t01, _) :: _
      | (.w10, 3) :: _, (.t0, _) :: _ | (.w10, 3) :: _, (.t1, 0) :: _ | (.w10, 3) :: _, (.t1, 1) :: _
      | (.w10, 3) :: _, (.t1, 2) :: _ | (.w10, 3) :: _, (.t1, 3) :: _ | (.w10, 3) :: _, (.t1, 4) :: _
      | (.w10, 3) :: _, (.t1, 5) :: _ | (.w10, 3) :: _, (.t1, 6) :: _ =>
          exact hfromOrig hs
theorem step_sound_626 (s s' : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) (hs : stepStack s = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L)
        (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm_626 (evalCfg626 s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm_626 (evalCfg626 s) n Dir.right) ∧
      multiStep target_tm_626 (evalCfg626 s) n = some (evalCfg626 s') := by
  rcases step_sound_204 s s' hv hs with ⟨hv', n, hj, hdl, hdr, hms⟩
  refine ⟨hv', n, hj,
    fun h1 h2 => finalStepDir_relabel (hdl h1 h2),
    fun h1 h2 => finalStepDir_relabel (hdr h1 h2), ?_⟩
  simp only [evalCfg626]; rw [multiStep_relabel, hms]; rfl
theorem step_none_halts_204 (s : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) (hnone : stepStack s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      n_h ≤ 64 ∧ multiStep target_tm_204 (evalCfg204 s) n_h = some cfg_h ∧
      (step target_tm_204 cfg_h).isNone := by
  rw [evalOneSidedValid_iff_validState] at hv
  apply step_none_halts_orig_204 s hv
  rcases s with ⟨m, L, R⟩
  cases m with
  | mBL | mAR | mER => exact hnone
  | mCL =>
      match L, R with
      | (.w10, 3) :: _, (.t1, _ + 7) :: _ => simp [stepStack] at hnone
      | [], _ | (.o1, _) :: _, _ | (.w10, 0) :: _, _ | (.w10, 1) :: _, _ | (.w10, 2) :: _, _
      | (.w10, _ + 4) :: _, _ | (.w10, 3) :: _, [] | (.w10, 3) :: _, (.t01, _) :: _
      | (.w10, 3) :: _, (.t0, _) :: _ | (.w10, 3) :: _, (.t1, 0) :: _ | (.w10, 3) :: _, (.t1, 1) :: _
      | (.w10, 3) :: _, (.t1, 2) :: _ | (.w10, 3) :: _, (.t1, 3) :: _ | (.w10, 3) :: _, (.t1, 4) :: _
      | (.w10, 3) :: _, (.t1, 5) :: _ | (.w10, 3) :: _, (.t1, 6) :: _ =>
          exact hnone
theorem step_none_halts_626 (s : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) (hnone : stepStack s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      n_h ≤ 64 ∧ multiStep target_tm_626 (evalCfg626 s) n_h = some cfg_h ∧
      (step target_tm_626 cfg_h).isNone := by
  rcases step_none_halts_204 s hv hnone with ⟨kh, ch, hle, hms, hisNone⟩
  refine ⟨kh, mapCfg perm204to626 ch, hle, ?_, ?_⟩
  · simp only [evalCfg626]; rw [multiStep_relabel, hms]; rfl
  · rw [step_relabel]
    cases hst : step target_tm_204 ch with
    | none => rfl
    | some _ => rw [hst] at hisNone; simp at hisNone
end BusyBeaver.M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA
