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

/-!
# Sweep Shard B (`SolutionPart2`, base `797:#735 / 608:#557`, mirror-transported to `797:#587 / 608:#443` in `SolutionPart6`) (`TokL4 + TokR3`)

- Right-facing inductive sweep (`sweep_E_001`, `sweep_E_001_dir`)
- Unconditional `GSFinalStepDir` + `UnifiedJBLU` + `validL`/`validR` soundness
  for right-facing modes `mAR` and `mER` (`step_sim_right_modes`)
- Strict halting-exit soundness (`step_none_halts_of_validLR`, `n_h ≤ 3 ≤ 64`).
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH

-- ============================================================================
-- Section 1: Small Length, Validity, Encoding & Sweep Helpers
-- ============================================================================

private lemma list_pow_two_lb (w : List (Fin 2)) (z : zB) : (w ^ 2) +> z = w +> (w +> z) := by
  rw [list_pow_succ_left, append_assoc_lb, list_pow_one_lb]
private lemma list_pow_three_lb (w : List (Fin 2)) (z : zB) : (w ^ 3) +> z = w +> (w +> (w +> z)) := by
  rw [list_pow_succ_left, append_assoc_lb, list_pow_two_lb]
private lemma list_pow_four_lb (w : List (Fin 2)) (z : zB) : (w ^ 4) +> z = w +> (w +> (w +> (w +> z))) := by
  rw [list_pow_succ_left, append_assoc_lb, list_pow_three_lb]

private lemma encR_R001_unfold (d : ℕ) (Rs : List (TokL × ℕ)) :
    encGuardedHalf specR ((.R001, d) :: Rs) =
      (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (([(0 : Fin 2), 0, 1] ^ d) +> encGuardedHalf specR Rs))) := by
  rw [encR_R001, list_pow_succ_left, append_assoc_lb]; rfl

private lemma encR_push01R (xs : List (TokL × ℕ)) :
    encGuardedHalf specR (push01R xs) = (0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR xs) := by
  simp [push01R, encR_R0, encR_push1R, list_pow_one_lb, ListBlank.append]

private lemma encR_push011R (xs : List (TokL × ℕ)) :
    encGuardedHalf specR (push011R xs) = (0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR xs)) := by
  simp [push011R, encR_R0, encR_push1R, list_pow_one_lb, list_pow_two_lb, ListBlank.append]

private lemma encR_push0101R (xs : List (TokL × ℕ)) :
    encGuardedHalf specR (push0101R xs) =
      (0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR xs))) := by
  simp [push0101R, encR_R0, encR_R1, encR_push1R, list_pow_one_lb, ListBlank.append]

private lemma validR_tail {r : TokL × ℕ} {rest : List (TokL × ℕ)} (h : validR (r :: rest) = true) :
    validR rest = true := by
  rcases r with ⟨t, d⟩
  cases rest with
  | nil => rfl
  | cons r2 rs =>
      rcases r2 with ⟨t2, d2⟩
      cases t with
      | R0 =>
          cases t2 with
          | R0 => simp [validR] at h
          | R1 => cases d with | zero => simpa [validR] using h | succ _ => simp [validR] at h
          | R001 => simpa [validR] using h
      | R1 => cases t2 with | R1 => simp [validR] at h | _ => simpa [validR] using h
      | R001 => cases t2 with | R001 => simp [validR] at h | _ => simpa [validR] using h

private lemma validR_dec_R0_ge1 {d : ℕ} {rest : List (TokL × ℕ)}
    (h : validR ((.R0, d + 1) :: rest) = true) : validR ((.R0, d) :: rest) = true := by
  cases rest with
  | nil => simp [validR] at h
  | cons r2 rs =>
      rcases r2 with ⟨t2, d2⟩
      cases t2 with
      | R0 => simp [validR] at h
      | R1 => simp [validR] at h
      | R001 => simpa [validR] using h

private lemma validR_dec_R1 {d : ℕ} {rest : List (TokL × ℕ)}
    (h : validR ((.R1, d + 1) :: rest) = true) : validR ((.R0, 0) :: (.R1, d) :: rest) = true := by
  simp only [validR]; rw [validR_head_count_R1 d (d + 1) rest]; exact h

private lemma validR_dec_R001 {d : ℕ} {rest : List (TokL × ℕ)}
    (h : validR ((.R001, d + 1) :: rest) = true) : validR ((.R0, 0) :: (.R1, 1) :: (.R001, d) :: rest) = true := by
  simp only [validR]; rw [validR_head_count_R001 d (d + 1) rest]; exact h

private lemma validR_dec_R001_0101 {d : ℕ} {rest : List (TokL × ℕ)}
    (h : validR ((.R001, d + 1) :: rest) = true) :
    validR ((.R0, 0) :: (.R1, 0) :: (.R0, 0) :: (.R1, 0) :: (.R001, d) :: rest) = true := by
  simp only [validR]; rw [validR_head_count_R001 d (d + 1) rest]; exact h

private lemma validR_push01R {xs : List (TokL × ℕ)} (h : validR xs = true) :
    validR (push01R xs) = true := by
  have h1 := validR_push1R 0 xs h
  cases xs with
  | nil => rfl
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t <;> simpa [push01R, push1R, validR] using h1

private lemma validR_push011R {xs : List (TokL × ℕ)} (h : validR xs = true) :
    validR (push011R xs) = true := by
  have h1 := validR_push1R 1 xs h
  cases xs with
  | nil => rfl
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t <;> simpa [push011R, push1R, validR] using h1

private lemma validR_push0101R {xs : List (TokL × ℕ)} (h : validR xs = true) :
    validR (push0101R xs) = true := by
  have h1 := validR_push01R h
  simpa [push0101R, push01R, validR] using h1

private lemma sblL_push011L (k : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specL (push011L k xs) = guardedStackBitLen specL xs + 3 * (k + 1) := by
  cases xs with
  | nil => simp [push011L, sblL_cons, sblL_nil, recLenL_L011]
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [push011L, sblL_cons, recLenL_L011, recLenL_L0, recLenL_L1, recLenL_L01] <;> omega

private lemma sblL_push011L_opt (k : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specL (push011L_opt k xs) = guardedStackBitLen specL xs + 3 * k := by
  cases k with
  | zero => simp [push011L_opt]
  | succ k' => simpa [push011L_opt] using sblL_push011L k' xs

private lemma sblL_push01L (k : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specL (push01L k xs) = guardedStackBitLen specL xs + 2 * (k + 1) := by
  cases xs with
  | nil => simp [push01L, sblL_cons, sblL_nil, recLenL_L01]
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | L01 => simp [push01L, sblL_cons, recLenL_L01]; omega
      | L0 => simp [push01L, sblL_cons, recLenL_L01, recLenL_L0]; omega
      | L011 => simp [push01L, sblL_cons, recLenL_L01, recLenL_L011]; omega
      | L1 =>
          cases d with
          | zero =>
              cases k <;> simp [push01L, sblL_push011L, sblL_cons, recLenL_L01, recLenL_L1] <;> omega
          | succ d' =>
              cases k <;> simp [push01L, sblL_cons, recLenL_L01, recLenL_L011, recLenL_L1] <;> omega

private lemma sblL_push0L (xs : List (TokR × ℕ)) (h : xs ≠ []) :
    guardedStackBitLen specL (push0L xs) = guardedStackBitLen specL xs + 1 := by
  cases xs with
  | nil => exact absurd rfl h
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => simp [push0L, sblL_cons, recLenL_L0]; omega
      | L01 => simp [push0L, sblL_cons, recLenL_L0, recLenL_L01]; omega
      | L011 => simp [push0L, sblL_cons, recLenL_L0, recLenL_L011]; omega
      | L1 =>
          match d with
          | 0 => simp [push0L, sblL_push01L, sblL_cons, recLenL_L1]; omega
          | 1 => simp [push0L, sblL_push011L, sblL_cons, recLenL_L1]; omega
          | d' + 2 => simp [push0L, sblL_cons, recLenL_L011, recLenL_L1]; omega

private lemma sblL_push0L_cons (x : TokR × ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specL (push0L (x :: xs)) = guardedStackBitLen specL (x :: xs) + 1 :=
  sblL_push0L (x :: xs) (by simp)

private lemma sblR_push0R_cons (x : TokL × ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specR (push0R (x :: xs)) = guardedStackBitLen specR (x :: xs) + 1 := by
  have h := sblR_push0R (x :: xs)
  simp only [List.cons_ne_nil, ↓reduceIte] at h
  omega

private lemma chu_push01R (xs : List (TokL × ℕ)) :
    HalfUpdate specR xs (push01R xs) 0 2 false := by
  have h := chu_prepend specR [(.R0, 0)] (hu_push1R 0 xs)
  simpa [push01R, sblR_cons, sblR_nil, recLenR_R0] using h

private lemma chu_push011R (xs : List (TokL × ℕ)) :
    HalfUpdate specR xs (push011R xs) 0 3 false := by
  have h := chu_prepend specR [(.R0, 0)] (hu_push1R 1 xs)
  simpa [push011R, sblR_cons, sblR_nil, recLenR_R0] using h

private lemma chu_push0101R (xs : List (TokL × ℕ)) :
    HalfUpdate specR xs (push0101R xs) 0 4 false := by
  have h := chu_prepend specR [(.R0, 0), (.R1, 0), (.R0, 0)] (hu_push1R 0 xs)
  simpa [push0101R, sblR_cons, sblR_nil, recLenR_R0, recLenR_R1] using h

private lemma chu_push0L_w (xs : List (TokR × ℕ)) :
    ∃ rd wr p, rd ≤ 2 ∧ wr ≤ 3 ∧
      (p = true → guardedStackBitLen specL xs < guardedStackBitLen specL (push0L xs)) ∧
      HalfUpdate specL xs (push0L xs) rd wr p := by
  obtain ⟨rd, wr, p, hchu, hrd, hwr⟩ := hu_push0L xs
  refine ⟨rd, wr, p, hrd, by omega, ?_, hchu⟩
  intro hp
  cases xs with
  | nil =>
      rcases hchu with ⟨_, _, _, _, _, _, _, hpf⟩ | ⟨u, _, _, _, _, _, hu, _⟩
      · exact absurd (hp.symm.trans hpf) (by decide)
      · cases u <;> simp at hu
  | cons _ _ => rw [sblL_push0L_cons]; omega

private lemma chu_push0R_w (xs : List (TokL × ℕ)) :
    ∃ rd wr p, rd ≤ 2 ∧ wr ≤ 3 ∧
      (p = true → guardedStackBitLen specR xs < guardedStackBitLen specR (push0R xs)) ∧
      HalfUpdate specR xs (push0R xs) rd wr p := by
  obtain ⟨rd, wr, p, hchu, hrd, hwr⟩ := hu_push0R xs
  refine ⟨rd, wr, p, hrd, by omega, ?_, hchu⟩
  intro hp
  cases xs with
  | nil =>
      rcases hchu with ⟨_, _, _, _, _, _, _, hpf⟩ | ⟨u, _, _, _, _, _, hu, _⟩
      · exact absurd (hp.symm.trans hpf) (by decide)
      · cases u <;> simp at hu
  | cons _ _ => rw [sblR_push0R_cons]; omega

private lemma chu_push01L_w (k : ℕ) (xs : List (TokR × ℕ)) :
    ∃ rd wr p, rd ≤ 1 ∧ wr ≤ 2 * (k + 1) + 1 ∧
      (p = true → guardedStackBitLen specL xs < guardedStackBitLen specL (push01L k xs)) ∧
      HalfUpdate specL xs (push01L k xs) rd wr p := by
  obtain ⟨rd, wr, p, hchu, hrd, hwr⟩ := hu_push01L k xs
  refine ⟨rd, wr, p, hrd, by omega, ?_, hchu⟩
  intro _; rw [sblL_push01L]; omega

private lemma push011L_push01L_succ (m k : ℕ) (xs : List (TokR × ℕ)) :
    push011L m (push01L (k + 1) xs) = (.L011, m) :: push01L (k + 1) xs := by
  cases xs with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => cases d <;> rfl
      | L0 => rfl
      | L01 => rfl
      | L011 => rfl

private lemma chu_push011L_opt_push01L_succ (n k : ℕ) (xs : List (TokR × ℕ)) :
    ∃ rd wr p, rd ≤ 1 ∧ wr ≤ 3 * n + 2 * (k + 2) + 1 ∧
      (p = true → guardedStackBitLen specL xs < guardedStackBitLen specL (push011L_opt n (push01L (k + 1) xs))) ∧
      HalfUpdate specL xs (push011L_opt n (push01L (k + 1) xs)) rd wr p := by
  cases n with
  | zero => simpa [push011L_opt] using chu_push01L_w (k + 1) xs
  | succ m =>
      obtain ⟨rd, wr, p, hrd, hwr, _, hchu⟩ := chu_push01L_w (k + 1) xs
      refine ⟨rd, 3 * (m + 1) + wr, p, hrd, by omega, ?_, ?_⟩
      · intro _; rw [sblL_push011L_opt, sblL_push01L]; omega
      · have h := chu_prepend specL [(.L011, m)] hchu
        have hlen : guardedStackBitLen specL [(.L011, m)] = 3 * (m + 1) := by
          simp [sblL_cons, sblL_nil, recLenL_L011]
        rw [hlen] at h
        simpa [push011L_opt, push011L_push01L_succ] using h

lemma step_E_001_one (l r : zB) :
    multiStep tm735 (l {{4}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))) 5 =
      some (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))) {{4}}> r) :=
  ms_succ (step_E0_R _ _)
    (ms_succ (step_C0_R _ _)
      (ms_succ (step_D0_L _ _)
        (ms_succ (step_A0_R _ _)
          (ms_succ (step_B1_R _ _) (ms_zero _)))))

lemma dir_E_001_one (l r : zB) :
    GSFinalStepDir tm735 (l {{4}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))) 5 Dir.right :=
  ⟨((1 : Fin 2) >> ((1 : Fin 2) >> l)) {{2}}> ((1 : Fin 2) >> r),
    ms_succ (step_E0_R _ _)
      (ms_succ (step_C0_R _ _)
        (ms_succ (step_D0_L _ _)
          (ms_succ (step_A0_R _ _) (ms_zero _)))),
    dir_B1_R _ _⟩

lemma sweep_E_001 (n : ℕ) (l r : zB) :
    multiStep tm735 (l {{4}}> (([(0 : Fin 2), 0, 1] ^ n) +> r)) (5 * n) =
      some ((([(0 : Fin 2), 1, 1] ^ n) +> l) {{4}}> r) := by
  induction n generalizing l r with
  | zero => exact ms_zero _
  | succ k ih =>
      have h1 : multiStep tm735 (l {{4}}> (([(0 : Fin 2), 0, 1] ^ (k + 1)) +> r)) 5 =
          some (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))) {{4}}> (([(0 : Fin 2), 0, 1] ^ k) +> r)) := by
        rw [list_pow_succ_left, append_assoc_lb]
        exact step_E_001_one _ _
      have h2 := ih ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))) r
      have heq : ([(0 : Fin 2), 1, 1] ^ k) +> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))) =
          ([(0 : Fin 2), 1, 1] ^ (k + 1)) +> l := by
        have := pow_add_lb [(0 : Fin 2), 1, 1] k 1 l
        simpa [list_pow_one_lb, ListBlank.append] using this.symm
      rw [heq] at h2
      have hk : 5 + 5 * k = 5 * (k + 1) := by omega
      rw [← hk]; exact ms_trans h1 h2

lemma sweep_E_001_dir (n : ℕ) (l r : zB) :
    GSFinalStepDir tm735 (l {{4}}> (([(0 : Fin 2), 0, 1] ^ (n + 1)) +> r)) (5 * (n + 1)) Dir.right := by
  have hcomm : ([(0 : Fin 2), 0, 1] ^ (n + 1)) +> r =
      ([(0 : Fin 2), 0, 1] ^ n) +> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r))) := by
    have := pow_add_lb [(0 : Fin 2), 0, 1] n 1 r
    simpa [list_pow_one_lb, ListBlank.append] using this
  rw [hcomm, show 5 * (n + 1) = 5 * n + 5 by omega]
  exact final_dir_prepend (sweep_E_001 n l _) (by decide) (dir_E_001_one _ r)


-- ============================================================================
-- Section 2: Unconditional `GSFinalStepDir` + `UnifiedJBLU` Builders
-- ============================================================================

/-- Unconditional `UnifiedJBLU` + `GSFinalStepDir` progress obligation. -/
abbrev StepProgressR (s s' : GuardedStackState StackMode TokR TokL) (n : ℕ) : Prop :=
  UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
    (gsEffCushionLen specL (modePfxL s.mode) s.L)
    (gsEffCushionLen specR (modePfxR s.mode) s.R)
    (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
    (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
    s.L s'.L s.R s'.R n ∧
  GSFinalStepDir tm735 (evalStackCfg735 s) n (if modeIsRight s'.mode then Dir.right else Dir.left)

/-- Guard-independent simulation contract with unconditional `GSFinalStepDir`. -/
def StepSimContractR (s s' : GuardedStackState StackMode TokR TokL) : Prop :=
  (validL s'.L = true ∧ validR s'.R = true) ∧
  ∃ n, StepProgressR s s' n ∧ ((evalStackCfg735 s) [tm735]⊢^{n} evalStackCfg735 s')

private lemma ujblu_RR {m m' : StackMode} {L L' : List (TokR × ℕ)} {R R' : List (TokL × ℕ)}
    {k rdL wrL rdR wrR : ℕ} {pL : Bool}
    (hm : modeIsRight m = true) (hm' : modeIsRight m' = true)
    (hk : 1 ≤ k)
    (hL : HalfUpdate specL L L' rdL wrL pL)
    (hR : HalfUpdate specR R R' rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hLgrow : L' = [] ∨ guardedStackBitLen specL L ≤ guardedStackBitLen specL L')
    (hpL : pL = true → guardedStackBitLen specL L < guardedStackBitLen specL L')
    (hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨m, L, R⟩) k Dir.right) :
    StepProgressR ⟨m, L, R⟩ ⟨m', L', R'⟩ k := by
  dsimp only [StepProgressR]
  rw [effCushionL_zero, effCushionR_zero, effCushionL_zero, effCushionR_zero, hm']
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, pL, false, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩, hdir⟩
  · simp
  · intro _; rw [hm]; exact ⟨by simpa using hLgrow, rfl⟩
  · intro hp; exact Or.inl (by simpa using hpL hp)
  · intro h; cases h

private lemma ujblu_RL {m m' : StackMode} {L L' : List (TokR × ℕ)} {R R' : List (TokL × ℕ)}
    {k rdL wrL rdR wrR : ℕ} {pL pR : Bool}
    (hm : modeIsRight m = true) (hm' : modeIsRight m' = false)
    (hk : 1 ≤ k)
    (hL : HalfUpdate specL L L' rdL wrL pL)
    (hR : HalfUpdate specR R R' rdR wrR pR)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hpL : pL = true → guardedStackBitLen specL L < guardedStackBitLen specL L')
    (hpR : pR = true → guardedStackBitLen specL L + guardedStackBitLen specR R ≤
        guardedStackBitLen specL L' + guardedStackBitLen specR R')
    (hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨m, L, R⟩) k Dir.left) :
    StepProgressR ⟨m, L, R⟩ ⟨m', L', R'⟩ k := by
  dsimp only [StepProgressR]
  rw [effCushionL_zero, effCushionR_zero, effCushionL_zero, effCushionR_zero]
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, pL, pR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩, by simpa [hm'] using hdir⟩
  · intro ⟨⟨hpl, hng⟩, _⟩; exact hng (by simpa using hpL hpl)
  · intro h; rw [hm, hm'] at h; cases h
  · intro hpl; exact Or.inl (by simpa using hpL hpl)
  · intro hpr; exact Or.inr ⟨hm, hm', by simpa using hpR hpr⟩

private lemma trace_A_00 (l r : zB) :
    multiStep tm735 (l {{1}}> ((0 : Fin 2) >> ((0 : Fin 2) >> r))) 3 =
      some (l <{{3}} ((0 : Fin 2) >> ((1 : Fin 2) >> r))) ∧
    GSFinalStepDir tm735 (l {{1}}> ((0 : Fin 2) >> ((0 : Fin 2) >> r))) 3 Dir.left := by
  have h1 := step_A0_R l ((0 : Fin 2) >> r)
  have h2 := step_B0_R ((1 : Fin 2) >> l) r
  have h3 := step_A1_L l ((1 : Fin 2) >> r)
  exact ⟨ms_succ h1 (ms_succ h2 (ms_succ h3 (ms_zero _))),
    ⟨((1 : Fin 2) >> l) <{{1}} ((1 : Fin 2) >> r), ms_succ h1 (ms_succ h2 (ms_zero _)), dir_A1_L _ _⟩⟩

private lemma trace_E_000_nil (r : zB) :
    multiStep tm735 ((default : zB) {{4}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> r)))) 7 =
      some ((default : zB) <{{2}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))) ∧
    GSFinalStepDir tm735 ((default : zB) {{4}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> r)))) 7 Dir.left := by
  have s1 : step tm735 (default {{4}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> r)))) =
      some (default {{3}}> ((0 : Fin 2) >> ((0 : Fin 2) >> r))) := by
    have h := step_E0_R default ((0 : Fin 2) >> ((0 : Fin 2) >> r)); rwa [zero_cons_default_lb] at h
  have s2 := step_C0_R default ((0 : Fin 2) >> r)
  have s3 : step tm735 (default <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> r))) =
      some (((1 : Fin 2) >> (default : zB)) {{1}}> ((0 : Fin 2) >> ((0 : Fin 2) >> r))) := by
    have h := step_D0_L default ((0 : Fin 2) >> ((0 : Fin 2) >> r)); rwa [zero_cons_default_lb] at h
  have s4 := step_A0_R ((1 : Fin 2) >> (default : zB)) ((0 : Fin 2) >> r)
  have s5 := step_B0_R ((1 : Fin 2) >> ((1 : Fin 2) >> (default : zB))) r
  have s6 := step_A1_L ((1 : Fin 2) >> (default : zB)) ((1 : Fin 2) >> r)
  have s7 := step_C1_L default ((0 : Fin 2) >> ((1 : Fin 2) >> r))
  exact ⟨ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_succ s4 (ms_succ s5 (ms_succ s6 (ms_succ s7 (ms_zero _))))))),
    ⟨((1 : Fin 2) >> (default : zB)) <{{3}} ((0 : Fin 2) >> ((1 : Fin 2) >> r)),
      ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_succ s4 (ms_succ s5 (ms_succ s6 (ms_zero _)))))), dir_C1_L _ _⟩⟩

private lemma trace_E_010_nil (r : zB) :
    multiStep tm735 ((default : zB) {{4}}> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> r)))) 7 =
      some (((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB)))) <{{0}} ((0 : Fin 2) >> r)) ∧
    GSFinalStepDir tm735 ((default : zB) {{4}}> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> r)))) 7 Dir.left := by
  have s1 : step tm735 (default {{4}}> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> r)))) =
      some (default {{3}}> ((1 : Fin 2) >> ((0 : Fin 2) >> r))) := by
    have h := step_E0_R default ((1 : Fin 2) >> ((0 : Fin 2) >> r)); rwa [zero_cons_default_lb] at h
  have s2 := step_C1_R default ((0 : Fin 2) >> r)
  have s3 : step tm735 (default <{{2}} ((0 : Fin 2) >> ((0 : Fin 2) >> r))) =
      some (default <{{1}} ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> r)))) := by
    have h := step_B0_L default ((0 : Fin 2) >> ((0 : Fin 2) >> r)); rwa [zero_cons_default_lb] at h
  have s4 : step tm735 (default <{{1}} ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> r)))) =
      some (((1 : Fin 2) >> (default : zB)) {{2}}> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> r)))) := by
    have h := step_A0_L default ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> r))); rwa [zero_cons_default_lb] at h
  have s5 := step_B1_R ((1 : Fin 2) >> (default : zB)) ((0 : Fin 2) >> ((0 : Fin 2) >> r))
  have s6 := step_E0_R ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB))) ((0 : Fin 2) >> r)
  have s7 := step_C0_R ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB)))) r
  exact ⟨ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_succ s4 (ms_succ s5 (ms_succ s6 (ms_succ s7 (ms_zero _))))))),
    ⟨((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB)))) {{3}}> ((0 : Fin 2) >> r),
      ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_succ s4 (ms_succ s5 (ms_succ s6 (ms_zero _)))))), dir_C0_R _ _⟩⟩

private lemma trace_E_011_nil (r : zB) :
    multiStep tm735 ((default : zB) {{4}}> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> r)))) 7 =
      some (((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB)))) <{{2}} ((0 : Fin 2) >> r)) ∧
    GSFinalStepDir tm735 ((default : zB) {{4}}> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> r)))) 7 Dir.left := by
  have s1 : step tm735 (default {{4}}> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> r)))) =
      some (default {{3}}> ((1 : Fin 2) >> ((1 : Fin 2) >> r))) := by
    have h := step_E0_R default ((1 : Fin 2) >> ((1 : Fin 2) >> r)); rwa [zero_cons_default_lb] at h
  have s2 := step_C1_R default ((1 : Fin 2) >> r)
  have s3 : step tm735 (default <{{2}} ((0 : Fin 2) >> ((1 : Fin 2) >> r))) =
      some (default <{{1}} ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))) := by
    have h := step_B0_L default ((0 : Fin 2) >> ((1 : Fin 2) >> r)); rwa [zero_cons_default_lb] at h
  have s4 : step tm735 (default <{{1}} ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))) =
      some (((1 : Fin 2) >> (default : zB)) {{2}}> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))) := by
    have h := step_A0_L default ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r))); rwa [zero_cons_default_lb] at h
  have s5 := step_B1_R ((1 : Fin 2) >> (default : zB)) ((0 : Fin 2) >> ((1 : Fin 2) >> r))
  have s6 := step_E0_R ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB))) ((1 : Fin 2) >> r)
  have s7 := step_C1_R ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB)))) r
  exact ⟨ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_succ s4 (ms_succ s5 (ms_succ s6 (ms_succ s7 (ms_zero _))))))),
    ⟨((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB)))) {{3}}> ((1 : Fin 2) >> r),
      ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_succ s4 (ms_succ s5 (ms_succ s6 (ms_zero _)))))), dir_C1_R _ _⟩⟩

-- ============================================================================
-- Section 3: Right-Facing Mode Soundness (`mAR`, `mER`)
-- ============================================================================

theorem step_sim_right_modes
    (m : StackMode) (hm : modeIsRight m = true)
    (L : List (TokR × ℕ)) (R : List (TokL × ℕ))
    (s' : GuardedStackState StackMode TokR TokL)
    (hvL : validL L = true) (hvR : validR R = true)
    (hs : stepStack735 ⟨m, L, R⟩ = some s') :
    StepSimContractR ⟨m, L, R⟩ s' := by
  cases m with
  | mBL => simp [modeIsRight] at hm
  | mCL => simp [modeIsRight] at hm
  | mDL => simp [modeIsRight] at hm
  | mAR =>
      match R with
      | [] =>
          simp [stepStack735] at hs; subst hs
          have ⟨hms, hdir⟩ := trace_A_00 (encGuardedHalf specL L) default
          have hms' : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, []⟩) 3 =
              some (evalStackCfg735 ⟨.mCL, L, [(.R0, 0), (.R1, 0)]⟩) := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R0, encR_R1, zero_cons_default_lb, ListBlank.append] using hms
          have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mAR, L, []⟩) 3 Dir.left := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, zero_cons_default_lb] using hdir
          exact ⟨⟨hvL, rfl⟩, 3,
            ujblu_RL rfl rfl (by decide) (chu_refl specL L)
              (by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1] using chu_A specR [] [(.R0, 0), (.R1, 0)] [])
              (by omega) (by omega) (by simp) (by simp) hdir', hms'⟩
      | (.R1, 0) :: rest =>
          simp [stepStack735] at hs; subst hs
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R1, 0) :: rest⟩) 1 =
              some (evalStackCfg735 ⟨.mCL, L, push0R rest⟩) := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R1, encR_push0R, ListBlank.append] using
              ms_succ (step_A1_R (encGuardedHalf specL L) (encGuardedHalf specR rest)) (ms_zero _)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mAR, L, (.R1, 0) :: rest⟩) 1 Dir.left := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R1, ListBlank.append] using
              final_dir_single (dir_A1_R (encGuardedHalf specL L) (encGuardedHalf specR rest))
          obtain ⟨rdR, wrR, pR, hrdR, hwrR, hltR, hchuR⟩ := chu_push0R_w rest
          have hchuR' := chu_drop_prefix specR [(.R1, 0)] hchuR
          have hlen : guardedStackBitLen specR [(.R1, 0)] = 1 := by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R1]
          rw [hlen] at hchuR'
          exact ⟨⟨hvL, (validR_push0R _ (validR_tail hvR))⟩, 1,
            ujblu_RL rfl rfl (by decide) (chu_refl specL L) hchuR' (by omega) (by omega) (by simp)
              (by intro hp; cases rest with
                  | nil => have := hltR hp; simp [push0R] at this
                  | cons _ _ => simp [sblR_push0R_cons, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R1]; omega) hdir, hms⟩
      | (.R1, d + 1) :: rest =>
          simp [stepStack735] at hs; subst hs
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R1, d + 1) :: rest⟩) 1 =
              some (evalStackCfg735 ⟨.mCL, L, (.R0, 0) :: (.R1, d) :: rest⟩) := by
            rw [evalStackCfg735, encR_R1, list_pow_succ_left, append_assoc_lb]
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R0, encR_R1, ListBlank.append] using
              ms_succ (step_A1_R (encGuardedHalf specL L) (([(1 : Fin 2)] ^ (d + 1)) +> encGuardedHalf specR rest)) (ms_zero _)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mAR, L, (.R1, d + 1) :: rest⟩) 1 Dir.left := by
            rw [evalStackCfg735, encR_R1, list_pow_succ_left, append_assoc_lb]
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, ListBlank.append] using
              final_dir_single (dir_A1_R (encGuardedHalf specL L) (([(1 : Fin 2)] ^ (d + 1)) +> encGuardedHalf specR rest))
          have hvR' : validR ((.R0, 0) :: (.R1, d) :: rest) = true := validR_dec_R1 hvR
          have hchuR := chu_B specR [] [(.R0, 0)] rest .R1 (d + 1) d (by decide)
          have hrd : guardedStackBitLen specR [] + (d + 1 - d) * specR.stride .R1 * (specR.word .R1).length = 1 := by
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specR]; omega
          have hwr : guardedStackBitLen specR [(.R0, 0)] + (d - (d + 1)) * specR.stride .R1 * (specR.word .R1).length = 1 := by
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0]; dsimp [specR]; omega
          rw [hrd, hwr] at hchuR
          exact ⟨⟨hvL, hvR'⟩, 1,
            ujblu_RL rfl rfl (by decide) (chu_refl specL L) hchuR (by omega) (by omega) (by simp)
              (by intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1]; omega) hdir, hms⟩
      | (.R001, 0) :: rest =>
          simp [stepStack735] at hs; subst hs
          have ⟨hms, hdir⟩ := trace_A_00 (encGuardedHalf specL L) ((1 : Fin 2) >> encGuardedHalf specR rest)
          have hms' : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R001, 0) :: rest⟩) 3 =
              some (evalStackCfg735 ⟨.mCL, L, push011R rest⟩) := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R001, encR_push011R, ListBlank.append] using hms
          have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mAR, L, (.R001, 0) :: rest⟩) 3 Dir.left := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R001, ListBlank.append] using hdir
          have hchuR := chu_drop_prefix specR [(.R001, 0)] (chu_push011R rest)
          have hlen : guardedStackBitLen specR [(.R001, 0)] = 3 := by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R001]
          rw [hlen] at hchuR
          exact ⟨⟨hvL, (validR_push011R (validR_tail hvR))⟩, 3,
            ujblu_RL rfl rfl (by decide) (chu_refl specL L) hchuR (by omega) (by omega) (by simp) (by simp) hdir', hms'⟩
      | (.R001, d + 1) :: rest =>
          simp [stepStack735] at hs; subst hs
          have ⟨hms, hdir⟩ := trace_A_00 (encGuardedHalf specL L) ((1 : Fin 2) >> (([(0 : Fin 2), 0, 1] ^ (d + 1)) +> encGuardedHalf specR rest))
          have hms' : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R001, d + 1) :: rest⟩) 3 =
              some (evalStackCfg735 ⟨.mCL, L, (.R0, 0) :: (.R1, 1) :: (.R001, d) :: rest⟩) := by
            rw [evalStackCfg735, encR_R001, list_pow_succ_left, append_assoc_lb]
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R0, encR_R1, encR_R001, ListBlank.append] using hms
          have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mAR, L, (.R001, d + 1) :: rest⟩) 3 Dir.left := by
            rw [evalStackCfg735, encR_R001, list_pow_succ_left, append_assoc_lb]
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, ListBlank.append] using hdir
          have hvR' : validR ((.R0, 0) :: (.R1, 1) :: (.R001, d) :: rest) = true := validR_dec_R001 hvR
          have hchuR := chu_B specR [] [(.R0, 0), (.R1, 1)] rest .R001 (d + 1) d (by decide)
          have hrd : guardedStackBitLen specR [] + (d + 1 - d) * specR.stride .R001 * (specR.word .R001).length = 3 := by
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specR]; omega
          have hwr : guardedStackBitLen specR [(.R0, 0), (.R1, 1)] + (d - (d + 1)) * specR.stride .R001 * (specR.word .R001).length = 3 := by
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1]; dsimp [specR]; omega
          rw [hrd, hwr] at hchuR
          exact ⟨⟨hvL, hvR'⟩, 3,
            ujblu_RL rfl rfl (by decide) (chu_refl specL L) hchuR (by omega) (by omega) (by simp)
              (by intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1, recLenR_R001]; omega) hdir', hms'⟩
      | (.R0, 1) :: rest =>
          simp [stepStack735] at hs; subst hs
          have ⟨hms, hdir⟩ := trace_A_00 (encGuardedHalf specL L) (encGuardedHalf specR rest)
          have hms' : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 1) :: rest⟩) 3 =
              some (evalStackCfg735 ⟨.mCL, L, push01R rest⟩) := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R0, encR_push01R, ListBlank.append] using hms
          have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 1) :: rest⟩) 3 Dir.left := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R0, ListBlank.append] using hdir
          have hchuR := chu_drop_prefix specR [(.R0, 1)] (chu_push01R rest)
          have hlen : guardedStackBitLen specR [(.R0, 1)] = 2 := by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0]
          rw [hlen] at hchuR
          exact ⟨⟨hvL, (validR_push01R (validR_tail hvR))⟩, 3,
            ujblu_RL rfl rfl (by decide) (chu_refl specL L) hchuR (by omega) (by omega) (by simp) (by simp) hdir', hms'⟩
      | (.R0, d + 2) :: rest =>
          simp [stepStack735] at hs; subst hs
          have ⟨hms, hdir⟩ := trace_A_00 (encGuardedHalf specL L) (([(0 : Fin 2)] ^ (d + 1)) +> encGuardedHalf specR rest)
          have hms' : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, d + 2) :: rest⟩) 3 =
              some (evalStackCfg735 ⟨.mCL, L, (.R0, 0) :: (.R1, 0) :: (.R0, d) :: rest⟩) := by
            rw [evalStackCfg735, encR_R0, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R0, encR_R1, ListBlank.append] using hms
          have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, d + 2) :: rest⟩) 3 Dir.left := by
            rw [evalStackCfg735, encR_R0, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, ListBlank.append] using hdir
          have hvR' : validR ((.R0, 0) :: (.R1, 0) :: (.R0, d) :: rest) = true := by
            simp only [validR]; exact validR_dec_R0_ge1 (validR_dec_R0_ge1 hvR)
          have hchuR := chu_B specR [] [(.R0, 0), (.R1, 0)] rest .R0 (d + 2) d (by decide)
          have hrd : guardedStackBitLen specR [] + (d + 2 - d) * specR.stride .R0 * (specR.word .R0).length = 2 := by
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specR]; omega
          have hwr : guardedStackBitLen specR [(.R0, 0), (.R1, 0)] + (d - (d + 2)) * specR.stride .R0 * (specR.word .R0).length = 2 := by
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1]; dsimp [specR]; omega
          rw [hrd, hwr] at hchuR
          exact ⟨⟨hvL, hvR'⟩, 3,
            ujblu_RL rfl rfl (by decide) (chu_refl specL L) hchuR (by omega) (by omega) (by simp)
              (by intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1]; omega) hdir', hms'⟩
      | (.R0, 0) :: (.R001, 0) :: rest2 =>
          simp [stepStack735] at hs; subst hs
          have ⟨hms, hdir⟩ := trace_A_00 (encGuardedHalf specL L) ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR rest2))
          have hms' : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R001, 0) :: rest2⟩) 3 =
              some (evalStackCfg735 ⟨.mCL, L, push0101R rest2⟩) := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R0, encR_R001, encR_push0101R, ListBlank.append] using hms
          have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R001, 0) :: rest2⟩) 3 Dir.left := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R0, encR_R001, ListBlank.append] using hdir
          have hchuR := chu_drop_prefix specR [(.R0, 0), (.R001, 0)] (chu_push0101R rest2)
          have hlen : guardedStackBitLen specR [(.R0, 0), (.R001, 0)] = 4 := by
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R001]
          rw [hlen] at hchuR
          exact ⟨⟨hvL, (validR_push0101R (validR_tail (validR_tail hvR)))⟩, 3,
            ujblu_RL rfl rfl (by decide) (chu_refl specL L) hchuR (by omega) (by omega) (by simp) (by simp) hdir', hms'⟩
      | (.R0, 0) :: (.R001, d2 + 1) :: rest2 =>
          simp [stepStack735] at hs; subst hs
          have ⟨hms, hdir⟩ := trace_A_00 (encGuardedHalf specL L) ((0 : Fin 2) >> ((1 : Fin 2) >> (([(0 : Fin 2), 0, 1] ^ (d2 + 1)) +> encGuardedHalf specR rest2)))
          have hms' : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R001, d2 + 1) :: rest2⟩) 3 =
              some (evalStackCfg735 ⟨.mCL, L, (.R0, 0) :: (.R1, 0) :: (.R0, 0) :: (.R1, 0) :: (.R001, d2) :: rest2⟩) := by
            rw [evalStackCfg735, encR_R0, encR_R001_unfold]
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R0, encR_R1, encR_R001, ListBlank.append] using hms
          have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R001, d2 + 1) :: rest2⟩) 3 Dir.left := by
            rw [evalStackCfg735, encR_R0, encR_R001_unfold]
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, ListBlank.append] using hdir
          have hvR' : validR ((.R0, 0) :: (.R1, 0) :: (.R0, 0) :: (.R1, 0) :: (.R001, d2) :: rest2) = true :=
            validR_dec_R001_0101 (validR_tail hvR)
          have hchuR := chu_B specR [(.R0, 0)] [(.R0, 0), (.R1, 0), (.R0, 0), (.R1, 0)] rest2 .R001 (d2 + 1) d2 (by decide)
          have hrd : guardedStackBitLen specR [(.R0, 0)] + (d2 + 1 - d2) * specR.stride .R001 * (specR.word .R001).length = 4 := by
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0]; dsimp [specR]; omega
          have hwr : guardedStackBitLen specR [(.R0, 0), (.R1, 0), (.R0, 0), (.R1, 0)] + (d2 - (d2 + 1)) * specR.stride .R001 * (specR.word .R001).length = 4 := by
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1]; dsimp [specR]; omega
          rw [hrd, hwr] at hchuR
          exact ⟨⟨hvL, hvR'⟩, 3,
            ujblu_RL rfl rfl (by decide) (chu_refl specL L) hchuR (by omega) (by omega) (by simp)
              (by intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1, recLenR_R001]; omega) hdir', hms'⟩
      | (.R0, 0) :: (.R1, 0) :: rest2 =>
          simp [stepStack735] at hs; subst hs
          have s1 := step_A0_R (encGuardedHalf specL L) ((1 : Fin 2) >> encGuardedHalf specR rest2)
          have s2 := step_B1_R ((1 : Fin 2) >> encGuardedHalf specL L) (encGuardedHalf specR rest2)
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 0) :: rest2⟩) 2 =
              some (evalStackCfg735 ⟨.mER, push01L 0 L, rest2⟩) := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R0, encR_R1, encL_push01L, ListBlank.append] using
              ms_succ s1 (ms_succ s2 (ms_zero _))
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 0) :: rest2⟩) 2 Dir.right := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, GSFinalStepDir, evalStackCfg735, encR_R0, encR_R1, ListBlank.append] using
              (⟨((1 : Fin 2) >> encGuardedHalf specL L) {{2}}> ((1 : Fin 2) >> encGuardedHalf specR rest2),
                ms_succ s1 (ms_zero _), dir_B1_R _ _⟩ :
                GSFinalStepDir tm735 (encGuardedHalf specL L {{1}}> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR rest2))) 2 Dir.right)
          obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push01L_w 0 L
          exact ⟨⟨(validL_push01L 0 L hvL), (validR_tail (validR_tail hvR))⟩, 2,
            ujblu_RR rfl rfl (by decide) hchuL
              (by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1] using chu_A specR [(.R0, 0), (.R1, 0)] [] rest2)
              (by omega) (by omega) (Or.inr (by rw [sblL_push01L]; omega)) hltL hdir, hms⟩
      | (.R0, 0) :: (.R1, 1) :: rest2 =>
          have s1 := step_A0_R (encGuardedHalf specL L) ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR rest2))
          have s2 := step_B1_R ((1 : Fin 2) >> encGuardedHalf specL L) ((1 : Fin 2) >> encGuardedHalf specR rest2)
          have s3 := step_E1_R ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L)) (encGuardedHalf specR rest2)
          have hpre : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: rest2⟩) 3 =
              some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))) {{5}}> encGuardedHalf specR rest2) := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R0, encR_R1, ListBlank.append] using
              ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_zero _)))
          match rest2 with
          | [] =>
              simp [stepStack735] at hs; subst hs
              have s4 : step tm735 (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))) {{5}}> default) =
                  some (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L)))) {{1}}> default) := by
                have h := step_F0_R ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))) default
                rwa [zero_cons_default_lb] at h
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: []⟩) 4 =
                  some (evalStackCfg735 ⟨.mAR, push01L 1 L, []⟩) := by
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push01L] using ms_trans hpre (ms_succ s4 (ms_zero _))
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: []⟩) 4 Dir.right := by
                have hd := dir_F0_R ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))) default
                rw [zero_cons_default_lb] at hd
                exact final_dir_prepend hpre (by decide) (final_dir_single hd)
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push01L_w 1 L
              exact ⟨⟨(validL_push01L 1 L hvL), rfl⟩, 4,
                ujblu_RR rfl rfl (by decide) hchuL
                  (by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1] using chu_A specR [(.R0, 0), (.R1, 1)] [] [])
                  (by omega) (by omega) (Or.inr (by rw [sblL_push01L]; omega)) hltL hdir, hms⟩
          | (.R0, 0) :: rest3 =>
              simp [stepStack735] at hs; subst hs
              have s4 := step_F0_R ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))) (encGuardedHalf specR rest3)
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: (.R0, 0) :: rest3⟩) 4 =
                  some (evalStackCfg735 ⟨.mAR, push01L 1 L, rest3⟩) := by
                have hpre' : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: (.R0, 0) :: rest3⟩) 3 =
                    some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))) {{5}}> ((0 : Fin 2) >> encGuardedHalf specR rest3)) := by
                  simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, encR_R0, ListBlank.append] using hpre
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push01L] using ms_trans hpre' (ms_succ s4 (ms_zero _))
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: (.R0, 0) :: rest3⟩) 4 Dir.right := by
                have hpre' : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: (.R0, 0) :: rest3⟩) 3 =
                    some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))) {{5}}> ((0 : Fin 2) >> encGuardedHalf specR rest3)) := by
                  simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, encR_R0, ListBlank.append] using hpre
                exact final_dir_prepend hpre' (by decide) (final_dir_single (dir_F0_R _ _))
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push01L_w 1 L
              exact ⟨⟨(validL_push01L 1 L hvL), (validR_tail (validR_tail (validR_tail hvR)))⟩, 4,
                ujblu_RR rfl rfl (by decide) hchuL
                  (by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1] using chu_A specR [(.R0, 0), (.R1, 1), (.R0, 0)] [] rest3)
                  (by omega) (by omega) (Or.inr (by rw [sblL_push01L]; omega)) hltL hdir, hms⟩
          | (.R0, 1) :: rest3 =>
              simp [stepStack735] at hs; subst hs
              have s4 := step_F0_R ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))) ((0 : Fin 2) >> encGuardedHalf specR rest3)
              have hpre' : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: (.R0, 1) :: rest3⟩) 3 =
                  some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))) {{5}}> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest3))) := by
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, encR_R0, ListBlank.append] using hpre
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: (.R0, 1) :: rest3⟩) 4 =
                  some (evalStackCfg735 ⟨.mAR, push01L 1 L, (.R0, 0) :: rest3⟩) := by
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push01L, encR_R0, ListBlank.append] using ms_trans hpre' (ms_succ s4 (ms_zero _))
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: (.R0, 1) :: rest3⟩) 4 Dir.right :=
                final_dir_prepend hpre' (by decide) (final_dir_single (dir_F0_R _ _))
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push01L_w 1 L
              have hchuR := chu_B specR [(.R0, 0), (.R1, 1)] [] rest3 .R0 1 0 (by decide)
              have hrd : guardedStackBitLen specR [(.R0, 0), (.R1, 1)] + (1 - 0) * specR.stride .R0 * (specR.word .R0).length = 4 := by
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1]; dsimp [specR]
              have hwr : guardedStackBitLen specR [] + (0 - 1) * specR.stride .R0 * (specR.word .R0).length = 0 := by
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specR]
              have hp : decide (0 < 1 ∧ 2 ≤ 1) = false := rfl
              rw [hrd, hwr, hp] at hchuR
              exact ⟨⟨(validL_push01L 1 L hvL), (validR_dec_R0_ge1 (validR_tail (validR_tail hvR)))⟩, 4,
                ujblu_RR rfl rfl (by decide) hchuL hchuR (by omega) (by omega)
                  (Or.inr (by rw [sblL_push01L]; omega)) hltL hdir, hms⟩
          | (.R0, 2) :: rest3 =>
              simp [stepStack735] at hs; subst hs
              have hpre' : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: (.R0, 2) :: rest3⟩) 3 =
                  some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))) {{5}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest3)))) := by
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, encR_R0, ListBlank.append] using hpre
              have s4 := step_F0_R ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))) ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest3))
              have ⟨hm2, hd2⟩ := trace_A_00 ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L)))) (encGuardedHalf specR rest3)
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: (.R0, 2) :: rest3⟩) 7 =
                  some (evalStackCfg735 ⟨.mCL, push01L 1 L, push01R rest3⟩) := by
                have hm4 := ms_trans hpre' (ms_succ s4 (ms_zero _))
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push01L, encR_push01R, ListBlank.append] using ms_trans hm4 hm2
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: (.R0, 2) :: rest3⟩) 7 Dir.left :=
                final_dir_prepend (ms_trans hpre' (ms_succ s4 (ms_zero _))) (by decide) hd2
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push01L_w 1 L
              have hchuR := chu_drop_prefix specR [(.R0, 0), (.R1, 1), (.R0, 2)] (chu_push01R rest3)
              have hlen : guardedStackBitLen specR [(.R0, 0), (.R1, 1), (.R0, 2)] = 6 := by
                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1]
              rw [hlen] at hchuR
              exact ⟨⟨(validL_push01L 1 L hvL), (validR_push01R (validR_tail (validR_tail (validR_tail hvR))))⟩, 7,
                ujblu_RL rfl rfl (by decide) hchuL hchuR (by omega) (by omega) hltL (by simp) hdir, hms⟩
          | (.R0, d3 + 3) :: rest3 =>
              simp [stepStack735] at hs; subst hs
              have hpre' : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: (.R0, d3 + 3) :: rest3⟩) 3 =
                  some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))) {{5}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> (([(0 : Fin 2)] ^ (d3 + 1)) +> encGuardedHalf specR rest3))))) := by
                rw [encR_R0, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb] at hpre
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, ListBlank.append] using hpre
              have s4 := step_F0_R ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))) ((0 : Fin 2) >> ((0 : Fin 2) >> (([(0 : Fin 2)] ^ (d3 + 1)) +> encGuardedHalf specR rest3)))
              have ⟨hm2, hd2⟩ := trace_A_00 ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L)))) (([(0 : Fin 2)] ^ (d3 + 1)) +> encGuardedHalf specR rest3)
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: (.R0, d3 + 3) :: rest3⟩) 7 =
                  some (evalStackCfg735 ⟨.mCL, push01L 1 L, (.R0, 0) :: (.R1, 0) :: (.R0, d3) :: rest3⟩) := by
                have hm4 := ms_trans hpre' (ms_succ s4 (ms_zero _))
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push01L, encR_R0, encR_R1, ListBlank.append] using ms_trans hm4 hm2
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: (.R0, d3 + 3) :: rest3⟩) 7 Dir.left :=
                final_dir_prepend (ms_trans hpre' (ms_succ s4 (ms_zero _))) (by decide) hd2
              have hvR' : validR ((.R0, 0) :: (.R1, 0) :: (.R0, d3) :: rest3) = true := by
                simp only [validR]; exact validR_dec_R0_ge1 (validR_dec_R0_ge1 (validR_dec_R0_ge1 (validR_tail (validR_tail hvR))))
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push01L_w 1 L
              have hchuR := chu_B specR [(.R0, 0), (.R1, 1)] [(.R0, 0), (.R1, 0)] rest3 .R0 (d3 + 3) d3 (by decide)
              have hrd : guardedStackBitLen specR [(.R0, 0), (.R1, 1)] + (d3 + 3 - d3) * specR.stride .R0 * (specR.word .R0).length = 6 := by
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1]; dsimp [specR]; omega
              have hwr : guardedStackBitLen specR [(.R0, 0), (.R1, 0)] + (d3 - (d3 + 3)) * specR.stride .R0 * (specR.word .R0).length = 2 := by
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1]; dsimp [specR]; omega
              rw [hrd, hwr] at hchuR
              exact ⟨⟨(validL_push01L 1 L hvL), hvR'⟩, 7,
                ujblu_RL rfl rfl (by decide) hchuL hchuR (by omega) (by omega) hltL
                  (by intro _; simp [sblL_push01L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1]; omega) hdir, hms⟩
          | (.R001, d3) :: rest3 =>
              simp [stepStack735] at hs; subst hs
              let tailR := ([(0 : Fin 2), 0, 1] ^ d3) +> encGuardedHalf specR rest3
              have hpre' : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: (.R001, d3) :: rest3⟩) 3 =
                  some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))) {{5}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> tailR)))) := by
                rw [encR_R001, list_pow_succ_left, append_assoc_lb] at hpre
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, tailR, ListBlank.append] using hpre
              have s4 := step_F0_R ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))) ((0 : Fin 2) >> ((1 : Fin 2) >> tailR))
              have s5 := step_A0_R ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L)))) ((1 : Fin 2) >> tailR)
              have s6 := step_B1_R ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))))) tailR
              have hm6 : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: (.R001, d3) :: rest3⟩) 6 =
                  some (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L)))))) {{4}}> tailR) :=
                ms_trans hpre' (ms_succ s4 (ms_succ s5 (ms_succ s6 (ms_zero _))))
              have hm_sw := sweep_E_001 d3 ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L)))))) (encGuardedHalf specR rest3)
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: (.R001, d3) :: rest3⟩) (6 + 5 * d3) =
                  some (evalStackCfg735 ⟨.mER, push011L_opt d3 (push01L 2 L), rest3⟩) := by
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push011L_opt, encL_push01L, tailR] using ms_trans hm6 hm_sw
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mAR, L, (.R0, 0) :: (.R1, 1) :: (.R001, d3) :: rest3⟩) (6 + 5 * d3) Dir.right := by
                cases d3 with
                | zero =>
                    change GSFinalStepDir _ _ ((3 + 2) + 1) _
                    exact final_dir_prepend (ms_trans hpre' (ms_succ s4 (ms_succ s5 (ms_zero _)))) (by decide) (final_dir_single (dir_B1_R _ _))
                | succ k =>
                    exact final_dir_prepend hm6 (by omega) (sweep_E_001_dir k _ _)
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push011L_opt_push01L_succ d3 1 L
              exact ⟨⟨(validL_push011L_opt d3 _ (validL_push01L 2 L hvL)), (validR_tail (validR_tail (validR_tail hvR)))⟩,
                6 + 5 * d3,
                ujblu_RR rfl rfl (by omega) hchuL
                  (by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1, recLenR_R001] using
                    chu_A specR [(.R0, 0), (.R1, 1), (.R001, d3)] [] rest3)
                  (by omega) (by omega) (Or.inr (by rw [sblL_push011L_opt, sblL_push01L]; omega)) hltL hdir, hms⟩
          | (.R1, _) :: _ => simp [validR] at hvR
      | (.R0, 0) :: (.R1, _ + 2) :: _ => simp [stepStack735] at hs
      | (.R0, 0) :: [] => simp [validR] at hvR
      | (.R0, 0) :: (.R0, _) :: _ => simp [validR] at hvR

  | mER =>
      match R with
      | [] =>
          simp [stepStack735] at hs; subst hs
          have s1 : step tm735 (encGuardedHalf specL L {{4}}> default) =
              some (((0 : Fin 2) >> encGuardedHalf specL L) {{3}}> default) := by
            have h := step_E0_R (encGuardedHalf specL L) default; rwa [zero_cons_default_lb] at h
          have s2 : step tm735 (((0 : Fin 2) >> encGuardedHalf specL L) {{3}}> default) =
              some (((0 : Fin 2) >> encGuardedHalf specL L) <{{0}} default) := by
            have h := step_C0_R ((0 : Fin 2) >> encGuardedHalf specL L) default
            rw [zero_cons_default_lb] at h; exact h
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mER, L, []⟩) 2 =
              some (evalStackCfg735 ⟨.mDL, push0L L, []⟩) := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push0L] using ms_succ s1 (ms_succ s2 (ms_zero _))
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, L, []⟩) 2 Dir.left := by
            have hd := dir_C0_R ((0 : Fin 2) >> encGuardedHalf specL L) default
            rw [zero_cons_default_lb] at hd
            exact ⟨((0 : Fin 2) >> encGuardedHalf specL L) {{3}}> default, ms_succ s1 (ms_zero _), hd⟩
          obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push0L_w L
          exact ⟨⟨(validL_push0L _ hvL), rfl⟩, 2,
            ujblu_RL rfl rfl (by decide) hchuL (chu_refl specR []) (by omega) (by omega) hltL (by simp) hdir, hms⟩
      | (.R001, d) :: rest =>
          simp [stepStack735] at hs; subst hs
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mER, L, (.R001, d) :: rest⟩) (5 * (d + 1)) =
              some (evalStackCfg735 ⟨.mER, push011L d L, rest⟩) := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R001, encL_push011L] using
              sweep_E_001 (d + 1) (encGuardedHalf specL L) (encGuardedHalf specR rest)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, L, (.R001, d) :: rest⟩) (5 * (d + 1)) Dir.right := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R001] using sweep_E_001_dir d (encGuardedHalf specL L) (encGuardedHalf specR rest)
          exact ⟨⟨(validL_push011L d L hvL), (validR_tail hvR)⟩, 5 * (d + 1),
            ujblu_RR rfl rfl (by omega) (hu_push011L d L)
              (by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R001] using chu_A specR [(.R001, d)] [] rest)
              (by omega) (by omega) (Or.inr (by rw [sblL_push011L]; omega)) (by simp) hdir, hms⟩
      | (.R0, 1) :: rest =>
          simp [stepStack735] at hs; subst hs
          have s1 := step_E0_R (encGuardedHalf specL L) ((0 : Fin 2) >> encGuardedHalf specR rest)
          have s2 := step_C0_R ((0 : Fin 2) >> encGuardedHalf specL L) (encGuardedHalf specR rest)
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mER, L, (.R0, 1) :: rest⟩) 2 =
              some (evalStackCfg735 ⟨.mDL, push0L L, (.R0, 0) :: rest⟩) := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push0L, encR_R0, ListBlank.append] using
              ms_succ s1 (ms_succ s2 (ms_zero _))
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, L, (.R0, 1) :: rest⟩) 2 Dir.left := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, GSFinalStepDir, evalStackCfg735, encR_R0, ListBlank.append] using
              (⟨((0 : Fin 2) >> encGuardedHalf specL L) {{3}}> ((0 : Fin 2) >> encGuardedHalf specR rest),
                ms_succ s1 (ms_zero _), dir_C0_R _ _⟩ :
                GSFinalStepDir tm735 (encGuardedHalf specL L {{4}}> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest))) 2 Dir.left)
          obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push0L_w L
          have hchuR := chu_B specR [] [] rest .R0 1 0 (by decide)
          have hrd : guardedStackBitLen specR [] + (1 - 0) * specR.stride .R0 * (specR.word .R0).length = 1 := by
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specR]
          have hwr : guardedStackBitLen specR [] + (0 - 1) * specR.stride .R0 * (specR.word .R0).length = 0 := by
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specR]
          have hp : decide (0 < 1 ∧ 2 ≤ 1) = false := rfl
          rw [hrd, hwr, hp] at hchuR
          exact ⟨⟨(validL_push0L _ hvL), (validR_dec_R0_ge1 hvR)⟩, 2,
            ujblu_RL rfl rfl (by decide) hchuL hchuR (by omega) (by omega) hltL (by simp) hdir, hms⟩
      | (.R0, d + 2) :: rest =>
          cases L with
          | cons l0 ls =>
              simp [stepStack735] at hs; subst hs
              have s1 := step_E0_R (encGuardedHalf specL (l0 :: ls)) (([(0 : Fin 2)] ^ (d + 2)) +> encGuardedHalf specR rest)
              have s2 := step_C0_R ((0 : Fin 2) >> encGuardedHalf specL (l0 :: ls)) (([(0 : Fin 2)] ^ (d + 1)) +> encGuardedHalf specR rest)
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mER, l0 :: ls, (.R0, d + 2) :: rest⟩) 2 =
                  some (evalStackCfg735 ⟨.mDL, push0L (l0 :: ls), (.R0, d + 1) :: rest⟩) := by
                rw [evalStackCfg735, encR_R0, list_pow_succ_left, append_assoc_lb]
                have h2 : ([(0 : Fin 2)] ^ (d + 2)) +> encGuardedHalf specR rest =
                    (0 : Fin 2) >> (([(0 : Fin 2)] ^ (d + 1)) +> encGuardedHalf specR rest) := by
                  rw [list_pow_succ_left, append_assoc_lb]; rfl
                rw [h2] at s1
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push0L, encR_R0, list_pow_succ_left, append_assoc_lb, ListBlank.append] using
                  ms_succ s1 (ms_succ s2 (ms_zero _))
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, l0 :: ls, (.R0, d + 2) :: rest⟩) 2 Dir.left := by
                rw [evalStackCfg735, encR_R0, list_pow_succ_left, append_assoc_lb]
                have h2 : ([(0 : Fin 2)] ^ (d + 2)) +> encGuardedHalf specR rest =
                    (0 : Fin 2) >> (([(0 : Fin 2)] ^ (d + 1)) +> encGuardedHalf specR rest) := by
                  rw [list_pow_succ_left, append_assoc_lb]; rfl
                rw [h2] at s1 ⊢
                exact ⟨((0 : Fin 2) >> encGuardedHalf specL (l0 :: ls)) {{3}}> ((0 : Fin 2) >> (([(0 : Fin 2)] ^ (d + 1)) +> encGuardedHalf specR rest)),
                  by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, ListBlank.append] using ms_succ s1 (ms_zero _), dir_C0_R _ _⟩
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push0L_w (l0 :: ls)
              have hchuR := chu_B specR [] [] rest .R0 (d + 2) (d + 1) (by decide)
              have hrd : guardedStackBitLen specR [] + (d + 2 - (d + 1)) * specR.stride .R0 * (specR.word .R0).length = 1 := by
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specR]; omega
              have hwr : guardedStackBitLen specR [] + ((d + 1) - (d + 2)) * specR.stride .R0 * (specR.word .R0).length = 0 := by
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specR]; omega
              rw [hrd, hwr] at hchuR
              exact ⟨⟨(validL_push0L _ hvL), (validR_dec_R0_ge1 hvR)⟩, 2,
                ujblu_RL rfl rfl (by decide) hchuL hchuR (by omega) (by omega) hltL
                  (by intro _; simp [sblL_push0L_cons, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0]; omega) hdir, hms⟩
          | nil =>
              cases d with
              | zero =>
                  simp [stepStack735] at hs; subst hs
                  have ⟨hms, hdir⟩ := trace_E_000_nil (encGuardedHalf specR rest)
                  have hms' : multiStep tm735 (evalStackCfg735 ⟨.mER, [], (.R0, 2) :: rest⟩) 7 =
                      some (evalStackCfg735 ⟨.mBL, [], push001R 0 rest⟩) := by
                    simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R0, encR_push001R, ListBlank.append] using hms
                  have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, [], (.R0, 2) :: rest⟩) 7 Dir.left := by
                    simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R0, ListBlank.append] using hdir
                  have hchuR := chu_drop_prefix specR [(.R0, 2)] (hu_push001R 0 rest)
                  have hlen : guardedStackBitLen specR [(.R0, 2)] = 3 := by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0]
                  rw [hlen] at hchuR
                  exact ⟨⟨rfl, (validR_push001R 0 _ (validR_tail hvR))⟩, 7,
                    ujblu_RL rfl rfl (by decide) (chu_refl specL []) hchuR (by omega) (by omega) (by simp) (by simp) hdir', hms'⟩
              | succ d' =>
                  simp [stepStack735] at hs; subst hs
                  have ⟨hms, hdir⟩ := trace_E_000_nil (([(0 : Fin 2)] ^ (d' + 1)) +> encGuardedHalf specR rest)
                  have hms' : multiStep tm735 (evalStackCfg735 ⟨.mER, [], (.R0, d' + 3) :: rest⟩) 7 =
                      some (evalStackCfg735 ⟨.mBL, [], (.R001, 0) :: (.R0, d') :: rest⟩) := by
                    rw [evalStackCfg735, encR_R0, list_pow_succ_left, append_assoc_lb,
                        list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                    simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R001, encR_R0, ListBlank.append] using hms
                  have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, [], (.R0, d' + 3) :: rest⟩) 7 Dir.left := by
                    rw [evalStackCfg735, encR_R0, list_pow_succ_left, append_assoc_lb,
                        list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                    simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, ListBlank.append] using hdir
                  have hvR' : validR ((.R001, 0) :: (.R0, d') :: rest) = true :=
                    validR_dec_R0_ge1 (validR_dec_R0_ge1 (validR_dec_R0_ge1 hvR))
                  have hchuR := chu_B specR [] [(.R001, 0)] rest .R0 (d' + 3) d' (by decide)
                  have hrd : guardedStackBitLen specR [] + (d' + 3 - d') * specR.stride .R0 * (specR.word .R0).length = 3 := by
                    simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specR]; omega
                  have hwr : guardedStackBitLen specR [(.R001, 0)] + (d' - (d' + 3)) * specR.stride .R0 * (specR.word .R0).length = 3 := by
                    simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R001]; dsimp [specR]; omega
                  rw [hrd, hwr] at hchuR
                  exact ⟨⟨rfl, hvR'⟩, 7,
                    ujblu_RL rfl rfl (by decide) (chu_refl specL []) hchuR (by omega) (by omega) (by simp)
                      (by intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R001, recLenR_R0]; omega) hdir', hms'⟩
      | (.R0, 0) :: (.R001, d2) :: rest2 =>
          simp [stepStack735] at hs; subst hs
          let tailR := ([(0 : Fin 2), 0, 1] ^ d2) +> encGuardedHalf specR rest2
          have s1 := step_E0_R (encGuardedHalf specL L) ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> tailR)))
          have s2 := step_C0_R ((0 : Fin 2) >> encGuardedHalf specL L) ((0 : Fin 2) >> ((1 : Fin 2) >> tailR))
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mER, L, (.R0, 0) :: (.R001, d2) :: rest2⟩) 2 =
              some (evalStackCfg735 ⟨.mDL, push0L L, (.R001, d2) :: rest2⟩) := by
            rw [evalStackCfg735, encR_R0, encR_R001_unfold]
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, tailR, evalStackCfg735, encL_push0L, encR_R001_unfold, ListBlank.append] using
              ms_succ s1 (ms_succ s2 (ms_zero _))
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, L, (.R0, 0) :: (.R001, d2) :: rest2⟩) 2 Dir.left := by
            rw [evalStackCfg735, encR_R0, encR_R001_unfold]
            exact ⟨((0 : Fin 2) >> encGuardedHalf specL L) {{3}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> tailR))),
              by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, tailR, ListBlank.append] using ms_succ s1 (ms_zero _), dir_C0_R _ _⟩
          obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push0L_w L
          exact ⟨⟨(validL_push0L _ hvL), (validR_tail hvR)⟩, 2,
            ujblu_RL rfl rfl (by decide) hchuL
              (by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0] using chu_A specR [(.R0, 0)] [] ((.R001, d2) :: rest2))
              (by omega) (by omega) hltL (by simp) hdir, hms⟩
      | (.R0, 0) :: (.R1, 0) :: rest2 =>
          cases L with
          | cons l0 ls =>
              simp [stepStack735] at hs; subst hs
              have s1 := step_E0_R (encGuardedHalf specL (l0 :: ls)) ((1 : Fin 2) >> encGuardedHalf specR rest2)
              have s2 := step_C1_R ((0 : Fin 2) >> encGuardedHalf specL (l0 :: ls)) (encGuardedHalf specR rest2)
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mER, l0 :: ls, (.R0, 0) :: (.R1, 0) :: rest2⟩) 2 =
                  some (evalStackCfg735 ⟨.mBL, push0L (l0 :: ls), push0R rest2⟩) := by
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push0L, encR_R0, encR_R1, encR_push0R, ListBlank.append] using
                  ms_succ s1 (ms_succ s2 (ms_zero _))
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, l0 :: ls, (.R0, 0) :: (.R1, 0) :: rest2⟩) 2 Dir.left := by
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, GSFinalStepDir, evalStackCfg735, encR_R0, encR_R1, ListBlank.append] using
                  (⟨((0 : Fin 2) >> encGuardedHalf specL (l0 :: ls)) {{3}}> ((1 : Fin 2) >> encGuardedHalf specR rest2),
                    ms_succ s1 (ms_zero _), dir_C1_R _ _⟩ :
                    GSFinalStepDir tm735 (encGuardedHalf specL (l0 :: ls) {{4}}> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR rest2))) 2 Dir.left)
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push0L_w (l0 :: ls)
              obtain ⟨rdR, wrR, pR, hrdR, hwrR, hltR, hchuR⟩ := chu_push0R_w rest2
              have hchuR' := chu_drop_prefix specR [(.R0, 0), (.R1, 0)] hchuR
              have hlen : guardedStackBitLen specR [(.R0, 0), (.R1, 0)] = 2 := by
                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1]
              rw [hlen] at hchuR'
              exact ⟨⟨(validL_push0L _ hvL), (validR_push0R _ (validR_tail (validR_tail hvR)))⟩, 2,
                ujblu_RL rfl rfl (by decide) hchuL hchuR' (by omega) (by omega) hltL
                  (by intro hp; cases rest2 with
                      | nil => have := hltR hp; simp [push0R] at this
                      | cons _ _ => simp [sblL_push0L_cons, sblR_push0R_cons, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1]; omega) hdir, hms⟩
          | nil =>
              match rest2 with
              | (.R0, d3) :: rest3 =>
                  simp [stepStack735] at hs; subst hs
                  have ⟨hms, hdir⟩ := trace_E_010_nil (([(0 : Fin 2)] ^ d3) +> encGuardedHalf specR rest3)
                  have hms' : multiStep tm735 (evalStackCfg735 ⟨.mER, [], (.R0, 0) :: (.R1, 0) :: (.R0, d3) :: rest3⟩) 7 =
                      some (evalStackCfg735 ⟨.mDL, [(.L0, 0), (.L01, 0)], (.R0, d3) :: rest3⟩) := by
                    rw [evalStackCfg735, encR_R0, encR_R1, encR_R0, pow_one_cons_lb, pow_one_cons_lb, pow_succ_cons_lb]
                    simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_L0, encL_L01, encR_R0, pow_succ_cons_lb, ListBlank.append] using hms
                  have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, [], (.R0, 0) :: (.R1, 0) :: (.R0, d3) :: rest3⟩) 7 Dir.left := by
                    rw [evalStackCfg735, encR_R0, encR_R1, encR_R0, pow_one_cons_lb, pow_one_cons_lb, pow_succ_cons_lb]
                    exact hdir
                  exact ⟨⟨rfl, (validR_tail (validR_tail hvR))⟩, 7,
                    ujblu_RL rfl rfl (by decide)
                      (by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0, recLenL_L01] using chu_A specL [] [(.L0, 0), (.L01, 0)] [])
                      (by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1] using chu_A specR [(.R0, 0), (.R1, 0)] [] ((.R0, d3) :: rest3))
                      (by omega) (by omega) (by simp) (by simp) hdir', hms'⟩
              | [] =>
                  simp [stepStack735] at hs; subst hs
                  have s1 := step_E0_R default ((1 : Fin 2) >> (default : zB))
                  have s2 := step_C1_R ((0 : Fin 2) >> (default : zB)) default
                  have hms : multiStep tm735 (evalStackCfg735 ⟨.mER, [], [(.R0, 0), (.R1, 0)]⟩) 2 =
                      some (evalStackCfg735 ⟨.mBL, [], []⟩) := by
                    simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R0, encR_R1, zero_cons_default_lb, ListBlank.append] using
                      ms_succ s1 (ms_succ s2 (ms_zero _))
                  have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, [], [(.R0, 0), (.R1, 0)]⟩) 2 Dir.left := by
                    simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, GSFinalStepDir, evalStackCfg735, encR_R0, encR_R1, zero_cons_default_lb, ListBlank.append] using
                      (⟨((0 : Fin 2) >> (default : zB)) {{3}}> ((1 : Fin 2) >> (default : zB)), ms_succ s1 (ms_zero _), dir_C1_R _ _⟩ :
                        GSFinalStepDir tm735 (default {{4}}> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB)))) 2 Dir.left)
                  exact ⟨⟨rfl, rfl⟩, 2,
                    ujblu_RL rfl rfl (by decide) (chu_refl specL [])
                      (by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, push0R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1] using chu_A specR [(.R0, 0), (.R1, 0)] [] [])
                      (by omega) (by omega) (by simp) (by simp) hdir, hms⟩
              | (.R001, d3) :: rest3 =>
                  simp [stepStack735] at hs; subst hs
                  have s1 := step_E0_R default ((1 : Fin 2) >> encGuardedHalf specR ((.R001, d3) :: rest3))
                  have s2 := step_C1_R ((0 : Fin 2) >> (default : zB)) (encGuardedHalf specR ((.R001, d3) :: rest3))
                  have hms : multiStep tm735 (evalStackCfg735 ⟨.mER, [], (.R0, 0) :: (.R1, 0) :: (.R001, d3) :: rest3⟩) 2 =
                      some (evalStackCfg735 ⟨.mBL, [], (.R0, 0) :: (.R001, d3) :: rest3⟩) := by
                    simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R0, encR_R1, zero_cons_default_lb, ListBlank.append] using
                      ms_succ s1 (ms_succ s2 (ms_zero _))
                  have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, [], (.R0, 0) :: (.R1, 0) :: (.R001, d3) :: rest3⟩) 2 Dir.left := by
                    simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, GSFinalStepDir, evalStackCfg735, encR_R0, encR_R1, ListBlank.append] using
                      (⟨((0 : Fin 2) >> (default : zB)) {{3}}> ((1 : Fin 2) >> encGuardedHalf specR ((.R001, d3) :: rest3)),
                        ms_succ s1 (ms_zero _), dir_C1_R _ _⟩ :
                        GSFinalStepDir tm735 (default {{4}}> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR ((.R001, d3) :: rest3)))) 2 Dir.left)
                  exact ⟨⟨rfl, (by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, push0R, validR] using validR_tail (validR_tail hvR))⟩, 2,
                    ujblu_RL rfl rfl (by decide) (chu_refl specL [])
                      (by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, push0R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1] using
                        chu_A specR [(.R0, 0), (.R1, 0)] [(.R0, 0)] ((.R001, d3) :: rest3))
                      (by omega) (by omega) (by simp) (by simp) hdir, hms⟩
              | (.R1, _) :: _ => simp [validR] at hvR
      | (.R0, 0) :: (.R1, 1) :: rest2 =>
          simp [stepStack735] at hs; subst hs
          have s1 := step_E0_R (encGuardedHalf specL L) ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR rest2))
          have s2 := step_C1_R ((0 : Fin 2) >> encGuardedHalf specL L) ((1 : Fin 2) >> encGuardedHalf specR rest2)
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mER, L, (.R0, 0) :: (.R1, 1) :: rest2⟩) 2 =
              some (evalStackCfg735 ⟨.mBL, push0L L, (.R0, 0) :: (.R1, 0) :: rest2⟩) := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push0L, encR_R0, encR_R1, ListBlank.append] using
              ms_succ s1 (ms_succ s2 (ms_zero _))
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, L, (.R0, 0) :: (.R1, 1) :: rest2⟩) 2 Dir.left := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, GSFinalStepDir, evalStackCfg735, encR_R0, encR_R1, ListBlank.append] using
              (⟨((0 : Fin 2) >> encGuardedHalf specL L) {{3}}> ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR rest2)),
                ms_succ s1 (ms_zero _), dir_C1_R _ _⟩ :
                GSFinalStepDir tm735 (encGuardedHalf specL L {{4}}> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR rest2)))) 2 Dir.left)
          obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push0L_w L
          have hchuR := chu_B specR [(.R0, 0)] [(.R0, 0)] rest2 .R1 1 0 (by decide)
          have hrd : guardedStackBitLen specR [(.R0, 0)] + (1 - 0) * specR.stride .R1 * (specR.word .R1).length = 2 := by
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0]; dsimp [specR]
          have hwr : guardedStackBitLen specR [(.R0, 0)] + (0 - 1) * specR.stride .R1 * (specR.word .R1).length = 1 := by
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0]; dsimp [specR]
          have hp : decide (0 < 1 ∧ 2 ≤ 1) = false := rfl
          rw [hrd, hwr, hp] at hchuR
          exact ⟨⟨(validL_push0L _ hvL), (validR_dec_R1 (validR_tail hvR))⟩, 2,
            ujblu_RL rfl rfl (by decide) hchuL hchuR (by omega) (by omega) hltL (by simp) hdir, hms⟩
      | (.R0, 0) :: (.R1, d2 + 2) :: rest2 =>
          cases L with
          | cons l0 ls =>
              simp [stepStack735] at hs; subst hs
              have s1 := step_E0_R (encGuardedHalf specL (l0 :: ls)) (([(1 : Fin 2)] ^ (d2 + 3)) +> encGuardedHalf specR rest2)
              have s2 := step_C1_R ((0 : Fin 2) >> encGuardedHalf specL (l0 :: ls)) (([(1 : Fin 2)] ^ (d2 + 2)) +> encGuardedHalf specR rest2)
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mER, l0 :: ls, (.R0, 0) :: (.R1, d2 + 2) :: rest2⟩) 2 =
                  some (evalStackCfg735 ⟨.mBL, push0L (l0 :: ls), (.R0, 0) :: (.R1, d2 + 1) :: rest2⟩) := by
                rw [evalStackCfg735, encR_R0, encR_R1]
                have h2 : ([(1 : Fin 2)] ^ (d2 + 3)) +> encGuardedHalf specR rest2 =
                    (1 : Fin 2) >> (([(1 : Fin 2)] ^ (d2 + 2)) +> encGuardedHalf specR rest2) := by
                  rw [list_pow_succ_left, append_assoc_lb]; rfl
                rw [h2] at s1
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push0L, encR_R0, encR_R1, ListBlank.append, h2] using
                  ms_succ s1 (ms_succ s2 (ms_zero _))
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, l0 :: ls, (.R0, 0) :: (.R1, d2 + 2) :: rest2⟩) 2 Dir.left := by
                rw [evalStackCfg735, encR_R0, encR_R1]
                have h2 : ([(1 : Fin 2)] ^ (d2 + 3)) +> encGuardedHalf specR rest2 =
                    (1 : Fin 2) >> (([(1 : Fin 2)] ^ (d2 + 2)) +> encGuardedHalf specR rest2) := by
                  rw [list_pow_succ_left, append_assoc_lb]; rfl
                rw [h2] at s1
                exact ⟨((0 : Fin 2) >> encGuardedHalf specL (l0 :: ls)) {{3}}> ((1 : Fin 2) >> (([(1 : Fin 2)] ^ (d2 + 2)) +> encGuardedHalf specR rest2)),
                  by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, ListBlank.append, h2] using ms_succ s1 (ms_zero _), dir_C1_R _ _⟩
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push0L_w (l0 :: ls)
              have hchuR := chu_B specR [(.R0, 0)] [(.R0, 0)] rest2 .R1 (d2 + 2) (d2 + 1) (by decide)
              have hrd : guardedStackBitLen specR [(.R0, 0)] + (d2 + 2 - (d2 + 1)) * specR.stride .R1 * (specR.word .R1).length = 2 := by
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0]; dsimp [specR]; omega
              have hwr : guardedStackBitLen specR [(.R0, 0)] + ((d2 + 1) - (d2 + 2)) * specR.stride .R1 * (specR.word .R1).length = 1 := by
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0]; dsimp [specR]; omega
              rw [hrd, hwr] at hchuR
              exact ⟨⟨(validL_push0L _ hvL), (validR_dec_R1 (validR_tail hvR))⟩, 2,
                ujblu_RL rfl rfl (by decide) hchuL hchuR (by omega) (by omega) hltL
                  (by intro _; simp [sblL_push0L_cons, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1]; omega) hdir, hms⟩
          | nil =>
              simp [stepStack735] at hs; subst hs
              have ⟨hms, hdir⟩ := trace_E_011_nil (([(1 : Fin 2)] ^ (d2 + 1)) +> encGuardedHalf specR rest2)
              have hms' : multiStep tm735 (evalStackCfg735 ⟨.mER, [], (.R0, 0) :: (.R1, d2 + 2) :: rest2⟩) 7 =
                  some (evalStackCfg735 ⟨.mBL, [(.L0, 0), (.L01, 0)], (.R0, 0) :: (.R1, d2) :: rest2⟩) := by
                rw [evalStackCfg735, encR_R0, encR_R1, pow_one_cons_lb, pow_succ_cons_lb, pow_succ_cons_lb]
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_L0, encL_L01, encR_R0, encR_R1, ListBlank.append] using hms
              have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, [], (.R0, 0) :: (.R1, d2 + 2) :: rest2⟩) 7 Dir.left := by
                rw [evalStackCfg735, encR_R0, encR_R1, pow_one_cons_lb, pow_succ_cons_lb, pow_succ_cons_lb]
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, ListBlank.append] using hdir
              have hvR' : validR ((.R0, 0) :: (.R1, d2) :: rest2) = true := validR_dec_R1 (validR_dec_R1 (validR_tail hvR))
              have hchuR := chu_B specR [(.R0, 0)] [(.R0, 0)] rest2 .R1 (d2 + 2) d2 (by decide)
              have hrd : guardedStackBitLen specR [(.R0, 0)] + (d2 + 2 - d2) * specR.stride .R1 * (specR.word .R1).length = 3 := by
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0]; dsimp [specR]; omega
              have hwr : guardedStackBitLen specR [(.R0, 0)] + (d2 - (d2 + 2)) * specR.stride .R1 * (specR.word .R1).length = 1 := by
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0]; dsimp [specR]; omega
              rw [hrd, hwr] at hchuR
              exact ⟨⟨rfl, hvR'⟩, 7,
                ujblu_RL rfl rfl (by decide)
                  (by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0, recLenL_L01] using chu_A specL [] [(.L0, 0), (.L01, 0)] [])
                  hchuR (by omega) (by omega) (by simp)
                  (by intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0, recLenL_L01, recLenR_R0, recLenR_R1]; omega) hdir', hms'⟩
      | (.R1, 0) :: rest =>
          have s1 := step_E1_R (encGuardedHalf specL L) (encGuardedHalf specR rest)
          have hpre : multiStep tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: rest⟩) 1 =
              some (((1 : Fin 2) >> encGuardedHalf specL L) {{5}}> encGuardedHalf specR rest) := by
            simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encR_R1, ListBlank.append] using ms_succ s1 (ms_zero _)
          match rest with
          | [] =>
              simp [stepStack735] at hs; subst hs
              have s2 : step tm735 (((1 : Fin 2) >> encGuardedHalf specL L) {{5}}> default) =
                  some (((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L)) {{1}}> default) := by
                have h := step_F0_R ((1 : Fin 2) >> encGuardedHalf specL L) default; rwa [zero_cons_default_lb] at h
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: []⟩) 2 =
                  some (evalStackCfg735 ⟨.mAR, push01L 0 L, []⟩) := by
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push01L] using ms_trans hpre (ms_succ s2 (ms_zero _))
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: []⟩) 2 Dir.right := by
                have hd := dir_F0_R ((1 : Fin 2) >> encGuardedHalf specL L) default; rw [zero_cons_default_lb] at hd
                exact final_dir_prepend hpre (by decide) (final_dir_single hd)
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push01L_w 0 L
              exact ⟨⟨(validL_push01L 0 L hvL), rfl⟩, 2,
                ujblu_RR rfl rfl (by decide) hchuL
                  (by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R1] using chu_A specR [(.R1, 0)] [] [])
                  (by omega) (by omega) (Or.inr (by rw [sblL_push01L]; omega)) hltL hdir, hms⟩
          | (.R0, 0) :: rest2 =>
              simp [stepStack735] at hs; subst hs
              have hpre' : multiStep tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: (.R0, 0) :: rest2⟩) 1 =
                  some (((1 : Fin 2) >> encGuardedHalf specL L) {{5}}> ((0 : Fin 2) >> encGuardedHalf specR rest2)) := by
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, encR_R0, ListBlank.append] using hpre
              have s2 := step_F0_R ((1 : Fin 2) >> encGuardedHalf specL L) (encGuardedHalf specR rest2)
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: (.R0, 0) :: rest2⟩) 2 =
                  some (evalStackCfg735 ⟨.mAR, push01L 0 L, rest2⟩) := by
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push01L] using ms_trans hpre' (ms_succ s2 (ms_zero _))
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: (.R0, 0) :: rest2⟩) 2 Dir.right :=
                final_dir_prepend hpre' (by decide) (final_dir_single (dir_F0_R _ _))
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push01L_w 0 L
              exact ⟨⟨(validL_push01L 0 L hvL), (validR_tail (validR_tail hvR))⟩, 2,
                ujblu_RR rfl rfl (by decide) hchuL
                  (by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R1, recLenR_R0] using chu_A specR [(.R1, 0), (.R0, 0)] [] rest2)
                  (by omega) (by omega) (Or.inr (by rw [sblL_push01L]; omega)) hltL hdir, hms⟩
          | (.R0, 1) :: rest2 =>
              simp [stepStack735] at hs; subst hs
              have hpre' : multiStep tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: (.R0, 1) :: rest2⟩) 1 =
                  some (((1 : Fin 2) >> encGuardedHalf specL L) {{5}}> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest2))) := by
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, encR_R0, ListBlank.append] using hpre
              have s2 := step_F0_R ((1 : Fin 2) >> encGuardedHalf specL L) ((0 : Fin 2) >> encGuardedHalf specR rest2)
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: (.R0, 1) :: rest2⟩) 2 =
                  some (evalStackCfg735 ⟨.mAR, push01L 0 L, (.R0, 0) :: rest2⟩) := by
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push01L, encR_R0, ListBlank.append] using ms_trans hpre' (ms_succ s2 (ms_zero _))
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: (.R0, 1) :: rest2⟩) 2 Dir.right :=
                final_dir_prepend hpre' (by decide) (final_dir_single (dir_F0_R _ _))
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push01L_w 0 L
              have hchuR := chu_B specR [(.R1, 0)] [] rest2 .R0 1 0 (by decide)
              have hrd : guardedStackBitLen specR [(.R1, 0)] + (1 - 0) * specR.stride .R0 * (specR.word .R0).length = 2 := by
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R1]; dsimp [specR]
              have hwr : guardedStackBitLen specR [] + (0 - 1) * specR.stride .R0 * (specR.word .R0).length = 0 := by
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specR]
              have hp : decide (0 < 1 ∧ 2 ≤ 1) = false := rfl
              rw [hrd, hwr, hp] at hchuR
              exact ⟨⟨(validL_push01L 0 L hvL), (validR_dec_R0_ge1 (validR_tail hvR))⟩, 2,
                ujblu_RR rfl rfl (by decide) hchuL hchuR (by omega) (by omega)
                  (Or.inr (by rw [sblL_push01L]; omega)) hltL hdir, hms⟩
          | (.R0, 2) :: rest2 =>
              simp [stepStack735] at hs; subst hs
              have hpre' : multiStep tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: (.R0, 2) :: rest2⟩) 1 =
                  some (((1 : Fin 2) >> encGuardedHalf specL L) {{5}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest2)))) := by
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, encR_R0, ListBlank.append] using hpre
              have s2 := step_F0_R ((1 : Fin 2) >> encGuardedHalf specL L) ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest2))
              have ⟨hm2, hd2⟩ := trace_A_00 ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L)) (encGuardedHalf specR rest2)
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: (.R0, 2) :: rest2⟩) 5 =
                  some (evalStackCfg735 ⟨.mCL, push01L 0 L, push01R rest2⟩) := by
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push01L, encR_push01R, ListBlank.append] using
                  ms_trans (ms_trans hpre' (ms_succ s2 (ms_zero _))) hm2
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: (.R0, 2) :: rest2⟩) 5 Dir.left :=
                final_dir_prepend (ms_trans hpre' (ms_succ s2 (ms_zero _))) (by decide) hd2
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push01L_w 0 L
              have hchuR := chu_drop_prefix specR [(.R1, 0), (.R0, 2)] (chu_push01R rest2)
              have hlen : guardedStackBitLen specR [(.R1, 0), (.R0, 2)] = 4 := by
                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R1, recLenR_R0]
              rw [hlen] at hchuR
              exact ⟨⟨(validL_push01L 0 L hvL), (validR_push01R (validR_tail (validR_tail hvR)))⟩, 5,
                ujblu_RL rfl rfl (by decide) hchuL hchuR (by omega) (by omega) hltL (by simp) hdir, hms⟩
          | (.R0, d2 + 3) :: rest2 =>
              simp [stepStack735] at hs; subst hs
              have hpre' : multiStep tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: (.R0, d2 + 3) :: rest2⟩) 1 =
                  some (((1 : Fin 2) >> encGuardedHalf specL L) {{5}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> (([(0 : Fin 2)] ^ (d2 + 1)) +> encGuardedHalf specR rest2))))) := by
                rw [encR_R0, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb] at hpre
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, ListBlank.append] using hpre
              have s2 := step_F0_R ((1 : Fin 2) >> encGuardedHalf specL L) ((0 : Fin 2) >> ((0 : Fin 2) >> (([(0 : Fin 2)] ^ (d2 + 1)) +> encGuardedHalf specR rest2)))
              have ⟨hm2, hd2⟩ := trace_A_00 ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L)) (([(0 : Fin 2)] ^ (d2 + 1)) +> encGuardedHalf specR rest2)
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: (.R0, d2 + 3) :: rest2⟩) 5 =
                  some (evalStackCfg735 ⟨.mCL, push01L 0 L, (.R0, 0) :: (.R1, 0) :: (.R0, d2) :: rest2⟩) := by
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push01L, encR_R0, encR_R1, ListBlank.append] using
                  ms_trans (ms_trans hpre' (ms_succ s2 (ms_zero _))) hm2
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: (.R0, d2 + 3) :: rest2⟩) 5 Dir.left :=
                final_dir_prepend (ms_trans hpre' (ms_succ s2 (ms_zero _))) (by decide) hd2
              have hvR' : validR ((.R0, 0) :: (.R1, 0) :: (.R0, d2) :: rest2) = true := by
                simp only [validR]; exact validR_dec_R0_ge1 (validR_dec_R0_ge1 (validR_dec_R0_ge1 (validR_tail hvR)))
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push01L_w 0 L
              have hchuR := chu_B specR [(.R1, 0)] [(.R0, 0), (.R1, 0)] rest2 .R0 (d2 + 3) d2 (by decide)
              have hrd : guardedStackBitLen specR [(.R1, 0)] + (d2 + 3 - d2) * specR.stride .R0 * (specR.word .R0).length = 4 := by
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R1]; dsimp [specR]; omega
              have hwr : guardedStackBitLen specR [(.R0, 0), (.R1, 0)] + (d2 - (d2 + 3)) * specR.stride .R0 * (specR.word .R0).length = 2 := by
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1]; dsimp [specR]; omega
              rw [hrd, hwr] at hchuR
              exact ⟨⟨(validL_push01L 0 L hvL), hvR'⟩, 5,
                ujblu_RL rfl rfl (by decide) hchuL hchuR (by omega) (by omega) hltL
                  (by intro _; simp [sblL_push01L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R1, recLenR_R0]; omega) hdir, hms⟩
          | (.R001, d2) :: rest2 =>
              simp [stepStack735] at hs; subst hs
              let tailR := ([(0 : Fin 2), 0, 1] ^ d2) +> encGuardedHalf specR rest2
              have hpre' : multiStep tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: (.R001, d2) :: rest2⟩) 1 =
                  some (((1 : Fin 2) >> encGuardedHalf specL L) {{5}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> tailR)))) := by
                rw [encR_R001, list_pow_succ_left, append_assoc_lb] at hpre
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, tailR, ListBlank.append] using hpre
              have s2 := step_F0_R ((1 : Fin 2) >> encGuardedHalf specL L) ((0 : Fin 2) >> ((1 : Fin 2) >> tailR))
              have s3 := step_A0_R ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L)) ((1 : Fin 2) >> tailR)
              have s4 := step_B1_R ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))) tailR
              have hm4 : multiStep tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: (.R001, d2) :: rest2⟩) 4 =
                  some (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L)))) {{4}}> tailR) :=
                ms_trans hpre' (ms_succ s2 (ms_succ s3 (ms_succ s4 (ms_zero _))))
              have hm_sw := sweep_E_001 d2 ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L)))) (encGuardedHalf specR rest2)
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: (.R001, d2) :: rest2⟩) (4 + 5 * d2) =
                  some (evalStackCfg735 ⟨.mER, push011L_opt d2 (push01L 1 L), rest2⟩) := by
                simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, evalStackCfg735, encL_push011L_opt, encL_push01L, tailR] using ms_trans hm4 hm_sw
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mER, L, (.R1, 0) :: (.R001, d2) :: rest2⟩) (4 + 5 * d2) Dir.right := by
                cases d2 with
                | zero =>
                    change GSFinalStepDir _ _ ((1 + 2) + 1) _
                    exact final_dir_prepend (ms_trans hpre' (ms_succ s2 (ms_succ s3 (ms_zero _)))) (by decide) (final_dir_single (dir_B1_R _ _))
                | succ k =>
                    exact final_dir_prepend hm4 (by omega) (sweep_E_001_dir k _ _)
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hltL, hchuL⟩ := chu_push011L_opt_push01L_succ d2 0 L
              exact ⟨⟨(validL_push011L_opt d2 _ (validL_push01L 1 L hvL)), (validR_tail (validR_tail hvR))⟩,
                4 + 5 * d2,
                ujblu_RR rfl rfl (by omega) hchuL
                  (by simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R1, recLenR_R001] using chu_A specR [(.R1, 0), (.R001, d2)] [] rest2)
                  (by omega) (by omega) (Or.inr (by rw [sblL_push011L_opt, sblL_push01L]; omega)) hltL hdir, hms⟩
          | (.R1, _) :: _ => simp [validR] at hvR
      | (.R1, _ + 1) :: _ => simp [stepStack735] at hs
      | (.R0, 0) :: [] => simp [validR] at hvR
      | (.R0, 0) :: (.R0, _) :: _ => simp [validR] at hvR


-- ============================================================================
-- Section 4: Strict Halting-Exit Soundness (`step_none_halts_of_validLR`)
-- ============================================================================

theorem step_none_halts_of_validLR :
    ∀ s, validL s.L = true → validR s.R = true → stepStack735 s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        n_h ≤ 64 ∧ ((evalStackCfg735 s) [tm735]⊢^{n_h} cfg_h) ∧ (step tm735 cfg_h).isNone := by
  intro s hvL hvR hs
  rcases s with ⟨m, L, R⟩
  dsimp only at hvL hvR hs
  cases m with
  | mBL =>
      match L with
      | [] => simp [stepStack735] at hs
      | (.L011, _) :: _ => simp [stepStack735] at hs
      | (.L1, 0) :: _ => simp [stepStack735] at hs
      | (.L1, _ + 1) :: _ => simp [stepStack735] at hs
      | (.L01, 0) :: _ | (.L01, 1) :: _ | (.L01, 2) :: _ | (.L01, _ + 3) :: _ => simp [stepStack735] at hs
      | (.L0, 0) :: [] => simp [validL] at hvL
      | (.L0, 0) :: (.L0, _) :: _ => simp [validL] at hvL
      | (.L0, 0) :: (.L1, _) :: _ => simp [validL] at hvL
      | (.L0, 0) :: (.L01, 0) :: _ => simp [stepStack735] at hs
      | (.L0, 0) :: (.L01, _ + 1) :: _ => simp [stepStack735] at hs
      | (.L0, 0) :: (.L011, 0) :: _ => simp [stepStack735] at hs
      | (.L0, 0) :: (.L011, _ + 1) :: _ => simp [stepStack735] at hs
      | (.L0, 1) :: _ => simp [stepStack735] at hs
      | (.L0, _ + 2) :: _ => simp [stepStack735] at hs
  | mCL =>
      match L with
      | [] => simp [stepStack735] at hs
      | (.L0, 0) :: _ => simp [stepStack735] at hs
      | (.L0, 1) :: _ => simp [stepStack735] at hs
      | (.L0, d + 2) :: rest =>
          cases R with
          | cons _ _ => simp [stepStack735] at hs
          | nil =>
              match d with
              | 0 =>
                  match rest with
                  | [] => simp [validL] at hvL
                  | (.L0, _) :: _ => simp [validL] at hvL
                  | (.L1, _) :: _ => simp [validL] at hvL
                  | (.L01, 0) :: _ => simp [stepStack735] at hs
                  | (.L01, _ + 1) :: _ => simp [stepStack735] at hs
                  | (.L011, 0) :: _ => simp [stepStack735] at hs
                  | (.L011, _ + 1) :: _ => simp [stepStack735] at hs
              | 1 => simp [stepStack735] at hs
              | _ + 2 => simp [stepStack735] at hs
      | (.L01, 0) :: _ | (.L01, 1) :: _ => simp [stepStack735] at hs
      | (.L01, d + 2) :: _ => cases R with | cons _ _ => simp [stepStack735] at hs | nil => cases d <;> simp [stepStack735] at hs
      | (.L1, 0) :: _ => simp [stepStack735] at hs
      | (.L1, 1) :: _ => cases R <;> simp [stepStack735] at hs
      | (.L1, _ + 2) :: _ => cases R <;> simp [stepStack735] at hs
      | (.L011, 0) :: _ => simp [stepStack735] at hs
      | (.L011, 1) :: _ => cases R <;> simp [stepStack735] at hs
      | (.L011, _ + 2) :: _ => cases R <;> simp [stepStack735] at hs
  | mDL =>
      match L with
      | [] => simp [stepStack735] at hs
      | (.L1, _) :: _ => simp [stepStack735] at hs
      | (.L0, 0) :: _ => simp [stepStack735] at hs
      | (.L0, _ + 1) :: _ => simp [stepStack735] at hs
      | (.L01, 0) :: _ => simp [stepStack735] at hs
      | (.L01, _ + 1) :: _ => simp [stepStack735] at hs
      | (.L011, 0) :: _ => simp [stepStack735] at hs
      | (.L011, _ + 1) :: _ => simp [stepStack735] at hs
  | mAR =>
      match R with
      | [] => simp [stepStack735] at hs
      | (.R1, 0) :: _ => simp [stepStack735] at hs
      | (.R1, _ + 1) :: _ => simp [stepStack735] at hs
      | (.R001, 0) :: _ => simp [stepStack735] at hs
      | (.R001, _ + 1) :: _ => simp [stepStack735] at hs
      | (.R0, 1) :: _ => simp [stepStack735] at hs
      | (.R0, _ + 2) :: _ => simp [stepStack735] at hs
      | (.R0, 0) :: [] => simp [validR] at hvR
      | (.R0, 0) :: (.R0, _) :: _ => simp [validR] at hvR
      | (.R0, 0) :: (.R001, 0) :: _ => simp [stepStack735] at hs
      | (.R0, 0) :: (.R001, _ + 1) :: _ => simp [stepStack735] at hs
      | (.R0, 0) :: (.R1, 0) :: _ => simp [stepStack735] at hs
      | (.R0, 0) :: (.R1, 1) :: rest2 =>
          match rest2 with
          | [] => simp [stepStack735] at hs
          | (.R0, 0) :: _ => simp [stepStack735] at hs
          | (.R0, 1) :: _ => simp [stepStack735] at hs
          | (.R0, 2) :: _ => simp [stepStack735] at hs
          | (.R0, _ + 3) :: _ => simp [stepStack735] at hs
          | (.R001, _) :: _ => simp [stepStack735] at hs
          | (.R1, _) :: _ => simp [validR] at hvR
      | (.R0, 0) :: (.R1, d2 + 2) :: rest2 =>
          let tl := ([(1 : Fin 2)] ^ d2) +> encGuardedHalf specR rest2
          have s1 := step_A0_R (encGuardedHalf specL L) ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> tl)))
          have s2 := step_B1_R ((1 : Fin 2) >> encGuardedHalf specL L) ((1 : Fin 2) >> ((1 : Fin 2) >> tl))
          have s3 := step_E1_R ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L)) ((1 : Fin 2) >> tl)
          refine ⟨3, ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L))) {{5}}> ((1 : Fin 2) >> tl), by decide, ?_, step_F1_R_halt _ _⟩
          rw [evalStackCfg735, encR_R0, encR_R1, pow_one_cons_lb, pow_succ_cons_lb, pow_succ_cons_lb, pow_succ_cons_lb]
          simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, tl, ListBlank.append] using ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_zero _)))
  | mER =>
      match R with
      | [] => simp [stepStack735] at hs
      | (.R001, _) :: _ => simp [stepStack735] at hs
      | (.R0, 1) :: _ => simp [stepStack735] at hs
      | (.R0, d + 2) :: _ =>
          cases L with
          | cons _ _ => simp [stepStack735] at hs
          | nil => cases d <;> simp [stepStack735] at hs
      | (.R0, 0) :: [] => simp [validR] at hvR
      | (.R0, 0) :: (.R0, _) :: _ => simp [validR] at hvR
      | (.R0, 0) :: (.R001, _) :: _ => simp [stepStack735] at hs
      | (.R0, 0) :: (.R1, 0) :: _ => simp [stepStack735] at hs; split at hs <;> cases hs
      | (.R0, 0) :: (.R1, 1) :: _ => simp [stepStack735] at hs
      | (.R0, 0) :: (.R1, _ + 2) :: _ => cases L <;> simp [stepStack735] at hs
      | (.R1, 0) :: rest =>
          match rest with
          | [] => simp [stepStack735] at hs
          | (.R0, 0) :: _ => simp [stepStack735] at hs
          | (.R0, 1) :: _ => simp [stepStack735] at hs
          | (.R0, 2) :: _ => simp [stepStack735] at hs
          | (.R0, _ + 3) :: _ => simp [stepStack735] at hs
          | (.R001, _) :: _ => simp [stepStack735] at hs
          | (.R1, _) :: _ => simp [validR] at hvR
      | (.R1, d + 1) :: rest =>
          let tl := ([(1 : Fin 2)] ^ d) +> encGuardedHalf specR rest
          have s1 := step_E1_R (encGuardedHalf specL L) ((1 : Fin 2) >> tl)
          refine ⟨1, ((1 : Fin 2) >> encGuardedHalf specL L) {{5}}> ((1 : Fin 2) >> tl), by decide, ?_, step_F1_R_halt _ _⟩
          rw [evalStackCfg735, encR_R1, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
          simpa [list_pow_zero_lb, list_pow_one_lb, list_pow_two_lb, list_pow_three_lb, list_pow_four_lb, encL_nil, encR_nil, tl, ListBlank.append] using ms_succ s1 (ms_zero _)

theorem step_sim_right_modes_contract
    (s : GuardedStackState StackMode TokR TokL)
    (hm : modeIsRight s.mode = true)
    (hvL : validL s.L = true) (hvR : validR s.R = true) :
    StepSimContract s := by
  intro s' hs
  rcases s with ⟨m, L, R⟩; dsimp only at hm hvL hvR hs
  obtain ⟨⟨hvL', hvR'⟩, n, ⟨huj, hdir⟩, hms⟩ := step_sim_right_modes m hm L R s' hvL hvR hs
  refine ⟨hvL', hvR', n, huj, ?_, ?_, hms⟩
  · intro _ hm'; simpa [hm'] using hdir
  · intro h; rw [hm] at h; cases h

end BusyBeaver.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH

