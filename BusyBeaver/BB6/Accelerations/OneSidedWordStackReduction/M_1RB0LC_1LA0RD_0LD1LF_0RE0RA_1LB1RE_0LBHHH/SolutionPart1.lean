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
# Sweep Shard A (`SolutionPart1`, base `797:#735 / 608:#557`, mirror-transported to `797:#587 / 608:#443` in `SolutionPart6`)

Disjoint Sweep Shard A over the locked `TokL4 + TokR3` `SolutionPart0`:
- Inductive multi-cell left sweeps (`step_B_011_one`, `sweep_B_011`, `sweep_B_011_dir`,
  `sweep_D_ones`, `sweep_D_dir`)
- `HalfUpdate`, `UnifiedJBLU`, and unconditional `GSFinalStepDir` builders
- Complete TM simulation, canonical `validL`/`validR` preservation, `UnifiedJBLU`, and
  `GSFinalStepDir` soundness for all left-facing modes `mBL`, `mCL`, `mDL`
  (`step_sim_left_modes_dir` and `step_sim_left_modes : StepSimContract s`).
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH

-- ============================================================================
-- Section 1: Auxiliary `ListBlank`, `validL`/`validR`, `sbl`, and Inductive Sweeps
-- ============================================================================

private lemma list_pow_two_lb (w : List (Fin 2)) (z : zB) :
    (w ^ 2) +> z = w +> (w +> z) := by
  rw [list_pow_succ_left, append_assoc_lb, list_pow_one_lb]

private lemma list_pow_three_lb (w : List (Fin 2)) (z : zB) :
    (w ^ 3) +> z = w +> (w +> (w +> z)) := by
  rw [list_pow_succ_left, append_assoc_lb, list_pow_two_lb]

private lemma list_pow_four_lb (w : List (Fin 2)) (z : zB) :
    (w ^ 4) +> z = w +> (w +> (w +> (w +> z))) := by
  rw [list_pow_succ_left, append_assoc_lb, list_pow_three_lb]

private lemma encL_L01_unfold (d : ℕ) (Ls : List (TokR × ℕ)) :
    encGuardedHalf specL ((.L01, d + 1) :: Ls) =
      (0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL ((.L01, d) :: Ls)) := by
  rw [encL_L01, encL_L01, list_pow_succ_left, append_assoc_lb]; rfl

private lemma encL_L011_unfold (d : ℕ) (Ls : List (TokR × ℕ)) :
    encGuardedHalf specL ((.L011, d + 1) :: Ls) =
      (0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL ((.L011, d) :: Ls))) := by
  rw [encL_L011, encL_L011, list_pow_succ_left, append_assoc_lb]; rfl

private lemma dir_C0_L (l r : zB) : gsStepMoveDir tm735 (((0 : Fin 2) >> l) <{{3}} r) = some Dir.left := by
  simp [gsStepMoveDir, tm735]
private lemma dir_D1_L (l r : zB) : gsStepMoveDir tm735 (((1 : Fin 2) >> l) <{{0}} r) = some Dir.left := by
  simp [gsStepMoveDir, tm735]

-- 1) `B` sweeping `[0,1,1]^n` on `L` -> `[0,0,1]^n` on `R` (3*n steps, ends Dir.left)
lemma step_B_011_one (l r : zB) :
    multiStep tm735 (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))) <{{2}} r) 3 =
      some (l <{{2}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))) :=
  ms_succ (step_B0_L _ _) (ms_succ (step_A1_L _ _) (ms_succ (step_C1_L _ _) (ms_zero _)))

lemma dir_B_011_one (l r : zB) :
    GSFinalStepDir tm735 (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))) <{{2}} r) 3 Dir.left :=
  ⟨((1 : Fin 2) >> l) <{{3}} ((0 : Fin 2) >> ((1 : Fin 2) >> r)),
    ms_succ (step_B0_L _ _) (ms_succ (step_A1_L _ _) (ms_zero _)), dir_C1_L _ _⟩

lemma sweep_B_011 (n : ℕ) (l r : zB) :
    multiStep tm735 ((([(0 : Fin 2), 1, 1] ^ n) +> l) <{{2}} r) (3 * n) =
      some (l <{{2}} (([(0 : Fin 2), 0, 1] ^ n) +> r)) := by
  induction n generalizing l r with
  | zero => exact ms_zero _
  | succ k ih =>
      have h1 : multiStep tm735 ((([(0 : Fin 2), 1, 1] ^ (k + 1)) +> l) <{{2}} r) 3 =
          some ((([(0 : Fin 2), 1, 1] ^ k) +> l) <{{2}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))) := by
        rw [list_pow_succ_left, append_assoc_lb]; exact step_B_011_one _ _
      have h2 := ih l ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))
      have heq : ([(0 : Fin 2), 0, 1] ^ k) +> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r))) =
          ([(0 : Fin 2), 0, 1] ^ (k + 1)) +> r := by
        have := pow_add_lb [(0 : Fin 2), 0, 1] k 1 r; simpa [list_pow_one_lb] using this.symm
      rw [heq] at h2; rw [show 3 * (k + 1) = 3 + 3 * k by omega]; exact ms_trans h1 h2

lemma sweep_B_011_dir (n : ℕ) (l r : zB) :
    GSFinalStepDir tm735 ((([(0 : Fin 2), 1, 1] ^ (n + 1)) +> l) <{{2}} r) (3 * (n + 1)) Dir.left := by
  have hcomm : ([(0 : Fin 2), 1, 1] ^ (n + 1)) +> l =
      ([(0 : Fin 2), 1, 1] ^ n) +> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))) := by
    have := pow_add_lb [(0 : Fin 2), 1, 1] n 1 l; simpa [list_pow_one_lb] using this
  rw [hcomm, show 3 * (n + 1) = 3 * n + 3 by omega]
  exact final_dir_prepend (sweep_B_011 n _ r) (by decide) (dir_B_011_one l _)

-- 2) `D` sweeping `[1]^n` on `L` -> `[1]^n` on `R` (n steps, ends Dir.left)
lemma sweep_D_ones (n : ℕ) (l r : zB) :
    multiStep tm735 ((([(1 : Fin 2)] ^ n) +> l) <{{0}} r) n =
      some (l <{{0}} (([(1 : Fin 2)] ^ n) +> r)) := by
  induction n generalizing l r with
  | zero => exact ms_zero _
  | succ k ih =>
      have h1 : step tm735 ((([(1 : Fin 2)] ^ (k + 1)) +> l) <{{0}} r) =
          some ((([(1 : Fin 2)] ^ k) +> l) <{{0}} ((1 : Fin 2) >> r)) := by
        rw [list_pow_succ_left, append_assoc_lb]; exact step_D1_L _ _
      have h2 := ih l ((1 : Fin 2) >> r)
      have heq : ([(1 : Fin 2)] ^ k) +> ((1 : Fin 2) >> r) = ([(1 : Fin 2)] ^ (k + 1)) +> r := by
        have := pow_add_lb [(1 : Fin 2)] k 1 r; simpa [list_pow_one_lb] using this.symm
      rw [heq] at h2; exact ms_succ h1 h2

lemma sweep_D_dir (n : ℕ) (l r : zB) :
    GSFinalStepDir tm735 ((([(1 : Fin 2)] ^ (n + 1)) +> l) <{{0}} r) (n + 1) Dir.left := by
  have hcomm : ([(1 : Fin 2)] ^ (n + 1)) +> l = ([(1 : Fin 2)] ^ n) +> ((1 : Fin 2) >> l) := by
    have := pow_add_lb [(1 : Fin 2)] n 1 l; simpa [list_pow_one_lb] using this
  rw [hcomm]
  exact ⟨((1 : Fin 2) >> l) <{{0}} (([(1 : Fin 2)] ^ n) +> r), sweep_D_ones n _ r, dir_D1_L _ _⟩

-- Validity & encoding/bit-length helpers not already in `SolutionPart0`
private lemma validL_tail {f : TokR × ℕ} {rest : List (TokR × ℕ)}
    (h : validL (f :: rest) = true) : validL rest = true := by
  rcases f with ⟨t, d⟩
  cases rest with
  | nil => rfl
  | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t <;> cases t2 <;> simp [validL] at h ⊢ <;> exact h

private lemma validL_dec {t : TokR} {d : ℕ} {rest : List (TokR × ℕ)}
    (h : validL ((t, d + 1) :: rest) = true) : validL ((t, d) :: rest) = true := by
  rw [validL_head_count t d (d + 1) rest]; exact h

private lemma encL_push10L (xs : List (TokR × ℕ)) :
    encGuardedHalf specL (push10L xs) = (1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL xs) := by
  simp [push10L, encL_L1, encL_push0L, list_pow_one_lb]

private lemma encL_push101101L (xs : List (TokR × ℕ)) :
    encGuardedHalf specL (push101101L xs) =
      (1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL xs))))) := by
  simp [push101101L, encL_L1, encL_push011L, encL_push01L, list_pow_one_lb]

private lemma push0L_not_L1 (xs : List (TokR × ℕ)) : ∀ d rest, push0L xs ≠ (.L1, d) :: rest := by
  cases xs with
  | nil => intro _ _ h; simp [push0L] at h
  | cons f r =>
      rcases f with ⟨t, d0⟩
      cases t with
      | L0 | L01 | L011 => intro _ _ h; simp [push0L] at h
      | L1 =>
          match d0 with
          | 0 =>
              intro d r' h
              cases r with
              | nil => simp [push0L, push01L] at h
              | cons f2 r2 =>
                  rcases f2 with ⟨t2, d2⟩
                  cases t2 with
                  | L0 | L01 | L011 => simp [push0L, push01L] at h
                  | L1 =>
                      cases d2 with
                      | succ _ => simp [push0L, push01L] at h
                      | zero =>
                          cases r2 with
                          | nil => simp [push0L, push01L, push011L] at h
                          | cons f3 r3 => rcases f3 with ⟨t3, _⟩; cases t3 <;> simp [push0L, push01L, push011L] at h
          | 1 =>
              intro d r' h
              cases r with
              | nil => simp [push0L, push011L] at h
              | cons f2 r2 => rcases f2 with ⟨t2, _⟩; cases t2 <;> simp [push0L, push011L] at h
          | _ + 2 => intro _ _ h; simp [push0L] at h

private lemma validL_push10L {xs : List (TokR × ℕ)} (h : validL xs = true) :
    validL (push10L xs) = true := by
  have hv := validL_push0L xs h
  have hne := push0L_not_L1 xs
  cases hp : push0L xs with
  | nil => simp [push10L, hp, validL]
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => exact absurd hp (hne d r)
      | L0 | L01 | L011 => simpa [push10L, hp, validL] using hv

private lemma validL_push101101L {xs : List (TokR × ℕ)} (h : validL xs = true) :
    validL (push101101L xs) = true := by
  have hv := validL_push011L 0 (push01L 0 xs) (validL_push01L 0 xs h)
  cases hp : push01L 0 xs with
  | nil => simp [push101101L, hp, push011L, validL]
  | cons f r => rcases f with ⟨t, d⟩; cases t <;> (simp only [push101101L, hp, push011L, validL] at hv ⊢; exact hv)

private lemma encR_push01R (xs : List (TokL × ℕ)) :
    encGuardedHalf specR (push01R xs) = (0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR xs) := by
  simp [push01R, encR_R0, encR_push1R, list_pow_one_lb]

private lemma encR_push110R (xs : List (TokL × ℕ)) :
    encGuardedHalf specR (push110R xs) =
      (1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR xs)) := by
  simp [push110R, encR_R1, encR_push0R, list_pow_two_lb]

private lemma validR_push01R {xs : List (TokL × ℕ)} (h : validR xs = true) :
    validR (push01R xs) = true := by
  have hv := validR_push1R 0 xs h
  cases xs with
  | nil => rfl
  | cons f r => rcases f with ⟨t, d⟩; cases t <;> simpa [push01R, push1R, validR] using hv

private lemma validR_push110R {xs : List (TokL × ℕ)} (h : validR xs = true) :
    validR (push110R xs) = true := by
  have hv := validR_push0R xs h
  have hne := push0R_not_R1 xs
  cases hp : push0R xs with
  | nil => simp [push110R, hp, validR]
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => exact absurd hp (hne d r)
      | R0 | R001 => simpa [push110R, hp, validR] using hv

private lemma sblL_push011L (k : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specL (push011L k xs) = 3 * (k + 1) + guardedStackBitLen specL xs := by
  cases xs with
  | nil => simp [push011L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011]
  | cons f r => rcases f with ⟨t, d⟩; cases t <;> (simp [push011L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011]; try omega)

private lemma sblL_push01L (xs : List (TokR × ℕ)) :
    guardedStackBitLen specL (push01L 0 xs) = 2 + guardedStackBitLen specL xs := by
  cases xs with
  | nil => simp [push01L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L01]
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 | L01 | L011 => simp [push01L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L01]; try omega
      | L1 =>
          cases d with
          | zero => simp [push01L, sblL_push011L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]; omega
          | succ d' => simp [push01L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011, recLenL_L1]; omega

private lemma sblL_push0L (xs : List (TokR × ℕ)) :
    guardedStackBitLen specL (push0L xs) = if xs = [] then 0 else 1 + guardedStackBitLen specL xs := by
  cases xs with
  | nil => rfl
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 | L01 | L011 => simp [push0L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0]; try omega
      | L1 =>
          match d with
          | 0 => simp [push0L, sblL_push01L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]; omega
          | 1 => simp [push0L, sblL_push011L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]; omega
          | _ + 2 => simp [push0L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011, recLenL_L1]; omega

private lemma sblL_push10L (xs : List (TokR × ℕ)) :
    guardedStackBitLen specL (push10L xs) = if xs = [] then 1 else 2 + guardedStackBitLen specL xs := by
  simp only [push10L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1, sblL_push0L]; split <;> omega

private lemma sblL_push101101L (xs : List (TokR × ℕ)) :
    guardedStackBitLen specL (push101101L xs) = 6 + guardedStackBitLen specL xs := by
  simp [push101101L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1, sblL_push011L, sblL_push01L]; omega

private lemma sblR_push1R (k : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specR (push1R k xs) = (k + 1) + guardedStackBitLen specR xs := by
  cases xs with
  | nil => simp [push1R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R1]
  | cons f r => rcases f with ⟨t, d⟩; cases t <;> (simp [push1R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R1]; try omega)

private lemma sblR_push01R (xs : List (TokL × ℕ)) :
    guardedStackBitLen specR (push01R xs) = 2 + guardedStackBitLen specR xs := by
  simp [push01R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, sblR_push1R]; omega

private lemma sblR_push110R (xs : List (TokL × ℕ)) :
    guardedStackBitLen specR (push110R xs) = if xs = [] then 2 else 3 + guardedStackBitLen specR xs := by
  simp only [push110R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R1, sblR_push0R]; split <;> omega

-- ============================================================================
-- Section 2: `HalfUpdate`, `UnifiedJBLU`, and `StepProgress` Builders
-- ============================================================================

private lemma hu_peel_ne_nil {Tok : Type} {spec : GuardedStackSpec (Fin 2) Tok}
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ}
    (h : HalfUpdate spec xs xs' rd wr true) : xs ≠ [] := by
  rcases h with ⟨_, _, _, _, _, _, _, hpf⟩ | ⟨u, _, _, _, _, _, rfl, _⟩
  · cases hpf
  · intro he; cases u <;> simp at he

private lemma chu_B_eq {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) (t : Tok) (d d' rd wr : ℕ) (p : Bool)
    (hs : 1 ≤ spec.stride t)
    (hrd : guardedStackBitLen spec u + (d - d') * spec.stride t * (spec.word t).length = rd)
    (hwr : guardedStackBitLen spec v + (d' - d) * spec.stride t * (spec.word t).length = wr)
    (hp : decide (d' < d ∧ 2 ≤ d) = p) :
    HalfUpdate spec (u ++ (t, d) :: rest) (v ++ (t, d') :: rest) rd wr p := by
  rw [← hrd, ← hwr, ← hp]; exact chu_B spec u v rest t d d' hs

private lemma chu_push10L (xs : List (TokR × ℕ)) :
    ∃ rd wr p, rd ≤ 2 ∧ wr ≤ 4 ∧ HalfUpdate specL xs (push10L xs) rd wr p := by
  obtain ⟨rd, wr, p, hchu, hrd, hwr⟩ := hu_push0L xs
  exact ⟨rd, 1 + wr, p, hrd, by omega, by simpa [push10L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1] using chu_prepend specL [(.L1, 0)] hchu⟩

private lemma chu_push101101L (xs : List (TokR × ℕ)) :
    ∃ rd wr p, rd ≤ 1 ∧ wr ≤ 7 ∧ HalfUpdate specL xs (push101101L xs) rd wr p := by
  cases xs with
  | nil =>
      exact ⟨0, 6, false, by omega, by omega,
        by simpa [push101101L, push011L, push01L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1, recLenL_L011, recLenL_L01] using
          chu_A specL [] [(.L1, 0), (.L011, 0), (.L01, 0)] []⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L0 | L011 =>
          exact ⟨0, 6, false, by omega, by omega,
            by simpa [push101101L, push011L, push01L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1, recLenL_L011, recLenL_L01] using
              chu_A specL [] [(.L1, 0), (.L011, 0), (.L01, 0)] (_ :: rest)⟩
      | L01 =>
          refine ⟨0, 6, false, by omega, by omega, ?_⟩
          simpa [push101101L, push011L, push01L] using
            chu_B_eq specL [] [(.L1, 0), (.L011, 0)] rest .L01 d (d + 1) 0 6 false (by decide)
              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specL]; omega)
              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1, recLenL_L011]; dsimp [specL]; omega) (by simp)
      | L1 =>
          cases d with
          | zero =>
              have h1 : push101101L ((.L1, 0) :: rest) = (.L1, 0) :: push011L 1 rest := by
                cases rest with
                | nil => rfl
                | cons f r2 => rcases f with ⟨t2, d2⟩; cases t2 <;> simp [push101101L, push01L, push011L]
              refine ⟨1, 7, false, by omega, by omega, ?_⟩
              rw [h1]
              simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1] using
                chu_drop_prefix specL [(.L1, 0)] (chu_prepend specL [(.L1, 0)] (hu_push011L 1 rest))
          | succ d' =>
              refine ⟨1, 7, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_⟩
              simpa [push101101L, push011L, push01L] using
                chu_B_eq specL [] [(.L1, 0), (.L011, 1)] rest .L1 (d' + 1) d' 1 7 _ (by decide)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specL]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1, recLenL_L011]; dsimp [specL]; omega) rfl

private lemma chu_L1_dec1_push0 (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr p, rd ≤ 3 ∧ wr ≤ 3 ∧ HalfUpdate specL ((.L1, d + 1) :: rest) (push0L ((.L1, d) :: rest)) rd wr p := by
  match d with
  | 0 =>
      obtain ⟨rd, wr, p, hchu, hrd, hwr⟩ := hu_push01L 0 rest
      exact ⟨2 + rd, wr, p, by omega, by omega,
        by simpa [push0L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1] using chu_drop_prefix specL [(.L1, 1)] hchu⟩
  | 1 =>
      exact ⟨3, 3, false, by omega, by omega,
        by simpa [push0L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1] using chu_drop_prefix specL [(.L1, 2)] (hu_push011L 0 rest)⟩
  | d' + 2 =>
      refine ⟨3, 3, true, by omega, by omega, ?_⟩
      simpa [push0L] using chu_B_eq specL [] [(.L011, 0)] rest .L1 (d' + 3) d' 3 3 true (by decide)
        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specL]; omega)
        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011]; dsimp [specL]; omega) (by simp)

private lemma chu_L1_dec2_push0 (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr p, rd ≤ 4 ∧ wr ≤ 3 ∧ HalfUpdate specL ((.L1, d + 2) :: rest) (push0L ((.L1, d) :: rest)) rd wr p := by
  match d with
  | 0 =>
      obtain ⟨rd, wr, p, hchu, hrd, hwr⟩ := hu_push01L 0 rest
      exact ⟨3 + rd, wr, p, by omega, by omega,
        by simpa [push0L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1] using chu_drop_prefix specL [(.L1, 2)] hchu⟩
  | 1 =>
      exact ⟨4, 3, false, by omega, by omega,
        by simpa [push0L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1] using chu_drop_prefix specL [(.L1, 3)] (hu_push011L 0 rest)⟩
  | d' + 2 =>
      refine ⟨4, 3, true, by omega, by omega, ?_⟩
      simpa [push0L] using chu_B_eq specL [] [(.L011, 0)] rest .L1 (d' + 4) d' 4 3 true (by decide)
        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specL]; omega)
        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011]; dsimp [specL]; omega) (by simp)

private lemma chu_L1_dec2_push10 (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr p, rd ≤ 4 ∧ wr ≤ 4 ∧ HalfUpdate specL ((.L1, d + 2) :: rest) (push10L ((.L1, d) :: rest)) rd wr p := by
  obtain ⟨rd, wr, p, hrd, hwr, hchu⟩ := chu_L1_dec2_push0 d rest
  exact ⟨rd, 1 + wr, p, hrd, by omega, by simpa [push10L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1] using chu_prepend specL [(.L1, 0)] hchu⟩

private lemma chu_push01_push1_1 (u rest2 : List (TokR × ℕ)) :
    HalfUpdate specL (u ++ rest2) (push01L 0 (push1L 1 rest2)) (guardedStackBitLen specL u) 4 false := by
  cases rest2 with
  | nil =>
      simpa [push1L, push01L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011, recLenL_L1] using
        chu_A specL u [(.L011, 0), (.L1, 0)] []
  | cons r3 rs3 =>
      rcases r3 with ⟨t3, d3⟩
      cases t3 with
      | L0 | L01 | L011 =>
          simpa [push1L, push01L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011, recLenL_L1] using
            chu_A specL u [(.L011, 0), (.L1, 0)] (_ :: rs3)
      | L1 =>
          simpa [push1L, push01L, show d3 + 1 + 1 = (d3 + 1) + 1 by omega] using
            chu_B_eq specL u [(.L011, 0)] rs3 .L1 d3 (d3 + 1) (guardedStackBitLen specL u) 4 false (by decide)
              (by dsimp [specL]; omega)
              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011]; dsimp [specL]; omega) (by simp)

private lemma chu_push01R (xs : List (TokL × ℕ)) :
    HalfUpdate specR xs (push01R xs) 0 2 false := by
  simpa [push01R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0] using chu_prepend specR [(.R0, 0)] (hu_push1R 0 xs)

private lemma chu_push1001R (xs : List (TokL × ℕ)) :
    HalfUpdate specR xs (push1001R xs) 0 4 false := by
  simpa [push1001R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R1] using chu_prepend specR [(.R1, 0)] (hu_push001R 0 xs)

private lemma chu_push10R (xs : List (TokL × ℕ)) :
    ∃ rd wr p, rd ≤ 2 ∧ wr ≤ 4 ∧
      (p = true → guardedStackBitLen specR xs < guardedStackBitLen specR (push10R xs)) ∧
      HalfUpdate specR xs (push10R xs) rd wr p := by
  obtain ⟨rd, wr, p, hchu, hrd, hwr⟩ := hu_push0R xs
  refine ⟨rd, 1 + wr, p, hrd, by omega, ?_,
    by simpa [push10R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R1] using chu_prepend specR [(.R1, 0)] hchu⟩
  intro hp; subst hp
  have hne := hu_peel_ne_nil hchu
  rw [sblR_push10R, if_neg hne]; omega

private lemma chu_push110R (xs : List (TokL × ℕ)) :
    ∃ rd wr p, rd ≤ 2 ∧ wr ≤ 5 ∧
      (p = true → guardedStackBitLen specR xs < guardedStackBitLen specR (push110R xs)) ∧
      HalfUpdate specR xs (push110R xs) rd wr p := by
  obtain ⟨rd, wr, p, hchu, hrd, hwr⟩ := hu_push0R xs
  refine ⟨rd, 2 + wr, p, hrd, by omega, ?_,
    by simpa [push110R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R1] using chu_prepend specR [(.R1, 1)] hchu⟩
  intro hp; subst hp
  have hne := hu_peel_ne_nil hchu
  rw [sblR_push110R, if_neg hne]; omega

private lemma hu_push0R_lt {xs : List (TokL × ℕ)} {rd wr : ℕ} {p : Bool}
    (hchu : HalfUpdate specR xs (push0R xs) rd wr p)
    (hp : p = true) : guardedStackBitLen specR xs < guardedStackBitLen specR (push0R xs) := by
  subst hp; rw [sblR_push0R, if_neg (hu_peel_ne_nil hchu)]; omega

/-- Packaged `UnifiedJBLU` + unconditional `GSFinalStepDir` progress obligation. -/
abbrev StepProgress (s s' : GuardedStackState StackMode TokR TokL) (n : ℕ) : Prop :=
  UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
    (gsEffCushionLen specL (modePfxL s.mode) s.L)
    (gsEffCushionLen specR (modePfxR s.mode) s.R)
    (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
    (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
    s.L s'.L s.R s'.R n ∧
  GSFinalStepDir tm735 (evalStackCfg735 s) n (if modeIsRight s'.mode then Dir.right else Dir.left)

/-- Strengthened simulation contract with unconditional `GSFinalStepDir`. -/
def StepSimContractDir (s s' : GuardedStackState StackMode TokR TokL) : Prop :=
  (validL s'.L = true ∧ validR s'.R = true) ∧
  ∃ n, StepProgress s s' n ∧ ((evalStackCfg735 s) [tm735]⊢^{n} evalStackCfg735 s')

private lemma ujblu_LL {m m' : StackMode} {L L' : List (TokR × ℕ)} {R R' : List (TokL × ℕ)}
    {k rdL wrL rdR wrR : ℕ} {pR : Bool}
    (hm : modeIsRight m = false) (hm' : modeIsRight m' = false) (hk : 1 ≤ k)
    (hL : HalfUpdate specL L L' rdL wrL false) (hR : HalfUpdate specR R R' rdR wrR pR)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hRgrow : R' = [] ∨ guardedStackBitLen specR R ≤ guardedStackBitLen specR R')
    (hpR : pR = true → guardedStackBitLen specR R < guardedStackBitLen specR R')
    (hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨m, L, R⟩) k Dir.left) :
    StepProgress ⟨m, L, R⟩ ⟨m', L', R'⟩ k := by
  dsimp only [StepProgress]
  rw [effCushionL_zero, effCushionR_zero, effCushionL_zero, effCushionR_zero, hm']
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, false, pR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩, hdir⟩
  · simp
  · intro _; rw [hm]; exact ⟨by simpa using hRgrow, rfl⟩
  · intro h; cases h
  · intro hp; exact Or.inl (by simpa using hpR hp)

private lemma ujblu_LR {m m' : StackMode} {L L' : List (TokR × ℕ)} {R R' : List (TokL × ℕ)}
    {k rdL wrL rdR wrR : ℕ} {pL pR : Bool}
    (hm : modeIsRight m = false) (hm' : modeIsRight m' = true) (hk : 1 ≤ k)
    (hL : HalfUpdate specL L L' rdL wrL pL) (hR : HalfUpdate specR R R' rdR wrR pR)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hpR : pR = true → guardedStackBitLen specR R < guardedStackBitLen specR R')
    (hpL : pL = true → guardedStackBitLen specL L + guardedStackBitLen specR R ≤
        guardedStackBitLen specL L' + guardedStackBitLen specR R')
    (hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨m, L, R⟩) k Dir.right) :
    StepProgress ⟨m, L, R⟩ ⟨m', L', R'⟩ k := by
  dsimp only [StepProgress]
  rw [effCushionL_zero, effCushionR_zero, effCushionL_zero, effCushionR_zero, hm']
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, pL, pR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩, hdir⟩
  · intro ⟨_, ⟨hpr, hng⟩⟩; exact hng (by simpa using hpR hpr)
  · intro h; rw [hm] at h; cases h
  · intro hpl; exact Or.inr ⟨hm, rfl, by simpa using hpL hpl⟩
  · intro hpr; exact Or.inl (by simpa using hpR hpr)

-- ============================================================================
-- Section 3: Left-Facing Multi-Step Traces & Mode Soundness (`mBL`, `mCL`, `mDL`)
-- ============================================================================

private lemma trace_B_00 (l r : zB) :
    multiStep tm735 (((0 : Fin 2) >> ((0 : Fin 2) >> l)) <{{2}} r) 3 =
      some (((0 : Fin 2) >> ((1 : Fin 2) >> l)) {{4}}> r) ∧
    GSFinalStepDir tm735 (((0 : Fin 2) >> ((0 : Fin 2) >> l)) <{{2}} r) 3 Dir.right := by
  have h1 := step_B0_L ((0 : Fin 2) >> l) r
  have h2 := step_A0_L l ((1 : Fin 2) >> r)
  have h3 := step_B1_R ((1 : Fin 2) >> l) r
  exact ⟨ms_succ h1 (ms_succ h2 (ms_succ h3 (ms_zero _))),
    ⟨((1 : Fin 2) >> l) {{2}}> ((1 : Fin 2) >> r), ms_succ h1 (ms_succ h2 (ms_zero _)), dir_B1_R _ _⟩⟩

private lemma trace_B_0101 (l r : zB) :
    multiStep tm735 (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))) <{{2}} r) 4 =
      some (l <{{0}} ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r))))) ∧
    GSFinalStepDir tm735 (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))) <{{2}} r) 4 Dir.left := by
  have s1 := step_B0_L ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) r
  have s2 := step_A1_L ((0 : Fin 2) >> ((1 : Fin 2) >> l)) ((1 : Fin 2) >> r)
  have s3 := step_C0_L ((1 : Fin 2) >> l) ((0 : Fin 2) >> ((1 : Fin 2) >> r))
  have s4 := step_D1_L l ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))
  exact ⟨ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_succ s4 (ms_zero _)))),
    ⟨((1 : Fin 2) >> l) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r))),
      ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_zero _))), dir_D1_L _ _⟩⟩

private lemma trace_B_010101 (l r : zB) :
    multiStep tm735 (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))))) <{{2}} r) 5 =
      some (((1 : Fin 2) >> ((1 : Fin 2) >> l)) {{1}}> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r))))) ∧
    GSFinalStepDir tm735 (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))))) <{{2}} r) 5 Dir.right := by
  have ⟨h4, _⟩ := trace_B_0101 ((0 : Fin 2) >> ((1 : Fin 2) >> l)) r
  have s5 := step_D0_L ((1 : Fin 2) >> l) ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r))))
  exact ⟨ms_trans h4 (ms_succ s5 (ms_zero _)),
    ⟨((0 : Fin 2) >> ((1 : Fin 2) >> l)) <{{0}} ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))),
      h4, dir_D0_L _ _⟩⟩

private lemma trace_C_010101_nil (l : zB) :
    multiStep tm735 (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))))) <{{3}} (default : zB)) 16 =
      some (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))) {{4}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB))))) ∧
    GSFinalStepDir tm735 (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))))) <{{3}} (default : zB)) 16 Dir.right := by
  have s1 : step tm735 (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))))) <{{3}} default) =
      some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))))) <{{0}} default) := by
    have h := step_C0_L ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))))) default; rwa [zero_cons_default_lb] at h
  have s2 := step_D1_L ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))) (default : zB)
  have s3 := step_D0_L ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) ((1 : Fin 2) >> (default : zB))
  have s4 : step tm735 (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))) {{1}}> ((1 : Fin 2) >> (default : zB))) =
      some (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))) <{{3}} default) := by
    have h := step_A1_R ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))) default; rwa [zero_cons_default_lb] at h
  have s5 : step tm735 (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))) <{{3}} default) =
      some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) <{{2}} default) := by
    have h := step_C1_L ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) default; rwa [zero_cons_default_lb] at h
  have s6 := step_B1_L ((0 : Fin 2) >> ((1 : Fin 2) >> l)) (default : zB)
  have s7 : step tm735 (((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) {{4}}> default) =
      some (((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))) {{3}}> default) := by
    have h := step_E0_R ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) default; rwa [zero_cons_default_lb] at h
  have s8 : step tm735 (((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))) {{3}}> default) =
      some (((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))) <{{0}} default) := by
    have h := step_C0_R ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))) default; rwa [zero_cons_default_lb] at h
  have s9 := step_D0_L ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) (default : zB)
  have s10 : step tm735 (((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))) {{1}}> default) =
      some (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))))) {{2}}> default) := by
    have h := step_A0_R ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))) default; rwa [zero_cons_default_lb] at h
  have s11 : step tm735 (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))))) {{2}}> default) =
      some (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))))) <{{1}} ((1 : Fin 2) >> (default : zB))) := by
    have h := step_B0_R ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))))) default; rwa [zero_cons_default_lb] at h
  have s12 := step_A1_L ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))) ((1 : Fin 2) >> (default : zB))
  have s13 := step_C1_L ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB)))
  have s14 := step_B0_L ((0 : Fin 2) >> ((1 : Fin 2) >> l)) ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB))))
  have s15 := step_A0_L ((1 : Fin 2) >> l) ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB)))))
  have s16 := step_B1_R ((1 : Fin 2) >> ((1 : Fin 2) >> l)) ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB))))
  have h15 := ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_succ s4 (ms_succ s5 (ms_succ s6 (ms_succ s7 (ms_succ s8
    (ms_succ s9 (ms_succ s10 (ms_succ s11 (ms_succ s12 (ms_succ s13 (ms_succ s14 (ms_succ s15 (ms_zero _)))))))))))))))
  exact ⟨ms_trans h15 (ms_succ s16 (ms_zero _)),
    ⟨((1 : Fin 2) >> ((1 : Fin 2) >> l)) {{2}}> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB))))),
      h15, dir_B1_R _ _⟩⟩

private lemma trace_C_0000_nil (l : zB) :
    multiStep tm735 (((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> l)))) <{{3}} (default : zB)) 9 =
      some (((0 : Fin 2) >> ((1 : Fin 2) >> l)) {{4}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB))))) ∧
    GSFinalStepDir tm735 (((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> l)))) <{{3}} (default : zB)) 9 Dir.right := by
  have s1 : step tm735 (((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> l)))) <{{3}} default) =
      some (((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> l))) <{{0}} default) := by
    have h := step_C0_L ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> l))) default; rwa [zero_cons_default_lb] at h
  have s2 := step_D0_L ((0 : Fin 2) >> ((0 : Fin 2) >> l)) (default : zB)
  have s3 : step tm735 (((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> l))) {{1}}> default) =
      some (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> l)))) {{2}}> default) := by
    have h := step_A0_R ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> l))) default; rwa [zero_cons_default_lb] at h
  have s4 : step tm735 (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> l)))) {{2}}> default) =
      some (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> l)))) <{{1}} ((1 : Fin 2) >> (default : zB))) := by
    have h := step_B0_R ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> l)))) default; rwa [zero_cons_default_lb] at h
  have s5 := step_A1_L ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> l))) ((1 : Fin 2) >> (default : zB))
  have s6 := step_C1_L ((0 : Fin 2) >> ((0 : Fin 2) >> l)) ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB)))
  have s7 := step_B0_L ((0 : Fin 2) >> l) ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB))))
  have s8 := step_A0_L l ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB)))))
  have s9 := step_B1_R ((1 : Fin 2) >> l) ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB))))
  have h8 := ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_succ s4 (ms_succ s5 (ms_succ s6 (ms_succ s7 (ms_succ s8 (ms_zero _))))))))
  exact ⟨ms_trans h8 (ms_succ s9 (ms_zero _)),
    ⟨((1 : Fin 2) >> l) {{2}}> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB))))), h8, dir_B1_R _ _⟩⟩

private lemma trace_C_11_nil (l : zB) :
    multiStep tm735 (((1 : Fin 2) >> ((1 : Fin 2) >> l)) <{{3}} (default : zB)) 5 =
      some (((1 : Fin 2) >> ((0 : Fin 2) >> l)) {{1}}> (default : zB)) ∧
    GSFinalStepDir tm735 (((1 : Fin 2) >> ((1 : Fin 2) >> l)) <{{3}} (default : zB)) 5 Dir.right := by
  have s1 : step tm735 (((1 : Fin 2) >> ((1 : Fin 2) >> l)) <{{3}} default) = some (((1 : Fin 2) >> l) <{{2}} default) := by
    have h := step_C1_L ((1 : Fin 2) >> l) default; rwa [zero_cons_default_lb] at h
  have s2 := step_B1_L l (default : zB)
  have s3 : step tm735 (((0 : Fin 2) >> l) {{4}}> default) = some (((0 : Fin 2) >> ((0 : Fin 2) >> l)) {{3}}> default) := by
    have h := step_E0_R ((0 : Fin 2) >> l) default; rwa [zero_cons_default_lb] at h
  have s4 : step tm735 (((0 : Fin 2) >> ((0 : Fin 2) >> l)) {{3}}> default) = some (((0 : Fin 2) >> ((0 : Fin 2) >> l)) <{{0}} default) := by
    have h := step_C0_R ((0 : Fin 2) >> ((0 : Fin 2) >> l)) default; rwa [zero_cons_default_lb] at h
  have s5 := step_D0_L ((0 : Fin 2) >> l) (default : zB)
  have h4 := ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_succ s4 (ms_zero _))))
  exact ⟨ms_trans h4 (ms_succ s5 (ms_zero _)), ⟨((0 : Fin 2) >> ((0 : Fin 2) >> l)) <{{0}} default, h4, dir_D0_L _ _⟩⟩

private lemma trace_C_011011_nil (l : zB) :
    multiStep tm735 (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l)))))) <{{3}} (default : zB)) 15 =
      some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))))) {{1}}> (default : zB)) ∧
    GSFinalStepDir tm735 (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l)))))) <{{3}} (default : zB)) 15 Dir.right := by
  have s1 : step tm735 (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l)))))) <{{3}} default) =
      some (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))))) <{{0}} default) := by
    have h := step_C0_L ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))))) default; rwa [zero_cons_default_lb] at h
  have s2 := step_D1_L ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l)))) (default : zB)
  have s3 := step_D1_L ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))) ((1 : Fin 2) >> (default : zB))
  have s4 := step_D0_L ((1 : Fin 2) >> ((1 : Fin 2) >> l)) ((1 : Fin 2) >> ((1 : Fin 2) >> (default : zB)))
  have s5 := step_A1_R ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))) ((1 : Fin 2) >> (default : zB))
  have s6 := step_C1_L ((1 : Fin 2) >> ((1 : Fin 2) >> l)) ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB)))
  have s7 := step_B1_L ((1 : Fin 2) >> l) ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB))))
  have s8 := step_E0_R ((0 : Fin 2) >> ((1 : Fin 2) >> l)) ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB)))
  have s9 := step_C0_R ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) ((1 : Fin 2) >> (default : zB))
  have s10 := step_D0_L ((0 : Fin 2) >> ((1 : Fin 2) >> l)) ((0 : Fin 2) >> ((1 : Fin 2) >> (default : zB)))
  have s11 := step_A0_R ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) ((1 : Fin 2) >> (default : zB))
  have s12 := step_B1_R ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))) (default : zB)
  have s13 : step tm735 (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))))) {{4}}> default) =
      some (((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))))) {{3}}> default) := by
    have h := step_E0_R ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))))) default; rwa [zero_cons_default_lb] at h
  have s14 : step tm735 (((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))))) {{3}}> default) =
      some (((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))))) <{{0}} default) := by
    have h := step_C0_R ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))))) default; rwa [zero_cons_default_lb] at h
  have s15 := step_D0_L ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))))) (default : zB)
  have h14 := ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_succ s4 (ms_succ s5 (ms_succ s6 (ms_succ s7 (ms_succ s8
    (ms_succ s9 (ms_succ s10 (ms_succ s11 (ms_succ s12 (ms_succ s13 (ms_succ s14 (ms_zero _))))))))))))))
  exact ⟨ms_trans h14 (ms_succ s15 (ms_zero _)),
    ⟨((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))))) <{{0}} default,
      h14, dir_D0_L _ _⟩⟩

theorem step_sim_left_modes_dir
    (m : StackMode) (hm : modeIsRight m = false)
    (L : List (TokR × ℕ)) (R : List (TokL × ℕ))
    (s' : GuardedStackState StackMode TokR TokL)
    (hvL : validL L = true) (hvR : validR R = true)
    (hs : stepStack735 ⟨m, L, R⟩ = some s') :
    StepSimContractDir ⟨m, L, R⟩ s' := by
  cases m with
  | mAR => simp [modeIsRight] at hm
  | mER => simp [modeIsRight] at hm
  | mBL =>
      match L with
      | [] =>
          simp [stepStack735] at hs; subst hs
          have ⟨hms, hdir⟩ := trace_B_00 default (encGuardedHalf specR R)
          have hms' : multiStep tm735 (evalStackCfg735 ⟨.mBL, [], R⟩) 3 = some (evalStackCfg735 ⟨.mER, [(.L01, 0)], R⟩) := by
            simpa [evalStackCfg735, encL_L01, zero_cons_default_lb, list_pow_one_lb, encL_nil] using hms
          have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mBL, [], R⟩) 3 Dir.right := by
            simpa [evalStackCfg735, zero_cons_default_lb, encL_nil] using hdir
          exact ⟨⟨rfl, hvR⟩, 3,
            ujblu_LR rfl rfl (by decide)
              (by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L01] using chu_A specL [] [(.L01, 0)] [])
              (chu_refl specR R) (by omega) (by omega) (by simp) (by simp) hdir', hms'⟩
      | (.L011, d) :: rest =>
          simp [stepStack735] at hs; subst hs
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mBL, (.L011, d) :: rest, R⟩) (3 * (d + 1)) =
              some (evalStackCfg735 ⟨.mBL, rest, push001R d R⟩) := by
            simpa [evalStackCfg735, encL_L011, encR_push001R] using sweep_B_011 (d + 1) (encGuardedHalf specL rest) (encGuardedHalf specR R)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mBL, (.L011, d) :: rest, R⟩) (3 * (d + 1)) Dir.left := by
            simpa [evalStackCfg735, encL_L011] using sweep_B_011_dir d (encGuardedHalf specL rest) (encGuardedHalf specR R)
          exact ⟨⟨validL_tail hvL, validR_push001R d R hvR⟩, 3 * (d + 1),
            ujblu_LL rfl rfl (by omega)
              (by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011] using chu_A specL [(.L011, d)] [] rest)
              (hu_push001R d R) (by omega) (by omega)
              (Or.inr (by rw [sblR_push001R]; omega)) (by simp) hdir, hms⟩
      | (.L1, 0) :: rest =>
          simp [stepStack735] at hs; subst hs
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mBL, (.L1, 0) :: rest, R⟩) 1 =
              some (evalStackCfg735 ⟨.mER, push0L rest, R⟩) := by
            simpa [evalStackCfg735, encL_L1, encL_push0L, list_pow_one_lb] using
              ms_succ (step_B1_L (encGuardedHalf specL rest) (encGuardedHalf specR R)) (ms_zero _)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mBL, (.L1, 0) :: rest, R⟩) 1 Dir.right := by
            simpa [evalStackCfg735, encL_L1, list_pow_one_lb] using final_dir_single (dir_B1_L (encGuardedHalf specL rest) (encGuardedHalf specR R))
          obtain ⟨rdL, wrL, pL, hchuL, hrdL, hwrL⟩ := hu_push0L rest
          have hchu' := chu_drop_prefix specL [(.L1, 0)] hchuL
          rw [show guardedStackBitLen specL [(.L1, 0)] = 1 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]] at hchu'
          exact ⟨⟨validL_push0L rest (validL_tail hvL), hvR⟩, 1,
            ujblu_LR rfl rfl (by decide) hchu' (chu_refl specR R) (by omega) (by omega) (by simp)
              (by intro hp; subst hp; rw [sblL_push0L, if_neg (hu_peel_ne_nil hchuL)]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]) hdir, hms⟩
      | (.L1, d + 1) :: rest =>
          simp [stepStack735] at hs; subst hs
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mBL, (.L1, d + 1) :: rest, R⟩) 1 =
              some (evalStackCfg735 ⟨.mER, push0L ((.L1, d) :: rest), R⟩) := by
            rw [evalStackCfg735, encL_L1, list_pow_succ_left, append_assoc_lb]
            simpa [evalStackCfg735, encL_push0L, encL_L1] using
              ms_succ (step_B1_L (([(1 : Fin 2)] ^ (d + 1)) +> encGuardedHalf specL rest) (encGuardedHalf specR R)) (ms_zero _)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mBL, (.L1, d + 1) :: rest, R⟩) 1 Dir.right := by
            rw [evalStackCfg735, encL_L1, list_pow_succ_left, append_assoc_lb]; exact final_dir_single (dir_B1_L _ _)
          obtain ⟨rdL, wrL, pL, hrdL, hwrL, hchuL⟩ := chu_L1_dec1_push0 d rest
          exact ⟨⟨validL_push0L _ (validL_dec hvL), hvR⟩, 1,
            ujblu_LR rfl rfl (by decide) hchuL (chu_refl specR R) (by omega) (by omega) (by simp)
              (by intro _; simp [sblL_push0L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]; omega) hdir, hms⟩
      | (.L01, 0) :: rest =>
          simp [stepStack735] at hs; subst hs
          have s1 := step_B0_L ((1 : Fin 2) >> encGuardedHalf specL rest) (encGuardedHalf specR R)
          have s2 := step_A1_L (encGuardedHalf specL rest) ((1 : Fin 2) >> encGuardedHalf specR R)
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mBL, (.L01, 0) :: rest, R⟩) 2 = some (evalStackCfg735 ⟨.mCL, rest, push01R R⟩) := by
            simpa [evalStackCfg735, encL_L01, encR_push01R, list_pow_one_lb] using ms_succ s1 (ms_succ s2 (ms_zero _))
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mBL, (.L01, 0) :: rest, R⟩) 2 Dir.left := by
            rw [evalStackCfg735, encL_L01, list_pow_one_lb]; exact ⟨_, ms_succ s1 (ms_zero _), dir_A1_L _ _⟩
          exact ⟨⟨validL_tail hvL, validR_push01R hvR⟩, 2,
            ujblu_LL rfl rfl (by decide)
              (by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L01] using chu_A specL [(.L01, 0)] [] rest)
              (chu_push01R R) (by omega) (by omega) (Or.inr (by rw [sblR_push01R]; omega)) (by simp) hdir, hms⟩
      | (.L01, 1) :: rest =>
          simp [stepStack735] at hs; subst hs
          have ⟨hms, hdir⟩ := trace_B_0101 (encGuardedHalf specL rest) (encGuardedHalf specR R)
          have hms' : multiStep tm735 (evalStackCfg735 ⟨.mBL, (.L01, 1) :: rest, R⟩) 4 = some (evalStackCfg735 ⟨.mDL, rest, push1001R R⟩) := by
            simpa [evalStackCfg735, encL_L01, encR_push1001R, list_pow_two_lb] using hms
          have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mBL, (.L01, 1) :: rest, R⟩) 4 Dir.left := by
            simpa [evalStackCfg735, encL_L01, list_pow_two_lb] using hdir
          exact ⟨⟨validL_tail hvL, validR_push1001R R hvR⟩, 4,
            ujblu_LL rfl rfl (by decide)
              (by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L01] using chu_A specL [(.L01, 1)] [] rest)
              (chu_push1001R R) (by omega) (by omega) (Or.inr (by rw [sblR_push1001R]; omega)) (by simp) hdir', hms'⟩
      | (.L01, 2) :: rest =>
          simp [stepStack735] at hs; subst hs
          have ⟨hms, hdir⟩ := trace_B_010101 (encGuardedHalf specL rest) (encGuardedHalf specR R)
          have hms' : multiStep tm735 (evalStackCfg735 ⟨.mBL, (.L01, 2) :: rest, R⟩) 5 = some (evalStackCfg735 ⟨.mAR, push1L 1 rest, push1001R R⟩) := by
            simpa [evalStackCfg735, encL_L01, encL_push1L, encR_push1001R, list_pow_three_lb, list_pow_two_lb] using hms
          have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mBL, (.L01, 2) :: rest, R⟩) 5 Dir.right := by
            simpa [evalStackCfg735, encL_L01, list_pow_three_lb] using hdir
          have hchuL := chu_drop_prefix specL [(.L01, 2)] (hu_push1L 1 rest)
          rw [show guardedStackBitLen specL [(.L01, 2)] = 6 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L01]] at hchuL
          exact ⟨⟨validL_push1L 1 rest (validL_tail hvL), validR_push1001R R hvR⟩, 5,
            ujblu_LR rfl rfl (by decide) hchuL (chu_push1001R R) (by omega) (by omega) (by simp) (by simp) hdir', hms'⟩
      | (.L01, d + 3) :: rest =>
          simp [stepStack735] at hs; subst hs
          have ⟨hms, hdir⟩ := trace_B_010101 (([(0 : Fin 2), 1] ^ (d + 1)) +> encGuardedHalf specL rest) (encGuardedHalf specR R)
          have hms' : multiStep tm735 (evalStackCfg735 ⟨.mBL, (.L01, d + 3) :: rest, R⟩) 5 =
              some (evalStackCfg735 ⟨.mAR, (.L1, 1) :: (.L01, d) :: rest, push1001R R⟩) := by
            rw [evalStackCfg735, encL_L01, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
            simpa [evalStackCfg735, encL_L1, encL_L01, encR_push1001R, list_pow_two_lb] using hms
          have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mBL, (.L01, d + 3) :: rest, R⟩) 5 Dir.right := by
            rw [evalStackCfg735, encL_L01, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]; exact hdir
          have hvL' : validL ((.L1, 1) :: (.L01, d) :: rest) = true := by simp only [validL]; exact validL_dec (validL_dec (validL_dec hvL))
          have hchuL := chu_B_eq specL [] [(.L1, 1)] rest .L01 (d + 3) d 6 2 true (by decide)
            (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specL]; omega)
            (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]; dsimp [specL]; omega) (by simp)
          exact ⟨⟨hvL', validR_push1001R R hvR⟩, 5,
            ujblu_LR rfl rfl (by decide) hchuL (chu_push1001R R) (by omega) (by omega) (by simp)
              (by intro _; simp [sblR_push1001R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1, recLenL_L01]; omega) hdir', hms'⟩
      | (.L0, 0) :: (.L011, 0) :: rest2 =>
          simp [stepStack735] at hs; subst hs
          have ⟨hms, hdir⟩ := trace_B_00 ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL rest2)) (encGuardedHalf specR R)
          have hms' : multiStep tm735 (evalStackCfg735 ⟨.mBL, (.L0, 0) :: (.L011, 0) :: rest2, R⟩) 3 =
              some (evalStackCfg735 ⟨.mER, push01L 0 (push1L 1 rest2), R⟩) := by
            simpa [evalStackCfg735, encL_L0, encL_L011, encL_push01L, encL_push1L, list_pow_one_lb, list_pow_two_lb] using hms
          have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mBL, (.L0, 0) :: (.L011, 0) :: rest2, R⟩) 3 Dir.right := by
            simpa [evalStackCfg735, encL_L0, encL_L011, list_pow_one_lb] using hdir
          have hchu := chu_push01_push1_1 [(.L0, 0), (.L011, 0)] rest2
          rw [show guardedStackBitLen specL [(.L0, 0), (.L011, 0)] = 4 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0, recLenL_L011]] at hchu
          exact ⟨⟨validL_push01L 0 _ (validL_push1L 1 rest2 (validL_tail (validL_tail hvL))), hvR⟩, 3,
            ujblu_LR rfl rfl (by decide) hchu (chu_refl specR R) (by omega) (by omega) (by simp) (by simp) hdir', hms'⟩
      | (.L0, 0) :: (.L011, d2 + 1) :: rest2 =>
          simp [stepStack735] at hs; subst hs
          have ⟨hms, hdir⟩ := trace_B_00 ((1 : Fin 2) >> ((1 : Fin 2) >> (([(0 : Fin 2), 1, 1] ^ (d2 + 1)) +> encGuardedHalf specL rest2))) (encGuardedHalf specR R)
          have hms' : multiStep tm735 (evalStackCfg735 ⟨.mBL, (.L0, 0) :: (.L011, d2 + 1) :: rest2, R⟩) 3 =
              some (evalStackCfg735 ⟨.mER, (.L011, 0) :: (.L1, 0) :: (.L011, d2) :: rest2, R⟩) := by
            rw [evalStackCfg735, encL_L0, encL_L011_unfold]
            simpa [evalStackCfg735, encL_L011, encL_L1, list_pow_one_lb] using hms
          have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mBL, (.L0, 0) :: (.L011, d2 + 1) :: rest2, R⟩) 3 Dir.right := by
            rw [evalStackCfg735, encL_L0, encL_L011_unfold]; simpa [encL_L011, list_pow_one_lb] using hdir
          have hv' : validL ((.L011, 0) :: (.L1, 0) :: (.L011, d2) :: rest2) = true := by simp only [validL]; exact validL_dec (validL_tail hvL)
          have hchu := chu_B_eq specL [(.L0, 0)] [(.L011, 0), (.L1, 0)] rest2 .L011 (d2 + 1) d2 4 4 _ (by decide)
            (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0]; dsimp [specL]; omega)
            (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011, recLenL_L1]; dsimp [specL]; omega) rfl
          exact ⟨⟨hv', hvR⟩, 3,
            ujblu_LR rfl rfl (by decide) hchu (chu_refl specR R) (by omega) (by omega) (by simp)
              (by intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0, recLenL_L011, recLenL_L1]; omega) hdir', hms'⟩
      | (.L0, 0) :: (.L01, 0) :: rest2 =>
          simp [stepStack735] at hs; subst hs
          have ⟨hms, hdir⟩ := trace_B_00 ((1 : Fin 2) >> encGuardedHalf specL rest2) (encGuardedHalf specR R)
          have hms' : multiStep tm735 (evalStackCfg735 ⟨.mBL, (.L0, 0) :: (.L01, 0) :: rest2, R⟩) 3 =
              some (evalStackCfg735 ⟨.mER, push011L 0 rest2, R⟩) := by
            simpa [evalStackCfg735, encL_L0, encL_L01, encL_push011L, list_pow_one_lb] using hms
          have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mBL, (.L0, 0) :: (.L01, 0) :: rest2, R⟩) 3 Dir.right := by
            simpa [evalStackCfg735, encL_L0, encL_L01, list_pow_one_lb] using hdir
          have hchu := chu_drop_prefix specL [(.L0, 0), (.L01, 0)] (hu_push011L 0 rest2)
          rw [show guardedStackBitLen specL [(.L0, 0), (.L01, 0)] = 3 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0, recLenL_L01]] at hchu
          exact ⟨⟨validL_push011L 0 rest2 (validL_tail (validL_tail hvL)), hvR⟩, 3,
            ujblu_LR rfl rfl (by decide) hchu (chu_refl specR R) (by omega) (by omega) (by simp) (by simp) hdir', hms'⟩
      | (.L0, 0) :: (.L01, d2 + 1) :: rest2 =>
          simp [stepStack735] at hs; subst hs
          have ⟨hms, hdir⟩ := trace_B_00 ((1 : Fin 2) >> (([(0 : Fin 2), 1] ^ (d2 + 1)) +> encGuardedHalf specL rest2)) (encGuardedHalf specR R)
          have hms' : multiStep tm735 (evalStackCfg735 ⟨.mBL, (.L0, 0) :: (.L01, d2 + 1) :: rest2, R⟩) 3 =
              some (evalStackCfg735 ⟨.mER, (.L011, 0) :: (.L01, d2) :: rest2, R⟩) := by
            rw [evalStackCfg735, encL_L0, encL_L01_unfold]
            simpa [evalStackCfg735, encL_L011, encL_L01, list_pow_one_lb] using hms
          have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mBL, (.L0, 0) :: (.L01, d2 + 1) :: rest2, R⟩) 3 Dir.right := by
            rw [evalStackCfg735, encL_L0, encL_L01_unfold]; simpa [encL_L01, list_pow_one_lb] using hdir
          have hv' : validL ((.L011, 0) :: (.L01, d2) :: rest2) = true := by simp only [validL]; exact validL_dec (validL_tail hvL)
          have hchu := chu_B_eq specL [(.L0, 0)] [(.L011, 0)] rest2 .L01 (d2 + 1) d2 3 3 _ (by decide)
            (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0]; dsimp [specL]; omega)
            (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011]; dsimp [specL]; omega) rfl
          exact ⟨⟨hv', hvR⟩, 3,
            ujblu_LR rfl rfl (by decide) hchu (chu_refl specR R) (by omega) (by omega) (by simp)
              (by intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0, recLenL_L011, recLenL_L01]; omega) hdir', hms'⟩
      | (.L0, 1) :: rest =>
          simp [stepStack735] at hs; subst hs
          have ⟨hms, hdir⟩ := trace_B_00 (encGuardedHalf specL rest) (encGuardedHalf specR R)
          have hms' : multiStep tm735 (evalStackCfg735 ⟨.mBL, (.L0, 1) :: rest, R⟩) 3 = some (evalStackCfg735 ⟨.mER, push01L 0 rest, R⟩) := by
            simpa [evalStackCfg735, encL_L0, encL_push01L, list_pow_two_lb, list_pow_one_lb] using hms
          have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mBL, (.L0, 1) :: rest, R⟩) 3 Dir.right := by
            simpa [evalStackCfg735, encL_L0, list_pow_two_lb] using hdir
          obtain ⟨rdL, wrL, pL, hchuL, hrdL, hwrL⟩ := hu_push01L 0 rest
          have hchu' := chu_drop_prefix specL [(.L0, 1)] hchuL
          rw [show guardedStackBitLen specL [(.L0, 1)] = 2 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0]] at hchu'
          exact ⟨⟨validL_push01L 0 rest (validL_tail hvL), hvR⟩, 3,
            ujblu_LR rfl rfl (by decide) hchu' (chu_refl specR R) (by omega) (by omega) (by simp)
              (by intro _; simp [sblL_push01L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0]) hdir', hms'⟩
      | (.L0, d + 2) :: rest =>
          simp [stepStack735] at hs; subst hs
          have ⟨hms, hdir⟩ := trace_B_00 (([(0 : Fin 2)] ^ (d + 1)) +> encGuardedHalf specL rest) (encGuardedHalf specR R)
          have hms' : multiStep tm735 (evalStackCfg735 ⟨.mBL, (.L0, d + 2) :: rest, R⟩) 3 =
              some (evalStackCfg735 ⟨.mER, (.L01, 0) :: (.L0, d) :: rest, R⟩) := by
            rw [evalStackCfg735, encL_L0, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
            simpa [evalStackCfg735, encL_L0, encL_L01, list_pow_one_lb] using hms
          have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mBL, (.L0, d + 2) :: rest, R⟩) 3 Dir.right := by
            rw [evalStackCfg735, encL_L0, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]; exact hdir
          have hv' : validL ((.L01, 0) :: (.L0, d) :: rest) = true := by simp only [validL]; exact validL_dec (validL_dec hvL)
          have hchu := chu_B_eq specL [] [(.L01, 0)] rest .L0 (d + 2) d 2 2 true (by decide)
            (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specL]; omega)
            (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L01]; dsimp [specL]; omega) (by simp)
          exact ⟨⟨hv', hvR⟩, 3,
            ujblu_LR rfl rfl (by decide) hchu (chu_refl specR R) (by omega) (by omega) (by simp)
              (by intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0, recLenL_L01]; omega) hdir', hms'⟩
      | (.L0, 0) :: [] => simp [validL] at hvL
      | (.L0, 0) :: (.L0, _) :: _ => simp [validL] at hvL
      | (.L0, 0) :: (.L1, _) :: _ => simp [validL] at hvL

  | mCL =>
      match L with
      | [] =>
          simp [stepStack735] at hs; subst hs
          have hstep := step_C0_L default (encGuardedHalf specR R); rw [zero_cons_default_lb] at hstep
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mCL, [], R⟩) 1 = some (evalStackCfg735 ⟨.mDL, [], push0R R⟩) := by
            simpa [evalStackCfg735, encL_nil, encR_push0R] using ms_succ hstep (ms_zero _)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, [], R⟩) 1 Dir.left := by
            have h := dir_C0_L default (encGuardedHalf specR R); rw [zero_cons_default_lb] at h
            simpa [evalStackCfg735, encL_nil] using final_dir_single h
          obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR⟩ := hu_push0R R
          exact ⟨⟨rfl, validR_push0R R hvR⟩, 1,
            ujblu_LL rfl rfl (by decide) (chu_refl specL []) hchuR (by omega) (by omega)
              (by cases R with | nil => exact Or.inl rfl | cons _ _ => exact Or.inr (by rw [sblR_push0R]; simp))
              (hu_push0R_lt hchuR) hdir, hms⟩
      | (.L0, 0) :: rest =>
          simp [stepStack735] at hs; subst hs
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L0, 0) :: rest, R⟩) 1 = some (evalStackCfg735 ⟨.mDL, rest, push0R R⟩) := by
            simpa [evalStackCfg735, encL_L0, encR_push0R, list_pow_one_lb] using
              ms_succ (step_C0_L (encGuardedHalf specL rest) (encGuardedHalf specR R)) (ms_zero _)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L0, 0) :: rest, R⟩) 1 Dir.left := by
            simpa [evalStackCfg735, encL_L0, list_pow_one_lb] using final_dir_single (dir_C0_L (encGuardedHalf specL rest) (encGuardedHalf specR R))
          obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR⟩ := hu_push0R R
          exact ⟨⟨validL_tail hvL, validR_push0R R hvR⟩, 1,
            ujblu_LL rfl rfl (by decide)
              (by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0] using chu_A specL [(.L0, 0)] [] rest)
              hchuR (by omega) (by omega)
              (by cases R with | nil => exact Or.inl rfl | cons _ _ => exact Or.inr (by rw [sblR_push0R]; simp))
              (hu_push0R_lt hchuR) hdir, hms⟩
      | (.L0, 1) :: rest =>
          simp [stepStack735] at hs; subst hs
          have s1 := step_C0_L ((0 : Fin 2) >> encGuardedHalf specL rest) (encGuardedHalf specR R)
          have s2 := step_D0_L (encGuardedHalf specL rest) ((0 : Fin 2) >> encGuardedHalf specR R)
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L0, 1) :: rest, R⟩) 2 = some (evalStackCfg735 ⟨.mAR, push1L 0 rest, push0R R⟩) := by
            simpa [evalStackCfg735, encL_L0, encL_push1L, encR_push0R, list_pow_two_lb, list_pow_one_lb] using ms_succ s1 (ms_succ s2 (ms_zero _))
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L0, 1) :: rest, R⟩) 2 Dir.right := by
            rw [evalStackCfg735, encL_L0, list_pow_two_lb]; exact ⟨_, ms_succ s1 (ms_zero _), dir_D0_L _ _⟩
          have hchuL := chu_drop_prefix specL [(.L0, 1)] (hu_push1L 0 rest)
          rw [show guardedStackBitLen specL [(.L0, 1)] = 2 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0]] at hchuL
          obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR⟩ := hu_push0R R
          exact ⟨⟨validL_push1L 0 rest (validL_tail hvL), validR_push0R R hvR⟩, 2,
            ujblu_LR rfl rfl (by decide) hchuL hchuR (by omega) (by omega) (hu_push0R_lt hchuR) (by simp) hdir, hms⟩
      | (.L0, d + 2) :: rest =>
          cases R with
          | cons r0 rs =>
              simp [stepStack735] at hs; subst hs
              let tl := ([(0 : Fin 2)] ^ (d + 1)) +> encGuardedHalf specL rest
              have s1 := step_C0_L ((0 : Fin 2) >> tl) (encGuardedHalf specR (r0 :: rs))
              have s2 := step_D0_L tl ((0 : Fin 2) >> encGuardedHalf specR (r0 :: rs))
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L0, d + 2) :: rest, r0 :: rs⟩) 2 =
                  some (evalStackCfg735 ⟨.mAR, (.L1, 0) :: (.L0, d) :: rest, push0R (r0 :: rs)⟩) := by
                rw [evalStackCfg735, encL_L0, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                simpa [tl, evalStackCfg735, encL_L1, encL_L0, encR_push0R, list_pow_one_lb] using ms_succ s1 (ms_succ s2 (ms_zero _))
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L0, d + 2) :: rest, r0 :: rs⟩) 2 Dir.right := by
                rw [evalStackCfg735, encL_L0, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                exact ⟨_, ms_succ s1 (ms_zero _), dir_D0_L _ _⟩
              have hvL' : validL ((.L1, 0) :: (.L0, d) :: rest) = true := by simp only [validL]; exact validL_dec (validL_dec hvL)
              have hchuL := chu_B_eq specL [] [(.L1, 0)] rest .L0 (d + 2) d 2 1 true (by decide)
                (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specL]; omega)
                (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]; dsimp [specL]; omega) (by simp)
              obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR⟩ := hu_push0R (r0 :: rs)
              exact ⟨⟨hvL', validR_push0R _ hvR⟩, 2,
                ujblu_LR rfl rfl (by decide) hchuL hchuR (by omega) (by omega) (hu_push0R_lt hchuR)
                  (by intro _; simp [sblR_push0R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0, recLenL_L1]; omega) hdir, hms⟩
          | nil =>
              match d with
              | 0 =>
                  match rest with
                  | (.L01, 0) :: rest2 =>
                      simp [stepStack735] at hs; subst hs
                      have ⟨hms, hdir⟩ := trace_C_0000_nil ((1 : Fin 2) >> encGuardedHalf specL rest2)
                      have hms' : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L0, 2) :: (.L01, 0) :: rest2, []⟩) 9 =
                          some (evalStackCfg735 ⟨.mER, push011L 0 rest2, [(.R001, 0)]⟩) := by
                        simpa [evalStackCfg735, encL_L0, encL_L01, encL_push011L, encR_R001, encR_nil, list_pow_three_lb, list_pow_one_lb] using hms
                      have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L0, 2) :: (.L01, 0) :: rest2, []⟩) 9 Dir.right := by
                        simpa [evalStackCfg735, encL_L0, encL_L01, encR_nil, list_pow_three_lb, list_pow_one_lb] using hdir
                      have hchu := chu_drop_prefix specL [(.L0, 2), (.L01, 0)] (hu_push011L 0 rest2)
                      rw [show guardedStackBitLen specL [(.L0, 2), (.L01, 0)] = 5 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0, recLenL_L01]] at hchu
                      exact ⟨⟨validL_push011L 0 rest2 (validL_tail (validL_tail hvL)), rfl⟩, 9,
                        ujblu_LR rfl rfl (by decide) hchu
                          (by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R001] using chu_A specR [] [(.R001, 0)] [])
                          (by omega) (by omega) (by simp) (by simp) hdir', hms'⟩
                  | (.L01, d2 + 1) :: rest2 =>
                      simp [stepStack735] at hs; subst hs
                      have ⟨hms, hdir⟩ := trace_C_0000_nil ((1 : Fin 2) >> (([(0 : Fin 2), 1] ^ (d2 + 1)) +> encGuardedHalf specL rest2))
                      have hms' : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L0, 2) :: (.L01, d2 + 1) :: rest2, []⟩) 9 =
                          some (evalStackCfg735 ⟨.mER, (.L011, 0) :: (.L01, d2) :: rest2, [(.R001, 0)]⟩) := by
                        rw [evalStackCfg735, encL_L0, encL_L01_unfold]
                        simpa [evalStackCfg735, encL_L011, encL_L01, encR_R001, encR_nil, list_pow_three_lb, list_pow_one_lb] using hms
                      have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L0, 2) :: (.L01, d2 + 1) :: rest2, []⟩) 9 Dir.right := by
                        rw [evalStackCfg735, encL_L0, encL_L01_unfold]; simpa [encL_L01, encR_nil, list_pow_three_lb] using hdir
                      have hv' : validL ((.L011, 0) :: (.L01, d2) :: rest2) = true := by simp only [validL]; exact validL_dec (validL_tail hvL)
                      have hchu := chu_B_eq specL [(.L0, 2)] [(.L011, 0)] rest2 .L01 (d2 + 1) d2 5 3 _ (by decide)
                        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0]; dsimp [specL]; omega)
                        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011]; dsimp [specL]; omega) rfl
                      exact ⟨⟨hv', rfl⟩, 9,
                        ujblu_LR rfl rfl (by decide) hchu
                          (by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R001] using chu_A specR [] [(.R001, 0)] [])
                          (by omega) (by omega) (by simp)
                          (by intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0, recLenL_L011, recLenL_L01, recLenR_R001]; omega) hdir', hms'⟩
                  | (.L011, 0) :: rest2 =>
                      simp [stepStack735] at hs; subst hs
                      have ⟨hms, hdir⟩ := trace_C_0000_nil ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL rest2))
                      have hms' : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L0, 2) :: (.L011, 0) :: rest2, []⟩) 9 =
                          some (evalStackCfg735 ⟨.mER, push01L 0 (push1L 1 rest2), [(.R001, 0)]⟩) := by
                        simpa [evalStackCfg735, encL_L0, encL_L011, encL_push01L, encL_push1L, encR_R001, encR_nil,
                               list_pow_three_lb, list_pow_two_lb, list_pow_one_lb] using hms
                      have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L0, 2) :: (.L011, 0) :: rest2, []⟩) 9 Dir.right := by
                        simpa [evalStackCfg735, encL_L0, encL_L011, encR_nil, list_pow_three_lb, list_pow_one_lb] using hdir
                      have hchu := chu_push01_push1_1 [(.L0, 2), (.L011, 0)] rest2
                      rw [show guardedStackBitLen specL [(.L0, 2), (.L011, 0)] = 6 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0, recLenL_L011]] at hchu
                      exact ⟨⟨validL_push01L 0 _ (validL_push1L 1 rest2 (validL_tail (validL_tail hvL))), rfl⟩, 9,
                        ujblu_LR rfl rfl (by decide) hchu
                          (by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R001] using chu_A specR [] [(.R001, 0)] [])
                          (by omega) (by omega) (by simp) (by simp) hdir', hms'⟩
                  | (.L011, d2 + 1) :: rest2 =>
                      simp [stepStack735] at hs; subst hs
                      have ⟨hms, hdir⟩ := trace_C_0000_nil ((1 : Fin 2) >> ((1 : Fin 2) >> (([(0 : Fin 2), 1, 1] ^ (d2 + 1)) +> encGuardedHalf specL rest2)))
                      have hms' : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L0, 2) :: (.L011, d2 + 1) :: rest2, []⟩) 9 =
                          some (evalStackCfg735 ⟨.mER, (.L011, 0) :: (.L1, 0) :: (.L011, d2) :: rest2, [(.R001, 0)]⟩) := by
                        rw [evalStackCfg735, encL_L0, encL_L011_unfold]
                        simpa [evalStackCfg735, encL_L011, encL_L1, encR_R001, encR_nil, list_pow_three_lb, list_pow_one_lb] using hms
                      have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L0, 2) :: (.L011, d2 + 1) :: rest2, []⟩) 9 Dir.right := by
                        rw [evalStackCfg735, encL_L0, encL_L011_unfold]; simpa [encL_L011, encR_nil, list_pow_three_lb] using hdir
                      have hv' : validL ((.L011, 0) :: (.L1, 0) :: (.L011, d2) :: rest2) = true := by simp only [validL]; exact validL_dec (validL_tail hvL)
                      have hchu := chu_B_eq specL [(.L0, 2)] [(.L011, 0), (.L1, 0)] rest2 .L011 (d2 + 1) d2 6 4 _ (by decide)
                        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0]; dsimp [specL]; omega)
                        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011, recLenL_L1]; dsimp [specL]; omega) rfl
                      exact ⟨⟨hv', rfl⟩, 9,
                        ujblu_LR rfl rfl (by decide) hchu
                          (by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R001] using chu_A specR [] [(.R001, 0)] [])
                          (by omega) (by omega) (by simp)
                          (by intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0, recLenL_L011, recLenL_L1, recLenR_R001]; omega) hdir', hms'⟩
                  | [] => simp [validL] at hvL
                  | (.L0, _) :: _ => simp [validL] at hvL
                  | (.L1, _) :: _ => simp [validL] at hvL
              | 1 =>
                  simp [stepStack735] at hs; subst hs
                  have ⟨hms, hdir⟩ := trace_C_0000_nil (encGuardedHalf specL rest)
                  have hms' : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L0, 3) :: rest, []⟩) 9 =
                      some (evalStackCfg735 ⟨.mER, push01L 0 rest, [(.R001, 0)]⟩) := by
                    simpa [evalStackCfg735, encL_L0, encL_push01L, encR_R001, encR_nil, list_pow_four_lb, list_pow_one_lb] using hms
                  have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L0, 3) :: rest, []⟩) 9 Dir.right := by
                    simpa [evalStackCfg735, encL_L0, encR_nil, list_pow_four_lb] using hdir
                  obtain ⟨rdL, wrL, pL, hchuL, hrdL, hwrL⟩ := hu_push01L 0 rest
                  have hchu' := chu_drop_prefix specL [(.L0, 3)] hchuL
                  rw [show guardedStackBitLen specL [(.L0, 3)] = 4 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0]] at hchu'
                  exact ⟨⟨validL_push01L 0 rest (validL_tail hvL), rfl⟩, 9,
                    ujblu_LR rfl rfl (by decide) hchu'
                      (by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R001] using chu_A specR [] [(.R001, 0)] [])
                      (by omega) (by omega) (by simp)
                      (by intro _; simp [sblL_push01L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0, recLenR_R001]; omega) hdir', hms'⟩
              | d' + 2 =>
                  simp [stepStack735] at hs; subst hs
                  have ⟨hms, hdir⟩ := trace_C_0000_nil (([(0 : Fin 2)] ^ (d' + 1)) +> encGuardedHalf specL rest)
                  have hms' : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L0, d' + 4) :: rest, []⟩) 9 =
                      some (evalStackCfg735 ⟨.mER, (.L01, 0) :: (.L0, d') :: rest, [(.R001, 0)]⟩) := by
                    rw [evalStackCfg735, encL_L0, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb,
                        list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                    simpa [evalStackCfg735, encL_L0, encL_L01, encR_R001, encR_nil, list_pow_one_lb] using hms
                  have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L0, d' + 4) :: rest, []⟩) 9 Dir.right := by
                    rw [evalStackCfg735, encL_L0, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb,
                        list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                    simpa [encR_nil] using hdir
                  have hv' : validL ((.L01, 0) :: (.L0, d') :: rest) = true := by
                    simp only [validL]; exact validL_dec (validL_dec (validL_dec (validL_dec hvL)))
                  have hchu := chu_B_eq specL [] [(.L01, 0)] rest .L0 (d' + 4) d' 4 2 true (by decide)
                    (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specL]; omega)
                    (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L01]; dsimp [specL]; omega) (by simp)
                  exact ⟨⟨hv', rfl⟩, 9,
                    ujblu_LR rfl rfl (by decide) hchu
                      (by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R001] using chu_A specR [] [(.R001, 0)] [])
                      (by omega) (by omega) (by simp)
                      (by intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0, recLenL_L01, recLenR_R001]; omega) hdir', hms'⟩
      | (.L01, 0) :: rest =>
          simp [stepStack735] at hs; subst hs
          have s1 := step_C0_L ((1 : Fin 2) >> encGuardedHalf specL rest) (encGuardedHalf specR R)
          have s2 := step_D1_L (encGuardedHalf specL rest) ((0 : Fin 2) >> encGuardedHalf specR R)
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L01, 0) :: rest, R⟩) 2 = some (evalStackCfg735 ⟨.mDL, rest, push10R R⟩) := by
            simpa [evalStackCfg735, encL_L01, encR_push10R, list_pow_one_lb] using ms_succ s1 (ms_succ s2 (ms_zero _))
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L01, 0) :: rest, R⟩) 2 Dir.left := by
            rw [evalStackCfg735, encL_L01, list_pow_one_lb]; exact ⟨_, ms_succ s1 (ms_zero _), dir_D1_L _ _⟩
          obtain ⟨rdR, wrR, pR, hrdR, hwrR, hltR, hchuR⟩ := chu_push10R R
          exact ⟨⟨validL_tail hvL, validR_push10R R hvR⟩, 2,
            ujblu_LL rfl rfl (by decide)
              (by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L01] using chu_A specL [(.L01, 0)] [] rest)
              hchuR (by omega) (by omega)
              (Or.inr (by cases R with | nil => simp [sblR_push10R, guardedStackBitLen_nil, guardedStackBitLen_cons] | cons _ _ => rw [sblR_push10R]; simp))
              hltR hdir, hms⟩
      | (.L01, 1) :: rest =>
          simp [stepStack735] at hs; subst hs
          have s1 := step_C0_L ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL rest))) (encGuardedHalf specR R)
          have s2 := step_D1_L ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL rest)) ((0 : Fin 2) >> encGuardedHalf specR R)
          have s3 := step_D0_L ((1 : Fin 2) >> encGuardedHalf specL rest) ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR R))
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L01, 1) :: rest, R⟩) 3 = some (evalStackCfg735 ⟨.mAR, push1L 1 rest, push10R R⟩) := by
            simpa [evalStackCfg735, encL_L01, encL_push1L, encR_push10R, list_pow_two_lb] using ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_zero _)))
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L01, 1) :: rest, R⟩) 3 Dir.right := by
            rw [evalStackCfg735, encL_L01, list_pow_two_lb]; exact ⟨_, ms_succ s1 (ms_succ s2 (ms_zero _)), dir_D0_L _ _⟩
          have hchuL := chu_drop_prefix specL [(.L01, 1)] (hu_push1L 1 rest)
          rw [show guardedStackBitLen specL [(.L01, 1)] = 4 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L01]] at hchuL
          obtain ⟨rdR, wrR, pR, hrdR, hwrR, hltR, hchuR⟩ := chu_push10R R
          exact ⟨⟨validL_push1L 1 rest (validL_tail hvL), validR_push10R R hvR⟩, 3,
            ujblu_LR rfl rfl (by decide) hchuL hchuR (by omega) (by omega) hltR (by simp) hdir, hms⟩
      | (.L01, d + 2) :: rest =>
          cases R with
          | cons r0 rs =>
              simp [stepStack735] at hs; subst hs
              let tl := ([(0 : Fin 2), 1] ^ (d + 1)) +> encGuardedHalf specL rest
              have s1 := step_C0_L ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> tl))) (encGuardedHalf specR (r0 :: rs))
              have s2 := step_D1_L ((0 : Fin 2) >> ((1 : Fin 2) >> tl)) ((0 : Fin 2) >> encGuardedHalf specR (r0 :: rs))
              have s3 := step_D0_L ((1 : Fin 2) >> tl) ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR (r0 :: rs)))
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L01, d + 2) :: rest, r0 :: rs⟩) 3 =
                  some (evalStackCfg735 ⟨.mAR, (.L1, 1) :: (.L01, d) :: rest, push10R (r0 :: rs)⟩) := by
                rw [evalStackCfg735, encL_L01, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                simpa [tl, evalStackCfg735, encL_L1, encL_L01, encR_push10R, list_pow_two_lb] using ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_zero _)))
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L01, d + 2) :: rest, r0 :: rs⟩) 3 Dir.right := by
                rw [evalStackCfg735, encL_L01, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                exact ⟨_, ms_succ s1 (ms_succ s2 (ms_zero _)), dir_D0_L _ _⟩
              have hvL' : validL ((.L1, 1) :: (.L01, d) :: rest) = true := by simp only [validL]; exact validL_dec (validL_dec hvL)
              have hchuL := chu_B_eq specL [] [(.L1, 1)] rest .L01 (d + 2) d 4 2 true (by decide)
                (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specL]; omega)
                (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]; dsimp [specL]; omega) (by simp)
              obtain ⟨rdR, wrR, pR, hrdR, hwrR, hltR, hchuR⟩ := chu_push10R (r0 :: rs)
              exact ⟨⟨hvL', validR_push10R _ hvR⟩, 3,
                ujblu_LR rfl rfl (by decide) hchuL hchuR (by omega) (by omega) hltR
                  (by intro _; simp [sblR_push10R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1, recLenL_L01]; omega) hdir, hms⟩
          | nil =>
              match d with
              | 0 =>
                  simp [stepStack735] at hs; subst hs
                  have ⟨hms, hdir⟩ := trace_C_010101_nil (encGuardedHalf specL rest)
                  have hms' : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L01, 2) :: rest, []⟩) 16 =
                      some (evalStackCfg735 ⟨.mER, push011L 0 rest, [(.R001, 0)]⟩) := by
                    simpa [evalStackCfg735, encL_L01, encL_push011L, encR_R001, encR_nil, list_pow_three_lb, list_pow_one_lb] using hms
                  have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L01, 2) :: rest, []⟩) 16 Dir.right := by
                    simpa [evalStackCfg735, encL_L01, encR_nil, list_pow_three_lb] using hdir
                  have hchuL := chu_drop_prefix specL [(.L01, 2)] (hu_push011L 0 rest)
                  rw [show guardedStackBitLen specL [(.L01, 2)] = 6 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L01]] at hchuL
                  exact ⟨⟨validL_push011L 0 rest (validL_tail hvL), rfl⟩, 16,
                    ujblu_LR rfl rfl (by decide) hchuL
                      (by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R001] using chu_A specR [] [(.R001, 0)] [])
                      (by omega) (by omega) (by simp) (by simp) hdir', hms'⟩
              | d' + 1 =>
                  simp [stepStack735] at hs; subst hs
                  have ⟨hms, hdir⟩ := trace_C_010101_nil (([(0 : Fin 2), 1] ^ (d' + 1)) +> encGuardedHalf specL rest)
                  have hms' : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L01, d' + 3) :: rest, []⟩) 16 =
                      some (evalStackCfg735 ⟨.mER, (.L011, 0) :: (.L01, d') :: rest, [(.R001, 0)]⟩) := by
                    rw [evalStackCfg735, encL_L01, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                    simpa [evalStackCfg735, encL_L011, encL_L01, encR_R001, encR_nil, list_pow_one_lb] using hms
                  have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L01, d' + 3) :: rest, []⟩) 16 Dir.right := by
                    rw [evalStackCfg735, encL_L01, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                    simpa [encR_nil] using hdir
                  have hvL' : validL ((.L011, 0) :: (.L01, d') :: rest) = true := by
                    simp only [validL]; exact validL_dec (validL_dec (validL_dec hvL))
                  have hchuL := chu_B_eq specL [] [(.L011, 0)] rest .L01 (d' + 3) d' 6 3 true (by decide)
                    (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specL]; omega)
                    (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011]; dsimp [specL]; omega) (by simp)
                  exact ⟨⟨hvL', rfl⟩, 16,
                    ujblu_LR rfl rfl (by decide) hchuL
                      (by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R001] using chu_A specR [] [(.R001, 0)] [])
                      (by omega) (by omega) (by simp)
                      (by intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011, recLenL_L01, recLenR_R001]; omega) hdir', hms'⟩
      | (.L1, 0) :: rest =>
          simp [stepStack735] at hs; subst hs
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L1, 0) :: rest, R⟩) 1 = some (evalStackCfg735 ⟨.mBL, rest, push0R R⟩) := by
            simpa [evalStackCfg735, encL_L1, encR_push0R, list_pow_one_lb] using
              ms_succ (step_C1_L (encGuardedHalf specL rest) (encGuardedHalf specR R)) (ms_zero _)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L1, 0) :: rest, R⟩) 1 Dir.left := by
            simpa [evalStackCfg735, encL_L1, list_pow_one_lb] using final_dir_single (dir_C1_L (encGuardedHalf specL rest) (encGuardedHalf specR R))
          obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR⟩ := hu_push0R R
          exact ⟨⟨validL_tail hvL, validR_push0R R hvR⟩, 1,
            ujblu_LL rfl rfl (by decide)
              (by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1] using chu_A specL [(.L1, 0)] [] rest)
              hchuR (by omega) (by omega)
              (by cases R with | nil => exact Or.inl rfl | cons _ _ => exact Or.inr (by rw [sblR_push0R]; simp))
              (hu_push0R_lt hchuR) hdir, hms⟩
      | (.L1, 1) :: rest =>
          cases R with
          | cons r0 rs =>
              simp [stepStack735] at hs; subst hs
              have s1 := step_C1_L ((1 : Fin 2) >> encGuardedHalf specL rest) (encGuardedHalf specR (r0 :: rs))
              have s2 := step_B1_L (encGuardedHalf specL rest) ((0 : Fin 2) >> encGuardedHalf specR (r0 :: rs))
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L1, 1) :: rest, r0 :: rs⟩) 2 =
                  some (evalStackCfg735 ⟨.mER, push0L rest, push0R (r0 :: rs)⟩) := by
                simpa [evalStackCfg735, encL_L1, encL_push0L, encR_push0R, list_pow_two_lb] using ms_succ s1 (ms_succ s2 (ms_zero _))
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L1, 1) :: rest, r0 :: rs⟩) 2 Dir.right := by
                rw [evalStackCfg735, encL_L1, list_pow_two_lb]; exact ⟨_, ms_succ s1 (ms_zero _), dir_B1_L _ _⟩
              obtain ⟨rdL, wrL, pL, hchuL, hrdL, hwrL⟩ := hu_push0L rest
              have hchuL' := chu_drop_prefix specL [(.L1, 1)] hchuL
              rw [show guardedStackBitLen specL [(.L1, 1)] = 2 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]] at hchuL'
              obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR⟩ := hu_push0R (r0 :: rs)
              exact ⟨⟨validL_push0L rest (validL_tail hvL), validR_push0R _ hvR⟩, 2,
                ujblu_LR rfl rfl (by decide) hchuL' hchuR (by omega) (by omega) (hu_push0R_lt hchuR)
                  (by intro hp; subst hp; rw [sblL_push0L, if_neg (hu_peel_ne_nil hchuL)]; simp [sblR_push0R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]; omega) hdir, hms⟩
          | nil =>
              simp [stepStack735] at hs; subst hs
              have ⟨hms, hdir⟩ := trace_C_11_nil (encGuardedHalf specL rest)
              have hms' : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L1, 1) :: rest, []⟩) 5 = some (evalStackCfg735 ⟨.mAR, push10L rest, []⟩) := by
                simpa [evalStackCfg735, encL_L1, encL_push10L, encR_nil, list_pow_two_lb] using hms
              have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L1, 1) :: rest, []⟩) 5 Dir.right := by
                simpa [evalStackCfg735, encL_L1, encR_nil, list_pow_two_lb] using hdir
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hchuL⟩ := chu_push10L rest
              have hchuL' := chu_drop_prefix specL [(.L1, 1)] hchuL
              rw [show guardedStackBitLen specL [(.L1, 1)] = 2 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]] at hchuL'
              exact ⟨⟨validL_push10L (validL_tail hvL), rfl⟩, 5,
                ujblu_LR rfl rfl (by decide) hchuL' (chu_refl specR []) (by omega) (by omega) (by simp)
                  (by intro hp; subst hp; rw [sblL_push10L, if_neg (hu_peel_ne_nil hchuL)]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]) hdir', hms'⟩
      | (.L1, d + 2) :: rest =>
          cases R with
          | cons r0 rs =>
              simp [stepStack735] at hs; subst hs
              let tl := ([(1 : Fin 2)] ^ (d + 1)) +> encGuardedHalf specL rest
              have s1 := step_C1_L ((1 : Fin 2) >> tl) (encGuardedHalf specR (r0 :: rs))
              have s2 := step_B1_L tl ((0 : Fin 2) >> encGuardedHalf specR (r0 :: rs))
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L1, d + 2) :: rest, r0 :: rs⟩) 2 =
                  some (evalStackCfg735 ⟨.mER, push0L ((.L1, d) :: rest), push0R (r0 :: rs)⟩) := by
                rw [evalStackCfg735, encL_L1, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                simpa [tl, evalStackCfg735, encL_push0L, encL_L1, encR_push0R] using ms_succ s1 (ms_succ s2 (ms_zero _))
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L1, d + 2) :: rest, r0 :: rs⟩) 2 Dir.right := by
                rw [evalStackCfg735, encL_L1, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                exact ⟨_, ms_succ s1 (ms_zero _), dir_B1_L _ _⟩
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hchuL⟩ := chu_L1_dec2_push0 d rest
              obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR⟩ := hu_push0R (r0 :: rs)
              exact ⟨⟨validL_push0L _ (validL_dec (validL_dec hvL)), validR_push0R _ hvR⟩, 2,
                ujblu_LR rfl rfl (by decide) hchuL hchuR (by omega) (by omega) (hu_push0R_lt hchuR)
                  (by intro _; simp [sblL_push0L, sblR_push0R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]; omega) hdir, hms⟩
          | nil =>
              simp [stepStack735] at hs; subst hs
              have ⟨hms, hdir⟩ := trace_C_11_nil (([(1 : Fin 2)] ^ (d + 1)) +> encGuardedHalf specL rest)
              have hms' : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L1, d + 2) :: rest, []⟩) 5 =
                  some (evalStackCfg735 ⟨.mAR, push10L ((.L1, d) :: rest), []⟩) := by
                rw [evalStackCfg735, encL_L1, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                simpa [evalStackCfg735, encL_push10L, encL_L1, encR_nil] using hms
              have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L1, d + 2) :: rest, []⟩) 5 Dir.right := by
                rw [evalStackCfg735, encL_L1, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                simpa [encR_nil] using hdir
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hchuL⟩ := chu_L1_dec2_push10 d rest
              exact ⟨⟨validL_push10L (validL_dec (validL_dec hvL)), rfl⟩, 5,
                ujblu_LR rfl rfl (by decide) hchuL (chu_refl specR []) (by omega) (by omega) (by simp)
                  (by intro _; simp [sblL_push10L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]; omega) hdir', hms'⟩
      | (.L011, 0) :: rest =>
          simp [stepStack735] at hs; subst hs
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L011, 0) :: rest, R⟩) 1 = some (evalStackCfg735 ⟨.mDL, push1L 1 rest, push0R R⟩) := by
            simpa [evalStackCfg735, encL_L011, encL_push1L, encR_push0R, list_pow_one_lb, list_pow_two_lb] using
              ms_succ (step_C0_L ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL rest)) (encGuardedHalf specR R)) (ms_zero _)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L011, 0) :: rest, R⟩) 1 Dir.left := by
            simpa [evalStackCfg735, encL_L011, list_pow_one_lb] using
              final_dir_single (dir_C0_L ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL rest)) (encGuardedHalf specR R))
          have hchuL := chu_drop_prefix specL [(.L011, 0)] (hu_push1L 1 rest)
          rw [show guardedStackBitLen specL [(.L011, 0)] = 3 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011]] at hchuL
          obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR⟩ := hu_push0R R
          exact ⟨⟨validL_push1L 1 rest (validL_tail hvL), validR_push0R R hvR⟩, 1,
            ujblu_LL rfl rfl (by decide) hchuL hchuR (by omega) (by omega)
              (by cases R with | nil => exact Or.inl rfl | cons _ _ => exact Or.inr (by rw [sblR_push0R]; simp))
              (hu_push0R_lt hchuR) hdir, hms⟩
      | (.L011, 1) :: rest =>
          cases R with
          | cons r0 rs =>
              simp [stepStack735] at hs; subst hs
              have s1 := step_C0_L ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL rest))))) (encGuardedHalf specR (r0 :: rs))
              have s2 := step_D1_L ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL rest)))) ((0 : Fin 2) >> encGuardedHalf specR (r0 :: rs))
              have s3 := step_D1_L ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL rest))) ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR (r0 :: rs)))
              have s4 := step_D0_L ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL rest)) ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR (r0 :: rs))))
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L011, 1) :: rest, r0 :: rs⟩) 4 =
                  some (evalStackCfg735 ⟨.mAR, push1L 2 rest, push110R (r0 :: rs)⟩) := by
                simpa [evalStackCfg735, encL_L011, encL_push1L, encR_push110R, list_pow_two_lb, list_pow_three_lb] using
                  ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_succ s4 (ms_zero _))))
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L011, 1) :: rest, r0 :: rs⟩) 4 Dir.right := by
                rw [evalStackCfg735, encL_L011, list_pow_two_lb]; exact ⟨_, ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_zero _))), dir_D0_L _ _⟩
              have hchuL := chu_drop_prefix specL [(.L011, 1)] (hu_push1L 2 rest)
              rw [show guardedStackBitLen specL [(.L011, 1)] = 6 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011]] at hchuL
              obtain ⟨rdR, wrR, pR, hrdR, hwrR, hltR, hchuR⟩ := chu_push110R (r0 :: rs)
              exact ⟨⟨validL_push1L 2 rest (validL_tail hvL), validR_push110R hvR⟩, 4,
                ujblu_LR rfl rfl (by decide) hchuL hchuR (by omega) (by omega) hltR (by simp) hdir, hms⟩
          | nil =>
              simp [stepStack735] at hs; subst hs
              have ⟨hms, hdir⟩ := trace_C_011011_nil (encGuardedHalf specL rest)
              have hms' : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L011, 1) :: rest, []⟩) 15 = some (evalStackCfg735 ⟨.mAR, push101101L rest, []⟩) := by
                simpa [evalStackCfg735, encL_L011, encL_push101101L, encR_nil, list_pow_two_lb] using hms
              have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L011, 1) :: rest, []⟩) 15 Dir.right := by
                simpa [evalStackCfg735, encL_L011, encR_nil, list_pow_two_lb] using hdir
              obtain ⟨rdL, wrL, pL, hrdL, hwrL, hchuL⟩ := chu_push101101L rest
              have hchuL' := chu_drop_prefix specL [(.L011, 1)] hchuL
              rw [show guardedStackBitLen specL [(.L011, 1)] = 6 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011]] at hchuL'
              exact ⟨⟨validL_push101101L (validL_tail hvL), rfl⟩, 15,
                ujblu_LR rfl rfl (by decide) hchuL' (chu_refl specR []) (by omega) (by omega) (by simp)
                  (by intro _; simp [sblL_push101101L, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011]) hdir', hms'⟩
      | (.L011, d + 2) :: rest =>
          cases R with
          | cons r0 rs =>
              simp [stepStack735] at hs; subst hs
              let tl := ([(0 : Fin 2), 1, 1] ^ (d + 1)) +> encGuardedHalf specL rest
              have s1 := step_C0_L ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> tl))))) (encGuardedHalf specR (r0 :: rs))
              have s2 := step_D1_L ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> tl)))) ((0 : Fin 2) >> encGuardedHalf specR (r0 :: rs))
              have s3 := step_D1_L ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> tl))) ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR (r0 :: rs)))
              have s4 := step_D0_L ((1 : Fin 2) >> ((1 : Fin 2) >> tl)) ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR (r0 :: rs))))
              have hms : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L011, d + 2) :: rest, r0 :: rs⟩) 4 =
                  some (evalStackCfg735 ⟨.mAR, (.L1, 2) :: (.L011, d) :: rest, push110R (r0 :: rs)⟩) := by
                rw [evalStackCfg735, encL_L011, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                simpa [tl, evalStackCfg735, encL_L1, encL_L011, encR_push110R, list_pow_three_lb] using
                  ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_succ s4 (ms_zero _))))
              have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L011, d + 2) :: rest, r0 :: rs⟩) 4 Dir.right := by
                rw [evalStackCfg735, encL_L011, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                exact ⟨_, ms_succ s1 (ms_succ s2 (ms_succ s3 (ms_zero _))), dir_D0_L _ _⟩
              have hvL' : validL ((.L1, 2) :: (.L011, d) :: rest) = true := by simp only [validL]; exact validL_dec (validL_dec hvL)
              have hchuL := chu_B_eq specL [] [(.L1, 2)] rest .L011 (d + 2) d 6 3 true (by decide)
                (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specL]; omega)
                (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]; dsimp [specL]; omega) (by simp)
              obtain ⟨rdR, wrR, pR, hrdR, hwrR, hltR, hchuR⟩ := chu_push110R (r0 :: rs)
              exact ⟨⟨hvL', validR_push110R hvR⟩, 4,
                ujblu_LR rfl rfl (by decide) hchuL hchuR (by omega) (by omega) hltR
                  (by intro _; simp [sblR_push110R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1, recLenL_L011]; omega) hdir, hms⟩
          | nil =>
              simp [stepStack735] at hs; subst hs
              have ⟨hms, hdir⟩ := trace_C_011011_nil (([(0 : Fin 2), 1, 1] ^ (d + 1)) +> encGuardedHalf specL rest)
              have hms' : multiStep tm735 (evalStackCfg735 ⟨.mCL, (.L011, d + 2) :: rest, []⟩) 15 =
                  some (evalStackCfg735 ⟨.mAR, (.L1, 0) :: (.L011, 0) :: (.L01, 0) :: (.L011, d) :: rest, []⟩) := by
                rw [evalStackCfg735, encL_L011, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                simpa [evalStackCfg735, encL_L1, encL_L011, encL_L01, encR_nil, list_pow_one_lb] using hms
              have hdir' : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mCL, (.L011, d + 2) :: rest, []⟩) 15 Dir.right := by
                rw [evalStackCfg735, encL_L011, list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb]
                simpa [encR_nil] using hdir
              have hvL' : validL ((.L1, 0) :: (.L011, 0) :: (.L01, 0) :: (.L011, d) :: rest) = true := by
                simp only [validL]; exact validL_dec (validL_dec hvL)
              have hchuL := chu_B_eq specL [] [(.L1, 0), (.L011, 0), (.L01, 0)] rest .L011 (d + 2) d 6 6 true (by decide)
                (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specL]; omega)
                (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1, recLenL_L011, recLenL_L01]; dsimp [specL]; omega) (by simp)
              exact ⟨⟨hvL', rfl⟩, 15,
                ujblu_LR rfl rfl (by decide) hchuL (chu_refl specR []) (by omega) (by omega) (by simp)
                  (by intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1, recLenL_L011, recLenL_L01]; omega) hdir', hms'⟩

  | mDL =>
      match L with
      | [] =>
          simp [stepStack735] at hs; subst hs
          have hstep := step_D0_L default (encGuardedHalf specR R); rw [zero_cons_default_lb] at hstep
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mDL, [], R⟩) 1 = some (evalStackCfg735 ⟨.mAR, [(.L1, 0)], R⟩) := by
            simpa [evalStackCfg735, encL_L1, encL_nil, list_pow_one_lb] using ms_succ hstep (ms_zero _)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mDL, [], R⟩) 1 Dir.right := by
            have h := dir_D0_L default (encGuardedHalf specR R); rw [zero_cons_default_lb] at h
            simpa [evalStackCfg735, encL_nil] using final_dir_single h
          exact ⟨⟨rfl, hvR⟩, 1,
            ujblu_LR rfl rfl (by decide)
              (by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1] using chu_A specL [] [(.L1, 0)] [])
              (chu_refl specR R) (by omega) (by omega) (by simp) (by simp) hdir, hms⟩
      | (.L1, d) :: rest =>
          simp [stepStack735] at hs; subst hs
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mDL, (.L1, d) :: rest, R⟩) (d + 1) = some (evalStackCfg735 ⟨.mDL, rest, push1R d R⟩) := by
            simpa [evalStackCfg735, encL_L1, encR_push1R] using sweep_D_ones (d + 1) (encGuardedHalf specL rest) (encGuardedHalf specR R)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mDL, (.L1, d) :: rest, R⟩) (d + 1) Dir.left := by
            simpa [evalStackCfg735, encL_L1] using sweep_D_dir d (encGuardedHalf specL rest) (encGuardedHalf specR R)
          exact ⟨⟨validL_tail hvL, validR_push1R d R hvR⟩, d + 1,
            ujblu_LL rfl rfl (by omega)
              (by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1] using chu_A specL [(.L1, d)] [] rest)
              (hu_push1R d R) (by omega) (by omega) (Or.inr (by rw [sblR_push1R]; omega)) (by simp) hdir, hms⟩
      | (.L0, 0) :: rest =>
          simp [stepStack735] at hs; subst hs
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mDL, (.L0, 0) :: rest, R⟩) 1 = some (evalStackCfg735 ⟨.mAR, push1L 0 rest, R⟩) := by
            simpa [evalStackCfg735, encL_L0, encL_push1L, list_pow_one_lb] using
              ms_succ (step_D0_L (encGuardedHalf specL rest) (encGuardedHalf specR R)) (ms_zero _)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mDL, (.L0, 0) :: rest, R⟩) 1 Dir.right := by
            simpa [evalStackCfg735, encL_L0, list_pow_one_lb] using final_dir_single (dir_D0_L (encGuardedHalf specL rest) (encGuardedHalf specR R))
          have hchuL := chu_drop_prefix specL [(.L0, 0)] (hu_push1L 0 rest)
          rw [show guardedStackBitLen specL [(.L0, 0)] = 1 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0]] at hchuL
          exact ⟨⟨validL_push1L 0 rest (validL_tail hvL), hvR⟩, 1,
            ujblu_LR rfl rfl (by decide) hchuL (chu_refl specR R) (by omega) (by omega) (by simp) (by simp) hdir, hms⟩
      | (.L0, d + 1) :: rest =>
          simp [stepStack735] at hs; subst hs
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mDL, (.L0, d + 1) :: rest, R⟩) 1 = some (evalStackCfg735 ⟨.mAR, (.L1, 0) :: (.L0, d) :: rest, R⟩) := by
            rw [evalStackCfg735, encL_L0, list_pow_succ_left, append_assoc_lb]
            simpa [evalStackCfg735, encL_L1, encL_L0, list_pow_one_lb] using
              ms_succ (step_D0_L (([(0 : Fin 2)] ^ (d + 1)) +> encGuardedHalf specL rest) (encGuardedHalf specR R)) (ms_zero _)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mDL, (.L0, d + 1) :: rest, R⟩) 1 Dir.right := by
            rw [evalStackCfg735, encL_L0, list_pow_succ_left, append_assoc_lb]; exact final_dir_single (dir_D0_L _ _)
          have hvL' : validL ((.L1, 0) :: (.L0, d) :: rest) = true := by simp only [validL]; exact validL_dec hvL
          have hchuL := chu_B_eq specL [] [(.L1, 0)] rest .L0 (d + 1) d 1 1 _ (by decide)
            (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specL]; omega)
            (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]; dsimp [specL]; omega) rfl
          exact ⟨⟨hvL', hvR⟩, 1,
            ujblu_LR rfl rfl (by decide) hchuL (chu_refl specR R) (by omega) (by omega) (by simp)
              (by intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L0, recLenL_L1]; omega) hdir, hms⟩
      | (.L01, 0) :: rest =>
          simp [stepStack735] at hs; subst hs
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mDL, (.L01, 0) :: rest, R⟩) 1 = some (evalStackCfg735 ⟨.mAR, push1L 1 rest, R⟩) := by
            simpa [evalStackCfg735, encL_L01, encL_push1L, list_pow_one_lb, list_pow_two_lb] using
              ms_succ (step_D0_L ((1 : Fin 2) >> encGuardedHalf specL rest) (encGuardedHalf specR R)) (ms_zero _)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mDL, (.L01, 0) :: rest, R⟩) 1 Dir.right := by
            simpa [evalStackCfg735, encL_L01, list_pow_one_lb] using
              final_dir_single (dir_D0_L ((1 : Fin 2) >> encGuardedHalf specL rest) (encGuardedHalf specR R))
          have hchuL := chu_drop_prefix specL [(.L01, 0)] (hu_push1L 1 rest)
          rw [show guardedStackBitLen specL [(.L01, 0)] = 2 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L01]] at hchuL
          exact ⟨⟨validL_push1L 1 rest (validL_tail hvL), hvR⟩, 1,
            ujblu_LR rfl rfl (by decide) hchuL (chu_refl specR R) (by omega) (by omega) (by simp) (by simp) hdir, hms⟩
      | (.L01, d + 1) :: rest =>
          simp [stepStack735] at hs; subst hs
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mDL, (.L01, d + 1) :: rest, R⟩) 1 =
              some (evalStackCfg735 ⟨.mAR, (.L1, 1) :: (.L01, d) :: rest, R⟩) := by
            rw [evalStackCfg735, encL_L01, list_pow_succ_left, append_assoc_lb]
            simpa [evalStackCfg735, encL_L1, encL_L01, list_pow_two_lb] using
              ms_succ (step_D0_L ((1 : Fin 2) >> (([(0 : Fin 2), 1] ^ (d + 1)) +> encGuardedHalf specL rest)) (encGuardedHalf specR R)) (ms_zero _)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mDL, (.L01, d + 1) :: rest, R⟩) 1 Dir.right := by
            rw [evalStackCfg735, encL_L01, list_pow_succ_left, append_assoc_lb]; exact final_dir_single (dir_D0_L _ _)
          have hvL' : validL ((.L1, 1) :: (.L01, d) :: rest) = true := by simp only [validL]; exact validL_dec hvL
          have hchuL := chu_B_eq specL [] [(.L1, 1)] rest .L01 (d + 1) d 2 2 _ (by decide)
            (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specL]; omega)
            (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]; dsimp [specL]; omega) rfl
          exact ⟨⟨hvL', hvR⟩, 1,
            ujblu_LR rfl rfl (by decide) hchuL (chu_refl specR R) (by omega) (by omega) (by simp)
              (by intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1, recLenL_L01]; omega) hdir, hms⟩
      | (.L011, 0) :: rest =>
          simp [stepStack735] at hs; subst hs
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mDL, (.L011, 0) :: rest, R⟩) 1 = some (evalStackCfg735 ⟨.mAR, push1L 2 rest, R⟩) := by
            simpa [evalStackCfg735, encL_L011, encL_push1L, list_pow_one_lb, list_pow_three_lb] using
              ms_succ (step_D0_L ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL rest)) (encGuardedHalf specR R)) (ms_zero _)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mDL, (.L011, 0) :: rest, R⟩) 1 Dir.right := by
            simpa [evalStackCfg735, encL_L011, list_pow_one_lb] using
              final_dir_single (dir_D0_L ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL rest)) (encGuardedHalf specR R))
          have hchuL := chu_drop_prefix specL [(.L011, 0)] (hu_push1L 2 rest)
          rw [show guardedStackBitLen specL [(.L011, 0)] = 3 by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L011]] at hchuL
          exact ⟨⟨validL_push1L 2 rest (validL_tail hvL), hvR⟩, 1,
            ujblu_LR rfl rfl (by decide) hchuL (chu_refl specR R) (by omega) (by omega) (by simp) (by simp) hdir, hms⟩
      | (.L011, d + 1) :: rest =>
          simp [stepStack735] at hs; subst hs
          have hms : multiStep tm735 (evalStackCfg735 ⟨.mDL, (.L011, d + 1) :: rest, R⟩) 1 =
              some (evalStackCfg735 ⟨.mAR, (.L1, 2) :: (.L011, d) :: rest, R⟩) := by
            rw [evalStackCfg735, encL_L011, list_pow_succ_left, append_assoc_lb]
            simpa [evalStackCfg735, encL_L1, encL_L011, list_pow_three_lb] using
              ms_succ (step_D0_L ((1 : Fin 2) >> ((1 : Fin 2) >> (([(0 : Fin 2), 1, 1] ^ (d + 1)) +> encGuardedHalf specL rest))) (encGuardedHalf specR R)) (ms_zero _)
          have hdir : GSFinalStepDir tm735 (evalStackCfg735 ⟨.mDL, (.L011, d + 1) :: rest, R⟩) 1 Dir.right := by
            rw [evalStackCfg735, encL_L011, list_pow_succ_left, append_assoc_lb]; exact final_dir_single (dir_D0_L _ _)
          have hvL' : validL ((.L1, 2) :: (.L011, d) :: rest) = true := by simp only [validL]; exact validL_dec hvL
          have hchuL := chu_B_eq specL [] [(.L1, 2)] rest .L011 (d + 1) d 3 3 _ (by decide)
            (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; dsimp [specL]; omega)
            (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1]; dsimp [specL]; omega) rfl
          exact ⟨⟨hvL', hvR⟩, 1,
            ujblu_LR rfl rfl (by decide) hchuL (chu_refl specR R) (by omega) (by omega) (by simp)
              (by intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recLenL_L1, recLenL_L011]; omega) hdir, hms⟩

/-- Main `StepSimContract` theorem for all left-facing modes (`mBL`, `mCL`, `mDL`). -/
theorem step_sim_left_modes
    (s : GuardedStackState StackMode TokR TokL)
    (hm : modeIsRight s.mode = false)
    (hvL : validL s.L = true) (hvR : validR s.R = true) :
    StepSimContract s := by
  intro s' hs
  rcases s with ⟨m, L, R⟩
  obtain ⟨⟨hvL', hvR'⟩, n, ⟨huj, hdir⟩, hms⟩ := step_sim_left_modes_dir m hm L R s' hvL hvR hs
  refine ⟨hvL', hvR', n, huj, ?_, ?_, hms⟩
  · intro hmR _; rw [hm] at hmR; cases hmR
  · intro _ hmR'; simpa [hmR'] using hdir

end BusyBeaver.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH
