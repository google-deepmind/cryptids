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
# Guard Invariance & Nowhere-Density Shard (`SolutionPart3`, base `797:#735 / 608:#557`, mirror-transported to `797:#587 / 608:#443` in `SolutionPart6`)

Establishes:
1. `lbDfaR : zB → Fin 46` and `trieStep : Fin 105 → Bool → Fin 105` / `leafLB : zB → Fin 53`.
2. Exact 1-step and multi-step raw TM invariance (`step_preserves_dirInv`, `multiStep_preserves_dirInv`).
3. Exact equivalence `evalOneSidedValid_iff_dirInv` (with `leafOfTagL_eq_leafLB` and `evalDfaR_eq_lbDfaR`).
4. Right-side topological nowhere-density `active_R_trulyNowhereDense` (`NoFactor [1, 1, 0, 1, 1, 0, 1, 0]`).
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH

-- ============================================================================
-- Section 1: Bit-Level Right DFA (`lbDfaR`) & 105-State Left Trie (`trieStep`)
-- ============================================================================

def bitToBool (b : Fin 2) : Bool := decide (b = 1)

def dfaMoveR (q : Fin 46) (b : Bool) : Fin 46 :=
  ⟨(if b then stepR1 q.val else stepR0 q.val) % 46, Nat.mod_lt _ (by decide)⟩

private lemma dfaMoveR_zero : dfaMoveR 0 false = 0 := rfl

private lemma stepR0_lt46 : ∀ q : Fin 46, stepR0 q.val < 46 := by decide
private lemma stepR1_lt46 : ∀ q : Fin 46, stepR1 q.val < 46 := by decide

private lemma dfaMoveR_val_false (q : Fin 46) : (dfaMoveR q false).val = stepR0 q.val :=
  Nat.mod_eq_of_lt (stepR0_lt46 q)

private lemma dfaMoveR_val_true (q : Fin 46) : (dfaMoveR q true).val = stepR1 q.val :=
  Nat.mod_eq_of_lt (stepR1_lt46 q)

def listDfaR : List (Fin 2) → Fin 46
  | [] => 0
  | b :: bs => dfaMoveR (listDfaR bs) (bitToBool b)

private lemma listDfaR_append_rep_zero (a : List (Fin 2)) (k : ℕ) :
    listDfaR (a ++ List.replicate k 0) = listDfaR a := by
  induction a with
  | nil =>
      induction k with
      | zero => rfl
      | succ k ih =>
          simp only [List.nil_append, List.replicate_succ, listDfaR] at ih ⊢
          rw [ih]; exact dfaMoveR_zero
  | cons b bs ih => simp [listDfaR, ih]

def lbDfaR (t : zB) : Fin 46 :=
  t.liftOn listDfaR fun a b hab => by
    rcases hab with ⟨k, rfl⟩
    exact (listDfaR_append_rep_zero a k).symm

lemma lbDfaR_default : lbDfaR default = 0 := rfl

lemma lbDfaR_cons (b : Fin 2) (t : zB) :
    lbDfaR (b >> t) = dfaMoveR (lbDfaR t) (bitToBool b) := by
  induction t using Quotient.inductionOn with
  | h l => rfl

lemma lbDfaR_zero_cons (t : zB) : (lbDfaR ((0 : Fin 2) >> t)).val = stepR0 (lbDfaR t).val := by
  rw [lbDfaR_cons]; exact dfaMoveR_val_false _

lemma lbDfaR_one_cons (t : zB) : (lbDfaR ((1 : Fin 2) >> t)).val = stepR1 (lbDfaR t).val := by
  rw [lbDfaR_cons]; exact dfaMoveR_val_true _

-- Period lemmas for `R0` (on `Image(stepR001)`), `R1` (all 46), `R001` (all 46)
def tabR0s1 (q : ℕ) : ℕ := match q with | 0 => 3 | 1 => 3 | 2 => 8 | 3 => 3 | 4 => 13 | 5 => 3 | 6 => 17 | 7 => 13 | 8 => 3 | 9 => 13 | 10 => 31 | 11 => 33 | 12 => 36 | 13 => 8 | 14 => 22 | 15 => 22 | 16 => 39 | 17 => 3 | 18 => 22 | 19 => 33 | 20 => 13 | 21 => 22 | 22 => 22 | 23 => 22 | 24 => 22 | 25 => 22 | 26 => 22 | 27 => 33 | 28 => 3 | 29 => 22 | 30 => 22 | 31 => 33 | 32 => 22 | 33 => 17 | 34 => 22 | 35 => 22 | 36 => 22 | 37 => 22 | 38 => 44 | 39 => 36 | 40 => 22 | 41 => 22 | 42 => 44 | 43 => 31 | 44 => 3 | 45 => 3 | _ => 22
def tabR0s3 (q : ℕ) : ℕ := match q with | 0 => 3 | 1 => 3 | 2 => 15 | 3 => 3 | 4 => 30 | 5 => 3 | 6 => 35 | 7 => 30 | 8 => 3 | 9 => 30 | 10 => 22 | 11 => 22 | 12 => 22 | 13 => 15 | 14 => 22 | 15 => 22 | 16 => 22 | 17 => 3 | 18 => 22 | 19 => 22 | 20 => 30 | 21 => 22 | 22 => 22 | 23 => 22 | 24 => 22 | 25 => 22 | 26 => 22 | 27 => 22 | 28 => 3 | 29 => 22 | 30 => 22 | 31 => 22 | 32 => 22 | 33 => 35 | 34 => 22 | 35 => 22 | 36 => 22 | 37 => 22 | 38 => 30 | 39 => 22 | 40 => 22 | 41 => 22 | 42 => 30 | 43 => 22 | 44 => 3 | 45 => 3 | _ => 22
def tabR0s5 (q : ℕ) : ℕ := match q with | 0 => 3 | 1 => 3 | 2 => 22 | 3 => 3 | 4 => 22 | 5 => 3 | 6 => 22 | 7 => 22 | 8 => 3 | 9 => 22 | 10 => 22 | 11 => 22 | 12 => 22 | 13 => 22 | 14 => 22 | 15 => 22 | 16 => 22 | 17 => 3 | 18 => 22 | 19 => 22 | 20 => 22 | 21 => 22 | 22 => 22 | 23 => 22 | 24 => 22 | 25 => 22 | 26 => 22 | 27 => 22 | 28 => 3 | 29 => 22 | 30 => 22 | 31 => 22 | 32 => 22 | 33 => 22 | 34 => 22 | 35 => 22 | 36 => 22 | 37 => 22 | 38 => 22 | 39 => 22 | 40 => 22 | 41 => 22 | 42 => 22 | 43 => 22 | 44 => 3 | 45 => 3 | _ => 22
def tabR1s2 (q : ℕ) : ℕ := match q with | 0 => 3 | 1 => 5 | 2 => 7 | 3 => 5 | 4 => 7 | 5 => 5 | 6 => 7 | 7 => 7 | 8 => 3 | 9 => 7 | 10 => 22 | 11 => 26 | 12 => 22 | 13 => 7 | 14 => 22 | 15 => 22 | 16 => 22 | 17 => 3 | 18 => 22 | 19 => 26 | 20 => 7 | 21 => 22 | 22 => 22 | 23 => 22 | 24 => 22 | 25 => 22 | 26 => 22 | 27 => 26 | 28 => 5 | 29 => 22 | 30 => 22 | 31 => 26 | 32 => 22 | 33 => 42 | 34 => 22 | 35 => 22 | 36 => 22 | 37 => 22 | 38 => 42 | 39 => 22 | 40 => 22 | 41 => 22 | 42 => 42 | 43 => 22 | 44 => 3 | 45 => 5 | _ => 22
def tabR1s5 (q : ℕ) : ℕ := match q with | 0 => 5 | 1 => 5 | 2 => 7 | 3 => 5 | 4 => 7 | 5 => 5 | 6 => 7 | 7 => 7 | 8 => 5 | 9 => 7 | 10 => 22 | 11 => 22 | 12 => 22 | 13 => 7 | 14 => 22 | 15 => 22 | 16 => 22 | 17 => 5 | 18 => 22 | 19 => 22 | 20 => 7 | 21 => 22 | 22 => 22 | 23 => 22 | 24 => 22 | 25 => 22 | 26 => 22 | 27 => 22 | 28 => 5 | 29 => 22 | 30 => 22 | 31 => 22 | 32 => 22 | 33 => 42 | 34 => 22 | 35 => 22 | 36 => 22 | 37 => 22 | 38 => 42 | 39 => 22 | 40 => 22 | 41 => 22 | 42 => 42 | 43 => 22 | 44 => 5 | 45 => 5 | _ => 22
def tabR001s2 (q : ℕ) : ℕ := match q with | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 3 | 4 => 8 | 5 => 3 | 6 => 3 | 7 => 8 | 8 => 3 | 9 => 8 | 10 => 33 | 11 => 17 | 12 => 22 | 13 => 3 | 14 => 22 | 15 => 22 | 16 => 36 | 17 => 3 | 18 => 22 | 19 => 17 | 20 => 8 | 21 => 22 | 22 => 22 | 23 => 22 | 24 => 22 | 25 => 22 | 26 => 22 | 27 => 17 | 28 => 3 | 29 => 22 | 30 => 22 | 31 => 17 | 32 => 22 | 33 => 3 | 34 => 22 | 35 => 22 | 36 => 22 | 37 => 22 | 38 => 3 | 39 => 22 | 40 => 22 | 41 => 22 | 42 => 3 | 43 => 33 | 44 => 3 | 45 => 3 | _ => 22
def tabR001s5 (q : ℕ) : ℕ := match q with | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 3 | 4 => 3 | 5 => 3 | 6 => 3 | 7 => 3 | 8 => 3 | 9 => 3 | 10 => 3 | 11 => 3 | 12 => 22 | 13 => 3 | 14 => 22 | 15 => 22 | 16 => 22 | 17 => 3 | 18 => 22 | 19 => 3 | 20 => 3 | 21 => 22 | 22 => 22 | 23 => 22 | 24 => 22 | 25 => 22 | 26 => 22 | 27 => 3 | 28 => 3 | 29 => 22 | 30 => 22 | 31 => 3 | 32 => 22 | 33 => 3 | 34 => 22 | 35 => 22 | 36 => 22 | 37 => 22 | 38 => 3 | 39 => 22 | 40 => 22 | 41 => 22 | 42 => 3 | 43 => 3 | 44 => 3 | 45 => 3 | _ => 22

private lemma iterR0_succ_out (k q : ℕ) : iterR0 (k + 1) q = stepR0 (iterR0 k q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => exact ih (stepR0 q)

private lemma iterR1_succ_out (k q : ℕ) : iterR1 (k + 1) q = stepR1 (iterR1 k q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => exact ih (stepR1 q)

private lemma iterR001_succ_out (k q : ℕ) : iterR001 (k + 1) q = stepR001 (iterR001 k q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => exact ih (stepR001 q)

private lemma iterR0_add (a b q : ℕ) : iterR0 (a + b) q = iterR0 a (iterR0 b q) := by
  induction a with | zero => simp [iterR0] | succ a ih => rw [Nat.succ_add, iterR0_succ_out, iterR0_succ_out, ih]
private lemma iterR1_add (a b q : ℕ) : iterR1 (a + b) q = iterR1 a (iterR1 b q) := by
  induction a with | zero => simp [iterR1] | succ a ih => rw [Nat.succ_add, iterR1_succ_out, iterR1_succ_out, ih]
private lemma iterR001_add (a b q : ℕ) : iterR001 (a + b) q = iterR001 a (iterR001 b q) := by
  induction a with | zero => simp [iterR001] | succ a ih => rw [Nat.succ_add, iterR001_succ_out, iterR001_succ_out, ih]

private lemma tabR0s1_eq : ∀ q : Fin 46, stepR001 q.val = tabR0s1 q.val := by decide
private lemma tabR0s3_eq : ∀ q : Fin 46, iterR0 2 (tabR0s1 q.val) = tabR0s3 q.val := by decide
private lemma tabR0s5_eq : ∀ q : Fin 46, iterR0 3 (tabR0s3 q.val) = tabR0s5 q.val := by decide
private lemma tabR0s7_eq : ∀ q : Fin 46, iterR0 2 (tabR0s5 q.val) = tabR0s5 q.val := by decide

private lemma iterR0_stepR001_period (q : Fin 46) :
    iterR0 7 (stepR001 q.val) = iterR0 5 (stepR001 q.val) := by
  have h5 : iterR0 5 (stepR001 q.val) = tabR0s5 q.val := by
    rw [tabR0s1_eq q, show (5 : ℕ) = 3 + 2 by rfl, iterR0_add, tabR0s3_eq q, tabR0s5_eq q]
  rw [show (7 : ℕ) = 2 + 5 by rfl, iterR0_add, h5, tabR0s7_eq q]

private lemma tabR1s2_eq : ∀ q : Fin 46, iterR1 2 q.val = tabR1s2 q.val := by decide
private lemma tabR1s5_eq : ∀ q : Fin 46, iterR1 3 (tabR1s2 q.val) = tabR1s5 q.val := by decide
private lemma tabR1s7_eq : ∀ q : Fin 46, iterR1 2 (tabR1s5 q.val) = tabR1s5 q.val := by decide

private lemma iterR1_period (q : Fin 46) : iterR1 7 q.val = iterR1 5 q.val := by
  have h5 : iterR1 5 q.val = tabR1s5 q.val := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, iterR1_add, tabR1s2_eq q, tabR1s5_eq q]
  rw [show (7 : ℕ) = 2 + 5 by rfl, iterR1_add, h5, tabR1s7_eq q]

private lemma tabR001s2_eq : ∀ q : Fin 46, iterR001 2 q.val = tabR001s2 q.val := by decide
private lemma tabR001s5_eq : ∀ q : Fin 46, iterR001 3 (tabR001s2 q.val) = tabR001s5 q.val := by decide
private lemma tabR001s7_eq : ∀ q : Fin 46, iterR001 2 (tabR001s5 q.val) = tabR001s5 q.val := by decide

private lemma iterR001_period (q : Fin 46) : iterR001 7 q.val = iterR001 5 q.val := by
  have h5 : iterR001 5 q.val = tabR001s5 q.val := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, iterR001_add, tabR001s2_eq q, tabR001s5_eq q]
  rw [show (7 : ℕ) = 2 + 5 by rfl, iterR001_add, h5, tabR001s7_eq q]

private lemma iterR0_lt46 (k : ℕ) (q : ℕ) (hq : q < 46) : iterR0 k q < 46 := by
  induction k generalizing q with
  | zero => exact hq
  | succ k ih => exact ih (stepR0 q) (stepR0_lt46 ⟨q, hq⟩)

private lemma iterR1_lt46 (k : ℕ) (q : ℕ) (hq : q < 46) : iterR1 k q < 46 := by
  induction k generalizing q with
  | zero => exact hq
  | succ k ih => exact ih (stepR1 q) (stepR1_lt46 ⟨q, hq⟩)

private lemma stepR001_lt46 (q : ℕ) (hq : q < 46) : stepR001 q < 46 :=
  stepR0_lt46 ⟨stepR0 (stepR1 q), stepR0_lt46 ⟨stepR1 q, stepR1_lt46 ⟨q, hq⟩⟩⟩

private lemma iterR001_lt46 (k : ℕ) (q : ℕ) (hq : q < 46) : iterR001 k q < 46 := by
  induction k generalizing q with
  | zero => exact hq
  | succ k ih => exact ih (stepR001 q) (stepR001_lt46 q hq)

private lemma lbDfaR_pow0 (k : ℕ) (z : zB) :
    (lbDfaR (([(0 : Fin 2)] ^ k) +> z)).val = iterR0 k (lbDfaR z).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ_cons_lb, lbDfaR_zero_cons, ih, iterR0_succ_out]

private lemma lbDfaR_pow1 (k : ℕ) (z : zB) :
    (lbDfaR (([(1 : Fin 2)] ^ k) +> z)).val = iterR1 k (lbDfaR z).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ_cons_lb, lbDfaR_one_cons, ih, iterR1_succ_out]

private lemma lbDfaR_pow001 (k : ℕ) (z : zB) :
    (lbDfaR (([(0 : Fin 2), 0, 1] ^ k) +> z)).val = iterR001 k (lbDfaR z).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      change (lbDfaR ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (([(0 : Fin 2), 0, 1] ^ k) +> z))))).val = _
      rw [lbDfaR_zero_cons, lbDfaR_zero_cons, lbDfaR_one_cons, ih, iterR001_succ_out]; rfl

private lemma iter_period_mod2 (f : ℕ → ℕ) (iter : ℕ → ℕ → ℕ)
    (hstep : ∀ k x, iter (k + 1) x = f (iter k x))
    (q : ℕ) (hper : iter 7 q = iter 5 q) :
    ∀ d : ℕ, 4 ≤ d → iter (d + 1) q = if decide (d % 2 = 0) then iter 5 q else iter 6 q := by
  intro d hd
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 4 := ⟨d - 4, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
      have h1 : iter (m + 1 + 4 + 1) q = f (iter (m + 4 + 1) q) := by
        rw [show m + 1 + 4 + 1 = (m + 4 + 1) + 1 by omega, hstep]
      rw [h1, ih (by omega)]
      by_cases hm : (m + 4) % 2 = 0
      · have hm1 : (m + 1 + 4) % 2 ≠ 0 := by omega
        simp [hm, hm1, ← hstep]
      · have hm1 : (m + 1 + 4) % 2 = 0 := by omega
        simp [hm, hm1, ← hstep, hper]

private lemma dfaStep_R0_eq (d : ℕ) (q : Fin 46)
    (himg : d = 0 ∨ ∃ q0 : Fin 46, q.val = stepR001 q0.val) :
    dfaStepNat q.val (.R0, tagWordStackCount d) = iterR0 (d + 1) q.val := by
  unfold dfaStepNat tagWordStackCount
  dsimp only
  by_cases hd : d < 4
  · have hm : min d 4 = d := Nat.min_eq_left (by omega)
    simp [hm, hd]
  · have hm : min d 4 = 4 := Nat.min_eq_right (by omega)
    simp only [hm, show ¬(4 < 4) by omega, ↓reduceIte]
    rcases himg with rfl | ⟨q0, hq0⟩
    · omega
    · rw [hq0, ← iter_period_mod2 stepR0 iterR0 iterR0_succ_out (stepR001 q0.val) (iterR0_stepR001_period q0) d (by omega)]

private lemma dfaStep_R1_eq (d : ℕ) (q : Fin 46) :
    dfaStepNat q.val (.R1, tagWordStackCount d) = iterR1 (d + 1) q.val := by
  unfold dfaStepNat tagWordStackCount
  dsimp only
  by_cases hd : d < 4
  · have hm : min d 4 = d := Nat.min_eq_left (by omega)
    simp [hm, hd]
  · have hm : min d 4 = 4 := Nat.min_eq_right (by omega)
    simp only [hm, show ¬(4 < 4) by omega, ↓reduceIte]
    rw [← iter_period_mod2 stepR1 iterR1 iterR1_succ_out q.val (iterR1_period q) d (by omega)]

private lemma dfaStep_R001_eq (d : ℕ) (q : Fin 46) :
    dfaStepNat q.val (.R001, tagWordStackCount d) = iterR001 (d + 1) q.val := by
  unfold dfaStepNat tagWordStackCount
  dsimp only
  by_cases hd : d < 4
  · have hm : min d 4 = d := Nat.min_eq_left (by omega)
    simp [hm, hd]
  · have hm : min d 4 = 4 := Nat.min_eq_right (by omega)
    simp only [hm, show ¬(4 < 4) by omega, ↓reduceIte]
    rw [← iter_period_mod2 stepR001 iterR001 iterR001_succ_out q.val (iterR001_period q) d (by omega)]

lemma evalDfaR_eq_lbDfaR (R : List (TokL × ℕ)) (hR : validR R = true) :
    (R.foldr (fun f q => dfaStep q (f.1, tagWordStackCount f.2)) 0).val =
      (lbDfaR (encGuardedHalf specR R)).val := by
  induction R with
  | nil => rfl
  | cons f rest ih =>
      rcases f with ⟨t, d⟩
      have hrest : validR rest = true := by
        cases rest with
        | nil => rfl
        | cons f2 r2 =>
            rcases f2 with ⟨t2, d2⟩
            cases t with
            | R0 =>
                cases t2 with
                | R0 => simp [validR] at hR
                | R1 => cases d with | zero => simpa [validR] using hR | succ _ => simp [validR] at hR
                | R001 => simpa [validR] using hR
            | R1 =>
                cases t2 with
                | R1 => simp [validR] at hR
                | R0 => simpa [validR] using hR
                | R001 => simpa [validR] using hR
            | R001 =>
                cases t2 with
                | R001 => simp [validR] at hR
                | R0 => simpa [validR] using hR
                | R1 => simpa [validR] using hR
      have ih' := ih hrest
      simp only [List.foldr_cons]
      have hval : (dfaStep (rest.foldr (fun f q => dfaStep q (f.1, tagWordStackCount f.2)) 0)
          (t, tagWordStackCount d)).val =
          dfaStepNat (rest.foldr (fun f q => dfaStep q (f.1, tagWordStackCount f.2)) 0).val
            (t, tagWordStackCount d) % 48 := rfl
      rw [hval, ih']
      cases t with
      | R1 =>
          rw [encR_R1, lbDfaR_pow1, dfaStep_R1_eq d (lbDfaR (encGuardedHalf specR rest))]
          exact Nat.mod_eq_of_lt (lt_trans (iterR1_lt46 (d + 1) _ (lbDfaR _).isLt) (by decide))
      | R001 =>
          rw [encR_R001, lbDfaR_pow001, dfaStep_R001_eq d (lbDfaR (encGuardedHalf specR rest))]
          exact Nat.mod_eq_of_lt (lt_trans (iterR001_lt46 (d + 1) _ (lbDfaR _).isLt) (by decide))
      | R0 =>
          have himg : d = 0 ∨ ∃ q0 : Fin 46, (lbDfaR (encGuardedHalf specR rest)).val = stepR001 q0.val := by
            cases d with
            | zero => exact Or.inl rfl
            | succ d' =>
                right
                cases rest with
                | nil => simp [validR] at hR
                | cons f2 r2 =>
                    rcases f2 with ⟨t2, d2⟩
                    cases t2 with
                    | R0 => simp [validR] at hR
                    | R1 => simp [validR] at hR
                    | R001 =>
                        refine ⟨lbDfaR (([(0 : Fin 2), 0, 1] ^ d2) +> encGuardedHalf specR r2), ?_⟩
                        rw [encR_R001, list_pow_succ_left, append_assoc_lb]
                        change (lbDfaR ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> _)))).val = _
                        rw [lbDfaR_zero_cons, lbDfaR_zero_cons, lbDfaR_one_cons]; rfl
          rw [encR_R0, lbDfaR_pow0, dfaStep_R0_eq d (lbDfaR (encGuardedHalf specR rest)) himg]
          exact Nat.mod_eq_of_lt (lt_trans (iterR0_lt46 (d + 1) _ (lbDfaR _).isLt) (by decide))

-- 105-state absorbing trie automaton for `LEAVES_53` (0..51 internal, 52..104 leaves)
def trieStep0Nat : ℕ → ℕ
  | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 52 | 4 => 8 | 5 => 76 | 6 => 11 | 7 => 13 | 8 => 60 | 9 => 16 | 10 => 17 | 11 => 91
  | 12 => 20 | 13 => 53 | 14 => 58 | 15 => 22 | 16 => 70 | 17 => 77 | 18 => 26 | 19 => 27 | 20 => 99 | 21 => 30 | 22 => 61 | 23 => 32
  | 24 => 33 | 25 => 34 | 26 => 85 | 27 => 92 | 28 => 97 | 29 => 38 | 30 => 54 | 31 => 62 | 32 => 64 | 33 => 71 | 34 => 78 | 35 => 43
  | 36 => 44 | 37 => 45 | 38 => 100 | 39 => 55 | 40 => 47 | 41 => 72 | 42 => 79 | 43 => 81 | 44 => 86 | 45 => 93 | 46 => 101 | 47 => 65
  | 48 => 82 | 49 => 87 | 50 => 94 | 51 => 66 | 52 => 52 | 53 => 53 | 54 => 54 | 55 => 55 | 56 => 56 | 57 => 57 | 58 => 58 | 59 => 59
  | 60 => 60 | 61 => 61 | 62 => 62 | 63 => 63 | 64 => 64 | 65 => 65 | 66 => 66 | 67 => 67 | 68 => 68 | 69 => 69 | 70 => 70 | 71 => 71
  | 72 => 72 | 73 => 73 | 74 => 74 | 75 => 75 | 76 => 76 | 77 => 77 | 78 => 78 | 79 => 79 | 80 => 80 | 81 => 81 | 82 => 82 | 83 => 83
  | 84 => 84 | 85 => 85 | 86 => 86 | 87 => 87 | 88 => 88 | 89 => 89 | 90 => 90 | 91 => 91 | 92 => 92 | 93 => 93 | 94 => 94 | 95 => 95
  | 96 => 96 | 97 => 97 | 98 => 98 | 99 => 99 | 100 => 100 | 101 => 101 | 102 => 102 | 103 => 103 | 104 => 104
  | _ => 52

def trieStep1Nat : ℕ → ℕ
  | 0 => 2 | 1 => 4 | 2 => 6 | 3 => 7 | 4 => 9 | 5 => 10 | 6 => 12 | 7 => 14 | 8 => 15 | 9 => 75 | 10 => 18 | 11 => 19
  | 12 => 104 | 13 => 21 | 14 => 59 | 15 => 23 | 16 => 24 | 17 => 25 | 18 => 90 | 19 => 28 | 20 => 29 | 21 => 57 | 22 => 31 | 23 => 69
  | 24 => 74 | 25 => 35 | 26 => 36 | 27 => 37 | 28 => 98 | 29 => 103 | 30 => 39 | 31 => 63 | 32 => 40 | 33 => 41 | 34 => 42 | 35 => 84
  | 36 => 89 | 37 => 96 | 38 => 46 | 39 => 56 | 40 => 68 | 41 => 73 | 42 => 80 | 43 => 48 | 44 => 49 | 45 => 50 | 46 => 102 | 47 => 51
  | 48 => 83 | 49 => 88 | 50 => 95 | 51 => 67 | 52 => 52 | 53 => 53 | 54 => 54 | 55 => 55 | 56 => 56 | 57 => 57 | 58 => 58 | 59 => 59
  | 60 => 60 | 61 => 61 | 62 => 62 | 63 => 63 | 64 => 64 | 65 => 65 | 66 => 66 | 67 => 67 | 68 => 68 | 69 => 69 | 70 => 70 | 71 => 71
  | 72 => 72 | 73 => 73 | 74 => 74 | 75 => 75 | 76 => 76 | 77 => 77 | 78 => 78 | 79 => 79 | 80 => 80 | 81 => 81 | 82 => 82 | 83 => 83
  | 84 => 84 | 85 => 85 | 86 => 86 | 87 => 87 | 88 => 88 | 89 => 89 | 90 => 90 | 91 => 91 | 92 => 92 | 93 => 93 | 94 => 94 | 95 => 95
  | 96 => 96 | 97 => 97 | 98 => 98 | 99 => 99 | 100 => 100 | 101 => 101 | 102 => 102 | 103 => 103 | 104 => 104
  | _ => 52

def trieDepthNat : ℕ → ℕ
  | 0 => 10 | 1 => 9 | 2 => 8 | 3 => 6 | 4 => 8 | 5 => 7 | 6 => 7 | 7 => 5 | 8 => 7 | 9 => 5 | 10 => 6 | 11 => 6
  | 12 => 5 | 13 => 4 | 14 => 1 | 15 => 6 | 16 => 4 | 17 => 5 | 18 => 5 | 19 => 5 | 20 => 4 | 21 => 3 | 22 => 2 | 23 => 5
  | 24 => 3 | 25 => 4 | 26 => 4 | 27 => 4 | 28 => 1 | 29 => 3 | 30 => 2 | 31 => 1 | 32 => 4 | 33 => 2 | 34 => 2 | 35 => 3
  | 36 => 3 | 37 => 3 | 38 => 2 | 39 => 1 | 40 => 3 | 41 => 1 | 42 => 1 | 43 => 2 | 44 => 2 | 45 => 2 | 46 => 1 | 47 => 2
  | 48 => 1 | 49 => 1 | 50 => 1 | 51 => 1 | 52 => 0 | 53 => 0 | 54 => 0 | 55 => 0 | 56 => 0 | 57 => 0 | 58 => 0 | 59 => 0
  | 60 => 0 | 61 => 0 | 62 => 0 | 63 => 0 | 64 => 0 | 65 => 0 | 66 => 0 | 67 => 0 | 68 => 0 | 69 => 0 | 70 => 0 | 71 => 0
  | 72 => 0 | 73 => 0 | 74 => 0 | 75 => 0 | 76 => 0 | 77 => 0 | 78 => 0 | 79 => 0 | 80 => 0 | 81 => 0 | 82 => 0 | 83 => 0
  | 84 => 0 | 85 => 0 | 86 => 0 | 87 => 0 | 88 => 0 | 89 => 0 | 90 => 0 | 91 => 0 | 92 => 0 | 93 => 0 | 94 => 0 | 95 => 0
  | 96 => 0 | 97 => 0 | 98 => 0 | 99 => 0 | 100 => 0 | 101 => 0 | 102 => 0 | 103 => 0 | 104 => 0
  | _ => 0

def trieStep (s : Fin 105) (b : Bool) : Fin 105 :=
  ⟨(if b then trieStep1Nat s.val else trieStep0Nat s.val) % 105, Nat.mod_lt _ (by decide)⟩

def trieRun (s : Fin 105) : List Bool → Fin 105
  | [] => s
  | b :: bs => trieRun (trieStep s b) bs

private lemma trieRun_append (s : Fin 105) (u v : List Bool) :
    trieRun s (u ++ v) = trieRun (trieRun s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => exact ih (trieStep s b)

private lemma trieStep_leaf : ∀ s : Fin 105, 52 ≤ s.val → ∀ b : Bool, trieStep s b = s := by decide

private lemma trieRun_leaf (s : Fin 105) (hs : 52 ≤ s.val) (bs : List Bool) :
    trieRun s bs = s := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [trieRun, trieStep_leaf s hs b, ih]

private lemma trieDepth_dec :
    ∀ s : Fin 105, s.val < 52 → ∀ b : Bool, trieDepthNat (trieStep s b).val < trieDepthNat s.val := by decide

private lemma trieDepth_zero_iff :
    ∀ s : Fin 105, trieDepthNat s.val = 0 → 52 ≤ s.val := by decide

private lemma trieRun_depth_le (s : Fin 105) (bs : List Bool) :
    trieDepthNat s.val ≤ bs.length → 52 ≤ (trieRun s bs).val := by
  induction bs generalizing s with
  | nil => intro h; exact trieDepth_zero_iff s (by simp only [List.length_nil] at h; omega)
  | cons b bs ih =>
      intro h
      by_cases hs : 52 ≤ s.val
      · rw [trieRun, trieStep_leaf s hs b, trieRun_leaf s hs bs]; exact hs
      · have hd := trieDepth_dec s (by omega) b
        exact ih (trieStep s b) (by simp only [List.length_cons] at h; omega)

private lemma trieRun_len10 (s : Fin 105) (bs : List Bool) (h : 10 ≤ bs.length) :
    52 ≤ (trieRun s bs).val := by
  have hd : ∀ x : Fin 105, trieDepthNat x.val ≤ 10 := by decide
  exact trieRun_depth_le s bs (le_trans (hd s) h)

private lemma trieRun_five_false :
    ∀ s : Fin 105, 52 ≤ (trieRun s [false, false, false, false, false]).val := by decide
private lemma trieRun_five_true :
    ∀ s : Fin 105, 52 ≤ (trieRun s [true, true, true, true, true]).val := by decide
private lemma trieRun_five_01 (s : Fin 105) :
    52 ≤ (trieRun s [false, true, false, true, false, true, false, true, false, true]).val :=
  trieRun_len10 s _ (by decide)
private lemma trieRun_four_011 (s : Fin 105) :
    52 ≤ (trieRun s [false, true, true, false, true, true, false, true, true, false, true, true]).val :=
  trieRun_len10 s _ (by decide)

def takeLB : ℕ → zB → List Bool
  | 0, _ => []
  | n + 1, z => bitToBool z.head :: takeLB n z.tail

private lemma takeLB_len (n : ℕ) (z : zB) : (takeLB n z).length = n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [takeLB, ih]

private lemma takeLB_cons (n : ℕ) (b : Fin 2) (z : zB) :
    takeLB (n + 1) (b >> z) = bitToBool b :: takeLB n z := by
  simp [takeLB, ListBlank.head_cons, ListBlank.tail_cons]

private lemma takeLB_default (n : ℕ) : takeLB n default = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [← zero_cons_default_lb, takeLB_cons, ih]; rfl

private lemma takeLB_append (n : ℕ) (u : List (Fin 2)) (z : zB) :
    takeLB n (u +> z) = (u.map bitToBool ++ takeLB n z).take n := by
  induction u generalizing n with
  | nil => simp [List.take_of_length_le (le_of_eq (takeLB_len n z))]
  | cons b u ih =>
      cases n with
      | zero => rfl
      | succ n' =>
          simp only [ListBlank.append, takeLB_cons, List.map_cons, List.cons_append, List.take_succ_cons]
          congr 1
          rw [ih n']
          -- take n' (u.map ++ takeLB n' z) = take n' (u.map ++ takeLB (n'+1) z)
          have hpre : ∀ (m : ℕ) (w : zB), (takeLB (m + 1) w).take m = takeLB m w := by
            intro m; induction m with
            | zero => intro _; rfl
            | succ m ihm => intro w; change bitToBool w.head :: (takeLB (m + 1) w.tail).take m = bitToBool w.head :: takeLB m w.tail; rw [ihm w.tail]
          rw [List.take_append, List.take_append]
          congr 1
          have hsub : n' - (u.map bitToBool).length ≤ n' := Nat.sub_le _ _
          have htak : ∀ (k : ℕ), k ≤ n' → (takeLB (n' + 1) z).take k = (takeLB n' z).take k := by
            intro k hk
            rw [← hpre n' z, List.take_take, Nat.min_eq_left hk]
          exact (htak _ hsub).symm

-- Bridge `leafBits` to `trieRun 0`!
private lemma leafBits_eq_trieRun10 :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
      leafBits [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] + 52 =
        (trieRun 0 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]).val := by decide

private lemma leafBits_eq_trieRun_pad (bs : List Bool) :
    leafBits bs + 52 = (trieRun 0 (bs ++ List.replicate 10 false)).val := by
  have h10 : ∀ (l : List Bool), l.length = 10 →
      ∀ (tl : List Bool), trieRun 0 (l ++ tl) = trieRun 0 l := by
    intro l hl tl
    rw [trieRun_append, trieRun_leaf _ (trieRun_len10 0 l (by omega))]
  -- Reduce to 10-element prefix of (bs ++ replicate 10 false)
  have hlen : 10 ≤ (bs ++ List.replicate 10 false).length := by simp
  have hsplit : bs ++ List.replicate 10 false =
      (bs ++ List.replicate 10 false).take 10 ++ (bs ++ List.replicate 10 false).drop 10 :=
    (List.take_append_drop 10 _).symm
  have hlen10 : ((bs ++ List.replicate 10 false).take 10).length = 10 := by
    rw [List.length_take, Nat.min_eq_left hlen]
  -- Also leafBits bs = leafBits ((bs ++ replicate 10 false).take 10)
  have hlb : ∀ (xs : List Bool), leafBits xs = leafBits ((xs ++ List.replicate 10 false).take 10) := by
    intro xs
    rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · rfl
    · cases a0 <;> rfl
    · cases a0 <;> cases a1 <;> rfl
    · cases a0 <;> cases a1 <;> cases a2 <;> rfl
    · cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> rfl
    · cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> rfl
    · cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> rfl
    · cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases a6 <;> rfl
    · cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases a6 <;> cases a7 <;> rfl
    · cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases a6 <;> cases a7 <;> cases a8 <;> rfl
    · cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases a6 <;> cases a7 <;> cases a8 <;> cases a9 <;> rfl
  rw [hlb bs, hsplit, h10 _ hlen10]
  generalize hq : (bs ++ List.replicate 10 false).take 10 = l at hlen10 ⊢
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hlen10
  · simp at hlen10
  · simp at hlen10
  · simp at hlen10
  · simp at hlen10
  · simp at hlen10
  · simp at hlen10
  · simp at hlen10
  · simp at hlen10
  · simp at hlen10
  · have hr : rest = [] := by simpa using hlen10
    subst hr
    exact leafBits_eq_trieRun10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9

def leafLB (l : zB) : Fin 53 :=
  ⟨leafBits (takeLB 10 l) % 53, Nat.mod_lt _ (by decide)⟩

private lemma leafBits_lt53 (bs : List Bool) : leafBits bs < 53 := by
  have h := leafBits_eq_trieRun_pad bs
  have hlt := (trieRun 0 (bs ++ List.replicate 10 false)).isLt
  omega

private lemma leafLB_val (l : zB) : (leafLB l).val = leafBits (takeLB 10 l) :=
  Nat.mod_eq_of_lt (leafBits_lt53 _)

private lemma leafLB_trie (l : zB) : (leafLB l).val + 52 = (trieRun 0 (takeLB 10 l)).val := by
  rw [leafLB_val, leafBits_eq_trieRun_pad, trieRun_append,
      trieRun_leaf _ (trieRun_len10 0 (takeLB 10 l) (by rw [takeLB_len]))]

-- Frame-by-frame clamping & 2+2 factored proof of `leafOfTagL_eq_leafLB`
def bitsOfFrameL (f : TokR × ℕ) : List Bool :=
  ((specL.word f.1) ^ (f.2 + 1)).map bitToBool

def bitsOfListL : List (TokR × ℕ) → List Bool
  | [] => []
  | f :: rest => bitsOfFrameL f ++ bitsOfListL rest

private lemma takeLB_encL (L : List (TokR × ℕ)) :
    takeLB 10 (encGuardedHalf specL L) = (bitsOfListL L ++ List.replicate 10 false).take 10 := by
  induction L with
  | nil => simp [encL_nil, takeLB_default, bitsOfListL]
  | cons f rest ih =>
      rcases f with ⟨t, d⟩
      have he : encGuardedHalf specL ((t, d) :: rest) =
          ((specL.word t) ^ (d + 1)) +> encGuardedHalf specL rest := by
        cases t <;> simp [encGuardedHalf, specL]
      rw [he, takeLB_append, ih]
      simp only [bitsOfListL, bitsOfFrameL, List.append_assoc]
      conv_lhs => rw [List.take_append]
      conv_rhs => rw [List.take_append]
      congr 1
      rw [List.take_take, Nat.min_eq_left (Nat.sub_le _ _)]

private lemma trieRun_clamp_frame (s : Fin 105) (t : TokR) (d : ℕ) (rest : List Bool) :
    trieRun s (bitsOfFrameL (t, d) ++ rest) =
      trieRun s (tagFrameBitsL (t, tagWordStackCount d) ++ rest) := by
  by_cases hd : d < 4
  · have hm : min d 4 = d := Nat.min_eq_left (by omega)
    have hEq : bitsOfFrameL (t, d) = tagFrameBitsL (t, tagWordStackCount d) := by
      cases t <;> (
        simp only [bitsOfFrameL, tagFrameBitsL, tagWordStackCount, specL, hm]
        match d with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | 3 => rfl
        | _ + 4 => omega)
    rw [hEq]
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 4 := ⟨d - 4, by omega⟩
    have hpa : ∀ (w : List (Fin 2)) (a b : ℕ), w ^ (a + b) = w ^ a ++ w ^ b := by
      intro w a b
      induction a with
      | zero => simp [list_pow_zero]
      | succ a iha => rw [Nat.succ_add, list_pow_succ_left, list_pow_succ_left, iha, List.append_assoc]
    cases t with
    | L0 =>
        have h1 : bitsOfFrameL (.L0, m + 4) =
            [false, false, false, false, false] ++ ((specL.word .L0) ^ m).map bitToBool := by
          rw [bitsOfFrameL, show m + 4 + 1 = 5 + m by omega, hpa, List.map_append]; rfl
        have h2 : tagFrameBitsL (.L0, tagWordStackCount (m + 4)) = [false, false, false, false, false] := by
          simp [tagFrameBitsL, tagWordStackCount]
        rw [h1, h2, List.append_assoc]
        conv_lhs => rw [trieRun_append]
        conv_rhs => rw [trieRun_append]
        rw [trieRun_leaf _ (trieRun_five_false s), trieRun_leaf _ (trieRun_five_false s)]
    | L1 =>
        have h1 : bitsOfFrameL (.L1, m + 4) =
            [true, true, true, true, true] ++ ((specL.word .L1) ^ m).map bitToBool := by
          rw [bitsOfFrameL, show m + 4 + 1 = 5 + m by omega, hpa, List.map_append]; rfl
        have h2 : tagFrameBitsL (.L1, tagWordStackCount (m + 4)) = [true, true, true, true, true] := by
          simp [tagFrameBitsL, tagWordStackCount]
        rw [h1, h2, List.append_assoc]
        conv_lhs => rw [trieRun_append]
        conv_rhs => rw [trieRun_append]
        rw [trieRun_leaf _ (trieRun_five_true s), trieRun_leaf _ (trieRun_five_true s)]
    | L01 =>
        have h1 : bitsOfFrameL (.L01, m + 4) =
            [false, true, false, true, false, true, false, true, false, true] ++ ((specL.word .L01) ^ m).map bitToBool := by
          rw [bitsOfFrameL, show m + 4 + 1 = 5 + m by omega, hpa, List.map_append]; rfl
        have h2 : tagFrameBitsL (.L01, tagWordStackCount (m + 4)) =
            [false, true, false, true, false, true, false, true, false, true] := by
          simp [tagFrameBitsL, tagWordStackCount]
        rw [h1, h2, List.append_assoc]
        conv_lhs => rw [trieRun_append]
        conv_rhs => rw [trieRun_append]
        rw [trieRun_leaf _ (trieRun_five_01 s), trieRun_leaf _ (trieRun_five_01 s)]
    | L011 =>
        have h1 : bitsOfFrameL (.L011, m + 4) =
            [false, true, true, false, true, true, false, true, true, false, true, true] ++
              ((specL.word .L011) ^ (m + 1)).map bitToBool := by
          rw [bitsOfFrameL, show m + 4 + 1 = 4 + (m + 1) by omega, hpa, List.map_append]; rfl
        have h2 : tagFrameBitsL (.L011, tagWordStackCount (m + 4)) =
            [false, true, true, false, true, true, false, true, true, false, true, true] := by
          simp [tagFrameBitsL, tagWordStackCount]
        rw [h1, h2, List.append_assoc]
        conv_lhs => rw [trieRun_append]
        conv_rhs => rw [trieRun_append]
        rw [trieRun_leaf _ (trieRun_four_011 s), trieRun_leaf _ (trieRun_four_011 s)]

def validPairL (t1 t2 : TokR) : Bool :=
  match t1, t2 with
  | .L0, .L0 => false | .L0, .L1 => false
  | .L1, .L1 => false
  | .L01, .L01 => false | .L01, .L1 => false
  | .L011, .L011 => false
  | _, _ => true

def reach1List : TokR → List (Fin 105)
  | .L0 => [⟨1, by decide⟩, ⟨3, by decide⟩]
  | .L1 => [⟨2, by decide⟩, ⟨6, by decide⟩, ⟨12, by decide⟩]
  | .L01 => [⟨4, by decide⟩, ⟨15, by decide⟩, ⟨31, by decide⟩]
  | .L011 => [⟨9, by decide⟩]

def reach2List : TokR → List (Fin 105)
  | .L0 => [⟨5, by decide⟩, ⟨8, by decide⟩, ⟨11, by decide⟩, ⟨16, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩]
  | .L1 => []
  | .L01 => [⟨7, by decide⟩, ⟨10, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨24, by decide⟩, ⟨25, by decide⟩, ⟨29, by decide⟩, ⟨37, by decide⟩, ⟨39, by decide⟩, ⟨41, by decide⟩, ⟨42, by decide⟩, ⟨46, by decide⟩, ⟨50, by decide⟩]
  | .L011 => [⟨14, by decide⟩, ⟨18, by decide⟩, ⟨23, by decide⟩, ⟨28, by decide⟩]

def reach3List : TokR → List (Fin 105)
  | .L0 => [⟨13, by decide⟩, ⟨17, by decide⟩, ⟨26, by decide⟩, ⟨27, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩, ⟨34, by decide⟩, ⟨38, by decide⟩, ⟨45, by decide⟩]
  | .L1 => []
  | .L01 => [⟨36, by decide⟩, ⟨40, by decide⟩, ⟨49, by decide⟩, ⟨51, by decide⟩]
  | .L011 => [⟨35, by decide⟩]

def isReach (ls : List (Fin 105)) (s : Fin 105) : Bool :=
  decide (52 ≤ s.val) || ls.any (fun x => x == s)

private lemma reach1_ok (t1 : TokR) :
    ∀ d1 : Fin 5, isReach (reach1List t1) (trieRun 0 (tagFrameBitsL (t1, (d1, false)))) = true := by
  cases t1 <;> decide

private lemma reach2_ok_list (t1 t2 : TokR) :
    validPairL t1 t2 = true →
      (reach1List t1).all (fun s =>
        ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] : List (Fin 5)).all (fun d2 =>
          isReach (reach2List t2) (trieRun s (tagFrameBitsL (t2, (d2, false)))))) = true := by
  cases t1 <;> cases t2 <;> decide

private lemma reach3_ok_list (t2 t3 : TokR) :
    validPairL t2 t3 = true →
      (reach2List t2).all (fun s =>
        ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] : List (Fin 5)).all (fun d3 =>
          isReach (reach3List t3) (trieRun s (tagFrameBitsL (t3, (d3, false)))))) = true := by
  cases t2 <;> cases t3 <;> decide

private lemma reach4_ok_list (t3 t4 : TokR) :
    validPairL t3 t4 = true →
      (reach3List t3).all (fun s =>
        ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] : List (Fin 5)).all (fun d4 =>
          let s' := trieRun s (tagFrameBitsL (t4, (d4, false)))
          decide (52 ≤ (if t4 == .L0 || t4 == .L01 then trieStep s' false else s').val))) = true := by
  cases t3 <;> cases t4 <;> decide

private lemma mem_fin5 (d : Fin 5) :
    d ∈ ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] : List (Fin 5)) := by
  rcases d with ⟨v, hv⟩
  match v with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | 4 => simp
  | _ + 5 => omega

private lemma isReach_elim {ls : List (Fin 105)} {s : Fin 105} (h : isReach ls s = true) :
    52 ≤ s.val ∨ s ∈ ls := by
  simp only [isReach, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h
  rcases h with h1 | ⟨x, hx, rfl⟩
  · exact Or.inl h1
  · exact Or.inr hx

private lemma reach_step_next (t1 t2 : TokR) (s : Fin 105) (d2 : Fin 5)
    (hs : isReach (reach1List t1) s = true) (hp : validPairL t1 t2 = true) :
    isReach (reach2List t2) (trieRun s (tagFrameBitsL (t2, (d2, false)))) = true := by
  rcases isReach_elim hs with hge | hmem
  · rw [trieRun_leaf s hge]; simp [isReach, hge]
  · exact List.all_eq_true.mp (List.all_eq_true.mp (reach2_ok_list t1 t2 hp) s hmem) d2 (mem_fin5 d2)

private lemma reach_step_next3 (t2 t3 : TokR) (s : Fin 105) (d3 : Fin 5)
    (hs : isReach (reach2List t2) s = true) (hp : validPairL t2 t3 = true) :
    isReach (reach3List t3) (trieRun s (tagFrameBitsL (t3, (d3, false)))) = true := by
  rcases isReach_elim hs with hge | hmem
  · rw [trieRun_leaf s hge]; simp [isReach, hge]
  · exact List.all_eq_true.mp (List.all_eq_true.mp (reach3_ok_list t2 t3 hp) s hmem) d3 (mem_fin5 d3)

private lemma reach_finish4 (t3 t4 : TokR) (s : Fin 105) (d4 : Fin 5)
    (hs : isReach (reach3List t3) s = true) (hp : validPairL t3 t4 = true) :
    let s' := trieRun s (tagFrameBitsL (t4, (d4, false)))
    52 ≤ (if t4 == .L0 || t4 == .L01 then trieStep s' false else s').val := by
  rcases isReach_elim hs with hge | hmem
  · dsimp only
    rw [trieRun_leaf s hge]
    split
    · rw [trieStep_leaf s hge]; exact hge
    · exact hge
  · exact of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp (reach4_ok_list t3 t4 hp) s hmem) d4 (mem_fin5 d4))

private lemma tagFrameBitsL_eq_false (t : TokR) (d : ℕ) :
    tagFrameBitsL (t, tagWordStackCount d) = tagFrameBitsL (t, ((tagWordStackCount d).1, false)) := by
  cases t <;> rfl

private lemma validL_pair_of_cons (t1 t2 : TokR) (d1 d2 : ℕ) (rest : List (TokR × ℕ))
    (h : validL ((t1, d1) :: (t2, d2) :: rest) = true) :
    validPairL t1 t2 = true ∧ validL ((t2, d2) :: rest) = true := by
  cases t1 <;> cases t2 <;> simp [validL, validPairL] at h ⊢ <;> exact h

private lemma bitsOfListL_starts_false_after_L0_L01 (t4 : TokR) (d4 : ℕ) (rest : List (TokR × ℕ))
    (ht4 : t4 = .L0 ∨ t4 = .L01) (h : validL ((t4, d4) :: rest) = true) :
    ∃ tl, bitsOfListL rest ++ List.replicate 10 false = false :: tl := by
  cases rest with
  | nil => exact ⟨List.replicate 9 false, rfl⟩
  | cons f5 r5 =>
      rcases f5 with ⟨t5, d5⟩
      have hp := (validL_pair_of_cons t4 t5 d4 d5 r5 h).1
      rcases ht4 with rfl | rfl
      · cases t5 with
        | L0 => simp [validPairL] at hp
        | L1 => simp [validPairL] at hp
        | L01 => exact ⟨_, rfl⟩
        | L011 => exact ⟨_, rfl⟩
      · cases t5 with
        | L0 => exact ⟨_, rfl⟩
        | L1 => simp [validPairL] at hp
        | L01 => simp [validPairL] at hp
        | L011 => exact ⟨_, rfl⟩

lemma leafOfTagL_eq_leafLB (L : List (TokR × ℕ)) (hL : validL L = true) (hm : Bool) :
    leafOfTagL ((L.take 4).map fun f => (f.1, tagWordStackCount f.2)) hm =
      (leafLB (encGuardedHalf specL L)).val := by
  suffices h : leafOfTagL ((L.take 4).map fun f => (f.1, tagWordStackCount f.2)) hm + 52 =
      (leafLB (encGuardedHalf specL L)).val + 52 by omega
  rw [leafLB_trie, takeLB_encL]
  have h10 : ∀ xs : List Bool, 10 ≤ xs.length → trieRun 0 (xs.take 10) = trieRun 0 xs := by
    intro xs hlen
    have hs : xs = xs.take 10 ++ xs.drop 10 := (List.take_append_drop 10 xs).symm
    conv_rhs => rw [hs, trieRun_append]
    rw [trieRun_leaf _ (trieRun_len10 0 (xs.take 10) (by rw [List.length_take]; omega))]
  rw [h10 _ (by simp)]
  simp only [leafOfTagL]
  rw [leafBits_eq_trieRun_pad]
  congr 1
  rcases L with _ | ⟨⟨t1, d1⟩, _ | ⟨⟨t2, d2⟩, _ | ⟨⟨t3, d3⟩, _ | ⟨⟨t4, d4⟩, rest⟩⟩⟩⟩
  · rfl
  · simp only [List.take, List.map, bitsOfTagL, bitsOfListL, List.append_nil]
    exact (trieRun_clamp_frame 0 t1 d1 _).symm
  · simp only [List.take, List.map, bitsOfTagL, bitsOfListL, List.append_nil, List.append_assoc]
    conv_rhs => rw [trieRun_clamp_frame, trieRun_append, trieRun_clamp_frame, ← trieRun_append]
  · simp only [List.take, List.map, bitsOfTagL, bitsOfListL, List.append_nil, List.append_assoc]
    conv_rhs => rw [trieRun_clamp_frame, trieRun_append, trieRun_clamp_frame, trieRun_append,
        trieRun_clamp_frame, ← trieRun_append, ← trieRun_append]
  · simp only [List.take, List.map, bitsOfTagL, bitsOfListL, List.append_nil, List.append_assoc]
    conv_rhs => rw [trieRun_clamp_frame, trieRun_append, trieRun_clamp_frame, trieRun_append,
        trieRun_clamp_frame, trieRun_append, trieRun_clamp_frame,
        ← trieRun_append, ← trieRun_append, ← trieRun_append]
    have hp12 := validL_pair_of_cons t1 t2 d1 d2 _ hL
    have hp23 := validL_pair_of_cons t2 t3 d2 d3 _ hp12.2
    have hp34 := validL_pair_of_cons t3 t4 d3 d4 _ hp23.2
    rw [tagFrameBitsL_eq_false t1 d1, tagFrameBitsL_eq_false t2 d2,
        tagFrameBitsL_eq_false t3 d3, tagFrameBitsL_eq_false t4 d4]
    rw [trieRun_append, trieRun_append, trieRun_append, trieRun_append,
        trieRun_append, trieRun_append, trieRun_append, trieRun_append]
    set s1 := trieRun 0 (tagFrameBitsL (t1, ((tagWordStackCount d1).1, false)))
    set s2 := trieRun s1 (tagFrameBitsL (t2, ((tagWordStackCount d2).1, false)))
    set s3 := trieRun s2 (tagFrameBitsL (t3, ((tagWordStackCount d3).1, false)))
    set s4 := trieRun s3 (tagFrameBitsL (t4, ((tagWordStackCount d4).1, false)))
    have hr1 : isReach (reach1List t1) s1 = true := reach1_ok t1 _
    have hr2 : isReach (reach2List t2) s2 = true := reach_step_next t1 t2 s1 _ hr1 hp12.1
    have hr3 : isReach (reach3List t3) s3 = true := reach_step_next3 t2 t3 s2 _ hr2 hp23.1
    have hfin : 52 ≤ (if t4 == .L0 || t4 == .L01 then trieStep s4 false else s4).val :=
      reach_finish4 t3 t4 s3 _ hr3 hp34.1
    by_cases ht4 : t4 = .L0 ∨ t4 = .L01
    · have hcond : (t4 == .L0 || t4 == .L01) = true := by rcases ht4 with rfl | rfl <;> rfl
      rw [if_pos hcond] at hfin
      obtain ⟨tl, htl⟩ := bitsOfListL_starts_false_after_L0_L01 t4 d4 rest ht4 hp34.2
      rw [htl]
      have hrep : List.replicate 10 false = false :: List.replicate 9 false := rfl
      rw [hrep, trieRun, trieRun, trieRun_leaf _ hfin, trieRun_leaf _ hfin]
    · have hcond : (t4 == .L0 || t4 == .L01) = false := by
        cases t4 <;> simp_all
      rw [hcond] at hfin
      simp only [Bool.false_eq_true, ↓reduceIte] at hfin
      rw [trieRun_leaf s4 hfin, trieRun_leaf s4 hfin]

-- ============================================================================
-- Section 2: Raw-TM 1-Step Invariance (`step_preserves_dirInv`) & Equivalence
-- ============================================================================

def rawMaskLo : ℕ → ℕ
  | 0 => 6253 | 1 => 6253 | 2 => 2243949 | 3 => 2243949 | 4 => 530541 | 5 => 2243949 | 6 => 2243949 | 7 => 42 | 8 => 4206 | 9 => 42 | 10 => 1048618 | 11 => 42
  | 12 => 164139 | 13 => 298 | 14 => 33067 | 15 => 41259 | 16 => 131370 | 17 => 1 | 18 => 0 | 19 => 16434 | 20 => 344626 | 21 => 344626 | 22 => 34 | 23 => 1048634
  | 24 => 1048634 | 25 => 1048762 | 26 => 1114674 | 27 => 1376826 | 28 => 1049146 | 29 => 1114810 | 30 => 1049274 | 31 => 1131066 | 32 => 1049274 | 33 => 1310778 | 34 => 3150975 | 35 => 5197
  | 36 => 3290495 | 37 => 131340 | 38 => 662861 | 39 => 662861 | 40 => 131336 | 41 => 139529 | 42 => 139528 | 43 => 139597 | 44 => 139528 | 45 => 164105 | 46 => 165165 | 47 => 1748991
  | 48 => 165165 | 49 => 1131199 | 50 => 1136383 | 51 => 1557311 | 52 => 1393471 | 53 => 1431551 | 54 => 1398783 | 55 => 1434431 | 56 => 1398783 | 57 => 1398783 | 58 => 344638 | 59 => 1393214
  | 60 => 4 | 61 => 530509 | 62 => 76 | 63 => 526413 | 64 => 527437 | 65 => 4164 | 66 => 4172 | 67 => 5196 | 68 => 5196 | 69 => 6221 | 70 => 6383 | 71 => 3292671
  | 72 => 3292671 | 73 => 530671 | 74 => 3293183 | 75 => 3293183 | 76 => 1748991 | 77 => 703855 | 78 => 1753087 | 79 => 1818623 | 80 => 703855 | 81 => 2 | 82 => 42 | 83 => 1188863
  | 84 => 131371 | 85 => 1715199
  | _ => 0

def rawMaskHi : ℕ → ℕ
  | 0 => 1572945 | 1 => 1572932 | 2 => 3670085 | 3 => 3670084 | 4 => 1572933 | 5 => 3672132 | 6 => 3673156 | 7 => 524322 | 8 => 1572932 | 9 => 524290 | 10 => 4718594 | 11 => 557088
  | 12 => 561312 | 13 => 557088 | 14 => 561312 | 15 => 2658464 | 16 => 558112 | 17 => 0 | 18 => 0 | 19 => 4358176 | 20 => 4358176 | 21 => 4620320 | 22 => 4194336 | 23 => 4227104
  | 24 => 4194336 | 25 => 4718624 | 26 => 4227104 | 27 => 4194336 | 28 => 4194336 | 29 => 4718624 | 30 => 4718624 | 31 => 4194336 | 32 => 4718632 | 33 => 4194336 | 34 => 5242916 | 35 => 1048580
  | 36 => 7340068 | 37 => 3154944 | 38 => 3154960 | 39 => 3171344 | 40 => 2097152 | 41 => 2098176 | 42 => 2097152 | 43 => 2098432 | 44 => 2162688 | 45 => 2109952 | 46 => 3154944 | 47 => 7907120
  | 48 => 3155584 | 49 => 4882464 | 50 => 5931040 | 51 => 4886688 | 52 => 4882464 | 53 => 5935264 | 54 => 5931040 | 55 => 6983840 | 56 => 5931048 | 57 => 5931052 | 58 => 4620320 | 59 => 5144608
  | 60 => 0 | 61 => 16 | 62 => 0 | 63 => 16 | 64 => 1048592 | 65 => 4 | 66 => 1048576 | 67 => 1048576 | 68 => 1050624 | 69 => 1048657 | 70 => 5767268 | 71 => 7864421
  | 72 => 7864420 | 73 => 5767269 | 74 => 7899236 | 75 => 7900260 | 76 => 7906608 | 77 => 7972144 | 78 => 7972144 | 79 => 7972144 | 80 => 7988528 | 81 => 4194336 | 82 => 4194336 | 83 => 6849568
  | 84 => 6849568 | 85 => 6849840
  | _ => 0

def rawHasBit (rowId : ℕ) (q : Fin 46) : Bool :=
  if q.val < 23 then ((rawMaskLo rowId) / (pow2_23 q.val)) % 2 == 1
  else ((rawMaskHi rowId) / (pow2_23 (q.val - 23))) % 2 == 1

def rawRowId (q : Fin 6) (d : Bool) (lf : Fin 53) : ℕ :=
  match q.val, d with
  | 0, false => match lf.val with
      | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6 | 8 => 7 | 9 => 7 | 10 => 7
      | 11 => 7 | 12 => 7 | 13 => 7 | 14 => 7 | 15 => 7 | 16 => 7 | 17 => 7 | 18 => 8 | 19 => 8 | 20 => 9 | 21 => 8
      | 22 => 10 | 23 => 8 | 24 => 11 | 25 => 12 | 26 => 12 | 27 => 12 | 28 => 12 | 29 => 12 | 30 => 12 | 31 => 12 | 32 => 12
      | 33 => 13 | 34 => 13 | 35 => 14 | 36 => 13 | 37 => 15 | 38 => 13 | 39 => 16 | 40 => 16 | 41 => 16 | 42 => 16 | 43 => 16
      | 44 => 16 | 45 => 16 | 46 => 16 | 47 => 16 | 48 => 16 | 49 => 16 | 50 => 16 | 51 => 16 | 52 => 16
      | _ => 0
  | 0, true => match lf.val with
      | 0 => 17 | 1 => 18 | 2 => 18 | 3 => 18 | 4 => 18 | 5 => 18 | 6 => 18 | 7 => 18 | 8 => 18 | 9 => 18 | 10 => 18
      | 11 => 18 | 12 => 18 | 13 => 18 | 14 => 18 | 15 => 18 | 16 => 18 | 17 => 18 | 18 => 18 | 19 => 18 | 20 => 18 | 21 => 18
      | 22 => 18 | 23 => 18 | 24 => 18 | 25 => 18 | 26 => 18 | 27 => 18 | 28 => 18 | 29 => 18 | 30 => 18 | 31 => 18 | 32 => 18
      | 33 => 18 | 34 => 18 | 35 => 18 | 36 => 18 | 37 => 18 | 38 => 18 | 39 => 18 | 40 => 18 | 41 => 18 | 42 => 18 | 43 => 18
      | 44 => 18 | 45 => 18 | 46 => 18 | 47 => 18 | 48 => 18 | 49 => 18 | 50 => 18 | 51 => 18 | 52 => 18
      | _ => 0
  | 1, false => match lf.val with
      | 0 => 19 | 1 => 19 | 2 => 19 | 3 => 19 | 4 => 19 | 5 => 19 | 6 => 19 | 7 => 19 | 8 => 20 | 9 => 20 | 10 => 20
      | 11 => 20 | 12 => 20 | 13 => 20 | 14 => 20 | 15 => 20 | 16 => 20 | 17 => 20 | 18 => 21 | 19 => 21 | 20 => 21 | 21 => 21
      | 22 => 21 | 23 => 21 | 24 => 22 | 25 => 22 | 26 => 23 | 27 => 23 | 28 => 23 | 29 => 24 | 30 => 24 | 31 => 25 | 32 => 24
      | 33 => 26 | 34 => 26 | 35 => 26 | 36 => 26 | 37 => 26 | 38 => 26 | 39 => 27 | 40 => 28 | 41 => 28 | 42 => 29 | 43 => 30
      | 44 => 31 | 45 => 30 | 46 => 32 | 47 => 33 | 48 => 33 | 49 => 33 | 50 => 33 | 51 => 33 | 52 => 33
      | _ => 0
  | 1, true => match lf.val with
      | 0 => 18 | 1 => 18 | 2 => 18 | 3 => 18 | 4 => 18 | 5 => 18 | 6 => 18 | 7 => 18 | 8 => 18 | 9 => 34 | 10 => 34
      | 11 => 34 | 12 => 35 | 13 => 35 | 14 => 34 | 15 => 35 | 16 => 36 | 17 => 35 | 18 => 18 | 19 => 18 | 20 => 18 | 21 => 18
      | 22 => 18 | 23 => 18 | 24 => 0 | 25 => 1 | 26 => 1 | 27 => 2 | 28 => 3 | 29 => 4 | 30 => 4 | 31 => 4 | 32 => 4
      | 33 => 5 | 34 => 5 | 35 => 5 | 36 => 5 | 37 => 5 | 38 => 6 | 39 => 7 | 40 => 7 | 41 => 7 | 42 => 7 | 43 => 7
      | 44 => 7 | 45 => 7 | 46 => 7 | 47 => 8 | 48 => 8 | 49 => 9 | 50 => 8 | 51 => 10 | 52 => 8
      | _ => 0
  | 2, false => match lf.val with
      | 0 => 37 | 1 => 38 | 2 => 38 | 3 => 38 | 4 => 38 | 5 => 38 | 6 => 39 | 7 => 39 | 8 => 40 | 9 => 40 | 10 => 41
      | 11 => 42 | 12 => 43 | 13 => 43 | 14 => 43 | 15 => 43 | 16 => 43 | 17 => 43 | 18 => 42 | 19 => 42 | 20 => 42 | 21 => 42
      | 22 => 42 | 23 => 44 | 24 => 45 | 25 => 45 | 26 => 45 | 27 => 45 | 28 => 45 | 29 => 45 | 30 => 45 | 31 => 45 | 32 => 45
      | 33 => 45 | 34 => 45 | 35 => 45 | 36 => 45 | 37 => 45 | 38 => 45 | 39 => 46 | 40 => 46 | 41 => 47 | 42 => 47 | 43 => 47
      | 44 => 46 | 45 => 48 | 46 => 48 | 47 => 46 | 48 => 46 | 49 => 46 | 50 => 46 | 51 => 46 | 52 => 46
      | _ => 0
  | 2, true => match lf.val with
      | 0 => 18 | 1 => 18 | 2 => 18 | 3 => 18 | 4 => 18 | 5 => 18 | 6 => 18 | 7 => 18 | 8 => 18 | 9 => 18 | 10 => 18
      | 11 => 18 | 12 => 18 | 13 => 18 | 14 => 18 | 15 => 18 | 16 => 18 | 17 => 18 | 18 => 18 | 19 => 18 | 20 => 18 | 21 => 18
      | 22 => 18 | 23 => 18 | 24 => 19 | 25 => 19 | 26 => 49 | 27 => 49 | 28 => 49 | 29 => 49 | 30 => 49 | 31 => 50 | 32 => 49
      | 33 => 19 | 34 => 19 | 35 => 19 | 36 => 19 | 37 => 19 | 38 => 19 | 39 => 51 | 40 => 52 | 41 => 52 | 42 => 53 | 43 => 54
      | 44 => 55 | 45 => 56 | 46 => 57 | 47 => 58 | 48 => 58 | 49 => 58 | 50 => 58 | 51 => 58 | 52 => 59
      | _ => 0
  | 3, false => match lf.val with
      | 0 => 60 | 1 => 60 | 2 => 60 | 3 => 60 | 4 => 60 | 5 => 60 | 6 => 60 | 7 => 60 | 8 => 60 | 9 => 61 | 10 => 61
      | 11 => 61 | 12 => 62 | 13 => 62 | 14 => 63 | 15 => 62 | 16 => 64 | 17 => 62 | 18 => 65 | 19 => 65 | 20 => 65 | 21 => 65
      | 22 => 65 | 23 => 65 | 24 => 8 | 25 => 66 | 26 => 66 | 27 => 35 | 28 => 67 | 29 => 34 | 30 => 34 | 31 => 34 | 32 => 34
      | 33 => 67 | 34 => 67 | 35 => 67 | 36 => 67 | 37 => 67 | 38 => 68 | 39 => 69 | 40 => 69 | 41 => 69 | 42 => 69 | 43 => 69
      | 44 => 69 | 45 => 69 | 46 => 69 | 47 => 1 | 48 => 1 | 49 => 2 | 50 => 1 | 51 => 4 | 52 => 1
      | _ => 0
  | 3, true => match lf.val with
      | 0 => 69 | 1 => 70 | 2 => 70 | 3 => 71 | 4 => 72 | 5 => 73 | 6 => 74 | 7 => 75 | 8 => 18 | 9 => 18 | 10 => 18
      | 11 => 18 | 12 => 18 | 13 => 18 | 14 => 18 | 15 => 18 | 16 => 18 | 17 => 18 | 18 => 18 | 19 => 18 | 20 => 18 | 21 => 18
      | 22 => 18 | 23 => 18 | 24 => 18 | 25 => 18 | 26 => 18 | 27 => 18 | 28 => 18 | 29 => 18 | 30 => 18 | 31 => 18 | 32 => 18
      | 33 => 18 | 34 => 18 | 35 => 18 | 36 => 18 | 37 => 18 | 38 => 18 | 39 => 18 | 40 => 18 | 41 => 18 | 42 => 18 | 43 => 18
      | 44 => 18 | 45 => 18 | 46 => 18 | 47 => 18 | 48 => 18 | 49 => 18 | 50 => 18 | 51 => 18 | 52 => 18
      | _ => 0
  | 4, false => match lf.val with
      | 0 => 18 | 1 => 18 | 2 => 18 | 3 => 18 | 4 => 18 | 5 => 18 | 6 => 18 | 7 => 18 | 8 => 18 | 9 => 18 | 10 => 18
      | 11 => 18 | 12 => 18 | 13 => 18 | 14 => 18 | 15 => 18 | 16 => 18 | 17 => 18 | 18 => 18 | 19 => 18 | 20 => 18 | 21 => 18
      | 22 => 18 | 23 => 18 | 24 => 18 | 25 => 18 | 26 => 18 | 27 => 18 | 28 => 18 | 29 => 18 | 30 => 18 | 31 => 18 | 32 => 18
      | 33 => 18 | 34 => 18 | 35 => 18 | 36 => 18 | 37 => 18 | 38 => 18 | 39 => 18 | 40 => 18 | 41 => 18 | 42 => 18 | 43 => 18
      | 44 => 18 | 45 => 18 | 46 => 18 | 47 => 18 | 48 => 18 | 49 => 18 | 50 => 18 | 51 => 18 | 52 => 18
      | _ => 0
  | 4, true => match lf.val with
      | 0 => 45 | 1 => 45 | 2 => 45 | 3 => 45 | 4 => 45 | 5 => 45 | 6 => 45 | 7 => 45 | 8 => 46 | 9 => 46 | 10 => 47
      | 11 => 76 | 12 => 48 | 13 => 48 | 14 => 48 | 15 => 48 | 16 => 48 | 17 => 48 | 18 => 77 | 19 => 77 | 20 => 78 | 21 => 77
      | 22 => 79 | 23 => 80 | 24 => 18 | 25 => 18 | 26 => 18 | 27 => 18 | 28 => 18 | 29 => 18 | 30 => 18 | 31 => 18 | 32 => 18
      | 33 => 18 | 34 => 18 | 35 => 18 | 36 => 18 | 37 => 18 | 38 => 18 | 39 => 18 | 40 => 18 | 41 => 18 | 42 => 18 | 43 => 18
      | 44 => 18 | 45 => 18 | 46 => 18 | 47 => 18 | 48 => 18 | 49 => 18 | 50 => 18 | 51 => 18 | 52 => 18
      | _ => 0
  | 5, false => match lf.val with
      | 0 => 18 | 1 => 18 | 2 => 18 | 3 => 18 | 4 => 18 | 5 => 18 | 6 => 18 | 7 => 18 | 8 => 18 | 9 => 18 | 10 => 18
      | 11 => 18 | 12 => 18 | 13 => 18 | 14 => 18 | 15 => 18 | 16 => 18 | 17 => 18 | 18 => 18 | 19 => 18 | 20 => 18 | 21 => 18
      | 22 => 18 | 23 => 18 | 24 => 18 | 25 => 18 | 26 => 18 | 27 => 18 | 28 => 18 | 29 => 18 | 30 => 18 | 31 => 18 | 32 => 18
      | 33 => 18 | 34 => 18 | 35 => 18 | 36 => 18 | 37 => 18 | 38 => 18 | 39 => 18 | 40 => 18 | 41 => 18 | 42 => 18 | 43 => 18
      | 44 => 18 | 45 => 18 | 46 => 18 | 47 => 18 | 48 => 18 | 49 => 18 | 50 => 18 | 51 => 18 | 52 => 18
      | _ => 0
  | 5, true => match lf.val with
      | 0 => 18 | 1 => 18 | 2 => 18 | 3 => 18 | 4 => 18 | 5 => 18 | 6 => 18 | 7 => 18 | 8 => 18 | 9 => 18 | 10 => 18
      | 11 => 18 | 12 => 18 | 13 => 18 | 14 => 18 | 15 => 18 | 16 => 18 | 17 => 18 | 18 => 18 | 19 => 18 | 20 => 18 | 21 => 18
      | 22 => 18 | 23 => 18 | 24 => 81 | 25 => 82 | 26 => 82 | 27 => 83 | 28 => 83 | 29 => 82 | 30 => 82 | 31 => 82 | 32 => 82
      | 33 => 84 | 34 => 84 | 35 => 83 | 36 => 84 | 37 => 85 | 38 => 84 | 39 => 18 | 40 => 18 | 41 => 18 | 42 => 18 | 43 => 18
      | 44 => 18 | 45 => 18 | 46 => 18 | 47 => 18 | 48 => 18 | 49 => 18 | 50 => 18 | 51 => 18 | 52 => 18
      | _ => 0
  | _, _ => 0

def dirInv (q : Fin 6) (d : Bool) (l r : zB) : Bool :=
  rawHasBit (rawRowId q d (leafLB l)) (lbDfaR r)

def dirInvCfg (d : Bool) (c : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ q : Fin 6, c.q = some q ∧
    if d then dirInv q true c.tape.left (c.tape.head >> c.tape.right) = true
    else dirInv q false (c.tape.head >> c.tape.left) c.tape.right = true

-- Finite leaf-compatibility predicates on `Fin 53`
def leafPfx (lf : Fin 53) : List Bool :=
  match lf.val with
  | 0 => [false, false, false]
  | 1 => [false, false, true, false, false]
  | 2 => [false, false, true, false, true, false, false]
  | 3 => [false, false, true, false, true, false, true, false]
  | 4 => [false, false, true, false, true, false, true, true]
  | 5 => [false, false, true, false, true, true]
  | 6 => [false, false, true, true, false]
  | 7 => [false, false, true, true, true]
  | 8 => [false, true, false, false]
  | 9 => [false, true, false, true, false, false]
  | 10 => [false, true, false, true, false, true, false]
  | 11 => [false, true, false, true, false, true, true]
  | 12 => [false, true, false, true, true, false, false]
  | 13 => [false, true, false, true, true, false, true, false, false]
  | 14 => [false, true, false, true, true, false, true, false, true, false]
  | 15 => [false, true, false, true, true, false, true, false, true, true]
  | 16 => [false, true, false, true, true, false, true, true]
  | 17 => [false, true, false, true, true, true]
  | 18 => [false, true, true, false, false]
  | 19 => [false, true, true, false, true, false, false]
  | 20 => [false, true, true, false, true, false, true, false]
  | 21 => [false, true, true, false, true, false, true, true]
  | 22 => [false, true, true, false, true, true]
  | 23 => [false, true, true, true]
  | 24 => [true, false, false]
  | 25 => [true, false, true, false, false]
  | 26 => [true, false, true, false, true, false, false]
  | 27 => [true, false, true, false, true, false, true, false]
  | 28 => [true, false, true, false, true, false, true, true]
  | 29 => [true, false, true, false, true, true, false, false]
  | 30 => [true, false, true, false, true, true, false, true, false]
  | 31 => [true, false, true, false, true, true, false, true, true]
  | 32 => [true, false, true, false, true, true, true]
  | 33 => [true, false, true, true, false, false]
  | 34 => [true, false, true, true, false, true, false, false]
  | 35 => [true, false, true, true, false, true, false, true, false]
  | 36 => [true, false, true, true, false, true, false, true, true]
  | 37 => [true, false, true, true, false, true, true]
  | 38 => [true, false, true, true, true]
  | 39 => [true, true, false, false]
  | 40 => [true, true, false, true, false, false]
  | 41 => [true, true, false, true, false, true, false, false]
  | 42 => [true, true, false, true, false, true, false, true, false]
  | 43 => [true, true, false, true, false, true, false, true, true]
  | 44 => [true, true, false, true, false, true, true]
  | 45 => [true, true, false, true, true, false]
  | 46 => [true, true, false, true, true, true]
  | 47 => [true, true, true, false, false]
  | 48 => [true, true, true, false, true, false, false]
  | 49 => [true, true, true, false, true, false, true, false]
  | 50 => [true, true, true, false, true, false, true, true]
  | 51 => [true, true, true, false, true, true]
  | 52 => [true, true, true, true]
  | _ => []

def pfxCompat : List Bool → List Bool → Bool
  | [], _ => true
  | _, [] => true
  | a :: u, b :: v => (a == b) && pfxCompat u v

def leafHead (lf : Fin 53) : Bool :=
  match leafPfx lf with | b :: _ => b | [] => false

def okLeafPush (w : Bool) (lf1 lf2 : Fin 53) : Bool :=
  pfxCompat (w :: leafPfx lf1) (leafPfx lf2)

def okLeafPop (lf1 lf2 : Fin 53) : Bool :=
  pfxCompat (leafPfx lf1).tail (leafPfx lf2)

def okLeafSwap (w : Bool) (lf1 lf2 : Fin 53) : Bool :=
  pfxCompat (w :: (leafPfx lf1).tail) (leafPfx lf2)

def leaf10 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Fin 53 :=
  ⟨leafBits [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] % 53, Nat.mod_lt _ (by decide)⟩

private lemma leaf10_head :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
      leafHead (leaf10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) = b0 := by decide

private lemma leaf10_push :
    ∀ w b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
      okLeafPush w (leaf10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)
                   (leaf10 w b0 b1 b2 b3 b4 b5 b6 b7 b8) = true := by decide

private lemma leaf10_pop :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool,
      okLeafPop (leaf10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)
                (leaf10 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) = true := by decide

private lemma leaf10_swap :
    ∀ w b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
      okLeafSwap w (leaf10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)
                   (leaf10 w b1 b2 b3 b4 b5 b6 b7 b8 b9) = true := by decide

private lemma leafLB_eq_leaf10 (l : zB) :
    leafLB l = leaf10
      (bitToBool l.head) (bitToBool l.tail.head) (bitToBool l.tail.tail.head)
      (bitToBool l.tail.tail.tail.head) (bitToBool l.tail.tail.tail.tail.head)
      (bitToBool l.tail.tail.tail.tail.tail.head) (bitToBool l.tail.tail.tail.tail.tail.tail.head)
      (bitToBool l.tail.tail.tail.tail.tail.tail.tail.head)
      (bitToBool l.tail.tail.tail.tail.tail.tail.tail.tail.head)
      (bitToBool l.tail.tail.tail.tail.tail.tail.tail.tail.tail.head) := rfl

private lemma leafLB_head (b : Fin 2) (l : zB) : leafHead (leafLB (b >> l)) = bitToBool b := by
  rw [leafLB_eq_leaf10]
  simp only [ListBlank.head_cons, ListBlank.tail_cons]
  exact leaf10_head _ _ _ _ _ _ _ _ _ _

private lemma leafLB_push (w : Fin 2) (l : zB) : okLeafPush (bitToBool w) (leafLB l) (leafLB (w >> l)) = true := by
  rw [leafLB_eq_leaf10 l, leafLB_eq_leaf10 (w >> l)]
  simp only [ListBlank.head_cons, ListBlank.tail_cons]
  exact leaf10_push _ _ _ _ _ _ _ _ _ _ _

private lemma leafLB_pop (b : Fin 2) (l : zB) : okLeafPop (leafLB (b >> l)) (leafLB l) = true := by
  rw [leafLB_eq_leaf10 (b >> l), leafLB_eq_leaf10 l]
  simp only [ListBlank.head_cons, ListBlank.tail_cons]
  exact leaf10_pop _ _ _ _ _ _ _ _ _ _ _

private lemma leafLB_swap (b w : Fin 2) (l : zB) :
    okLeafSwap (bitToBool w) (leafLB (b >> l)) (leafLB (w >> l)) = true := by
  rw [leafLB_eq_leaf10 (b >> l), leafLB_eq_leaf10 (w >> l)]
  simp only [ListBlank.head_cons, ListBlank.tail_cons]
  exact leaf10_swap _ _ _ _ _ _ _ _ _ _ _

-- Raw TM transition closure on `(Fin 6, Bool, Fin 53, Fin 46)` (12 fast `by decide` checks!)
def tmStepInfo (q : Fin 6) (b : Bool) : Option (Fin 6 × Bool × Bool) :=
  match q.val, b with
  | 0, false => some (1, true, true)
  | 0, true => some (0, true, false)
  | 1, false => some (2, true, true)
  | 1, true => some (3, false, false)
  | 2, false => some (1, true, false)
  | 2, true => some (4, false, true)
  | 3, false => some (0, false, false)
  | 3, true => some (2, false, false)
  | 4, false => some (3, false, true)
  | 4, true => some (5, true, true)
  | 5, false => some (1, false, true)
  | _, _ => none

def pushLfs0 (lf : Fin 53) : List (Fin 53) := match lf.val with
  | 0 => [⟨0, by decide⟩] | 1 => [⟨0, by decide⟩] | 2 => [⟨0, by decide⟩] | 3 => [⟨0, by decide⟩]
  | 4 => [⟨0, by decide⟩] | 5 => [⟨0, by decide⟩] | 6 => [⟨0, by decide⟩] | 7 => [⟨0, by decide⟩]
  | 8 => [⟨1, by decide⟩] | 9 => [⟨2, by decide⟩] | 10 => [⟨3, by decide⟩] | 11 => [⟨4, by decide⟩]
  | 12 => [⟨5, by decide⟩] | 13 => [⟨5, by decide⟩] | 14 => [⟨5, by decide⟩] | 15 => [⟨5, by decide⟩]
  | 16 => [⟨5, by decide⟩] | 17 => [⟨5, by decide⟩] | 18 => [⟨6, by decide⟩] | 19 => [⟨6, by decide⟩]
  | 20 => [⟨6, by decide⟩] | 21 => [⟨6, by decide⟩] | 22 => [⟨6, by decide⟩] | 23 => [⟨7, by decide⟩]
  | 24 => [⟨8, by decide⟩] | 25 => [⟨9, by decide⟩] | 26 => [⟨10, by decide⟩] | 27 => [⟨10, by decide⟩]
  | 28 => [⟨10, by decide⟩] | 29 => [⟨11, by decide⟩] | 30 => [⟨11, by decide⟩] | 31 => [⟨11, by decide⟩]
  | 32 => [⟨11, by decide⟩] | 33 => [⟨12, by decide⟩] | 34 => [⟨13, by decide⟩] | 35 => [⟨14, by decide⟩]
  | 36 => [⟨15, by decide⟩] | 37 => [⟨16, by decide⟩] | 38 => [⟨17, by decide⟩] | 39 => [⟨18, by decide⟩]
  | 40 => [⟨19, by decide⟩] | 41 => [⟨20, by decide⟩] | 42 => [⟨20, by decide⟩] | 43 => [⟨20, by decide⟩]
  | 44 => [⟨21, by decide⟩] | 45 => [⟨22, by decide⟩] | 46 => [⟨22, by decide⟩] | 47 => [⟨23, by decide⟩]
  | 48 => [⟨23, by decide⟩] | 49 => [⟨23, by decide⟩] | 50 => [⟨23, by decide⟩] | 51 => [⟨23, by decide⟩]
  | 52 => [⟨23, by decide⟩]
  | _ => []

def pushLfs1 (lf : Fin 53) : List (Fin 53) := match lf.val with
  | 0 => [⟨24, by decide⟩] | 1 => [⟨24, by decide⟩] | 2 => [⟨24, by decide⟩] | 3 => [⟨24, by decide⟩]
  | 4 => [⟨24, by decide⟩] | 5 => [⟨24, by decide⟩] | 6 => [⟨24, by decide⟩] | 7 => [⟨24, by decide⟩]
  | 8 => [⟨25, by decide⟩] | 9 => [⟨26, by decide⟩] | 10 => [⟨27, by decide⟩] | 11 => [⟨28, by decide⟩]
  | 12 => [⟨29, by decide⟩] | 13 => [⟨30, by decide⟩] | 14 => [⟨30, by decide⟩] | 15 => [⟨30, by decide⟩]
  | 16 => [⟨31, by decide⟩] | 17 => [⟨32, by decide⟩] | 18 => [⟨33, by decide⟩] | 19 => [⟨34, by decide⟩]
  | 20 => [⟨35, by decide⟩] | 21 => [⟨36, by decide⟩] | 22 => [⟨37, by decide⟩] | 23 => [⟨38, by decide⟩]
  | 24 => [⟨39, by decide⟩] | 25 => [⟨40, by decide⟩] | 26 => [⟨41, by decide⟩] | 27 => [⟨42, by decide⟩]
  | 28 => [⟨43, by decide⟩] | 29 => [⟨44, by decide⟩] | 30 => [⟨44, by decide⟩] | 31 => [⟨44, by decide⟩]
  | 32 => [⟨44, by decide⟩] | 33 => [⟨45, by decide⟩] | 34 => [⟨45, by decide⟩] | 35 => [⟨45, by decide⟩]
  | 36 => [⟨45, by decide⟩] | 37 => [⟨45, by decide⟩] | 38 => [⟨46, by decide⟩] | 39 => [⟨47, by decide⟩]
  | 40 => [⟨48, by decide⟩] | 41 => [⟨49, by decide⟩] | 42 => [⟨49, by decide⟩] | 43 => [⟨49, by decide⟩]
  | 44 => [⟨50, by decide⟩] | 45 => [⟨51, by decide⟩] | 46 => [⟨51, by decide⟩] | 47 => [⟨52, by decide⟩]
  | 48 => [⟨52, by decide⟩] | 49 => [⟨52, by decide⟩] | 50 => [⟨52, by decide⟩] | 51 => [⟨52, by decide⟩]
  | 52 => [⟨52, by decide⟩]
  | _ => []

def popLfs (lf : Fin 53) : List (Fin 53) := match lf.val with
  | 0 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩] | 1 => [⟨8, by decide⟩] | 2 => [⟨9, by decide⟩] | 3 => [⟨10, by decide⟩]
  | 4 => [⟨11, by decide⟩] | 5 => [⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩] | 6 => [⟨18, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩] | 7 => [⟨23, by decide⟩]
  | 8 => [⟨24, by decide⟩] | 9 => [⟨25, by decide⟩] | 10 => [⟨26, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩] | 11 => [⟨29, by decide⟩, ⟨30, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩]
  | 12 => [⟨33, by decide⟩] | 13 => [⟨34, by decide⟩] | 14 => [⟨35, by decide⟩] | 15 => [⟨36, by decide⟩]
  | 16 => [⟨37, by decide⟩] | 17 => [⟨38, by decide⟩] | 18 => [⟨39, by decide⟩] | 19 => [⟨40, by decide⟩]
  | 20 => [⟨41, by decide⟩, ⟨42, by decide⟩, ⟨43, by decide⟩] | 21 => [⟨44, by decide⟩] | 22 => [⟨45, by decide⟩, ⟨46, by decide⟩] | 23 => [⟨47, by decide⟩, ⟨48, by decide⟩, ⟨49, by decide⟩, ⟨50, by decide⟩, ⟨51, by decide⟩, ⟨52, by decide⟩]
  | 24 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩] | 25 => [⟨8, by decide⟩] | 26 => [⟨9, by decide⟩] | 27 => [⟨10, by decide⟩]
  | 28 => [⟨11, by decide⟩] | 29 => [⟨12, by decide⟩] | 30 => [⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩] | 31 => [⟨16, by decide⟩]
  | 32 => [⟨17, by decide⟩] | 33 => [⟨18, by decide⟩] | 34 => [⟨19, by decide⟩] | 35 => [⟨20, by decide⟩]
  | 36 => [⟨21, by decide⟩] | 37 => [⟨22, by decide⟩] | 38 => [⟨23, by decide⟩] | 39 => [⟨24, by decide⟩]
  | 40 => [⟨25, by decide⟩] | 41 => [⟨26, by decide⟩] | 42 => [⟨27, by decide⟩] | 43 => [⟨28, by decide⟩]
  | 44 => [⟨29, by decide⟩, ⟨30, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩] | 45 => [⟨33, by decide⟩, ⟨34, by decide⟩, ⟨35, by decide⟩, ⟨36, by decide⟩, ⟨37, by decide⟩] | 46 => [⟨38, by decide⟩] | 47 => [⟨39, by decide⟩]
  | 48 => [⟨40, by decide⟩] | 49 => [⟨41, by decide⟩, ⟨42, by decide⟩, ⟨43, by decide⟩] | 50 => [⟨44, by decide⟩] | 51 => [⟨45, by decide⟩, ⟨46, by decide⟩]
  | 52 => [⟨47, by decide⟩, ⟨48, by decide⟩, ⟨49, by decide⟩, ⟨50, by decide⟩, ⟨51, by decide⟩, ⟨52, by decide⟩]
  | _ => []

def swapLfs0 (lf : Fin 53) : List (Fin 53) := match lf.val with
  | 0 => [⟨0, by decide⟩] | 1 => [⟨1, by decide⟩] | 2 => [⟨2, by decide⟩] | 3 => [⟨3, by decide⟩]
  | 4 => [⟨4, by decide⟩] | 5 => [⟨5, by decide⟩] | 6 => [⟨6, by decide⟩] | 7 => [⟨7, by decide⟩]
  | 8 => [⟨8, by decide⟩] | 9 => [⟨9, by decide⟩] | 10 => [⟨10, by decide⟩] | 11 => [⟨11, by decide⟩]
  | 12 => [⟨12, by decide⟩] | 13 => [⟨13, by decide⟩] | 14 => [⟨14, by decide⟩] | 15 => [⟨15, by decide⟩]
  | 16 => [⟨16, by decide⟩] | 17 => [⟨17, by decide⟩] | 18 => [⟨18, by decide⟩] | 19 => [⟨19, by decide⟩]
  | 20 => [⟨20, by decide⟩] | 21 => [⟨21, by decide⟩] | 22 => [⟨22, by decide⟩] | 23 => [⟨23, by decide⟩]
  | 24 => [⟨0, by decide⟩] | 25 => [⟨1, by decide⟩] | 26 => [⟨2, by decide⟩] | 27 => [⟨3, by decide⟩]
  | 28 => [⟨4, by decide⟩] | 29 => [⟨5, by decide⟩] | 30 => [⟨5, by decide⟩] | 31 => [⟨5, by decide⟩]
  | 32 => [⟨5, by decide⟩] | 33 => [⟨6, by decide⟩] | 34 => [⟨6, by decide⟩] | 35 => [⟨6, by decide⟩]
  | 36 => [⟨6, by decide⟩] | 37 => [⟨6, by decide⟩] | 38 => [⟨7, by decide⟩] | 39 => [⟨8, by decide⟩]
  | 40 => [⟨9, by decide⟩] | 41 => [⟨10, by decide⟩] | 42 => [⟨10, by decide⟩] | 43 => [⟨10, by decide⟩]
  | 44 => [⟨11, by decide⟩] | 45 => [⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩] | 46 => [⟨17, by decide⟩] | 47 => [⟨18, by decide⟩]
  | 48 => [⟨19, by decide⟩] | 49 => [⟨20, by decide⟩] | 50 => [⟨21, by decide⟩] | 51 => [⟨22, by decide⟩]
  | 52 => [⟨23, by decide⟩]
  | _ => []

def swapLfs1 (lf : Fin 53) : List (Fin 53) := match lf.val with
  | 0 => [⟨24, by decide⟩] | 1 => [⟨25, by decide⟩] | 2 => [⟨26, by decide⟩] | 3 => [⟨27, by decide⟩]
  | 4 => [⟨28, by decide⟩] | 5 => [⟨29, by decide⟩, ⟨30, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩] | 6 => [⟨33, by decide⟩, ⟨34, by decide⟩, ⟨35, by decide⟩, ⟨36, by decide⟩, ⟨37, by decide⟩] | 7 => [⟨38, by decide⟩]
  | 8 => [⟨39, by decide⟩] | 9 => [⟨40, by decide⟩] | 10 => [⟨41, by decide⟩, ⟨42, by decide⟩, ⟨43, by decide⟩] | 11 => [⟨44, by decide⟩]
  | 12 => [⟨45, by decide⟩] | 13 => [⟨45, by decide⟩] | 14 => [⟨45, by decide⟩] | 15 => [⟨45, by decide⟩]
  | 16 => [⟨45, by decide⟩] | 17 => [⟨46, by decide⟩] | 18 => [⟨47, by decide⟩] | 19 => [⟨48, by decide⟩]
  | 20 => [⟨49, by decide⟩] | 21 => [⟨50, by decide⟩] | 22 => [⟨51, by decide⟩] | 23 => [⟨52, by decide⟩]
  | 24 => [⟨24, by decide⟩] | 25 => [⟨25, by decide⟩] | 26 => [⟨26, by decide⟩] | 27 => [⟨27, by decide⟩]
  | 28 => [⟨28, by decide⟩] | 29 => [⟨29, by decide⟩] | 30 => [⟨30, by decide⟩] | 31 => [⟨31, by decide⟩]
  | 32 => [⟨32, by decide⟩] | 33 => [⟨33, by decide⟩] | 34 => [⟨34, by decide⟩] | 35 => [⟨35, by decide⟩]
  | 36 => [⟨36, by decide⟩] | 37 => [⟨37, by decide⟩] | 38 => [⟨38, by decide⟩] | 39 => [⟨39, by decide⟩]
  | 40 => [⟨40, by decide⟩] | 41 => [⟨41, by decide⟩] | 42 => [⟨42, by decide⟩] | 43 => [⟨43, by decide⟩]
  | 44 => [⟨44, by decide⟩] | 45 => [⟨45, by decide⟩] | 46 => [⟨46, by decide⟩] | 47 => [⟨47, by decide⟩]
  | 48 => [⟨48, by decide⟩] | 49 => [⟨49, by decide⟩] | 50 => [⟨50, by decide⟩] | 51 => [⟨51, by decide⟩]
  | 52 => [⟨52, by decide⟩]
  | _ => []

def pushLfs (w : Bool) (lf : Fin 53) : List (Fin 53) := if w then pushLfs1 lf else pushLfs0 lf
def swapLfs (w : Bool) (lf : Fin 53) : List (Fin 53) := if w then swapLfs1 lf else swapLfs0 lf

private lemma okLeafPush_mem : ∀ (w : Bool) (lf lf2 : Fin 53), okLeafPush w lf lf2 = true → lf2 ∈ pushLfs w lf := by decide
private lemma okLeafPop_mem : ∀ (lf lf2 : Fin 53), okLeafPop lf lf2 = true → lf2 ∈ popLfs lf := by decide
private lemma okLeafSwap_mem : ∀ (w : Bool) (lf lf2 : Fin 53), okLeafSwap w lf lf2 = true → lf2 ∈ swapLfs w lf := by decide

def rawStepDir0Fast (q : Fin 6) (lf : Fin 53) (s : Fin 46) : Bool :=
  if rawHasBit (rawRowId q false lf) s then
    match tmStepInfo q (leafHead lf) with
    | none => true
    | some (q2, w, true) => (swapLfs w lf).all (fun lf2 => rawHasBit (rawRowId q2 true lf2) s)
    | some (q2, w, false) => (popLfs lf).all (fun lf2 => rawHasBit (rawRowId q2 false lf2) (dfaMoveR s w))
  else true

def rawStepDir1Fast (q : Fin 6) (rb : Bool) (lf : Fin 53) (s : Fin 46) : Bool :=
  if rawHasBit (rawRowId q true lf) (dfaMoveR s rb) then
    match tmStepInfo q rb with
    | none => true
    | some (q2, w, true) => (pushLfs w lf).all (fun lf2 => rawHasBit (rawRowId q2 true lf2) s)
    | some (q2, w, false) => rawHasBit (rawRowId q2 false lf) (dfaMoveR s w)
  else true

private lemma raw_dir0_fast : ∀ (q : Fin 6) (lf : Fin 53) (s : Fin 46), rawStepDir0Fast q lf s = true := by decide
private lemma raw_dir1_fast : ∀ (q : Fin 6) (rb : Bool) (lf : Fin 53) (s : Fin 46), rawStepDir1Fast q rb lf s = true := by decide

def rawStepDir0Ok (q : Fin 6) (lf lf2 : Fin 53) (s : Fin 46) : Bool :=
  if rawHasBit (rawRowId q false lf) s then
    match tmStepInfo q (leafHead lf) with
    | none => true
    | some (q2, w, true) =>
        if okLeafSwap w lf lf2 then rawHasBit (rawRowId q2 true lf2) s else true
    | some (q2, w, false) =>
        if okLeafPop lf lf2 then rawHasBit (rawRowId q2 false lf2) (dfaMoveR s w) else true
  else true

def rawStepDir1Ok (q : Fin 6) (rb : Bool) (lf lf2 : Fin 53) (s : Fin 46) : Bool :=
  if rawHasBit (rawRowId q true lf) (dfaMoveR s rb) then
    match tmStepInfo q rb with
    | none => true
    | some (q2, w, true) =>
        if okLeafPush w lf lf2 then rawHasBit (rawRowId q2 true lf2) s else true
    | some (q2, w, false) =>
        rawHasBit (rawRowId q2 false lf) (dfaMoveR s w)
  else true

private lemma raw_dir0_all (q : Fin 6) (lf lf2 : Fin 53) (s : Fin 46) :
    rawStepDir0Ok q lf lf2 s = true := by
  have h := raw_dir0_fast q lf s
  unfold rawStepDir0Fast at h
  unfold rawStepDir0Ok
  by_cases hraw : rawHasBit (rawRowId q false lf) s = true
  · simp only [hraw, ↓reduceIte] at h ⊢
    cases htm : tmStepInfo q (leafHead lf) with
    | none => rfl
    | some st =>
        rcases st with ⟨q2, w, dr⟩
        rw [htm] at h
        cases dr with
        | true =>
            by_cases hok : okLeafSwap w lf lf2 = true
            · simp only [hok, ↓reduceIte]
              exact (List.all_eq_true.mp h) lf2 (okLeafSwap_mem w lf lf2 hok)
            · simp [hok]
        | false =>
            by_cases hok : okLeafPop lf lf2 = true
            · simp only [hok, ↓reduceIte]
              exact (List.all_eq_true.mp h) lf2 (okLeafPop_mem lf lf2 hok)
            · simp [hok]
  · simp [hraw]

private lemma raw_dir1_all (q : Fin 6) (rb : Bool) (lf lf2 : Fin 53) (s : Fin 46) :
    rawStepDir1Ok q rb lf lf2 s = true := by
  have h := raw_dir1_fast q rb lf s
  unfold rawStepDir1Fast at h
  unfold rawStepDir1Ok
  by_cases hraw : rawHasBit (rawRowId q true lf) (dfaMoveR s rb) = true
  · simp only [hraw, ↓reduceIte] at h ⊢
    cases htm : tmStepInfo q rb with
    | none => rfl
    | some st =>
        rcases st with ⟨q2, w, dr⟩
        rw [htm] at h
        cases dr with
        | true =>
            by_cases hok : okLeafPush w lf lf2 = true
            · simp only [hok, ↓reduceIte]
              exact (List.all_eq_true.mp h) lf2 (okLeafPush_mem w lf lf2 hok)
            · simp [hok]
        | false => exact h
  · simp [hraw]

private lemma lb_cons_head_tail (z : zB) : z.head >> z.tail = z := by
  induction z using Quotient.inductionOn with
  | h l =>
      cases l with
      | nil => exact zero_cons_default_lb
      | cons a tl => rfl

private lemma step_dir_right (q q2 : Fin 6) (hd w : Fin 2) (d : Bool) (lt rt : zB)
    (htm : tmStepInfo q (bitToBool hd) = some (q2, bitToBool w, true))
    (hbit : if d = true then dirInv q true lt (hd >> rt) = true
            else dirInv q false (hd >> lt) rt = true) :
    dirInvCfg true ⟨some q2, ⟨rt.head, w >> lt, rt.tail⟩⟩ := by
  refine ⟨q2, rfl, ?_⟩
  simp only [↓reduceIte, dirInv, lb_cons_head_tail]
  cases d with
  | true =>
      simp only [↓reduceIte, dirInv, lbDfaR_cons] at hbit
      have hok := raw_dir1_all q (bitToBool hd) (leafLB lt) (leafLB (w >> lt)) (lbDfaR rt)
      simp only [rawStepDir1Ok, hbit, ↓reduceIte, htm, leafLB_push] at hok
      exact hok
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, dirInv] at hbit
      have hok := raw_dir0_all q (leafLB (hd >> lt)) (leafLB (w >> lt)) (lbDfaR rt)
      have hhd := leafLB_head hd lt
      simp only [rawStepDir0Ok, hbit, ↓reduceIte, hhd, htm, leafLB_swap] at hok
      exact hok

private lemma step_dir_left (q q2 : Fin 6) (hd w : Fin 2) (d : Bool) (lt rt : zB)
    (htm : tmStepInfo q (bitToBool hd) = some (q2, bitToBool w, false))
    (hbit : if d = true then dirInv q true lt (hd >> rt) = true
            else dirInv q false (hd >> lt) rt = true) :
    dirInvCfg false ⟨some q2, ⟨lt.head, lt.tail, w >> rt⟩⟩ := by
  refine ⟨q2, rfl, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, dirInv, lb_cons_head_tail, lbDfaR_cons]
  cases d with
  | true =>
      simp only [↓reduceIte, dirInv, lbDfaR_cons] at hbit
      have hok := raw_dir1_all q (bitToBool hd) (leafLB lt) (leafLB lt) (lbDfaR rt)
      simp only [rawStepDir1Ok, hbit, ↓reduceIte, htm] at hok
      exact hok
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, dirInv] at hbit
      have hok := raw_dir0_all q (leafLB (hd >> lt)) (leafLB lt) (lbDfaR rt)
      have hhd := leafLB_head hd lt
      simp only [rawStepDir0Ok, hbit, ↓reduceIte, hhd, htm, leafLB_pop] at hok
      exact hok

lemma step_preserves_dirInv {d : Bool} {c c' : Cfg (Fin 2) (Fin 6)} {mv : Dir}
    (hinv : dirInvCfg d c) (hstep : step tm735 c = some c')
    (hmv : gsStepMoveDir tm735 c = some mv) :
    dirInvCfg (decide (mv = Dir.right)) c' := by
  rcases c with ⟨oq, ⟨hd, lt, rt⟩⟩
  rcases hinv with ⟨q, hq, hbit⟩
  simp only at hq
  subst hq
  rcases q with ⟨qv, hqv⟩; rcases hd with ⟨hv, hhv⟩
  have hcases : (qv = 0 ∨ qv = 1 ∨ qv = 2 ∨ qv = 3 ∨ qv = 4 ∨ qv = 5) ∧ (hv = 0 ∨ hv = 1) := by omega
  rcases hcases with ⟨rfl | rfl | rfl | rfl | rfl | rfl, rfl | rfl⟩
  · simp [step, gsStepMoveDir, tm735, Tape.write, Tape.move] at hstep hmv; rcases hstep with rfl; rcases hmv with rfl; exact step_dir_right 0 1 0 1 d lt rt rfl hbit
  · simp [step, gsStepMoveDir, tm735, Tape.write, Tape.move] at hstep hmv; rcases hstep with rfl; rcases hmv with rfl; exact step_dir_left 0 0 1 1 d lt rt rfl hbit
  · simp [step, gsStepMoveDir, tm735, Tape.write, Tape.move] at hstep hmv; rcases hstep with rfl; rcases hmv with rfl; exact step_dir_right 1 2 0 1 d lt rt rfl hbit
  · simp [step, gsStepMoveDir, tm735, Tape.write, Tape.move] at hstep hmv; rcases hstep with rfl; rcases hmv with rfl; exact step_dir_left 1 3 1 0 d lt rt rfl hbit
  · simp [step, gsStepMoveDir, tm735, Tape.write, Tape.move] at hstep hmv; rcases hstep with rfl; rcases hmv with rfl; exact step_dir_left 2 1 0 1 d lt rt rfl hbit
  · simp [step, gsStepMoveDir, tm735, Tape.write, Tape.move] at hstep hmv; rcases hstep with rfl; rcases hmv with rfl; exact step_dir_right 2 4 1 0 d lt rt rfl hbit
  · simp [step, gsStepMoveDir, tm735, Tape.write, Tape.move] at hstep hmv; rcases hstep with rfl; rcases hmv with rfl; exact step_dir_left 3 0 0 0 d lt rt rfl hbit
  · simp [step, gsStepMoveDir, tm735, Tape.write, Tape.move] at hstep hmv; rcases hstep with rfl; rcases hmv with rfl; exact step_dir_left 3 2 1 0 d lt rt rfl hbit
  · simp [step, gsStepMoveDir, tm735, Tape.write, Tape.move] at hstep hmv; rcases hstep with rfl; rcases hmv with rfl; exact step_dir_right 4 3 0 0 d lt rt rfl hbit
  · simp [step, gsStepMoveDir, tm735, Tape.write, Tape.move] at hstep hmv; rcases hstep with rfl; rcases hmv with rfl; exact step_dir_right 4 5 1 1 d lt rt rfl hbit
  · simp [step, gsStepMoveDir, tm735, Tape.write, Tape.move] at hstep hmv; rcases hstep with rfl; rcases hmv with rfl; exact step_dir_right 5 1 0 0 d lt rt rfl hbit
  · simp [step, tm735] at hstep

lemma multiStep_preserves_dirInv {d : Bool} {c c' : Cfg (Fin 2) (Fin 6)} {n : ℕ} {mv : Dir}
    (hinv : dirInvCfg d c) (hn : 1 ≤ n) (hmulti : multiStep tm735 c n = some c')
    (hdir : GSFinalStepDir tm735 c n mv) :
    dirInvCfg (decide (mv = Dir.right)) c' := by
  rcases hdir with ⟨cp, hmp, hdp⟩
  have h1 : ∃ d', dirInvCfg d' cp := by
    have hgen : ∀ (k : ℕ) (a b : Cfg (Fin 2) (Fin 6)) (da : Bool),
        dirInvCfg da a → multiStep tm735 a k = some b → ∃ db, dirInvCfg db b := by
      intro k
      induction k with
      | zero =>
          intro a b da ha hm
          simp [multiStep_zero] at hm; subst hm; exact ⟨da, ha⟩
      | succ k ih =>
          intro a b da ha hm
          rw [multiStep_succ] at hm
          cases hst : step tm735 a with
          | none => simp [hst] at hm
          | some a1 =>
              rw [hst, Option.bind_some] at hm
              have hmv : ∃ mv1, gsStepMoveDir tm735 a = some mv1 := by
                rcases a with ⟨oq, ⟨hd, lt, rt⟩⟩
                cases oq with
                | none => simp [step] at hst
                | some q =>
                    rcases q with ⟨qv, hqv⟩; rcases hd with ⟨hv, hhv⟩
                    have hcases : (qv = 0 ∨ qv = 1 ∨ qv = 2 ∨ qv = 3 ∨ qv = 4 ∨ qv = 5) ∧ (hv = 0 ∨ hv = 1) := by omega
                    rcases hcases with ⟨rfl | rfl | rfl | rfl | rfl | rfl, rfl | rfl⟩ <;>
                      simp [step, gsStepMoveDir, tm735] at hst ⊢
              rcases hmv with ⟨mv1, hmv1⟩
              exact ih a1 b _ (step_preserves_dirInv ha hst hmv1) hm
    exact hgen (n - 1) c cp d hinv hmp
  rcases h1 with ⟨dp, hdp_inv⟩

  have hstep_cp : step tm735 cp = some c' := by
    have heq : n = (n - 1) + 1 := by omega
    rw [heq, multiStep_succ', hmp, Option.bind_some] at hmulti
    exact hmulti
  exact step_preserves_dirInv hdp_inv hstep_cp hdp

-- Bridge `seedOfModeLeaf` + `maskHasBit46` to `rawRowId` + `rawHasBit`!
private lemma macro_acc_eq_raw (m : StackMode) :
    ∀ (lf : Fin 53) (q : Fin 46),
      maskHasBit46 (seedOfModeLeaf m lf.val) q.val =
        rawHasBit (rawRowId (modeToState m) (modeIsRight m) lf) q := by
  cases m <;> decide

private lemma seedOfModeLeaf_lt48 (m : StackMode) :
    ∀ (lf : Fin 53), seedOfModeLeaf m lf.val < 48 := by
  cases m <;> decide

lemma validL_iff_local (L : List (TokR × ℕ)) :
    validL L = true ↔
      checkWordStackWindows winOkL L = true ∧ checkWordStackTail tailOkL L = true := by
  induction L with
  | nil => simp [validL, checkWordStackWindows, checkWordStackTail]
  | cons f1 rest ih =>
      rcases f1 with ⟨t1, d1⟩
      cases rest with
      | nil => cases t1 <;> simp [validL, checkWordStackWindows, checkWordStackTail, tailOkL]
      | cons f2 r2 =>
          rcases f2 with ⟨t2, d2⟩
          cases r2 with
          | nil =>
              cases t1 <;> cases t2 <;>
                simp [validL, checkWordStackWindows, checkWordStackTail, winOkL, tailOkL]
          | cons f3 r3 =>
              rcases f3 with ⟨t3, d3⟩
              cases t1 <;> cases t2 <;>
                simp [validL, checkWordStackWindows, checkWordStackTail, winOkL, ih]

lemma validR_iff_local (R : List (TokL × ℕ)) :
    validR R = true ↔
      checkWordStackWindows winOkR R = true ∧ checkWordStackTail tailOkR R = true := by
  induction R with
  | nil => simp [validR, checkWordStackWindows, checkWordStackTail]
  | cons f1 rest ih =>
      rcases f1 with ⟨t1, d1⟩
      cases rest with
      | nil => cases t1 <;> simp [validR, checkWordStackWindows, checkWordStackTail, tailOkR]
      | cons f2 r2 =>
          rcases f2 with ⟨t2, d2⟩
          cases r2 with
          | nil =>
              cases t1 <;> cases t2 <;> cases d1 <;>
                simp [validR, checkWordStackWindows, checkWordStackTail, winOkR, tailOkR, tagWordStackCount]
          | cons f3 r3 =>
              rcases f3 with ⟨t3, d3⟩
              cases t1 with
              | R0 =>
                  cases t2 with
                  | R0 => simp [validR, checkWordStackWindows, winOkR]
                  | R1 => cases d1 <;> simp [validR, checkWordStackWindows, checkWordStackTail, winOkR, tagWordStackCount, ih]
                  | R001 => simp [validR, checkWordStackWindows, checkWordStackTail, winOkR, ih]
              | R1 => cases t2 <;> simp [validR, checkWordStackWindows, checkWordStackTail, winOkR, ih]
              | R001 => cases t2 <;> simp [validR, checkWordStackWindows, checkWordStackTail, winOkR, ih]

lemma evalOneSidedValid_iff_dirInv (s : GuardedStackState StackMode TokR TokL) :
    evalOneSidedValid guardSpec735 s = true ↔
      validL s.L = true ∧ validR s.R = true ∧
      dirInvCfg (modeIsRight s.mode) (evalStackCfg735 s) := by
  rw [OneSidedWordStack.evalOneSidedValid_iff_parts]
  simp only [guardSpec735, headOkL, headOkR, true_and]
  constructor
  · rintro ⟨hwL, hwR, htL, htR, hdfa⟩
    have hL : validL s.L = true := (validL_iff_local s.L).mpr ⟨hwL, htL⟩
    have hR : validR s.R = true := (validR_iff_local s.R).mpr ⟨hwR, htR⟩
    refine ⟨hL, hR, ?_⟩
    simp only [evalOneSidedDfa, dfaSpecR, Bool.false_eq_true, ↓reduceIte, dfaAcc, dfaSeed, toFin48] at hdfa
    rw [leafOfTagL_eq_leafLB s.L hL] at hdfa
    rw [Nat.mod_eq_of_lt (seedOfModeLeaf_lt48 s.mode _)] at hdfa
    erw [evalDfaR_eq_lbDfaR s.R hR] at hdfa
    rw [macro_acc_eq_raw] at hdfa
    rcases s with ⟨m, L, R⟩
    cases m <;> (
      simp only [modeIsRight, modeToState] at hdfa ⊢
      refine ⟨_, rfl, ?_⟩
      simpa [evalStackCfg735, dirInv, lb_cons_head_tail] using hdfa)
  · rintro ⟨hL, hR, hdir⟩
    have ⟨hwL, htL⟩ := (validL_iff_local s.L).mp hL
    have ⟨hwR, htR⟩ := (validR_iff_local s.R).mp hR
    refine ⟨hwL, hwR, htL, htR, ?_⟩
    simp only [evalOneSidedDfa, dfaSpecR, Bool.false_eq_true, ↓reduceIte, dfaAcc, dfaSeed, toFin48]
    rw [leafOfTagL_eq_leafLB s.L hL]
    rw [Nat.mod_eq_of_lt (seedOfModeLeaf_lt48 s.mode _)]
    erw [evalDfaR_eq_lbDfaR s.R hR]
    rw [macro_acc_eq_raw]
    rcases hdir with ⟨q, hq, hbit⟩
    cases hm : s.mode <;> (
      simp only [evalStackCfg735, hm] at hq hbit
      simp only [Option.some.injEq] at hq
      subst hq
      simpa [hm, modeIsRight, modeToState, dirInv, lb_cons_head_tail] using hbit)

-- ============================================================================
-- Section 3: Universal `NoFactor [1, 1, 0, 1, 1, 0, 1, 0]` (`IsTrulyNowhereDenseFamily`)
-- ============================================================================

private lemma dfaMoveR_dead_absorb : ∀ b : Bool, dfaMoveR ⟨22, by decide⟩ b = ⟨22, by decide⟩ := by decide

private lemma dfaMoveR_dead_word :
    ∀ q : Fin 46,
      dfaMoveR (dfaMoveR (dfaMoveR (dfaMoveR (dfaMoveR (dfaMoveR (dfaMoveR (dfaMoveR q false) true) false) true) true) false) true) true =
        ⟨22, by decide⟩ := by decide

private lemma rawHasBit_dead_false :
    ∀ (q : Fin 6) (d : Bool) (lf : Fin 53), rawHasBit (rawRowId q d lf) ⟨22, by decide⟩ = false := by decide

private lemma lbDfaR_dead_of_factor (n : ℕ) (t : zB)
    (h0 : t.nth n = 1) (h1 : t.nth (n + 1) = 1) (h2 : t.nth (n + 2) = 0)
    (h3 : t.nth (n + 3) = 1) (h4 : t.nth (n + 4) = 1) (h5 : t.nth (n + 5) = 0)
    (h6 : t.nth (n + 6) = 1) (h7 : t.nth (n + 7) = 0) :
    lbDfaR t = ⟨22, by decide⟩ := by
  induction n generalizing t with
  | zero =>
      have ht : t = (1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >>
          ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> t.tail.tail.tail.tail.tail.tail.tail.tail))))))) := by
        have step_eq : ∀ z : zB, z = z.head >> z.tail := fun z => (lb_cons_head_tail z).symm
        have hnth0 : ∀ z : zB, z.nth 0 = z.head := fun z => by
          induction z using Quotient.inductionOn with | h l => cases l <;> rfl
        have hnthS : ∀ (k : ℕ) (z : zB), z.nth (k + 1) = z.tail.nth k := fun k z => by
          induction z using Quotient.inductionOn with | h l => cases l <;> rfl
        rw [hnth0] at h0
        rw [hnthS, hnth0] at h1
        rw [hnthS, hnthS, hnth0] at h2
        rw [hnthS, hnthS, hnthS, hnth0] at h3
        rw [hnthS, hnthS, hnthS, hnthS, hnth0] at h4
        rw [hnthS, hnthS, hnthS, hnthS, hnthS, hnth0] at h5
        rw [hnthS, hnthS, hnthS, hnthS, hnthS, hnthS, hnth0] at h6
        rw [hnthS, hnthS, hnthS, hnthS, hnthS, hnthS, hnthS, hnth0] at h7
        conv_lhs => rw [step_eq t, h0, step_eq t.tail, h1, step_eq t.tail.tail, h2,
          step_eq t.tail.tail.tail, h3, step_eq t.tail.tail.tail.tail, h4,
          step_eq t.tail.tail.tail.tail.tail, h5, step_eq t.tail.tail.tail.tail.tail.tail, h6,
          step_eq t.tail.tail.tail.tail.tail.tail.tail, h7]
      rw [ht, lbDfaR_cons, lbDfaR_cons, lbDfaR_cons, lbDfaR_cons,
          lbDfaR_cons, lbDfaR_cons, lbDfaR_cons, lbDfaR_cons]
      exact dfaMoveR_dead_word _
  | succ k ih =>
      have hnthS : ∀ (j : ℕ) (z : zB), z.nth (j + 1) = z.tail.nth j := fun j z => by
        induction z using Quotient.inductionOn with | h l => cases l <;> rfl
      rw [hnthS] at h0
      rw [show k + 1 + 1 = (k + 1) + 1 by omega, hnthS] at h1
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, hnthS] at h2
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, hnthS] at h3
      rw [show k + 1 + 4 = (k + 4) + 1 by omega, hnthS] at h4
      rw [show k + 1 + 5 = (k + 5) + 1 by omega, hnthS] at h5
      rw [show k + 1 + 6 = (k + 6) + 1 by omega, hnthS] at h6
      rw [show k + 1 + 7 = (k + 7) + 1 by omega, hnthS] at h7
      have ih' := ih t.tail h0 h1 h2 h3 h4 h5 h6 h7
      rw [← lb_cons_head_tail t, lbDfaR_cons, ih']
      exact dfaMoveR_dead_absorb _

theorem active_R_trulyNowhereDense :
    IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec735 s = true)
      (fun s => encGuardedHalf specR s.R) := by
  intro _ _ n
  refine ⟨[1, 1, 0, 1, 1, 0, 1, 0], by decide, fun s' hs' hcyl => ?_⟩
  have hdir := ((evalOneSidedValid_iff_dirInv s').mp hs').2.2
  have hfac := hcyl.2
  have hd : lbDfaR (encGuardedHalf specR s'.R) = ⟨22, by decide⟩ :=
    lbDfaR_dead_of_factor n (encGuardedHalf specR s'.R)
      (hfac 0 (by decide)) (hfac 1 (by decide)) (hfac 2 (by decide)) (hfac 3 (by decide))
      (hfac 4 (by decide)) (hfac 5 (by decide)) (hfac 6 (by decide)) (hfac 7 (by decide))
  rcases hdir with ⟨q, hq, hbit⟩
  cases hm : s'.mode <;> (
    simp only [evalStackCfg735, hm, modeIsRight, Option.some.injEq] at hq hbit
    subst hq
    simp only [dirInv, lb_cons_head_tail, hd, rawHasBit_dead_false] at hbit
    cases hbit)

end BusyBeaver.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH
