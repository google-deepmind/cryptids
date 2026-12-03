/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB6.Accelerations.Stack
public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB`.

In the **Quadratic / Exponential Stack-Ladder** family, the machine enters a 4-mode (`A`, `B`,
`D`, `F`) single-zero-separated `1`-run digit-stack system (`encLeft1`, `encRight1`) in 1 raw step
with a non-empty left-stack invariant excluding the empty-`B` halt branch.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LF_1LC1RF_HHH1LD_0LE0LB_0RA0LA_0RA1RB

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 2, 0 => none
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 1, Stmt.write 1 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

private def A : Fin 6 := 0
private def B : Fin 6 := 1
private def C : Fin 6 := 2
private def D : Fin 6 := 3
private def E : Fin 6 := 4
private def F : Fin 6 := 5


@[simp] private theorem pow_zero_list (u : List (Fin 2)) : u ^ (0 : Nat) = [] := rfl
@[simp] private theorem pow_succ_list (u : List (Fin 2)) (n : Nat) : u ^ (n + 1) = u ++ u ^ n := rfl
@[simp] private theorem nil_append_list (l : List (Fin 2)) : ([] : List (Fin 2)) ++ l = l := rfl
@[simp] private theorem cons_append_list (x : Fin 2) (xs ys : List (Fin 2)) : (x :: xs) ++ ys = x
  :: (xs ++ ys) := rfl
@[simp] private theorem append_nil_list (l : List (Fin 2)) : l ++ [] = l := List.append_nil l
@[simp] private theorem listblank_append_nil (b : ListBlank (Fin 2)) : ([] : List (Fin 2)) +>
  b = b := rfl
@[simp] private theorem listblank_append_cons (x : Fin 2) (xs : List (Fin 2)) (b : ListBlank (Fin
  2)) :
    (x :: xs) +> b = x >> (xs +> b) := rfl
@[simp] private theorem zero_cons_default : (0 : Fin 2) >> default = default := by
  apply Turing.ListBlank.ext; intro i; cases i <;> rfl
@[simp] private theorem default_head : (default : ListBlank (Fin 2)).head = 0 := rfl
@[simp] private theorem default_tail : (default : ListBlank (Fin 2)).tail = default := rfl
@[simp] private theorem init_nil : (init ([] : List (Fin 2)) : Cfg (Fin 2) (Fin 6)) =
  ⟨some A, ⟨0, default, default⟩⟩ := rfl

-- ============================================================================
-- Digit-Stack Encodings (stride = 1, offset = 1, sep = 1)
-- ============================================================================

private def encLeft1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: L => ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | d :: R => (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((encRight1 R).cons 0)

@[simp] private theorem encLeft_nil : encLeft1 [] = default := rfl
@[simp] private theorem encLeft_cons (a : ℕ) (L : List ℕ) :
    encLeft1 (a :: L) = ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight1 [] = default := rfl
@[simp] private theorem encRight_cons (d : ℕ) (R : List ℕ) :
    encRight1 (d :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((encRight1 R).cons 0) := rfl

private theorem encLeft_zero (L : List ℕ) :
    encLeft1 (0 :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft1 L := rfl

private theorem encRight_zero (R : List ℕ) :
    encRight1 (0 :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight1 R := rfl

private theorem encLeft_succ (a : ℕ) (L : List ℕ) :
    encLeft1 ((a + 1) :: L) = (1 : Fin 2) >> encLeft1 (a :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rfl

private theorem encRight_succ (d : ℕ) (R : List ℕ) :
    encRight1 ((d + 1) :: R) = (1 : Fin 2) >> encRight1 (d :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rfl

@[simp] private theorem encLeft_cons_head (a : ℕ) (L : List ℕ) :
    (encLeft1 (a :: L)).head = 1 := by
  cases a with
  | zero => rw [encLeft_zero L]; exact Turing.ListBlank.head_cons 1 _
  | succ a => rw [encLeft_succ a L]; exact Turing.ListBlank.head_cons 1 _

@[simp] private theorem encLeft_cons_tail_cons (a : ℕ) (L : List ℕ) :
    (1 : Fin 2) >> (encLeft1 (a :: L)).tail = encLeft1 (a :: L) := by
  cases a with
  | zero => rw [encLeft_zero L, Turing.ListBlank.tail_cons]
  | succ a => rw [encLeft_succ a L, Turing.ListBlank.tail_cons]

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil,
    encLeft_cons_head, encLeft_cons_tail_cons,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, multiStep_zero]
  try rfl))

local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [listblank_append_cons, listblank_append_nil, encLeft_cons_head,
    encLeft_cons_tail_cons, Turing.ListBlank.head_cons, default_head]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, listblank_append_cons, listblank_append_nil,
    encLeft_cons_head, encLeft_cons_tail_cons,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
    zero_cons_default, default_head, default_tail]))

local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

-- ============================================================================
-- Stack Modes and Configuration Families
-- ============================================================================

private def cfg_A (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, encLeft1 L, encRight1 R⟩⟩

private def cfg_B (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft1 L, encRight1 R⟩⟩

private def cfg_D (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, encLeft1 L, encRight1 R⟩⟩

private def cfg_F (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨0, encLeft1 L, encRight1 R⟩⟩

private inductive StackMode
  | A
  | B
  | D
  | F

private def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .A, L, R => cfg_A L R
  | .B, L, R => cfg_B L R
  | .D, L, R => cfg_D L R
  | .F, L, R => cfg_F L R

private def IsInStackSystem1 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R

private def ReachesValid (c : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (c [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)

private theorem ReachesValid.trans {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : ReachesValid c₂) : ReachesValid c₁ := by
  rcases h₂ with ⟨cfg', h₂, hvalid⟩
  exact ⟨cfg', stepPlus_trans h₁ h₂, hvalid⟩

private theorem ReachesValid.of_B {c : Cfg (Fin 2) (Fin 6)} (L R : List ℕ)
    (h : c [target_tm]⊢⁺ cfg_B L R) : ReachesValid c :=
  ⟨cfg_B L R, h, Or.inl ⟨.B, L, R, rfl⟩⟩

private theorem ReachesValid.of_F {c : Cfg (Fin 2) (Fin 6)} (L R : List ℕ)
    (h : c [target_tm]⊢⁺ cfg_F L R) : ReachesValid c :=
  ⟨cfg_F L R, h, Or.inl ⟨.F, L, R, rfl⟩⟩

private theorem ReachesValid.of_halt {c cfg' : Cfg (Fin 2) (Fin 6)}
    (h : c [target_tm]⊢⁺ cfg') (hhalt : (step target_tm cfg').isNone) : ReachesValid c :=
  ⟨cfg', h, Or.inr hhalt⟩

-- ============================================================================
-- Layer 1: Right-Shift Induction (`bf_shift_r`)
-- ============================================================================

private def cfg_B1 (a : ℕ) (L : List ℕ) (d : ℕ) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨1, encLeft1 (a :: L), (([1] : List (Fin 2)) ^ (1 * d)) +> ((encRight1 R).cons 0)⟩⟩

private def cfg_F1 (a : ℕ) (L : List ℕ) (d : ℕ) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨1, encLeft1 (a :: L), (([1] : List (Fin 2)) ^ (1 * d)) +> ((encRight1 R).cons 0)⟩⟩

private theorem b1_zero (a : ℕ) (L R : List ℕ) :
    (cfg_B1 a L 0 R) [target_tm]⊢⁺ (cfg_F ((a + 1) :: L) R) := by
  unfold cfg_B1 cfg_F
  rw [encLeft_succ a L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

private theorem f1_zero (a : ℕ) (L R : List ℕ) :
    (cfg_F1 a L 0 R) [target_tm]⊢⁺ (cfg_B ((a + 1) :: L) R) := by
  unfold cfg_F1 cfg_B
  rw [encLeft_succ a L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

private theorem b1_succ (a : ℕ) (L : List ℕ) (d : ℕ) (R : List ℕ) :
    (cfg_B1 a L (d + 1) R) [target_tm]⊢⁺ (cfg_F1 (a + 1) L d R) := by
  unfold cfg_B1 cfg_F1
  rw [encLeft_succ a L]
  simp only [Nat.one_mul]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

private theorem f1_succ (a : ℕ) (L : List ℕ) (d : ℕ) (R : List ℕ) :
    (cfg_F1 a L (d + 1) R) [target_tm]⊢⁺ (cfg_B1 (a + 1) L d R) := by
  unfold cfg_F1 cfg_B1
  rw [encLeft_succ a L]
  simp only [Nat.one_mul]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

private theorem bf_shift_r (d : ℕ) :
    (∀ a L R, ReachesValid (cfg_B1 a L d R)) ∧
    (∀ a L R, ReachesValid (cfg_F1 a L d R)) := by
  induction d with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro a L R; exact ReachesValid.of_F ((a + 1) :: L) R (b1_zero a L R)
    · intro a L R; exact ReachesValid.of_B ((a + 1) :: L) R (f1_zero a L R)
  | succ d ih =>
    refine ⟨?_, ?_⟩
    · intro a L R; exact ReachesValid.trans (b1_succ a L d R) (ih.2 (a + 1) L R)
    · intro a L R; exact ReachesValid.trans (f1_succ a L d R) (ih.1 (a + 1) L R)

-- ============================================================================
-- Layer 2: Right-Token Sweep Induction (`rule_F` and `rf_loop`)
-- ============================================================================

private theorem f_nil (L : List ℕ) :
    (cfg_F L []) [target_tm]⊢⁺ (cfg_B (0 :: L) []) := by
  unfold cfg_F cfg_B
  rw [encRight_nil, encLeft_zero L]
  execute 2

private theorem f_zero (L R : List ℕ) :
    (cfg_F L (0 :: R)) [target_tm]⊢⁺ (cfg_B (0 :: L) R) := by
  unfold cfg_F cfg_B
  rw [encRight_zero R, encLeft_zero L]
  execute 4

private theorem f_succ (d : ℕ) (L R : List ℕ) :
    (cfg_F L ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_B1 0 L d R) := by
  unfold cfg_F cfg_B1
  rw [encRight_succ d R, encRight_cons d R, encLeft_zero L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_F (L R : List ℕ) : ReachesValid (cfg_F L R) := by
  rcases R with _ | ⟨_ | d, R'⟩
  · exact ReachesValid.of_B (0 :: L) [] (f_nil L)
  · exact ReachesValid.of_B (0 :: L) R' (f_zero L R')
  · exact ReachesValid.trans (f_succ d L R') ((bf_shift_r d).1 0 L R')

private def encToks : List Bool → List ℕ → ListBlank (Fin 2)
  | [], R => encRight1 R
  | false :: ts, R => (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encToks ts R
  | true :: ts, R => (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encToks ts R

@[simp] private theorem encToks_nil (R : List ℕ) : encToks [] R = encRight1 R := rfl
@[simp] private theorem encToks_false (ts : List Bool) (R : List ℕ) :
    encToks (false :: ts) R = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encToks ts R := rfl
@[simp] private theorem encToks_true (ts : List Bool) (R : List ℕ) :
    encToks (true :: ts) R = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encToks ts
      R := rfl

private def cfg_RF (ts : List Bool) (L : List ℕ) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨0, encLeft1 L, encToks ts R⟩⟩

private def cfg_RA0 (ts : List Bool) (L : List ℕ) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, (0 : Fin 2) >> encLeft1 L, encToks ts R⟩⟩

private def cfg_RB1 (ts : List Bool) (a : ℕ) (L : List ℕ) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨1, encLeft1 (a :: L), encToks ts R⟩⟩

private theorem ra0_nil_nil (L : List ℕ) :
    (cfg_RA0 [] L []) [target_tm]⊢⁺ (cfg_B (0 :: L) []) := by
  unfold cfg_RA0 cfg_B encToks
  rw [encRight_nil, encLeft_zero L]
  execute 1

private theorem ra0_nil_cons (d : ℕ) (L R : List ℕ) :
    (cfg_RA0 [] L (d :: R)) [target_tm]⊢⁺ (cfg_B1 0 L d R) := by
  unfold cfg_RA0 cfg_B1 encToks
  rw [encRight_cons d R, encLeft_zero L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

private theorem rb1_nil_nil (a : ℕ) (L : List ℕ) :
    (cfg_RB1 [] a L []) [target_tm]⊢⁺ (cfg_F ((a + 1) :: L) []) := by
  unfold cfg_RB1 cfg_F encToks
  rw [encRight_nil, encLeft_succ a L]
  execute 1

private theorem rb1_nil_cons (a d : ℕ) (L R : List ℕ) :
    (cfg_RB1 [] a L (d :: R)) [target_tm]⊢⁺ (cfg_F1 (a + 1) L d R) := by
  unfold cfg_RB1 cfg_F1 encToks
  rw [encRight_cons d R, encLeft_succ a L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

private theorem rf_false (ts : List Bool) (L R : List ℕ) :
    (cfg_RF (false :: ts) L R) [target_tm]⊢⁺ (cfg_RF ts (1 :: L) R) := by
  unfold cfg_RF
  rw [encToks_false, encLeft_succ 0 L, encLeft_zero L]
  execute 5

private theorem ra0_false (ts : List Bool) (L R : List ℕ) :
    (cfg_RA0 (false :: ts) L R) [target_tm]⊢⁺ (cfg_RB1 ts 0 (0 :: L) R) := by
  unfold cfg_RA0 cfg_RB1
  rw [encToks_false, encLeft_zero (0 :: L), encLeft_zero L]
  execute 11

private theorem rb1_false (ts : List Bool) (a : ℕ) (L R : List ℕ) :
    (cfg_RB1 (false :: ts) a L R) [target_tm]⊢⁺ (cfg_RF ts ((a + 3) :: L) R) := by
  unfold cfg_RB1 cfg_RF
  rw [encToks_false, encLeft_succ (a + 2) L, encLeft_succ (a + 1) L, encLeft_succ a L]
  execute 3

private theorem rf_true (ts : List Bool) (L R : List ℕ) :
    (cfg_RF (true :: ts) L R) [target_tm]⊢⁺ (cfg_RA0 ts (1 :: L) R) := by
  unfold cfg_RF cfg_RA0
  rw [encToks_true, encLeft_succ 0 L, encLeft_zero L]
  execute 6

private theorem ra0_true (ts : List Bool) (L R : List ℕ) :
    (cfg_RA0 (true :: ts) L R) [target_tm]⊢⁺ (cfg_RF ts (1 :: 0 :: L) R) := by
  unfold cfg_RA0 cfg_RF
  rw [encToks_true, encLeft_succ 0 (0 :: L), encLeft_zero (0 :: L), encLeft_zero L]
  execute 12

private theorem rb1_true (ts : List Bool) (a : ℕ) (L R : List ℕ) :
    (cfg_RB1 (true :: ts) a L R) [target_tm]⊢⁺ (cfg_RA0 ts ((a + 3) :: L) R) := by
  unfold cfg_RB1 cfg_RA0
  rw [encToks_true, encLeft_succ (a + 2) L, encLeft_succ (a + 1) L, encLeft_succ a L]
  execute 4

private theorem rf_loop (ts : List Bool) :
    (∀ L R, ReachesValid (cfg_RF ts L R)) ∧
    (∀ L R, ReachesValid (cfg_RA0 ts L R)) ∧
    (∀ a L R, ReachesValid (cfg_RB1 ts a L R)) := by
  induction ts with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro L R; exact rule_F L R
    · intro L R
      rcases R with _ | ⟨d, R'⟩
      · exact ReachesValid.of_B (0 :: L) [] (ra0_nil_nil L)
      · exact ReachesValid.trans (ra0_nil_cons d L R') ((bf_shift_r d).1 0 L R')
    · intro a L R
      rcases R with _ | ⟨d, R'⟩
      · exact ReachesValid.of_F ((a + 1) :: L) [] (rb1_nil_nil a L)
      · exact ReachesValid.trans (rb1_nil_cons a d L R') ((bf_shift_r d).2 (a + 1) L R')
  | cons b ts' ih =>
    cases b with
    | false =>
      refine ⟨?_, ?_, ?_⟩
      · intro L R; exact ReachesValid.trans (rf_false ts' L R) (ih.1 (1 :: L) R)
      · intro L R; exact ReachesValid.trans (ra0_false ts' L R) (ih.2.2 0 (0 :: L) R)
      · intro a L R; exact ReachesValid.trans (rb1_false ts' a L R) (ih.1 ((a + 3) :: L) R)
    | true =>
      refine ⟨?_, ?_, ?_⟩
      · intro L R; exact ReachesValid.trans (rf_true ts' L R) (ih.2.1 (1 :: L) R)
      · intro L R; exact ReachesValid.trans (ra0_true ts' L R) (ih.1 (1 :: 0 :: L) R)
      · intro a L R; exact ReachesValid.trans (rb1_true ts' a L R) (ih.2.1 ((a + 3) :: L) R)

-- ============================================================================
-- Layer 3: Left-Scanning Mutual Induction (`d_loop` and `b0_loop`)
-- ============================================================================

private def cfg_D_ts (ts : List Bool) (L : List ℕ) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, encLeft1 L, encToks ts R⟩⟩

private def cfg_B0_ts (ts : List Bool) (L : List ℕ) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft1 L, (0 : Fin 2) >> encToks ts R⟩⟩

private theorem d_ts_nil (ts : List Bool) (R : List ℕ) :
    (cfg_D_ts ts [] R) [target_tm]⊢⁺ (cfg_RA0 ts [] R) := by
  unfold cfg_D_ts cfg_RA0
  rw [encLeft_nil]
  execute 2

private theorem d_ts_zero_nil (ts : List Bool) (R : List ℕ) :
    (cfg_D_ts ts [0] R) [target_tm]⊢⁺ (cfg_D_ts (false :: ts) [] R) := by
  unfold cfg_D_ts
  rw [encLeft_zero [], encLeft_nil, encToks_false]
  execute 5

private theorem d_ts_zero_zero (ts : List Bool) (L R : List ℕ) :
    (cfg_D_ts ts (0 :: 0 :: L) R) [target_tm]⊢⁺ (cfg_B0_ts (false :: ts) L R) := by
  unfold cfg_D_ts cfg_B0_ts
  rw [encLeft_zero (0 :: L), encLeft_zero L, encToks_false]
  execute 6

private theorem d_ts_zero_succ (c : ℕ) (ts : List Bool) (L R : List ℕ) :
    (cfg_D_ts ts (0 :: (c + 1) :: L) R) [target_tm]⊢⁺ (cfg_RF (false :: ts) (c :: L) R) := by
  unfold cfg_D_ts cfg_RF
  rw [encLeft_zero ((c + 1) :: L), encLeft_succ c L, encToks_false]
  execute 7

private theorem d_ts_one (ts : List Bool) (L R : List ℕ) :
    (cfg_D_ts ts (1 :: L) R) [target_tm]⊢⁺ (cfg_D_ts (false :: ts) L R) := by
  unfold cfg_D_ts
  rw [encLeft_succ 0 L, encLeft_zero L, encToks_false]
  execute 7

private theorem d_ts_two (ts : List Bool) (L R : List ℕ) :
    (cfg_D_ts ts (2 :: L) R) [target_tm]⊢⁺ (cfg_D_ts (true :: ts) L R) := by
  unfold cfg_D_ts
  rw [encLeft_succ 1 L, encLeft_succ 0 L, encLeft_zero L, encToks_true]
  execute 6

private theorem d_ts_three (ts : List Bool) (L R : List ℕ) :
    (cfg_D_ts ts (3 :: L) R) [target_tm]⊢⁺ (cfg_B0_ts (true :: ts) L R) := by
  unfold cfg_D_ts cfg_B0_ts
  rw [encLeft_succ 2 L, encLeft_succ 1 L, encLeft_succ 0 L, encLeft_zero L, encToks_true]
  execute 7

private theorem d_ts_add4 (b : ℕ) (ts : List Bool) (L R : List ℕ) :
    (cfg_D_ts ts ((b + 4) :: L) R) [target_tm]⊢⁺ (cfg_RF (true :: ts) (b :: L) R) := by
  unfold cfg_D_ts cfg_RF
  rw [encLeft_succ (b + 3) L, encLeft_succ (b + 2) L, encLeft_succ (b + 1) L, encLeft_succ b L,
    encToks_true]
  execute 8

private theorem b0_ts_nil (ts : List Bool) (R : List ℕ) :
    (cfg_B0_ts ts [] R) [target_tm]⊢⁺
      ⟨some C, ⟨0, default, (1 : Fin 2) >> (0 : Fin 2) >> encToks ts R⟩⟩ := by
  unfold cfg_B0_ts
  rw [encLeft_nil]
  execute 1

private theorem b0_ts_zero (ts : List Bool) (L R : List ℕ) :
    (cfg_B0_ts ts (0 :: L) R) [target_tm]⊢⁺ (cfg_D_ts (false :: ts) L R) := by
  unfold cfg_B0_ts cfg_D_ts
  rw [encLeft_zero L, encToks_false]
  execute 2

private theorem b0_ts_one (ts : List Bool) (L R : List ℕ) :
    (cfg_B0_ts ts (1 :: L) R) [target_tm]⊢⁺ (cfg_B0_ts (false :: ts) L R) := by
  unfold cfg_B0_ts
  rw [encLeft_succ 0 L, encLeft_zero L, encToks_false]
  execute 3

private theorem b0_ts_add2 (a : ℕ) (ts : List Bool) (L R : List ℕ) :
    (cfg_B0_ts ts ((a + 2) :: L) R) [target_tm]⊢⁺ (cfg_RF (false :: ts) (a :: L) R) := by
  unfold cfg_B0_ts cfg_RF
  rw [encLeft_succ (a + 1) L, encLeft_succ a L, encToks_false]
  execute 4

mutual
private theorem d_loop : ∀ (L : List ℕ) (ts : List Bool) (R : List ℕ),
  ReachesValid (cfg_D_ts ts L R)
  | [], ts, R => ReachesValid.trans (d_ts_nil ts R) ((rf_loop ts).2.1 [] R)
  | [0], ts, R => ReachesValid.trans (d_ts_zero_nil ts R) (d_loop [] (false :: ts) R)
  | 0 :: 0 :: L'', ts,
    R => ReachesValid.trans (d_ts_zero_zero ts L'' R) (b0_loop L'' (false :: ts) R)
  | 0 :: (c + 1) :: L'',
    ts, R => ReachesValid.trans (d_ts_zero_succ c ts L'' R) ((rf_loop (false :: ts)).1 (c :: L'') R)
  | 1 :: L', ts, R => ReachesValid.trans (d_ts_one ts L' R) (d_loop L' (false :: ts) R)
  | 2 :: L', ts, R => ReachesValid.trans (d_ts_two ts L' R) (d_loop L' (true :: ts) R)
  | 3 :: L', ts, R => ReachesValid.trans (d_ts_three ts L' R) (b0_loop L' (true :: ts) R)
  | (b + 4) :: L', ts,
    R => ReachesValid.trans (d_ts_add4 b ts L' R) ((rf_loop (true :: ts)).1 (b :: L') R)
termination_by L => L.length

private theorem b0_loop : ∀ (L : List ℕ) (ts : List Bool) (R : List ℕ),
  ReachesValid (cfg_B0_ts ts L R)
  | [], ts, R => ReachesValid.of_halt (b0_ts_nil ts R) rfl
  | 0 :: L', ts, R => ReachesValid.trans (b0_ts_zero ts L' R) (d_loop L' (false :: ts) R)
  | 1 :: L', ts, R => ReachesValid.trans (b0_ts_one ts L' R) (b0_loop L' (false :: ts) R)
  | (a + 2) :: L', ts,
    R => ReachesValid.trans (b0_ts_add2 a ts L' R) ((rf_loop (false :: ts)).1 (a :: L') R)
termination_by L => L.length
end

-- ============================================================================
-- Layer 4: Mode Closure Rules (`rule_A`, `rule_B`, `rule_D`, `rule_F`)
-- ============================================================================

private theorem a_nil_nil : (cfg_A [] []) [target_tm]⊢⁺ (cfg_B [0] []) := by
  unfold cfg_A cfg_B
  rw [encLeft_nil, encRight_nil, encLeft_zero []]
  execute 1

private theorem a_nil_cons (d : ℕ) (R : List ℕ) :
    (cfg_A [] (d :: R)) [target_tm]⊢⁺ (cfg_B1 0 [] d R) := by
  unfold cfg_A cfg_B1
  rw [encLeft_nil, encRight_cons d R, encLeft_zero []]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

private theorem a_cons_nil (a : ℕ) (L : List ℕ) :
    (cfg_A (a :: L) []) [target_tm]⊢⁺ (cfg_B ((a + 1) :: L) []) := by
  unfold cfg_A cfg_B
  rw [encRight_nil, encLeft_succ a L]
  execute 1

private theorem a_cons_cons (a d : ℕ) (L R : List ℕ) :
    (cfg_A (a :: L) (d :: R)) [target_tm]⊢⁺ (cfg_B1 (a + 1) L d R) := by
  unfold cfg_A cfg_B1
  rw [encRight_cons d R, encLeft_succ a L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

private theorem rule_A (L R : List ℕ) : ReachesValid (cfg_A L R) := by
  rcases L with _ | ⟨a, L'⟩
  · rcases R with _ | ⟨d, R'⟩
    · exact ReachesValid.of_B [0] [] a_nil_nil
    · exact ReachesValid.trans (a_nil_cons d R') ((bf_shift_r d).1 0 [] R')
  · rcases R with _ | ⟨d, R'⟩
    · exact ReachesValid.of_B ((a + 1) :: L') [] (a_cons_nil a L')
    · exact ReachesValid.trans (a_cons_cons a d L' R') ((bf_shift_r d).1 (a + 1) L' R')

private theorem b_nil_halt (R : List ℕ) :
    (cfg_B [] R) [target_tm]⊢⁺ ⟨some C, ⟨0, default, (1 : Fin 2) >> encRight1 R⟩⟩ := by
  unfold cfg_B
  rw [encLeft_nil]
  execute 1

private theorem b_zero_nil (L : List ℕ) :
    (cfg_B (0 :: L) []) [target_tm]⊢⁺ (cfg_D_ts [false] L []) := by
  unfold cfg_B cfg_D_ts
  rw [encLeft_zero L, encRight_nil, encToks_false, encToks_nil, encRight_nil]
  execute 2

private theorem b_zero_cons (d : ℕ) (L R : List ℕ) :
    (cfg_B (0 :: L) (d :: R)) [target_tm]⊢⁺ (cfg_D_ts [] L ((d + 2) :: R)) := by
  unfold cfg_B cfg_D_ts
  rw [encLeft_zero L, encToks_nil, encRight_succ (d + 1) R, encRight_succ d R]
  execute 2

private theorem b_one_nil (L : List ℕ) :
    (cfg_B (1 :: L) []) [target_tm]⊢⁺ (cfg_B0_ts [false] L []) := by
  unfold cfg_B cfg_B0_ts
  rw [encLeft_succ 0 L, encLeft_zero L, encRight_nil, encToks_false, encToks_nil, encRight_nil]
  execute 3

private theorem b_one_cons (d : ℕ) (L R : List ℕ) :
    (cfg_B (1 :: L) (d :: R)) [target_tm]⊢⁺ (cfg_B0_ts [] L ((d + 2) :: R)) := by
  unfold cfg_B cfg_B0_ts
  rw [encLeft_succ 0 L, encLeft_zero L, encToks_nil, encRight_succ (d + 1) R, encRight_succ d R]
  execute 3

private theorem b_add2_nil (a : ℕ) (L : List ℕ) :
    (cfg_B ((a + 2) :: L) []) [target_tm]⊢⁺ (cfg_RF [false] (a :: L) []) := by
  unfold cfg_B cfg_RF
  rw [encLeft_succ (a + 1) L, encLeft_succ a L, encRight_nil, encToks_false, encToks_nil,
    encRight_nil]
  execute 4

private theorem b_add2_cons (a d : ℕ) (L R : List ℕ) :
    (cfg_B ((a + 2) :: L) (d :: R)) [target_tm]⊢⁺ (cfg_RF [] (a :: L) ((d + 2) :: R)) := by
  unfold cfg_B cfg_RF
  rw [encLeft_succ (a + 1) L, encLeft_succ a L, encToks_nil, encRight_succ (d + 1) R,
    encRight_succ d R]
  execute 4

private theorem rule_B (L R : List ℕ) : ReachesValid (cfg_B L R) := by
  rcases L with _ | ⟨_ | _ | a, L'⟩
  · exact ReachesValid.of_halt (b_nil_halt R) rfl
  · rcases R with _ | ⟨d, R'⟩
    · exact ReachesValid.trans (b_zero_nil L') (d_loop L' [false] [])
    · exact ReachesValid.trans (b_zero_cons d L' R') (d_loop L' [] ((d + 2) :: R'))
  · rcases R with _ | ⟨d, R'⟩
    · exact ReachesValid.trans (b_one_nil L') (b0_loop L' [false] [])
    · exact ReachesValid.trans (b_one_cons d L' R') (b0_loop L' [] ((d + 2) :: R'))
  · rcases R with _ | ⟨d, R'⟩
    · exact ReachesValid.trans (b_add2_nil a L') ((rf_loop [false]).1 (a :: L') [])
    · exact ReachesValid.trans (b_add2_cons a d L' R') ((rf_loop []).1 (a :: L') ((d + 2) :: R'))

private theorem rule_D (L R : List ℕ) : ReachesValid (cfg_D L R) :=
  d_loop L [] R

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | A => exact rule_A L R
  | B => exact rule_B L R
  | D => exact rule_D L R
  | F => exact rule_F L R

-- ============================================================================
-- Layer 4B: Multi-Step Shift/Token Contractions & Step-Closed Invariant (`ValidStack658`)
-- ============================================================================

/-- 2-step parity shift contraction in `cfg_B1`:
 `cfg_B1 a L (d + 2) R ⊢⁺ cfg_B1 (a + 2) L d R`. -/
private theorem b1_f1_shift_pair (a d : ℕ) (L R : List ℕ) :
    (cfg_B1 a L (d + 2) R) [target_tm]⊢⁺ (cfg_B1 (a + 2) L d R) :=
  stepPlus_trans (b1_succ a L (d + 1) R) (f1_succ (a + 1) L d R)

/-- Exact even-count shift contraction from `cfg_B1`:
 `cfg_B1 a L (2 * k) R ⊢⁺ cfg_F ((a + 2 * k + 1) :: L) R`. -/
private theorem b1_shift_even (k : ℕ) : ∀ (a : ℕ) (L R : List ℕ),
    (cfg_B1 a L (2 * k) R) [target_tm]⊢⁺ (cfg_F ((a + 2 * k + 1) :: L) R) := by
  induction k with
  | zero =>
    intro a L R
    simpa using b1_zero a L R
  | succ k ih =>
    intro a L R
    have h_split : 2 * (k + 1) = 2 * k + 2 := by omega
    have h_add : a + 2 * (k + 1) + 1 = (a + 2) + 2 * k + 1 := by omega
    rw [h_add, h_split]
    exact stepPlus_trans (b1_f1_shift_pair a (2 * k) L R) (ih (a + 2) L R)

/-- Exact odd-count shift contraction from `cfg_B1`:
 `cfg_B1 a L (2 * k + 1) R ⊢⁺ cfg_B ((a + 2 * k + 2) :: L) R`. -/
private theorem b1_shift_odd (k : ℕ) : ∀ (a : ℕ) (L R : List ℕ),
    (cfg_B1 a L (2 * k + 1) R) [target_tm]⊢⁺ (cfg_B ((a + 2 * k + 2) :: L) R) := by
  induction k with
  | zero =>
    intro a L R
    exact stepPlus_trans (b1_succ a L 0 R) (f1_zero (a + 1) L R)
  | succ k ih =>
    intro a L R
    have h_split : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    have h_add : a + 2 * (k + 1) + 2 = (a + 2) + 2 * k + 2 := by omega
    rw [h_add, h_split]
    exact stepPlus_trans (b1_f1_shift_pair a (2 * k + 1) L R) (ih (a + 2) L R)

/-- Multi-token `false`-run rightward sweep in `cfg_RF`:
 `cfg_RF (false^k ++ ts) L R ⊢* cfg_RF ts (1^k ++ L) R`. -/
private theorem rf_false_run (k : ℕ) : ∀ (ts : List Bool) (L R : List ℕ),
    (cfg_RF (List.replicate k false ++ ts) L R) [target_tm]⊢*
    (cfg_RF ts (List.replicate k 1 ++ L) R) := by
  induction k with
  | zero =>
    intro ts L R
    exact ⟨0, rfl⟩
  | succ k ih =>
    intro ts L R
    have h_step : (cfg_RF (List.replicate (k + 1) false ++ ts) L R) [target_tm]⊢⁺
        (cfg_RF (List.replicate k false ++ ts) (1 :: L) R) := by
      rw [List.replicate_succ, List.cons_append]
      exact rf_false (List.replicate k false ++ ts) L R
    refine stepStar_trans (stepPlus_stepStar h_step) ?_
    refine stepStar_trans (ih ts (1 :: L) R) ?_
    have h_rep : List.replicate k 1 ++ (1 :: L) = List.replicate (k + 1) 1 ++ L := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]

/-- Multi-block `1`-run leftward scan in `cfg_D_ts`:
 `cfg_D_ts ts (1^k ++ L) R ⊢* cfg_D_ts (false^k ++ ts) L R`. -/
private theorem d_ts_ones_run (k : ℕ) : ∀ (ts : List Bool) (L R : List ℕ),
    (cfg_D_ts ts (List.replicate k 1 ++ L) R) [target_tm]⊢*
    (cfg_D_ts (List.replicate k false ++ ts) L R) := by
  induction k with
  | zero =>
    intro ts L R
    exact ⟨0, rfl⟩
  | succ k ih =>
    intro ts L R
    have h_step : (cfg_D_ts ts (List.replicate (k + 1) 1 ++ L) R) [target_tm]⊢⁺
        (cfg_D_ts (false :: ts) (List.replicate k 1 ++ L) R) := by
      rw [List.replicate_succ, List.cons_append]
      exact d_ts_one ts (List.replicate k 1 ++ L) R
    refine stepStar_trans (stepPlus_stepStar h_step) ?_
    refine stepStar_trans (ih (false :: ts) L R) ?_
    have h_rep : List.replicate k false ++ (false :: ts) = List.replicate (k + 1) false ++ ts := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]

/-- Step-closed stack invariant (`ValidStack658`):
 In Mode `B`, the left stack is strictly non-empty (`L ≠ []`), eliminating the top-level
 halting branch `b_nil_halt : cfg_B [] R`! -/
private def ValidStack658 : StackMode → List ℕ → List ℕ → Prop
  | .A, _, _ => True
  | .B, L, _ => L ≠ []
  | .D, _, _ => True
  | .F, _, _ => True

private def ReachesValid658 (c : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (c [target_tm]⊢⁺ cfg') ∧
    ((∃ m L R, cfg' = evalStackCfg1 m L R ∧ ValidStack658 m L R) ∨
     (step target_tm cfg').isNone)

private theorem ReachesValid658.trans {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : ReachesValid658 c₂) : ReachesValid658 c₁ := by
  rcases h₂ with ⟨cfg', h₂, hvalid⟩
  exact ⟨cfg', stepPlus_trans h₁ h₂, hvalid⟩

private theorem ReachesValid658.of_B_cons {c : Cfg (Fin 2) (Fin 6)} (a : ℕ) (L R : List ℕ)
    (h : c [target_tm]⊢⁺ cfg_B (a :: L) R) : ReachesValid658 c :=
  ⟨cfg_B (a :: L) R, h, Or.inl ⟨.B, a :: L, R, rfl, List.cons_ne_nil _ _⟩⟩

private theorem ReachesValid658.of_F {c : Cfg (Fin 2) (Fin 6)} (L R : List ℕ)
    (h : c [target_tm]⊢⁺ cfg_F L R) : ReachesValid658 c :=
  ⟨cfg_F L R, h, Or.inl ⟨.F, L, R, rfl, trivial⟩⟩

private theorem ReachesValid658.of_halt {c cfg' : Cfg (Fin 2) (Fin 6)}
    (h : c [target_tm]⊢⁺ cfg') (hhalt : (step target_tm cfg').isNone) : ReachesValid658 c :=
  ⟨cfg', h, Or.inr hhalt⟩

private theorem bf_shift_r_valid (d : ℕ) :
    (∀ a L R, ReachesValid658 (cfg_B1 a L d R)) ∧
    (∀ a L R, ReachesValid658 (cfg_F1 a L d R)) := by
  induction d with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro a L R; exact ReachesValid658.of_F ((a + 1) :: L) R (b1_zero a L R)
    · intro a L R; exact ReachesValid658.of_B_cons (a + 1) L R (f1_zero a L R)
  | succ d ih =>
    refine ⟨?_, ?_⟩
    · intro a L R; exact ReachesValid658.trans (b1_succ a L d R) (ih.2 (a + 1) L R)
    · intro a L R; exact ReachesValid658.trans (f1_succ a L d R) (ih.1 (a + 1) L R)

private theorem rule_F_valid (L R : List ℕ) : ReachesValid658 (cfg_F L R) := by
  rcases R with _ | ⟨_ | d, R'⟩
  · exact ReachesValid658.of_B_cons 0 L [] (f_nil L)
  · exact ReachesValid658.of_B_cons 0 L R' (f_zero L R')
  · exact ReachesValid658.trans (f_succ d L R') ((bf_shift_r_valid d).1 0 L R')

private theorem rf_loop_valid (ts : List Bool) :
    (∀ L R, ReachesValid658 (cfg_RF ts L R)) ∧
    (∀ L R, ReachesValid658 (cfg_RA0 ts L R)) ∧
    (∀ a L R, ReachesValid658 (cfg_RB1 ts a L R)) := by
  induction ts with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro L R; exact rule_F_valid L R
    · intro L R
      rcases R with _ | ⟨d, R'⟩
      · exact ReachesValid658.of_B_cons 0 L [] (ra0_nil_nil L)
      · exact ReachesValid658.trans (ra0_nil_cons d L R') ((bf_shift_r_valid d).1 0 L R')
    · intro a L R
      rcases R with _ | ⟨d, R'⟩
      · exact ReachesValid658.of_F ((a + 1) :: L) [] (rb1_nil_nil a L)
      · exact ReachesValid658.trans (rb1_nil_cons a d L R') ((bf_shift_r_valid d).2 (a + 1) L R')
  | cons b ts' ih =>
    cases b with
    | false =>
      refine ⟨?_, ?_, ?_⟩
      · intro L R; exact ReachesValid658.trans (rf_false ts' L R) (ih.1 (1 :: L) R)
      · intro L R; exact ReachesValid658.trans (ra0_false ts' L R) (ih.2.2 0 (0 :: L) R)
      · intro a L R; exact ReachesValid658.trans (rb1_false ts' a L R) (ih.1 ((a + 3) :: L) R)
    | true =>
      refine ⟨?_, ?_, ?_⟩
      · intro L R; exact ReachesValid658.trans (rf_true ts' L R) (ih.2.1 (1 :: L) R)
      · intro L R; exact ReachesValid658.trans (ra0_true ts' L R) (ih.1 (1 :: 0 :: L) R)
      · intro a L R; exact ReachesValid658.trans (rb1_true ts' a L R) (ih.2.1 ((a + 3) :: L) R)

mutual
private theorem d_loop_valid : ∀ (L : List ℕ) (ts : List Bool) (R : List ℕ),
  ReachesValid658 (cfg_D_ts ts L R)
  | [], ts, R => ReachesValid658.trans (d_ts_nil ts R) ((rf_loop_valid ts).2.1 [] R)
  | [0], ts, R => ReachesValid658.trans (d_ts_zero_nil ts R) (d_loop_valid [] (false :: ts) R)
  | 0 :: 0 :: L'', ts,
    R => ReachesValid658.trans (d_ts_zero_zero ts L'' R) (b0_loop_valid L'' (false :: ts) R)
  | 0 :: (c + 1) :: L'',
    ts, R =>
      ReachesValid658.trans (d_ts_zero_succ c ts L'' R) ((rf_loop_valid (false :: ts)).1 (c :: L'')
        R)
  | 1 :: L', ts, R => ReachesValid658.trans (d_ts_one ts L' R) (d_loop_valid L' (false :: ts) R)
  | 2 :: L', ts, R => ReachesValid658.trans (d_ts_two ts L' R) (d_loop_valid L' (true :: ts) R)
  | 3 :: L', ts, R => ReachesValid658.trans (d_ts_three ts L' R) (b0_loop_valid L' (true :: ts) R)
  | (b + 4) :: L', ts,
    R => ReachesValid658.trans (d_ts_add4 b ts L' R) ((rf_loop_valid (true :: ts)).1 (b :: L') R)
termination_by L => L.length

private theorem b0_loop_valid : ∀ (L : List ℕ) (ts : List Bool) (R : List ℕ),
  ReachesValid658 (cfg_B0_ts ts L R)
  | [], ts, R => ReachesValid658.of_halt (b0_ts_nil ts R) rfl
  | 0 :: L', ts, R => ReachesValid658.trans (b0_ts_zero ts L' R) (d_loop_valid L' (false :: ts) R)
  | 1 :: L', ts, R => ReachesValid658.trans (b0_ts_one ts L' R) (b0_loop_valid L' (false :: ts) R)
  | (a + 2) :: L', ts,
    R => ReachesValid658.trans (b0_ts_add2 a ts L' R) ((rf_loop_valid (false :: ts)).1 (a :: L') R)
termination_by L => L.length
end

private theorem rule_A_valid (L R : List ℕ) : ReachesValid658 (cfg_A L R) := by
  rcases L with _ | ⟨a, L'⟩
  · rcases R with _ | ⟨d, R'⟩
    · exact ReachesValid658.of_B_cons 0 [] [] a_nil_nil
    · exact ReachesValid658.trans (a_nil_cons d R') ((bf_shift_r_valid d).1 0 [] R')
  · rcases R with _ | ⟨d, R'⟩
    · exact ReachesValid658.of_B_cons (a + 1) L' [] (a_cons_nil a L')
    · exact ReachesValid658.trans (a_cons_cons a d L' R') ((bf_shift_r_valid d).1 (a + 1) L' R')

/-- Initial entry `cfg_B [0] []` satisfies `ValidStack658`. -/
private theorem init_reaches_validStack658 : ValidStack658 .B [0] [] :=
  List.cons_ne_nil _ _

/-- In any reachable `ValidStack658` configuration in `B`, `L ≠ []` holds
 (so the top-level halting branch `b_nil_halt : cfg_B [] R` is never taken). -/
private theorem no_B_nil_halt_in_valid658 {L R : List ℕ} (hv : ValidStack658 .B L R) : L ≠ [] := hv

/-- `ValidStack658` is closed under the macro-transition rules of `target_tm`. -/
private theorem validStack658_step_closed (m : StackMode) (L R : List ℕ) (hv : ValidStack658 m L R)
  :
    ReachesValid658 (evalStackCfg1 m L R) := by
  cases m with
  | A => exact rule_A_valid L R
  | B =>
    rcases L with _ | ⟨_ | _ | a, L'⟩
    · exact False.elim (hv rfl)
    · rcases R with _ | ⟨d, R'⟩
      · exact ReachesValid658.trans (b_zero_nil L') (d_loop_valid L' [false] [])
      · exact ReachesValid658.trans (b_zero_cons d L' R') (d_loop_valid L' [] ((d + 2) :: R'))
    · rcases R with _ | ⟨d, R'⟩
      · exact ReachesValid658.trans (b_one_nil L') (b0_loop_valid L' [false] [])
      · exact ReachesValid658.trans (b_one_cons d L' R') (b0_loop_valid L' [] ((d + 2) :: R'))
    · rcases R with _ | ⟨d, R'⟩
      · exact ReachesValid658.trans (b_add2_nil a L') ((rf_loop_valid [false]).1 (a :: L') [])
      · exact ReachesValid658.trans (b_add2_cons a d L' R') ((rf_loop_valid []).1 (a :: L') ((d +
          2) :: R'))
  | D => exact d_loop_valid L [] R
  | F => exact rule_F_valid L R

/-- Multi-block `1`-run leftward scan in `cfg_B0_ts`:
 `cfg_B0_ts ts (1^k ++ L) R ⊢* cfg_B0_ts (false^k ++ ts) L R`. -/
private theorem b0_ts_ones_run (k : ℕ) : ∀ (ts : List Bool) (L R : List ℕ),
    (cfg_B0_ts ts (List.replicate k 1 ++ L) R) [target_tm]⊢*
    (cfg_B0_ts (List.replicate k false ++ ts) L R) := by
  induction k with
  | zero =>
    intro ts L R
    exact ⟨0, rfl⟩
  | succ k ih =>
    intro ts L R
    have h_step : (cfg_B0_ts ts (List.replicate (k + 1) 1 ++ L) R) [target_tm]⊢⁺
        (cfg_B0_ts (false :: ts) (List.replicate k 1 ++ L) R) := by
      rw [List.replicate_succ, List.cons_append]
      exact b0_ts_one ts (List.replicate k 1 ++ L) R
    refine stepStar_trans (stepPlus_stepStar h_step) ?_
    refine stepStar_trans (ih (false :: ts) L R) ?_
    have h_rep : List.replicate k false ++ (false :: ts) = List.replicate (k + 1) false ++ ts := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]

/-- Infinite family of `ValidStack658` configurations `cfg_B (1 :: 1^k) []` that halt via
 `b_one_nil`, `b0_ts_ones_run`, and `b0_ts_nil`. -/
private theorem b_ones_run_nil_halts (k : ℕ) :
    ∃ cfg_halt, ((cfg_B (1 :: List.replicate k 1) []) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone ∧
      ValidStack658 .B (1 :: List.replicate k 1) [] := by
  have h1 : (cfg_B (1 :: List.replicate k 1) []) [target_tm]⊢⁺
      (cfg_B0_ts [false] (List.replicate k 1) []) :=
    b_one_nil (List.replicate k 1)
  have h2 : (cfg_B0_ts [false] (List.replicate k 1) []) [target_tm]⊢*
      (cfg_B0_ts (List.replicate k false ++ [false]) [] []) := by
    simpa using b0_ts_ones_run k [false] [] []
  have h3 := b0_ts_nil (List.replicate k false ++ [false]) []
  exact ⟨_, stepPlus_trans (stepPlus_stepStar_stepPlus h1 h2) h3, rfl, List.cons_ne_nil _ _⟩

/-- 2-Round `0 :: 1 :: 0` Erosion Halting Theorem (`d_zero_one_zero_erodes_and_halts`):
 even when `L = [0, 1, 0]` has no adjacent `0 :: 0` and ends with `0`, `cfg_D [0, 1, 0] []`
 erodes the separating `1` into `0` via `d_ts_zero_succ 0` in Round 1 (`cfg_B [0, 1, 0, 0] []`),
 and in Round 2 scans past `1`, hits `[0, 0]` via `d_ts_zero_zero`, and halts via `b0_ts_nil`. -/
private theorem d_zero_one_zero_erodes_and_halts :
    ∃ cfg_halt, ((cfg_D [0, 1, 0] []) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone ∧
      ValidStack658 .D [0, 1, 0] [] := by
  have h1 : (cfg_D [0, 1, 0] []) [target_tm]⊢⁺ (cfg_RF [false] [0, 0] []) :=
    d_ts_zero_succ 0 [] [0] []
  have h2 : (cfg_RF [false] [0, 0] []) [target_tm]⊢⁺ (cfg_RF [] [1, 0, 0] []) :=
    rf_false [] [0, 0] []
  have h3 : (cfg_RF [] [1, 0, 0] []) [target_tm]⊢⁺ (cfg_B [0, 1, 0, 0] []) :=
    f_nil [1, 0, 0]
  have h4 : (cfg_B [0, 1, 0, 0] []) [target_tm]⊢⁺ (cfg_D_ts [false] [1, 0, 0] []) :=
    b_zero_nil [1, 0, 0]
  have h5 : (cfg_D_ts [false] [1, 0, 0] []) [target_tm]⊢⁺ (cfg_D_ts [false, false] [0, 0] []) :=
    d_ts_one [false] [0, 0] []
  have h6 : (cfg_D_ts [false, false] [0, 0] []) [target_tm]⊢⁺
      (cfg_B0_ts [false, false, false] [] []) :=
    d_ts_zero_zero [false, false] [] []
  have h7 := b0_ts_nil [false, false, false] []
  exact ⟨_, stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3
    (stepPlus_trans h4 (stepPlus_trans h5 (stepPlus_trans h6 h7))))), rfl, trivial⟩

-- ============================================================================
-- Audit & Packaging Theorems for `IsStackCryptid`
-- ============================================================================

private theorem init_to_B : (init ([] : List (Fin 2))) [target_tm]⊢⁺ cfg_B [0] [] := by
  rw [init_nil]
  exact a_nil_nil

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List ℕ),
      ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a) := by
  refine ⟨.B, [0, 1, 0], [], ?_, by decide, ⟨1, by decide, by decide⟩⟩
  change (init ([] : List (Fin 2))) [target_tm]⊢⁺ cfg_B [0, 1, 0] []
  rw [init_nil]
  unfold cfg_B
  rw [encLeft_cons 0 [1, 0], encLeft_cons 1 [0], encLeft_cons 0 [], encLeft_nil, encRight_nil]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 19

private theorem stack_transfer :
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f
          R))) ∨
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z ::
          R))) :=
  Or.inr ⟨.F, .B, 0, id, fun L => 0 :: L,
    fun s => by simp,
    fun z L R => f_zero L (z :: R)⟩

private theorem audit_encLeft_head (a : ℕ) (L : List ℕ) : (encLeft1 (a :: L)).head = 1 := by
  cases a with
  | zero => rw [encLeft_zero L]; exact Turing.ListBlank.head_cons 1 _
  | succ a => rw [encLeft_succ a L]; exact Turing.ListBlank.head_cons 1 _

private theorem audit_encRight_head (d : ℕ) (R : List ℕ) : (encRight1 (d :: R)).head = 1 := by
  cases d with
  | zero => rw [encRight_zero R]; exact Turing.ListBlank.head_cons 1 _
  | succ d => rw [encRight_succ d R]; exact Turing.ListBlank.head_cons 1 _

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List ℕ, encLeft1 L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨_ | a, L'⟩
  · have h0 := congrArg ListBlank.head h
    simp at h0
  · rw [encLeft_zero L'] at h
    rcases L' with _ | ⟨b, L''⟩
    · have h3 := congrArg (fun s => s.tail.tail.tail.head) h
      simp at h3
    · have h2 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, audit_encLeft_head b L''] at h2
      nomatch h2
  · rw [encLeft_succ a L'] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, audit_encLeft_head a L'] at h1
    nomatch h1

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List ℕ, encRight1 R ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨_ | d, R'⟩
  · have h0 := congrArg ListBlank.head h
    simp at h0
  · rw [encRight_zero R'] at h
    rcases R' with _ | ⟨e, R''⟩
    · have h3 := congrArg (fun s => s.tail.tail.tail.head) h
      simp at h3
    · have h2 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, audit_encRight_head e R''] at h2
      nomatch h2
  · rw [encRight_succ d R'] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, audit_encRight_head d R'] at h1
    nomatch h1

private theorem audit_block_encoding :
    ∃ strideL offsetL sepL strideR offsetR sepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧
      (∀ a L,
        encLeft1 (a :: L) = (encLeft1 L <+ (([0] : List (Fin 2)) ^ sepL)) <+
          (([1] : List (Fin 2)) ^ (strideL * a + offsetL))) ∧
      (∀ d R,
        encRight1 (d :: R) = (([1] : List (Fin 2)) ^ (strideR * d + offsetR)) +>
          ((([0] : List (Fin 2)) ^ sepR) +> encRight1 R)) := by
  refine
    ⟨1, 1, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro a L; rfl
  · intro d R; rfl

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.A, .B, .D, .F], by decide, ?_⟩
  intro m
  cases m with
  | A => exact List.Mem.head _
  | B => exact List.Mem.tail _ (List.Mem.head _)
  | D => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | F => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

private theorem audit_valid_stack_modes : IsValidStackModes encLeft1 encRight1 evalStackCfg1 := by
  intro m
  cases m with
  | A => exact ⟨A, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | B => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | D => exact ⟨D, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | F => exact ⟨F, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩


-- ============================================================================
-- Pair-Stack (`List (ℕ × ℕ)`) Lift of 1-Digit Stack System (`maxSep = 1`)
-- ============================================================================

private def encLeft (L : List (ℕ × ℕ)) : ListBlank (Fin 2) := encLeft1 (L.map Prod.fst)
private def encRight (R : List (ℕ × ℕ)) : ListBlank (Fin 2) := encRight1 (R.map Prod.fst)

private def evalStackCfg (m : StackMode) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  evalStackCfg1 m (L.map Prod.fst) (R.map Prod.fst)

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R


-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  Stack.HasStackReduction.of_oneDigit target_tm StackMode encLeft1 encRight1 evalStackCfg1
    IsInStackSystem1 ⟨
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB0LF_1LC1RF_HHH1LD_0LE0LB_0RA0LA_0RA1RB
