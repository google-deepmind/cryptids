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
# Busy Beaver Holdout `1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---`.

A fixed `00`-separator counter sweep (`F`, `B1`, `B0`) featuring full-tape sweeps
(`f_full_sweep`), Euclidean parity splitting (`Nat.div_add_mod d 2`), an unbounded
`k`-level odd carry cascade (`odd_cascade_B1`), complete even turnaround
(`even_turnaround_B1`), and the step-closed structural invariant `ValidStack451`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LAHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 1 => none

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack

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
@[simp] private theorem init_nil : (init ([] : List (Fin 2))) =
  ⟨some A, ⟨0, default, default⟩⟩ := rfl

omit [Inhabited Γ] in
@[simp]
private theorem list_pow_add (l : List Γ) (n m : Nat) : l^(n + m) = l^n ++ l^m :=
  BusyBeaver.list_pow_add l n m

omit [Inhabited Γ] in
private theorem list_pow_add_comm (l : List Γ) (n m : Nat) : l^n ++ l^m = l^m ++ l^n := by
  rw [← list_pow_add, add_comm, list_pow_add]

private theorem listblank_append_pow_add (s : ListBlank (Fin 2)) (n m : ℕ) :
    (s <+ (([1] : List (Fin 2)) ^ n)) <+ (([1] : List (Fin 2)) ^ m) =
    s <+ (([1] : List (Fin 2)) ^ (n + m)) := by
  rw [listblank_append_append, list_pow_add_comm, ← list_pow_add]

private theorem listblank_right_pow_add (s : ListBlank (Fin 2)) (n m : ℕ) :
    (([1] : List (Fin 2)) ^ n) +> ((([1] : List (Fin 2)) ^ m) +> s) =
    (([1] : List (Fin 2)) ^ (n + m)) +> s := by
  rw [← listblank_append_right_assoc, ← list_pow_add]

private def encLeft1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: L => (encLeft1 L <+ ([0, 0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (a + 1))

private def encRight1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | d :: R => (([1] : List (Fin 2)) ^ (d + 1)) +> (([0, 0] : List (Fin 2)) +> encRight1 R)

@[simp] private theorem encLeft_nil : encLeft1 [] = default := rfl
@[simp] private theorem encLeft_cons (a : ℕ) (L : List ℕ) :
    encLeft1 (a :: L) = (encLeft1 L <+ ([0,
      0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight1 [] = default := rfl
@[simp] private theorem encRight_cons (d : ℕ) (R : List ℕ) :
    encRight1 (d :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> (([0,
      0] : List (Fin 2)) +> encRight1 R) := rfl

private def bumpHead : List ℕ → List ℕ
  | [] => [0]
  | b :: L => (b + 1) :: L

private theorem encLeft_cons_one (L : List ℕ) :
    (1 : Fin 2) >> encLeft1 L = encLeft1 (bumpHead L) := by
  cases L with
  | nil => simp [bumpHead, encLeft1]
  | cons b L' => rfl

private theorem encRight_cons_one (R : List ℕ) :
    (1 : Fin 2) >> encRight1 R = encRight1 (bumpHead R) := by
  cases R with
  | nil => simp [bumpHead, encRight1]
  | cons d R' => rfl

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, multiStep_zero, listblank_append_cons,
      listblank_append_nil]
  try rfl))
local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    default_head]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
    zero_cons_default, default_head, default_tail]))
local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

private theorem list_pow_append_one (u : List (Fin 2)) (k : ℕ) :
    u ^ k ++ u = u ^ (k + 1) := by
  have h := list_pow_add_comm u k 1
  dsimp [HPow.hPow, List.replicate, List.flatten] at h ⊢
  rw [List.append_nil] at h
  exact h

private theorem shift_D_1 (k : ℕ) (l r : ListBlank (Fin 2)) :
    (⟨some D, ⟨1, l, (([1] : List (Fin 2)) ^ k) +> r⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢*
    ⟨some D, ⟨1, (([1] : List (Fin 2)) ^ k) +> l, r⟩⟩ := by
  induction k generalizing l r with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have h1 : (⟨some D,
      ⟨1, l, (([1] : List (Fin 2)) ^ (k + 1)) +> r⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
        ⟨some D, ⟨1, (1 : Fin 2) >> l, (([1] : List (Fin 2)) ^ k) +> r⟩⟩ := by
      rw [pow_succ_list, listblank_append_right_assoc]
      execute 1
    have h2 := ih ((1 : Fin 2) >> l) r
    have h3 := stepPlus_stepStar (stepPlus_stepStar_stepPlus h1 h2)
    have h_pow : (([1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> l) =
        (([1] : List (Fin 2)) ^ (k + 1)) +> l := by
      change (([1] : List (Fin 2)) ^ k) +> (([1] : List (Fin 2)) +> l) = _
      rw [← listblank_append_right_assoc, list_pow_append_one]
    rwa [h_pow] at h3

private theorem shift_E_1 (k : ℕ) (l r : ListBlank (Fin 2)) :
    (((([1] : List (Fin 2)) ^ k) +> l) <{{E}} r) [target_tm]⊢*
    (l <{{E}} ((([1] : List (Fin 2)) ^ k) +> r)) := by
  induction k generalizing l r with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have h1 : (((([1] : List (Fin 2)) ^ (k + 1)) +> l) <{{E}} r) [target_tm]⊢⁺
        (((([1] : List (Fin 2)) ^ k) +> l) <{{E}} ((1 : Fin 2) >> r)) := by
      rw [pow_succ_list, listblank_append_right_assoc]
      execute 1
    have h2 := ih l ((1 : Fin 2) >> r)
    have h3 := stepPlus_stepStar (stepPlus_stepStar_stepPlus h1 h2)
    have h_pow : (([1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> r) =
        (([1] : List (Fin 2)) ^ (k + 1)) +> r := by
      change (([1] : List (Fin 2)) ^ k) +> (([1] : List (Fin 2)) +> r) = _
      rw [← listblank_append_right_assoc, list_pow_append_one]
    rwa [h_pow] at h3

private theorem f_transfer (a : ℕ) (l r : ListBlank (Fin 2)) :
    (⟨some F,
      ⟨0, (l <+ ([0, 0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (a + 1)),
        r⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    ⟨some F, ⟨0, l, (([1] : List (Fin 2)) ^ (a + 1)) +> (([0, 0] : List (Fin 2)) +> r)⟩⟩ := by
  rw [pow_succ_list, listblank_append_right_assoc]
  iterate 2 step
  refine stepStar_trans (shift_E_1 a (l <+ ([0,
    0] : List (Fin 2))) ((0 : Fin 2) >> (0 : Fin 2) >> r)) ?_
  execute 1

private def cfg_F (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨0, encLeft1 L, encRight1 R⟩⟩

private def cfg_B1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, ([1] : List (Fin 2)) +> encLeft1 L, encRight1 R⟩⟩

private def cfg_B0 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, ([1, 0, 0] : List (Fin 2)) +> encLeft1 L, ([1] : List (Fin 2)) +> encRight1 R⟩⟩

private inductive StackMode
  | F
  | B1
  | B0
  deriving DecidableEq

private def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .F, L, R => cfg_F L R
  | .B1, L, R => cfg_B1 L R
  | .B0, L, R => cfg_B0 L R

private def IsInStackSystem1 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R

-- Mode F rules

private theorem rule_F_nil (R : List ℕ) :
    (cfg_F [] R) [target_tm]⊢⁺ (cfg_B1 [] R) := by
  unfold cfg_F cfg_B1
  rw [encLeft_nil]
  execute 2

private theorem rule_F_cons (a : ℕ) (L R : List ℕ) :
    (cfg_F (a :: L) R) [target_tm]⊢⁺ (cfg_F L (a :: R)) := by
  unfold cfg_F
  rw [encLeft_cons a L, encRight_cons a R]
  exact f_transfer a (encLeft1 L) (encRight1 R)

-- Mode B1 rules

private theorem rule_B1_nil (L : List ℕ) :
    (cfg_B1 L []) [target_tm]⊢⁺ (cfg_F (0 :: L) [0]) := by
  unfold cfg_B1 cfg_F
  rw [encRight_nil, encLeft_cons 0 L, encRight_cons 0 [], encRight_nil]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 8

private theorem rule_B1_zero_nil (L : List ℕ) :
    (cfg_B1 L [0]) [target_tm]⊢⁺ (cfg_F (2 :: L) [0]) := by
  unfold cfg_B1 cfg_F
  rw [encRight_cons 0 [], encRight_nil, encLeft_cons 2 L]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 14

private theorem rule_B1_zero_cons (L R : List ℕ) (d : ℕ) :
    (cfg_B1 L (0 :: d :: R)) [target_tm]⊢⁺ (cfg_F ((d + 3) :: L) (bumpHead R)) := by
  unfold cfg_B1 cfg_F
  rw [encRight_cons 0 (d :: R), encRight_cons d R, encLeft_cons (d + 3) L, ← encRight_cons_one R]
  have hd1 : d + 1 = 1 + d := by omega
  rw [hd1, ← listblank_right_pow_add (([0, 0] : List (Fin 2)) +> encRight1 R) 1 d]
  have hd4 : d + 3 + 1 = 1 + (d + 3) := by omega
  rw [hd4, ← listblank_right_pow_add (([0, 0] : List (Fin 2)) +> encLeft1 L) 1 (d + 3),
      ← listblank_right_pow_add (([0, 0] : List (Fin 2)) +> encLeft1 L) d 3]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  iterate 12 step
  refine stepStar_trans (shift_D_1 d ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
    (0 : Fin 2) >> encLeft1 L) ((0 : Fin 2) >> (0 : Fin 2) >> encRight1 R)) ?_
  execute 3

private theorem rule_B1_one (L R : List ℕ) :
    (cfg_B1 L (1 :: R)) [target_tm]⊢⁺ (cfg_B0 (bumpHead L) R) := by
  unfold cfg_B1 cfg_B0
  rw [encRight_cons 1 R]
  simp only [listblank_append_cons, listblank_append_nil, encLeft_cons_one L]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 7

private theorem rule_B1_add_two (L R : List ℕ) (d : ℕ) :
    (cfg_B1 L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_B1 (bumpHead L) (d :: bumpHead R)) := by
  unfold cfg_B1
  rw [encRight_cons (d + 2) R, encRight_cons d (bumpHead R), ← encRight_cons_one R]
  have hd3 : d + 2 + 1 = 3 + d := by omega
  rw [hd3, ← listblank_right_pow_add (([0, 0] : List (Fin 2)) +> encRight1 R) 3 d]
  simp only [listblank_append_cons, listblank_append_nil, encLeft_cons_one L]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  iterate 3 step
  refine stepStar_trans (shift_D_1 d ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft1
    (bumpHead L)) ((0 : Fin 2) >> (0 : Fin 2) >> encRight1 R)) ?_
  have h_mid : (⟨some D,
    ⟨1, (([1] : List (Fin 2)) ^ d) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft1 (bumpHead L)),
        (0 : Fin 2) >> (0 : Fin 2) >> encRight1 R⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      ⟨some F,
        ⟨0, (((0 : Fin 2) >> encLeft1 (bumpHead L)) <+ ([0,
          0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (d + 1)),
            (1 : Fin 2) >> encRight1 R⟩⟩ := by
    rw [pow_succ_list, listblank_append_right_assoc]
    execute 3
  refine stepPlus_stepStar (stepPlus_trans h_mid ?_)
  refine stepPlus_trans (f_transfer d ((0 : Fin 2) >> encLeft1 (bumpHead L)) ((1 : Fin 2) >>
    encRight1 R)) ?_
  execute 2

-- Mode B0 rules

private theorem rule_B0_nil_nil :
    (cfg_B0 [] []) [target_tm]⊢⁺ (cfg_F [2] [0]) := by
  unfold cfg_B0 cfg_F
  rw [encLeft_nil, encRight_nil, encLeft_cons 2 [], encLeft_nil, encRight_cons 0 [], encRight_nil]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 14

private def cfg_Halt_B0 (b : ℕ) (L : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨1, (encLeft1 L <+ ([0, 0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ b),
    [1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1] +> default⟩⟩

private theorem rule_B0_cons_nil (b : ℕ) (L : List ℕ) :
    ((cfg_B0 (b :: L) []) [target_tm]⊢⁺ (cfg_Halt_B0 b L)) ∧
    (step target_tm (cfg_Halt_B0 b L)).isNone := by
  refine ⟨?_, rfl⟩
  unfold cfg_B0 cfg_Halt_B0
  rw [encLeft_cons b L, encRight_nil, pow_succ_list, listblank_append_right_assoc]
  execute 58

private theorem rule_B0_zero (L R : List ℕ) :
    (cfg_B0 L (0 :: R)) [target_tm]⊢⁺ (cfg_B0 (0 :: L) R) := by
  unfold cfg_B0
  rw [encRight_cons 0 R, encLeft_cons 0 L]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 7

private theorem rule_B0_succ (L R : List ℕ) (d : ℕ) :
    (cfg_B0 L ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_B1 (0 :: L) (d :: bumpHead R)) := by
  unfold cfg_B0 cfg_B1
  rw [encRight_cons (d + 1) R, encLeft_cons 0 L, encRight_cons d (bumpHead R),
    ← encRight_cons_one R]
  have hd2 : d + 1 + 1 = 2 + d := by omega
  rw [hd2, ← listblank_right_pow_add (([0, 0] : List (Fin 2)) +> encRight1 R) 2 d]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  iterate 3 step
  refine stepStar_trans (shift_D_1 d ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
    (0 : Fin 2) >> (0 : Fin 2) >> encLeft1 L) ((0 : Fin 2) >> (0 : Fin 2) >> encRight1 R)) ?_
  have h_mid : (⟨some D,
    ⟨1, (([1] : List (Fin 2)) ^ d) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
        encLeft1 L),
          (0 : Fin 2) >> (0 : Fin 2) >> encRight1 R⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      ⟨some F,
        ⟨0, (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft1 L) <+ ([0,
          0] : List (Fin 2))) <+ (([1] : List (Fin 2)) ^ (d + 1)),
            (1 : Fin 2) >> encRight1 R⟩⟩ := by
    rw [pow_succ_list, listblank_append_right_assoc]
    execute 3
  refine stepPlus_stepStar (stepPlus_trans h_mid ?_)
  refine stepPlus_trans (f_transfer d ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
    encLeft1 L) ((1 : Fin 2) >> encRight1 R)) ?_
  execute 2

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List ℕ),
      ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a) := by
  have h0 : (init []) [target_tm]⊢⁺ cfg_B1 [] [] := by
    rw [init_nil]
    unfold cfg_B1
    rw [encLeft_nil, encRight_nil]
    execute 1
  have h1 : (cfg_B1 [] []) [target_tm]⊢⁺ cfg_F [0] [0] := rule_B1_nil []
  have h2 : (cfg_F [0] [0]) [target_tm]⊢⁺ cfg_F [] [0, 0] := rule_F_cons 0 [] [0]
  have h3 : (cfg_F [] [0, 0]) [target_tm]⊢⁺ cfg_B1 [] [0, 0] := rule_F_nil [0, 0]
  have h4 : (cfg_B1 [] [0, 0]) [target_tm]⊢⁺ cfg_F [3] [0] := rule_B1_zero_cons [] [] 0
  have h5 : (cfg_F [3] [0]) [target_tm]⊢⁺ cfg_F [] [3, 0] := rule_F_cons 3 [] [0]
  have h6 : (cfg_F [] [3, 0]) [target_tm]⊢⁺ cfg_B1 [] [3, 0] := rule_F_nil [3, 0]
  have h7 : (cfg_B1 [] [3, 0]) [target_tm]⊢⁺ cfg_B1 [0] [1, 1] := rule_B1_add_two [] [0] 1
  refine
    ⟨.B1, [0], [1, 1],
      stepPlus_trans h0 (stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3 (stepPlus_trans h4
        (stepPlus_trans h5 (stepPlus_trans h6 h7)))))), by decide, ⟨1, by decide, by decide⟩⟩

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
  Or.inl ⟨.F, .F, 0, id, fun R => 0 :: R,
    fun s => by simp,
    fun z L R => rule_F_cons 0 (z :: L) R⟩

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | F =>
    rcases L with _ | ⟨a, L'⟩
    · exact ⟨cfg_B1 [] R, rule_F_nil R, Or.inl ⟨.B1, [], R, rfl⟩⟩
    · exact ⟨cfg_F L' (a :: R), rule_F_cons a L' R, Or.inl ⟨.F, L', a :: R, rfl⟩⟩
  | B1 =>
    rcases R with _ | ⟨_ | _ | d, R'⟩
    · exact ⟨cfg_F (0 :: L) [0], rule_B1_nil L, Or.inl ⟨.F, 0 :: L, [0], rfl⟩⟩
    · rcases R' with _ | ⟨d, R''⟩
      · exact ⟨cfg_F (2 :: L) [0], rule_B1_zero_nil L, Or.inl ⟨.F, 2 :: L, [0], rfl⟩⟩
      · exact
          ⟨cfg_F ((d + 3) :: L) (bumpHead R''), rule_B1_zero_cons L R'' d, Or.inl
            ⟨.F, (d + 3) :: L, bumpHead R'', rfl⟩⟩
    · exact ⟨cfg_B0 (bumpHead L) R', rule_B1_one L R', Or.inl ⟨.B0, bumpHead L, R', rfl⟩⟩
    · exact
        ⟨cfg_B1 (bumpHead L) (d :: bumpHead R'), rule_B1_add_two L R' d, Or.inl
          ⟨.B1, bumpHead L, d :: bumpHead R', rfl⟩⟩
  | B0 =>
    rcases R with _ | ⟨_ | d, R'⟩
    · rcases L with _ | ⟨b, L'⟩
      · exact ⟨cfg_F [2] [0], rule_B0_nil_nil, Or.inl ⟨.F, [2], [0], rfl⟩⟩
      · obtain ⟨hstep, hnone⟩ := rule_B0_cons_nil b L'
        exact ⟨cfg_Halt_B0 b L', hstep, Or.inr hnone⟩
    · exact ⟨cfg_B0 (0 :: L) R', rule_B0_zero L R', Or.inl ⟨.B0, 0 :: L, R', rfl⟩⟩
    · exact
        ⟨cfg_B1 (0 :: L) (d :: bumpHead R'), rule_B0_succ L R' d, Or.inl
          ⟨.B1, 0 :: L, d :: bumpHead R', rfl⟩⟩

private theorem audit_encLeft_head (a : ℕ) (L : List ℕ) : (encLeft1 (a :: L)).head = 1 := by
  rw [encLeft_cons, Nat.add_comm a 1]; simp

private theorem audit_encRight_head (d : ℕ) (R : List ℕ) : (encRight1 (d :: R)).head = 1 := by
  rw [encRight_cons, Nat.add_comm d 1]; simp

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
    ⟨1, 1, 2, 1, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro a L; simp
  · intro d R; simp

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List ℕ, encLeft1 L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨_ | a, L'⟩
  · have h1 := congrArg ListBlank.head h
    simp at h1
  · have h1 := congrArg (fun s => s.tail.tail.head) h
    simp [encLeft1, list_pow_succ] at h1
  · have h_split : a + 1 + 1 = 2 + a := by omega
    have h1 := congrArg (fun s => s.tail.head) h
    rw [encLeft_cons (a + 1), h_split, list_pow_add, listblank_append_right_assoc] at h1
    simp [list_pow_succ] at h1

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List ℕ, encRight1 R ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨_ | d, R'⟩
  · have h1 := congrArg ListBlank.head h
    simp at h1
  · have h1 := congrArg (fun s => s.tail.tail.head) h
    simp [encRight1, list_pow_succ] at h1
  · have h_split : d + 1 + 1 = 2 + d := by omega
    have h1 := congrArg (fun s => s.tail.head) h
    rw [encRight_cons (d + 1), h_split, list_pow_add, listblank_append_right_assoc] at h1
    simp [list_pow_succ] at h1

private theorem audit_modes_finite :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.F, .B1, .B0], by decide, ?_⟩
  intro m; cases m <;> simp

private theorem audit_modes_valid : IsValidStackModes encLeft1 encRight1 evalStackCfg1 := by
  intro m; cases m with
  | F => exact ⟨F, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | B1 => exact ⟨B, .id [1], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | B0 => exact ⟨B, .id [1, 0, 0], .id [1], by decide, by decide, Or.inl (fun _ _ => rfl)⟩


-- ============================================================================
-- Pair-Stack (`List (ℕ × ℕ)`) Lift of 1-Digit Stack System (`maxSep = 1`)
-- ============================================================================

private def encLeft (L : List (ℕ × ℕ)) : ListBlank (Fin 2) := encLeft1 (L.map Prod.fst)
private def encRight (R : List (ℕ × ℕ)) : ListBlank (Fin 2) := encRight1 (R.map Prod.fst)

private def evalStackCfg (m : StackMode) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  evalStackCfg1 m (L.map Prod.fst) (R.map Prod.fst)

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R


-- ============================================================================
-- Section 7B: Full `F`-Sweep, `B0` Elimination, and Parity Countdown Contractions
-- ============================================================================

/-- Left-to-right stack transfer helper: reverses `L` onto `R`. -/
private def sweepList : List ℕ → List ℕ → List ℕ
  | [], R => R
  | a :: L, R => sweepList L (a :: R)

@[simp] private theorem sweepList_nil (R : List ℕ) : sweepList [] R = R := rfl
@[simp] private theorem sweepList_cons (a : ℕ) (L R : List ℕ) :
    sweepList (a :: L) R = sweepList L (a :: R) := rfl

/-- Complete `F`-stack sweep: `cfg_F L R` transfers all blocks of `L` onto `R` and enters
 `cfg_B1 [] (sweepList L R)`. -/
private theorem f_full_sweep (L R : List ℕ) :
    (cfg_F L R) [target_tm]⊢⁺ (cfg_B1 [] (sweepList L R)) := by
  induction L generalizing R with
  | nil => exact rule_F_nil R
  | cons a L' ih => exact stepPlus_trans (rule_F_cons a L' R) (ih (a :: R))

/-- Iterated `bumpHead` (`k` applications of `bumpHead`). -/
private def bumpHeadBy : ℕ → List ℕ → List ℕ
  | 0, S => S
  | k + 1, S => bumpHeadBy k (bumpHead S)

@[simp] private theorem bumpHeadBy_zero (S : List ℕ) : bumpHeadBy 0 S = S := rfl
@[simp] private theorem bumpHeadBy_succ (k : ℕ) (S : List ℕ) :
    bumpHeadBy (k + 1) S = bumpHeadBy k (bumpHead S) := rfl

@[simp] private theorem bumpHeadBy_cons (k c : ℕ) (R : List ℕ) :
    bumpHeadBy k (c :: R) = (c + k) :: R := by
  induction k generalizing c with
  | zero => simp [bumpHeadBy]
  | succ k ih =>
    rw [bumpHeadBy_succ, show bumpHead (c :: R) = (c + 1) :: R from rfl, ih]
    exact congrArg (· :: R) (by omega)

/-- Stride-2 `B1` countdown loop: decrements the top right digit by `2 * k` while applying
 `bumpHeadBy k` to both `L` and `R`. -/
private theorem accel_B1_add_two (k d : ℕ) (L R : List ℕ) :
    (cfg_B1 L ((d + 2 * k) :: R)) [target_tm]⊢*
      (cfg_B1 (bumpHeadBy k L) (d :: bumpHeadBy k R)) := by
  induction k generalizing d L R with
  | zero =>
    simp [bumpHeadBy]
  | succ k ih =>
    have h_split : d + 2 * (k + 1) = (d + 2 * k) + 2 := by omega
    rw [h_split, bumpHeadBy_succ, bumpHeadBy_succ]
    refine stepStar_trans (stepPlus_stepStar (rule_B1_add_two L R (d + 2 * k))) ?_
    exact ih d (bumpHead L) (bumpHead R)

/-- Mode-`B0` elimination contraction when the next right digit is positive (`d + 1 ≥ 1`):
 `cfg_B1 L (1 :: (d + 1) :: R)` steps through `cfg_B0` directly back to `cfg_B1` without
 touching the `rule_B0_cons_nil` halting branch. -/
private theorem rule_B1_one_succ (L R : List ℕ) (d : ℕ) :
    (cfg_B1 L (1 :: (d + 1) :: R)) [target_tm]⊢⁺ (cfg_B1 (0 :: bumpHead L) (d :: bumpHead R)) :=
  stepPlus_trans (rule_B1_one L ((d + 1) :: R)) (rule_B0_succ (bumpHead L) R d)

/-- Complete odd-digit carry contraction in `B1` across `(1 + 2 * k) :: (d + 1) :: R`. -/
private theorem odd_carry_B1 (k d : ℕ) (L R : List ℕ) :
    (cfg_B1 L ((1 + 2 * k) :: (d + 1) :: R)) [target_tm]⊢⁺
      (cfg_B1 (0 :: bumpHead (bumpHeadBy k L)) ((d + k) :: bumpHead R)) := by
  have h1 := accel_B1_add_two k 1 L ((d + 1) :: R)
  rw [bumpHeadBy_cons] at h1
  have h_eq : d + 1 + k = (d + k) + 1 := by omega
  rw [h_eq] at h1
  exact stepStar_stepPlus_stepPlus h1 (rule_B1_one_succ (bumpHeadBy k L) R (d + k))

/-- Complete even-digit turnaround in `B1` across `(0 + 2 * k) :: d :: R` into `cfg_F`. -/
private theorem even_turnaround_B1 (k d : ℕ) (L R : List ℕ) :
    (cfg_B1 L ((0 + 2 * k) :: d :: R)) [target_tm]⊢⁺
      (cfg_F ((d + k + 3) :: bumpHeadBy k L) (bumpHead R)) := by
  have h1 := accel_B1_add_two k 0 L (d :: R)
  rw [bumpHeadBy_cons] at h1
  exact stepStar_stepPlus_stepPlus h1 (rule_B1_zero_cons (bumpHeadBy k L) R (d + k))

/-- Odd-digit carry contraction in `B1` for any odd top digit `2 * (k + 1) + 1 ≥ 3`,
 even when the second right digit `d` is `0` (since `accel_B1_add_two` bumps `d` by `k + 1 ≥ 1`). -/
private theorem odd_ge3_carry_B1 (k d : ℕ) (L R : List ℕ) :
    (cfg_B1 L ((2 * (k + 1) + 1) :: d :: R)) [target_tm]⊢⁺
      (cfg_B1 (0 :: bumpHead (bumpHeadBy (k + 1) L)) ((d + k) :: bumpHead R)) := by
  have h_eq0 : 2 * (k + 1) + 1 = 1 + 2 * (k + 1) := by omega
  rw [h_eq0]
  have h1 := accel_B1_add_two (k + 1) 1 L (d :: R)
  rw [bumpHeadBy_cons] at h1
  have h_eq1 : d + (k + 1) = (d + k) + 1 := by omega
  rw [h_eq1] at h1
  exact stepStar_stepPlus_stepPlus h1 (rule_B1_one_succ (bumpHeadBy (k + 1) L) R (d + k))

/-- Bottom-of-stack Halving-Tower step in `B1`:
 `cfg_B1 L [2 * (k + 1) + 1, 0]` halves the bottom odd digit `2k + 3 ↦ k` while keeping
 the trailing `0` shield (`[k, 0]`) via `bumpHead [] = [0]`. -/
private theorem bottom_odd_halve_B1 (k : ℕ) (L : List ℕ) :
    (cfg_B1 L [2 * (k + 1) + 1, 0]) [target_tm]⊢⁺
      (cfg_B1 (0 :: bumpHead (bumpHeadBy (k + 1) L)) [k, 0]) := by
  have h := odd_ge3_carry_B1 k 0 L []
  dsimp [bumpHead] at h
  rwa [Nat.zero_add] at h

/-- Bottom-of-stack even turnaround in `B1`:
 `cfg_B1 L [2 * k, 0]` turns around cleanly into `cfg_F ((k + 3) :: bumpHeadBy k L) [0]`. -/
private theorem bottom_even_turnaround_B1 (k : ℕ) (L : List ℕ) :
    (cfg_B1 L [2 * k, 0]) [target_tm]⊢⁺
      (cfg_F ((k + 3) :: bumpHeadBy k L) [0]) := by
  have h := even_turnaround_B1 k 0 L []
  dsimp [bumpHead] at h
  rw [Nat.zero_add, Nat.zero_add] at h
  exact h

private theorem bumpHead_ne_nil (S : List ℕ) : bumpHead S ≠ [] := by
  cases S <;> simp [bumpHead]

/-- Step-closed structural stack invariant for `` (holding from step 2, `cfg_F [0] [0]`):
 - In `.F`: `R ≠ [] ∧ (L ≠ [] ∨ 2 ≤ R.length)`
 - In `.B1`: `L ≠ [] ∨ 2 ≤ R.length`
 - In `.B0`: `L ≠ []` -/
private def ValidStack451 : StackMode → List ℕ → List ℕ → Prop
  | .F, L, R => R ≠ [] ∧ (L ≠ [] ∨ 2 ≤ R.length)
  | .B1, L, R => L ≠ [] ∨ 2 ≤ R.length
  | .B0, L, _ => L ≠ []

/-- Blank tape `init []` reaches `cfg_F [0] [0]` satisfying `ValidStack451`. -/
private theorem init_reaches_validStack451 :
    ∃ m L R, ((init []) [target_tm]⊢⁺ evalStackCfg1 m L R) ∧ ValidStack451 m L R := by
  refine ⟨.F, [0], [0], ?_, by simp [ValidStack451]⟩
  have h1 : (init ([] : List (Fin 2))) [target_tm]⊢⁺ cfg_B1 [] [] := by
    rw [init_nil]
    unfold cfg_B1
    rw [encLeft_nil, encRight_nil]
    execute 1
  exact stepPlus_trans h1 (rule_B1_nil [])

/-- Under `ValidStack451`, the empty-stack `B0` branch `rule_B0_nil_nil` (`cfg_B0 [] []`) is
  unreachable. -/
private theorem no_B0_nil_nil_in_valid451 {L R : List ℕ} (h : ValidStack451 .B0 L R) : L ≠ [] := h

/-- Under `ValidStack451`, every `B1` turnaround configuration `cfg_B1 [] R` has `2 ≤ R.length`
 (so `cfg_B1 [] []` and the immediate-halt precursor `cfg_B1 [] [1]` are unreachable). -/
private theorem no_B1_singleton_turnaround_in_valid451 {R : List ℕ} (h : ValidStack451 .B1 [] R) :
    2 ≤ R.length := by
  rcases h with hL | hR
  · exact False.elim (hL rfl)
  · exact hR

/-- `ValidStack451` is 100% closed under the macro-step transitions of ``. -/
private theorem validStack451_step_closed (m : StackMode) (L R : List ℕ) (h : ValidStack451 m L R) :
    ∃ cfg', ((evalStackCfg1 m L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ m' L' R', cfg' = evalStackCfg1 m' L' R' ∧ ValidStack451 m' L' R') ∨
        (step target_tm cfg').isNone) := by
  cases m with
  | F =>
    rcases h with ⟨hR, hLR⟩
    rcases L with _ | ⟨a, L'⟩
    · have hlen : 2 ≤ R.length := by
        rcases hLR with hL | hlen
        · exact False.elim (hL rfl)
        · exact hlen
      exact ⟨cfg_B1 [] R, rule_F_nil R, Or.inl ⟨.B1, [], R, rfl, Or.inr hlen⟩⟩
    · have hlen : 2 ≤ (a :: R).length := by
        cases R with
        | nil => exact False.elim (hR rfl)
        | cons _ R' => exact Nat.le_add_left 2 R'.length
      exact ⟨cfg_F L' (a :: R), rule_F_cons a L' R,
        Or.inl ⟨.F, L', a :: R, rfl, List.cons_ne_nil a R, Or.inr hlen⟩⟩
  | B1 =>
    rcases R with _ | ⟨_ | _ | d, R'⟩
    · exact ⟨cfg_F (0 :: L) [0], rule_B1_nil L,
        Or.inl ⟨.F, 0 :: L, [0], rfl, List.cons_ne_nil 0 [], Or.inl (List.cons_ne_nil 0 L)⟩⟩
    · rcases R' with _ | ⟨d, R''⟩
      · exact ⟨cfg_F (2 :: L) [0], rule_B1_zero_nil L,
          Or.inl ⟨.F, 2 :: L, [0], rfl, List.cons_ne_nil 0 [], Or.inl (List.cons_ne_nil 2 L)⟩⟩
      · exact ⟨cfg_F ((d + 3) :: L) (bumpHead R''), rule_B1_zero_cons L R'' d,
          Or.inl
            ⟨.F, (d + 3) :: L, bumpHead R'', rfl, bumpHead_ne_nil R'',
              Or.inl (List.cons_ne_nil (d + 3) L)⟩⟩
    · exact ⟨cfg_B0 (bumpHead L) R', rule_B1_one L R',
        Or.inl ⟨.B0, bumpHead L, R', rfl, bumpHead_ne_nil L⟩⟩
    · exact ⟨cfg_B1 (bumpHead L) (d :: bumpHead R'), rule_B1_add_two L R' d,
        Or.inl ⟨.B1, bumpHead L, d :: bumpHead R', rfl, Or.inl (bumpHead_ne_nil L)⟩⟩
  | B0 =>
    rcases R with _ | ⟨_ | d, R'⟩
    · rcases L with _ | ⟨b, L'⟩
      · exact False.elim (h rfl)
      · obtain ⟨hstep, hnone⟩ := rule_B0_cons_nil b L'
        exact ⟨cfg_Halt_B0 b L', hstep, Or.inr hnone⟩
    · exact ⟨cfg_B0 (0 :: L) R', rule_B0_zero L R',
        Or.inl ⟨.B0, 0 :: L, R', rfl, List.cons_ne_nil 0 L⟩⟩
    · exact ⟨cfg_B1 (0 :: L) (d :: bumpHead R'), rule_B0_succ L R' d,
        Or.inl ⟨.B1, 0 :: L, d :: bumpHead R', rfl, Or.inl (List.cons_ne_nil 0 L)⟩⟩

-- ============================================================================
-- Section 7C: Positive Right-Head Shield & Halving-Tower Halting Preimages
-- ============================================================================

/-- Mode `.F` is unconditionally halt-free for all `L, R : List ℕ`. -/
private theorem mode_F_nonhalting (L R : List ℕ) :
    ∃ m' L' R', ((cfg_F L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R') := by
  cases L with
  | nil => exact ⟨.B1, [], R, rule_F_nil R⟩
  | cons a L' => exact ⟨.F, L', a :: R, rule_F_cons a L' R⟩

/-- Mode `.B1` is unconditionally halt-free for all `L, R : List ℕ`. -/
private theorem mode_B1_nonhalting (L R : List ℕ) :
    ∃ m' L' R', ((cfg_B1 L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R') := by
  rcases R with _ | ⟨_ | _ | d, R'⟩
  · exact ⟨.F, 0 :: L, [0], rule_B1_nil L⟩
  · rcases R' with _ | ⟨d, R''⟩
    · exact ⟨.F, 2 :: L, [0], rule_B1_zero_nil L⟩
    · exact ⟨.F, (d + 3) :: L, bumpHead R'', rule_B1_zero_cons L R'' d⟩
  · exact ⟨.B0, bumpHead L, R', rule_B1_one L R'⟩
  · exact ⟨.B1, bumpHead L, d :: bumpHead R', rule_B1_add_two L R' d⟩

/-- Positive right-head shield in `.B0`: whenever the top right digit is `d + 1 ≥ 1`,
 `cfg_B0 L ((d + 1) :: R)` escapes `.B0` back into `.B1` without halting. -/
private theorem mode_B0_pos_right_nonhalting (L R : List ℕ) (d : ℕ) :
    ∃ L' R', ((cfg_B0 L ((d + 1) :: R)) [target_tm]⊢⁺ cfg_B1 L' R') ∧
      ValidStack451 .B1 L' R' := by
  refine ⟨0 :: L, d :: bumpHead R, rule_B0_succ L R d, Or.inl (List.cons_ne_nil 0 L)⟩

private theorem replicate_zero_append_cons (k : ℕ) (L : List ℕ) :
    List.replicate k 0 ++ (0 :: L) = 0 :: (List.replicate k 0 ++ L) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- Arbitrary-length zero-run sweep in `.B0`: `cfg_B0` transfers `List.replicate k 0`
 from `R` to `L` while remaining in `.B0`. -/
private theorem b0_zero_run (k : ℕ) (L R : List ℕ) :
    (cfg_B0 L (List.replicate k 0 ++ R)) [target_tm]⊢*
      cfg_B0 (List.replicate k 0 ++ L) R := by
  induction k generalizing L with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    have h1 := rule_B0_zero L (List.replicate k 0 ++ R)
    have h2 := ih (0 :: L)
    rw [replicate_zero_append_cons] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

/-- Boundary erosion of the positive right-head shield: when `cfg_B1` encounters `1` followed
 solely by `k` zeros (`1 :: List.replicate k 0`), `.B0` drains all `k` zeros and halts
 via `rule_B0_cons_nil`. -/
private theorem b1_one_zeros_halts (k : ℕ) (L : List ℕ) :
    ∃ c, ((cfg_B1 L (1 :: List.replicate k 0)) [target_tm]⊢⁺ c) ∧
      (step target_tm c).isNone := by
  have h1 := rule_B1_one L (List.replicate k 0)
  have h2 := b0_zero_run k (bumpHead L) []
  rw [List.append_nil] at h2
  have h12 : (cfg_B1 L (1 :: List.replicate k 0)) [target_tm]⊢⁺
      cfg_B0 (List.replicate k 0 ++ bumpHead L) [] :=
    stepPlus_stepStar_stepPlus h1 h2
  have hne : List.replicate k 0 ++ bumpHead L ≠ [] := by
    intro hnil
    exact bumpHead_ne_nil L (List.append_eq_nil_iff.mp hnil).2
  cases hlist : List.replicate k 0 ++ bumpHead L with
  | nil => exact False.elim (hne hlist)
  | cons b L' =>
    rw [hlist] at h12
    obtain ⟨h3, hnone⟩ := rule_B0_cons_nil b L'
    exact ⟨cfg_Halt_B0 b L', stepPlus_trans h12 h3, hnone⟩

/-- Bottom `[1, 0]` halting transition in `.B1`: `cfg_B1 L [1, 0]` halts for every `L` by
 entering `cfg_B0 (bumpHead L) [0]`, sweeping the trailing `0`, and firing `rule_B0_cons_nil`. -/
private theorem b1_one_zero_halts (L : List ℕ) :
    ((cfg_B1 L [1, 0]) [target_tm]⊢⁺ cfg_Halt_B0 0 (bumpHead L)) ∧
      (step target_tm (cfg_Halt_B0 0 (bumpHead L))).isNone := by
  have h1 := rule_B1_one L [0]
  have h2 := rule_B0_zero (bumpHead L) []
  obtain ⟨h3, hnone⟩ := rule_B0_cons_nil 0 (bumpHead L)
  exact ⟨stepPlus_trans (stepPlus_trans h1 h2) h3, hnone⟩

/-- Recursive bottom Halving-Tower sequence $d_m = 3 \cdot 2^m - 1$ (`1, 3, 7, 15, ...`)
 that halves via `bottom_odd_halve_B1` down to `[1, 0]`. -/
private def halvingBottom : ℕ → ℕ
  | 0 => 1
  | m + 1 => 2 * (halvingBottom m + 1) + 1

/-- Every bottom Halving-Tower configuration `cfg_B1 L [halvingBottom m, 0]` satisfies
 `ValidStack451` (`2 ≤ R.length`) and halts by halving $m$ times to `[1, 0]`. -/
private theorem b1_halvingBottom_zero_halts (m : ℕ) :
    ∀ L : List ℕ,
      ValidStack451 .B1 L [halvingBottom m, 0] ∧
      ∃ c, ((cfg_B1 L [halvingBottom m, 0]) [target_tm]⊢⁺ c) ∧
        (step target_tm c).isNone := by
  induction m with
  | zero =>
    intro L
    refine ⟨Or.inr (Nat.le_refl 2), cfg_Halt_B0 0 (bumpHead L), ?_⟩
    exact b1_one_zero_halts L
  | succ m ih =>
    intro L
    refine ⟨Or.inr (Nat.le_refl 2), ?_⟩
    have hstep := bottom_odd_halve_B1 (halvingBottom m) L
    obtain ⟨_, c, hc, hnone⟩ := ih (0 :: bumpHead (bumpHeadBy (halvingBottom m + 1) L))
    exact ⟨c, stepPlus_trans hstep hc, hnone⟩

/-- Concrete turnaround halting counterexample inside `ValidStack451`:
 `cfg_F [1] [0]` satisfies `ValidStack451 .F [1] [0]`, sweeps to `cfg_B1 [] [1, 0]`,
 and halts at `cfg_Halt_B0 0 [0]`. -/
private theorem counterexample_validStack451_F_1_0_halts :
    ValidStack451 .F [1] [0] ∧
    ((cfg_F [1] [0]) [target_tm]⊢⁺ cfg_Halt_B0 0 [0]) ∧
    (step target_tm (cfg_Halt_B0 0 [0])).isNone := by
  refine ⟨⟨List.cons_ne_nil 0 [], Or.inl (List.cons_ne_nil 1 [])⟩, ?_⟩
  have h1 := rule_F_cons 1 [] [0]
  have h2 := rule_F_nil [1, 0]
  obtain ⟨h3, hnone⟩ := b1_one_zero_halts []
  dsimp [bumpHead] at h3 hnone
  exact ⟨stepPlus_trans (stepPlus_trans h1 h2) h3, hnone⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  Stack.HasStackReduction.of_oneDigit target_tm StackMode encLeft1 encRight1 evalStackCfg1
    IsInStackSystem1 ⟨
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_finite, audit_modes_valid,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LAHHH
