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
# Busy Beaver Holdout `1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB`.

A fixed `000`-separator (`sepR = 3`) bounded stack counter admitting a two-phase
block/return decomposition: stride-2 countdown (`countdown_C_zero_loop`), even/odd block
drains (`c_even_cons_drain`, `c_odd_cons_drain`), 1-pass affine list reversal
(`b0_ge3_drain_right_loop`), and a singleton halving cascade (`[2k + 4] |-> [k]`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LA_1LC0RE_HHH0LD_1LA0LF_1RA1RE_1LA0LB

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 2, 0 => none
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.left)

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

@[simp] private theorem multiStep_zero (M : Machine Γ Λ) (c : Cfg Γ Λ) : multiStep M c 0 = some c :=
  rfl
@[simp] private theorem multiStep_one (M : Machine Γ Λ) (c : Cfg Γ Λ) : multiStep M c 1 = step M c
  := rfl

private theorem multiStep_succ (M : Machine Γ Λ) (c : Cfg Γ Λ) (n : ℕ) :
    multiStep M c (n + 1) = (multiStep M c n).bind (step M) := by
  simp only [multiStep, Function.iterate_succ_apply']

private theorem multiStep_add (M : Machine Γ Λ) (c₁ : Cfg Γ Λ) (n m : ℕ) :
    multiStep M c₁ (n + m) = (multiStep M c₁ n).bind (fun c₂ => multiStep M c₂ m) := by
  induction m with
  | zero => simp
  | succ m' ih =>
    rw [Nat.add_succ, multiStep_succ, ih, Option.bind_assoc]
    simp_rw [multiStep_succ]

private theorem multiStep_trans (M : Machine Γ Λ) (c₁ c₂ c₃ : Cfg Γ Λ) (n m : ℕ)
    (h₁ : c₁ [M]⊢^{n} c₂) (h₂ : c₂ [M]⊢^{m} c₃) :
    c₁ [M]⊢^{n+m} c₃ := by
  rw [multiStep_add, h₁]; simp [h₂]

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

private def encLeft1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: L => ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))

private def encRight1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | d :: R => (([1] : List (Fin 2)) ^ (d + 1)) +> ((([0] : List (Fin 2)) ^ 3) +> encRight1 R)

@[simp] private theorem encLeft_nil : encLeft1 [] = default := rfl
@[simp] private theorem encLeft_cons (a : ℕ) (L : List ℕ) :
    encLeft1 (a :: L) = ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight1 [] = default := rfl
@[simp] private theorem encRight_cons (d : ℕ) (R : List ℕ) :
    encRight1 (d :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +>
      ((([0] : List (Fin 2)) ^ 3) +> encRight1 R) := rfl

private def bumpHead : List ℕ → List ℕ
  | [] => [0]
  | b :: L => (b + 1) :: L

private def headWeight : List ℕ → ℕ
  | [] => 0
  | d :: _ => d + 1

private theorem bumpHead_eq_cons (S : List ℕ) : bumpHead S = headWeight S :: S.tail := by
  cases S <;> rfl

@[simp] private theorem encLeft_cons_one (L : List ℕ) :
    (1 : Fin 2) >> encLeft1 L = encLeft1 (bumpHead L) := by
  cases L with
  | nil => simp [bumpHead, encLeft1]
  | cons b L' => rfl

@[simp] private theorem encRight_cons_one (R : List ℕ) :
    (1 : Fin 2) >> encRight1 R = encRight1 (bumpHead R) := by
  cases R with
  | nil => simp [bumpHead, encRight1]
  | cons d R' => rfl

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil, encLeft_cons_one, encRight_cons_one,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, multiStep_zero]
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

private theorem e_walk_right (k : ℕ) (l r : ListBlank (Fin 2)) :
    (l {{E}}> ((([1] : List (Fin 2)) ^ k) +> r)) [target_tm]⊢*
    ((l <+ (([1] : List (Fin 2)) ^ k)) {{E}}> r) := by
  induction k generalizing l r with
  | zero =>
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : k + 1 = 1 + k := by omega
    rw [h_split, list_pow_add, listblank_append_right_assoc]
    have h1 : (l {{E}}> (([1] : List (Fin 2)) ^ 1 +> (([1] : List (Fin 2)) ^ k +> r)))
        [target_tm]⊢⁺
        ((l <+ (([1] : List (Fin 2)) ^ 1)) {{E}}> (([1] : List (Fin 2)) ^ k +> r)) := by
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
        listblank_append_nil, List.append]
      execute 1
    refine stepStar_trans (stepPlus_stepStar h1) ?_
    refine stepStar_trans (ih (l <+ (([1] : List (Fin 2)) ^ 1)) r) ?_
    rw [← listblank_append_right_assoc, list_pow_add_comm]

private theorem a_walk_left (k : ℕ) (l r : ListBlank (Fin 2)) :
    ((l <+ (([1] : List (Fin 2)) ^ k)) <{{A}} r) [target_tm]⊢*
    (l <{{A}} ((([1] : List (Fin 2)) ^ k) +> r)) := by
  induction k generalizing l r with
  | zero =>
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : k + 1 = 1 + k := by omega
    rw [h_split, list_pow_add, listblank_append_right_assoc]
    have h1 : (((l <+ (([1] : List (Fin 2)) ^ k)) <+ (([1] : List (Fin 2)) ^ 1)) <{{A}} r)
        [target_tm]⊢⁺
        ((l <+ (([1] : List (Fin 2)) ^ k)) <{{A}} (([1] : List (Fin 2)) ^ 1 +> r)) := by
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
        listblank_append_nil, List.append]
      execute 1
    refine stepStar_trans (stepPlus_stepStar h1) ?_
    refine stepStar_trans (ih l (([1] : List (Fin 2)) ^ 1 +> r)) ?_
    rw [← listblank_append_right_assoc, list_pow_add_comm]

private def cfg_A (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, encLeft1 L, encRight1 R⟩⟩

private def cfg_B0 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft1 L, encRight1 R⟩⟩

private def cfg_B3 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft1 L, ([0, 0, 0] : List (Fin 2)) +> encRight1 R⟩⟩

private def cfg_C_step (L : List ℕ) (r : ℕ) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft1 L) <{{C}} (encRight1 (r :: R))

private inductive StackMode
  | A
  | B0
  | B3

private def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .A, L, R => cfg_A L R
  | .B0, L, R => cfg_B0 L R
  | .B3, L, R => cfg_B3 L R

private def IsInStackSystem1 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R

private theorem rule_A_nil (L : List ℕ) :
    (cfg_A L []) [target_tm]⊢⁺ (cfg_B0 (bumpHead L) []) := by
  unfold cfg_A cfg_B0
  rw [encRight_nil]
  execute 1

private theorem rule_A_cons (L R : List ℕ) (d : ℕ) :
    (cfg_A L (d :: R)) [target_tm]⊢⁺ (cfg_B0 ((d + 1) :: bumpHead L) R) := by
  unfold cfg_A cfg_B0
  rw [encRight_cons]
  have h_split : d + 1 = 1 + d := by omega
  rw [h_split, list_pow_add, listblank_append_right_assoc]
  have h_pre : (⟨some A,
    ⟨0, encLeft1 L,
      (([1] : List (Fin 2)) ^ 1) +>
        ((([1] : List (Fin 2)) ^ d) +>
          ((([0] : List (Fin 2)) ^ 3) +> encRight1 R))⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      (((encLeft1 (bumpHead L)).cons 0) {{E}}> ((([1] : List (Fin 2)) ^ d) +>
        ((([0] : List (Fin 2)) ^ 3) +> encRight1 R))) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 2
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (e_walk_right d ((encLeft1 (bumpHead L)).cons 0) ((([0] : List (Fin 2)) ^
    3) +> encRight1 R)) ?_
  have h_post : ((((encLeft1 (bumpHead L)).cons 0) <+
    (([1] : List (Fin 2)) ^ d)) {{E}}> ((([0] : List (Fin 2)) ^ 3) +> encRight1 R))
      [target_tm]⊢⁺
      (⟨some B,
        ⟨0, (((encLeft1 (bumpHead L)).cons 0) <+ (([1] : List (Fin 2)) ^ d)) <+
          (([1] : List (Fin 2)) ^ 2), encRight1 R⟩⟩ : Cfg (Fin 2) (Fin 6)) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 2
  refine stepStar_trans (stepPlus_stepStar h_post) ?_
  rw [← listblank_append_right_assoc, list_pow_add_comm, ← list_pow_add]
  have h_comm : d + 2 = (d + 1) + 1 := rfl
  have h_comm2 : 1 + d = d + 1 := by omega
  rw [h_comm, ← encLeft_cons (d + 1) (bumpHead L), h_comm2]

private theorem step_B0_to_C (L R : List ℕ) :
    (cfg_B0 L R) [target_tm]⊢⁺ (cfg_C_step L (headWeight R) R.tail) := by
  unfold cfg_B0 cfg_C_step
  rw [← bumpHead_eq_cons R]
  execute 1

private theorem step_B3_to_C (L R : List ℕ) :
    (cfg_B3 L R) [target_tm]⊢⁺ (cfg_C_step L 0 R) := by
  unfold cfg_B3 cfg_C_step
  rw [encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

private theorem rule_C_nil (r : ℕ) (R : List ℕ) :
    (step target_tm (cfg_C_step [] r R)).isNone := by
  rfl

private theorem rule_C_zero_nil (r : ℕ) (R : List ℕ) :
    (cfg_C_step [0] r R) [target_tm]⊢⁺ (cfg_A [0] ((r + 1) :: R)) := by
  unfold cfg_C_step cfg_A
  rw [encLeft_cons 0 [], encLeft_nil, encRight_cons r R]
  have h_r : (r + 1) :: R = bumpHead (r :: R) := rfl
  rw [h_r, ← encRight_cons_one (r :: R), encRight_cons r R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 7

private theorem rule_C_zero_cons (b r : ℕ) (L R : List ℕ) :
    (cfg_C_step (0 :: b :: L) r R) [target_tm]⊢⁺ (cfg_A (bumpHead L) ((r + b + 2) :: R)) := by
  unfold cfg_C_step cfg_A
  rw [encLeft_cons 0 (b :: L), encLeft_cons b L]
  have h_pre : (((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (b + 1))).cons 0 <+
    (([1] : List (Fin 2)) ^ 1)) <{{C}} (encRight1 (r :: R)))
      [target_tm]⊢⁺
      ((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (b + 1))) <{{A}} (([1,
        0] : List (Fin 2)) +> encRight1 (r :: R))) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 2
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (a_walk_left (b + 1) ((encLeft1 L).cons 0) (([1,
    0] : List (Fin 2)) +> encRight1 (r :: R))) ?_
  have h_mid : (((encLeft1 L).cons 0) <{{A}} ((([1] : List (Fin 2)) ^ (b + 1)) +> (([1,
    0] : List (Fin 2)) +> encRight1 (r :: R))))
      [target_tm]⊢⁺
      (((encLeft1 (bumpHead L)).cons 0) {{E}}> ((([1] : List (Fin 2)) ^ b) +> (([1,
        0] : List (Fin 2)) +> encRight1 (r :: R)))) := by
    have h_split : b + 1 = 1 + b := by omega
    rw [h_split, list_pow_add, listblank_append_right_assoc]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 2
  refine stepStar_trans (stepPlus_stepStar h_mid) ?_
  refine stepStar_trans (e_walk_right b ((encLeft1 (bumpHead L)).cons 0) (([1,
    0] : List (Fin 2)) +> encRight1 (r :: R))) ?_
  rw [encRight_cons r R]
  have h_split_r : r + 1 = 1 + r := by omega
  rw [h_split_r, list_pow_add, listblank_append_right_assoc]
  have h_turn : ((((encLeft1 (bumpHead L)).cons 0) <+ (([1] : List (Fin 2)) ^ b)) {{E}}>
        (([1,
          0] : List (Fin 2)) +>
            ((([1] : List (Fin 2)) ^ 1) +>
              ((([1] : List (Fin 2)) ^ r) +> ((([0] : List (Fin 2)) ^ 3) +> encRight1 R)))))
      [target_tm]⊢⁺
      (((((encLeft1 (bumpHead L)).cons 0) <+ (([1] : List (Fin 2)) ^ b)) <+
        (([1] : List (Fin 2)) ^ 1)) <{{A}}
        ((([1] : List (Fin 2)) ^ 2) +>
          ((([1] : List (Fin 2)) ^ r) +> ((([0] : List (Fin 2)) ^ 3) +> encRight1 R)))) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 4
  refine stepStar_trans (stepPlus_stepStar h_turn) ?_
  rw [← listblank_append_right_assoc, list_pow_add_comm, ← list_pow_add]
  refine stepStar_trans (a_walk_left (b + 1) ((encLeft1 (bumpHead L)).cons 0)
    ((([1] : List (Fin 2)) ^ 2) +>
      ((([1] : List (Fin 2)) ^ r) +> ((([0] : List (Fin 2)) ^ 3) +> encRight1 R)))) ?_
  have h_end : (([1] : List (Fin 2)) ^ (b + 1)) +>
    ((([1] : List (Fin 2)) ^ 2) +>
      ((([1] : List (Fin 2)) ^ r) +> ((([0] : List (Fin 2)) ^ 3) +> encRight1 R))) =
      encRight1 ((r + b + 2) :: R) := by
    rw [← listblank_append_right_assoc, ← list_pow_add, ← listblank_append_right_assoc,
      ← list_pow_add, encRight_cons]
    have h_exp : b + 1 + 2 + r = r + b + 2 + 1 := by omega
    rw [h_exp]
  rw [h_end]
  finish

private theorem rule_C_one_nil (r : ℕ) (R : List ℕ) :
    (cfg_C_step [1] r R) [target_tm]⊢⁺ (cfg_A [0, 0] (r :: R)) := by
  unfold cfg_C_step cfg_A
  rw [encLeft_cons 1 [], encLeft_cons 0 [0], encLeft_cons 0 [], encLeft_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 6

private theorem rule_C_one_cons (b r : ℕ) (L R : List ℕ) :
    (cfg_C_step (1 :: b :: L) r R) [target_tm]⊢⁺ (cfg_A ((b + 1) :: bumpHead L) (r :: R)) := by
  unfold cfg_C_step cfg_A
  rw [encLeft_cons 1 (b :: L), encLeft_cons b L]
  have h_pre : (((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (b + 1))).cons 0 <+
    (([1] : List (Fin 2)) ^ 2)) <{{C}} (encRight1 (r :: R)))
      [target_tm]⊢⁺
      ((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (b + 1))) <{{A}} (([1, 0,
        0] : List (Fin 2)) +> encRight1 (r :: R))) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 3
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (a_walk_left (b + 1) ((encLeft1 L).cons 0) (([1,
    0, 0] : List (Fin 2)) +> encRight1 (r :: R))) ?_
  have h_mid : (((encLeft1 L).cons 0) <{{A}} ((([1] : List (Fin 2)) ^ (b + 1)) +> (([1,
    0, 0] : List (Fin 2)) +> encRight1 (r :: R))))
      [target_tm]⊢⁺
      (((encLeft1 (bumpHead L)).cons 0) {{E}}> ((([1] : List (Fin 2)) ^ b) +> (([1,
        0, 0] : List (Fin 2)) +> encRight1 (r :: R)))) := by
    have h_split : b + 1 = 1 + b := by omega
    rw [h_split, list_pow_add, listblank_append_right_assoc]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 2
  refine stepStar_trans (stepPlus_stepStar h_mid) ?_
  refine stepStar_trans (e_walk_right b ((encLeft1 (bumpHead L)).cons 0) (([1, 0,
    0] : List (Fin 2)) +> encRight1 (r :: R))) ?_
  have h_post : ((((encLeft1 (bumpHead L)).cons 0) <+ (([1] : List (Fin 2)) ^ b)) {{E}}> (([1,
    0, 0] : List (Fin 2)) +> encRight1 (r :: R)))
      [target_tm]⊢⁺
      (⟨some A,
        ⟨0, (((encLeft1 (bumpHead L)).cons 0) <+ (([1] : List (Fin 2)) ^ b)) <+
          (([1] : List (Fin 2)) ^ 2), encRight1 (r :: R)⟩⟩ : Cfg (Fin 2) (Fin 6)) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 2
  refine stepStar_trans (stepPlus_stepStar h_post) ?_
  rw [← listblank_append_right_assoc, list_pow_add_comm, ← list_pow_add]
  have h_comm : b + 2 = (b + 1) + 1 := rfl
  rw [h_comm, ← encLeft_cons (b + 1) (bumpHead L)]

private theorem rule_C_two (L : List ℕ) (r : ℕ) (R : List ℕ) :
    (cfg_C_step (2 :: L) r R) [target_tm]⊢⁺ (cfg_B3 L (r :: R)) := by
  unfold cfg_C_step cfg_B3
  rw [encLeft_cons 2 L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

private theorem rule_C_three (L : List ℕ) (r : ℕ) (R : List ℕ) :
    (cfg_C_step (3 :: L) r R) [target_tm]⊢⁺ (cfg_A (0 :: bumpHead L) ((r + 1) :: R)) := by
  unfold cfg_C_step cfg_A
  rw [encLeft_cons 3 L, encLeft_cons 0 (bumpHead L)]
  have h_r : (r + 1) :: R = bumpHead (r :: R) := rfl
  rw [h_r]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 13

private theorem rule_C_ge4 (a : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) :
    (cfg_C_step ((a + 4) :: L) r R) [target_tm]⊢⁺ (cfg_B0 (1 :: a :: L) (r :: R)) := by
  unfold cfg_C_step cfg_B0
  rw [encLeft_cons (a + 4) L, encLeft_cons 1 (a :: L)]
  have h_split : a + 4 + 1 = 4 + (a + 1) := by omega
  rw [h_split, list_pow_add, listblank_append_right_assoc, ← encLeft_cons a L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 6

private theorem c_step_closed (L : List ℕ) (r : ℕ) (R : List ℕ) :
    (step target_tm (cfg_C_step L r R)).isNone ∨
    ∃ cfg', ((cfg_C_step L r R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem1 cfg' := by
  rcases L with _ | ⟨a, L'⟩
  · exact Or.inl (rule_C_nil r R)
  · rcases a with _ | _ | _ | _ | a
    · cases L' with
      | nil =>
        exact Or.inr ⟨cfg_A [0] ((r + 1) :: R), rule_C_zero_nil r R, ⟨.A, [0], (r + 1) :: R, rfl⟩⟩
      | cons b L'' =>
        exact Or.inr
          ⟨cfg_A (bumpHead L'') ((r + b + 2) :: R), rule_C_zero_cons b r L'' R,
            ⟨.A, bumpHead L'', (r + b + 2) :: R, rfl⟩⟩
    · cases L' with
      | nil => exact Or.inr ⟨cfg_A [0, 0] (r :: R), rule_C_one_nil r R, ⟨.A, [0, 0], r :: R, rfl⟩⟩
      | cons b L'' =>
        exact Or.inr
          ⟨cfg_A ((b + 1) :: bumpHead L'') (r :: R), rule_C_one_cons b r L'' R,
            ⟨.A, (b + 1) :: bumpHead L'', r :: R, rfl⟩⟩
    · exact Or.inr ⟨cfg_B3 L' (r :: R), rule_C_two L' r R, ⟨.B3, L', r :: R, rfl⟩⟩
    · exact Or.inr
        ⟨cfg_A (0 :: bumpHead L') ((r + 1) :: R), rule_C_three L' r R,
          ⟨.A, 0 :: bumpHead L', (r + 1) :: R, rfl⟩⟩
    · exact Or.inr
        ⟨cfg_B0 (1 :: a :: L') (r :: R), rule_C_ge4 a L' r R, ⟨.B0, 1 :: a :: L', r :: R, rfl⟩⟩

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | A =>
    cases R with
    | nil => exact ⟨cfg_B0 (bumpHead L) [], rule_A_nil L, Or.inl ⟨.B0, bumpHead L, [], rfl⟩⟩
    | cons d R' =>
      exact
        ⟨cfg_B0 ((d + 1) :: bumpHead L) R', rule_A_cons L R' d, Or.inl
          ⟨.B0, (d + 1) :: bumpHead L, R', rfl⟩⟩
  | B0 =>
    have h1 := step_B0_to_C L R
    rcases c_step_closed L (headWeight R) R.tail with hnone | ⟨cfg', h2, hsys⟩
    · exact ⟨cfg_C_step L (headWeight R) R.tail, h1, Or.inr hnone⟩
    · exact ⟨cfg', stepPlus_trans h1 h2, Or.inl hsys⟩
  | B3 =>
    have h1 := step_B3_to_C L R
    rcases c_step_closed L 0 R with hnone | ⟨cfg', h2, hsys⟩
    · exact ⟨cfg_C_step L 0 R, h1, Or.inr hnone⟩
    · exact ⟨cfg', stepPlus_trans h1 h2, Or.inl hsys⟩

private theorem init_to_cfg_B0 :
    (init []) [target_tm]⊢⁺ (cfg_B0 [0] []) := by
  unfold cfg_B0
  rw [encLeft_cons 0 [], encLeft_nil, encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

private theorem audit_encLeft_head (a : ℕ) (L : List ℕ) : (encLeft1 (a :: L)).head = 1 := by
  rw [encLeft_cons, Nat.add_comm a 1]; simp

private theorem audit_encRight_head (d : ℕ) (R : List ℕ) : (encRight1 (d :: R)).head = 1 := by
  rw [encRight_cons, Nat.add_comm d 1]; simp

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List ℕ, encLeft1 L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨_ | a, _ | ⟨b, L'⟩⟩
  · have h1 := congrArg ListBlank.head h
    simp at h1
  · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
    simp [encLeft1, list_pow_succ] at h1
  · have h1 := congrArg (fun s => s.tail.tail.head) h
    simp [encLeft1, list_pow_succ] at h1
  · have h_split : a + 1 + 1 = 2 + a := by omega
    have h1 := congrArg (fun s => s.tail.head) h
    rw [encLeft_cons (a + 1), h_split, list_pow_add, listblank_append_right_assoc] at h1
    simp [list_pow_succ] at h1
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
    ⟨1, 1, 1, 1, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro a L; simp
  · intro d R; simp

private theorem audit_modes_finite :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.A, .B0, .B3], by decide, ?_⟩
  intro m; cases m <;> simp

private theorem audit_modes_valid : IsValidStackModes encLeft1 encRight1 evalStackCfg1 := by
  intro m; cases m with
  | A => exact ⟨A, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | B0 => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | B3 => exact ⟨B, .id [], .id [0, 0, 0], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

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
-- Section 7B: Mode-`A` Elimination, `ge4` Contraction, and Countdown Loop
-- ============================================================================

/-- Contracting `rule_C_one_cons` with `rule_A_cons`: `cfg_C_step (1 :: b :: L) r R` steps
 through `cfg_A` directly to `cfg_B0 ((r + 1) :: (b + 2) :: bumpHead L) R`, matching ``. -/
private theorem rule_C_one_cons_contract (b r : ℕ) (L R : List ℕ) :
    (cfg_C_step (1 :: b :: L) r R) [target_tm]⊢⁺ (cfg_B0 ((r + 1) :: (b + 2) :: bumpHead L) R) :=
  stepPlus_trans (rule_C_one_cons b r L R) (rule_A_cons ((b + 1) :: bumpHead L) R r)

/-- Contracting `rule_C_three` with `rule_A_cons`: `cfg_C_step (3 :: L) r R` steps through
 `cfg_A` directly to `cfg_B0 ((r + 2) :: 1 :: bumpHead L) R`, matching ``. -/
private theorem rule_C_three_contract (L : List ℕ) (r : ℕ) (R : List ℕ) :
    (cfg_C_step (3 :: L) r R) [target_tm]⊢⁺ (cfg_B0 ((r + 2) :: 1 :: bumpHead L) R) :=
  stepPlus_trans (rule_C_three L r R) (rule_A_cons (0 :: bumpHead L) R (r + 1))

/-- Key `ge4` contraction for ``: `rule_C_ge4` pushes `1 :: a :: L` into `cfg_B0`, which
 immediately steps via `step_B0_to_C` and `rule_C_one_cons_contract` to
 `cfg_B0 ((r + 2) :: (a + 2) :: bumpHead L) R`. Even when `a = 0` (`a + 4 = 4`), the
 intermediate `0` in `1 :: 0 :: L` is absorbed into `0 + 2 = 2` and never reaches `C_zero`. -/
private theorem rule_C_ge4_contract (a : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) :
    (cfg_C_step ((a + 4) :: L) r R) [target_tm]⊢⁺ (cfg_B0 ((r + 2) :: (a + 2) :: bumpHead L) R) :=
      by
  have h1 := rule_C_ge4 a L r R
  have h2 := step_B0_to_C (1 :: a :: L) (r :: R)
  dsimp [headWeight, List.tail] at h2
  have h3 := rule_C_one_cons_contract a (r + 1) L R
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

/-- Single-round stride-2 countdown when `r = 0`: `r + 2 = 2` in `rule_C_ge4_contract`
 immediately peels via `step_B0_to_C`, `rule_C_two`, and `step_B3_to_C` to
 `cfg_C_step ((a + 2) :: bumpHead L) 0 (bumpHead R)`. -/
private theorem countdown_C_zero_step (a : ℕ) (L R : List ℕ) :
    (cfg_C_step ((a + 4) :: L) 0 R) [target_tm]⊢⁺
      (cfg_C_step ((a + 2) :: bumpHead L) 0 (bumpHead R)) := by
  have h1 := rule_C_ge4_contract a L 0 R
  have h2 := step_B0_to_C (2 :: (a + 2) :: bumpHead L) R
  have h3 := rule_C_two ((a + 2) :: bumpHead L) (headWeight R) R.tail
  rw [← bumpHead_eq_cons R] at h3
  have h4 := step_B3_to_C ((a + 2) :: bumpHead L) (bumpHead R)
  exact stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3 h4))

/-- Iterated `bumpHead` (`k` applications of `bumpHead`). -/
private def bumpHeadBy : ℕ → List ℕ → List ℕ
  | 0, S => S
  | k + 1, S => bumpHeadBy k (bumpHead S)

@[simp] private theorem bumpHeadBy_zero (S : List ℕ) : bumpHeadBy 0 S = S := rfl
@[simp] private theorem bumpHeadBy_succ (k : ℕ) (S : List ℕ) :
    bumpHeadBy (k + 1) S = bumpHeadBy k (bumpHead S) := rfl

/-- `k`-round stride-2 countdown loop in `cfg_C_step`: decrements the top left digit by `2 * k`
 while applying `bumpHeadBy k` to both `L` and `R`. -/
private theorem countdown_C_zero_loop (k a : ℕ) (L R : List ℕ) :
    (cfg_C_step ((a + 2 * k + 2) :: L) 0 R) [target_tm]⊢*
      (cfg_C_step ((a + 2) :: bumpHeadBy k L) 0 (bumpHeadBy k R)) := by
  induction k generalizing a L R with
  | zero =>
    simp [bumpHeadBy]
  | succ k ih =>
    have h_split : a + 2 * (k + 1) + 2 = (a + 2 * k) + 4 := by omega
    rw [h_split, bumpHeadBy_succ, bumpHeadBy_succ]
    refine stepStar_trans (stepPlus_stepStar (countdown_C_zero_step (a + 2 * k) L R)) ?_
    exact ih a (bumpHead L) (bumpHead R)

/-- When `r = 0`, `rule_C_three_contract` followed by `rule_C_two` and `step_B3_to_C` contracts
 `3 :: L` directly to `cfg_C_step (1 :: bumpHead L) 0 (bumpHead R)`. -/
private theorem rule_C_three_zero_contract (L R : List ℕ) :
    (cfg_C_step (3 :: L) 0 R) [target_tm]⊢⁺ (cfg_C_step (1 :: bumpHead L) 0 (bumpHead R)) := by
  have h1 := rule_C_three_contract L 0 R
  have h2 := step_B0_to_C (2 :: 1 :: bumpHead L) R
  have h3 := rule_C_two (1 :: bumpHead L) (headWeight R) R.tail
  rw [← bumpHead_eq_cons R] at h3
  have h4 := step_B3_to_C (1 :: bumpHead L) (bumpHead R)
  exact stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3 h4))

-- ============================================================================
-- Section 7C: Multi-Block `2^k` Peel, Full Even/Odd Block Drains, and Halving Cascade
-- ============================================================================

/-- Contracting `rule_C_two` with `step_B3_to_C`: peels `2` from `L` and pushes `r` onto `R`
 in `cfg_C_step`, matching ``'s `rule_C_two`. -/
private theorem rule_C_two_contract (L : List ℕ) (r : ℕ) (R : List ℕ) :
    (cfg_C_step (2 :: L) r R) [target_tm]⊢⁺ (cfg_C_step L 0 (r :: R)) :=
  stepPlus_trans (rule_C_two L r R) (step_B3_to_C L (r :: R))

/-- Contracting `rule_C_zero_nil` with `rule_A_cons`: steps `[0]` through `cfg_A` to
 `cfg_B0 [r + 2, 1] R`. -/
private theorem rule_C_zero_nil_contract (r : ℕ) (R : List ℕ) :
    (cfg_C_step [0] r R) [target_tm]⊢⁺ (cfg_B0 [r + 2, 1] R) :=
  stepPlus_trans (rule_C_zero_nil r R) (rule_A_cons [0] R (r + 1))

/-- Contracting `rule_C_zero_cons` with `rule_A_cons`: steps `0 :: b :: L` through `cfg_A` to
 `cfg_B0 ((r + b + 3) :: bumpHead (bumpHead L)) R`. -/
private theorem rule_C_zero_cons_contract (b r : ℕ) (L R : List ℕ) :
    (cfg_C_step (0 :: b :: L) r R) [target_tm]⊢⁺
      (cfg_B0 ((r + b + 3) :: bumpHead (bumpHead L)) R) :=
  stepPlus_trans (rule_C_zero_cons b r L R) (rule_A_cons (bumpHead L) R (r + b + 2))

/-- Contracting `rule_C_one_nil` with `rule_A_cons`: steps `[1]` through `cfg_A` to
 `cfg_B0 [r + 1, 1, 0] R`, matching ``. -/
private theorem rule_C_one_nil_contract (r : ℕ) (R : List ℕ) :
    (cfg_C_step [1] r R) [target_tm]⊢⁺ (cfg_B0 [r + 1, 1, 0] R) :=
  stepPlus_trans (rule_C_one_nil r R) (rule_A_cons [0, 0] R r)

private theorem replicate_zero_append_cons (k : ℕ) (R : List ℕ) :
    List.replicate k 0 ++ 0 :: R = List.replicate (k + 1) 0 ++ R := by
  induction k with
  | zero => rfl
  | succ k ihk =>
    rw [List.replicate_succ, List.cons_append, ihk]
    rfl

/-- `k`-step `2`-peel loop in `cfg_C_step`: peels `List.replicate k 2` from the left stack and
 pushes `k` zeros onto the right stack when `r = 0`. -/
private theorem rule_C_twos_zero_loop (k : ℕ) (L R : List ℕ) :
    (cfg_C_step (List.replicate k 2 ++ L) 0 R) [target_tm]⊢*
      (cfg_C_step L 0 (List.replicate k 0 ++ R)) := by
  induction k generalizing R with
  | zero =>
    simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    refine stepStar_trans (stepPlus_stepStar (rule_C_two_contract (List.replicate k 2 ++ L) 0 R)) ?_
    refine stepStar_trans (ih (0 :: R)) ?_
    rw [replicate_zero_append_cons k R]

/-- Non-empty `2^(k+1)` peel contraction from arbitrary carry digit `r`. -/
private theorem rule_C_twos_all (k : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) :
    (cfg_C_step (List.replicate (k + 1) 2 ++ L) r R) [target_tm]⊢⁺
      (cfg_C_step L 0 (List.replicate k 0 ++ (r :: R))) := by
  rw [List.replicate_succ, List.cons_append]
  exact stepPlus_stepStar_stepPlus
    (rule_C_two_contract (List.replicate k 2 ++ L) r R)
    (rule_C_twos_zero_loop k L (r :: R))

@[simp] private theorem bumpHeadBy_cons (k x : ℕ) (xs : List ℕ) :
    bumpHeadBy k (x :: xs) = (x + k) :: xs := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [bumpHeadBy_succ, bumpHead, ih]
    have h_add : x + 1 + k = x + (k + 1) := by omega
    rw [h_add]

/-- Full even block-drain contraction (`(2*k + 6) :: b :: L`):
 drains the top even digit `2*k + 6` in `k + 1` countdown rounds to `4`, then absorbs `4`
 via `rule_C_ge4_contract` and peels both resulting `2`s via `rule_C_two_contract`, leaving
 `cfg_C_step ((b + k + 2) :: L) 0 (0 :: (r + k + 2) :: R)`. -/
private theorem c_even_cons_drain (k b r : ℕ) (L R : List ℕ) :
    (cfg_C_step ((2 * k + 6) :: b :: L) 0 (r :: R)) [target_tm]⊢⁺
      (cfg_C_step ((b + k + 2) :: L) 0 (0 :: (r + k + 2) :: R)) := by
  have h_eq : 2 * k + 6 = 2 + 2 * (k + 1) + 2 := by omega
  rw [h_eq]
  have h1 := countdown_C_zero_loop (k + 1) 2 (b :: L) (r :: R)
  rw [bumpHeadBy_cons, bumpHeadBy_cons] at h1
  have h2 := rule_C_ge4_contract 0 ((b + (k + 1)) :: L) 0 ((r + (k + 1)) :: R)
  have h3 := step_B0_to_C (2 :: 2 :: bumpHead ((b + (k + 1)) :: L)) ((r + (k + 1)) :: R)
  dsimp [bumpHead, headWeight, List.tail] at h3
  have h4 := rule_C_two_contract (2 :: (b + (k + 1) + 1) :: L) (r + (k + 1) + 1) R
  have h5 := rule_C_two_contract ((b + (k + 1) + 1) :: L) 0 ((r + (k + 1) + 1) :: R)
  have h_b : b + (k + 1) + 1 = b + k + 2 := by omega
  have h_r : r + (k + 1) + 1 = r + k + 2 := by omega
  rw [h_b, h_r] at h5
  exact stepStar_stepPlus_stepPlus h1
    (stepPlus_trans h2 (stepPlus_trans h3 (stepPlus_trans h4 h5)))

/-- Full odd block-drain contraction (`(2*k + 3) :: b :: L`):
 drains `2*k + 3` in `k` countdown rounds to `3`, contracts `3` to `1` via
 `rule_C_three_zero_contract`, and fires two rounds of `rule_C_one_cons_contract` to reach
 `cfg_B0 ((r + k + 3) :: (b + k + 5) :: bumpHead (bumpHead L)) R`. -/
private theorem c_odd_cons_drain (k b r : ℕ) (L R : List ℕ) :
    (cfg_C_step ((2 * k + 3) :: b :: L) 0 (r :: R)) [target_tm]⊢⁺
      (cfg_B0 ((r + k + 3) :: (b + k + 5) :: bumpHead (bumpHead L)) R) := by
  have h_eq : 2 * k + 3 = 1 + 2 * k + 2 := by omega
  rw [h_eq]
  have h1 := countdown_C_zero_loop k 1 (b :: L) (r :: R)
  rw [bumpHeadBy_cons, bumpHeadBy_cons] at h1
  have h2 := rule_C_three_zero_contract ((b + k) :: L) ((r + k) :: R)
  dsimp [bumpHead] at h2
  have h3 := rule_C_one_cons_contract (b + k + 1) 0 L ((r + k + 1) :: R)
  have h4 := step_B0_to_C (1 :: (b + k + 1 + 2) :: bumpHead L) ((r + k + 1) :: R)
  dsimp [headWeight, List.tail] at h4
  have h5 := rule_C_one_cons_contract (b + k + 1 + 2) (r + k + 1 + 1) (bumpHead L) R
  have h_b : b + k + 1 + 2 + 2 = b + k + 5 := by omega
  have h_r : r + k + 1 + 1 + 1 = r + k + 3 := by omega
  rw [h_b, h_r] at h5
  exact stepStar_stepPlus_stepPlus h1
    (stepPlus_trans h2 (stepPlus_trans h3 (stepPlus_trans h4 h5)))

/-- Exact halving cascade step on `[2*k + 8, 1]`:
 `cfg_C_step [2*k + 8, 1] 0 (r :: R) ⊢⁺ cfg_C_step [k + 4] 0 (0 :: (r + k + 3) :: R)`. -/
private theorem c_halving_cascade_step (k r : ℕ) (R : List ℕ) :
    (cfg_C_step [2 * k + 8, 1] 0 (r :: R)) [target_tm]⊢⁺
      (cfg_C_step [k + 4] 0 (0 :: (r + k + 3) :: R)) := by
  have h_eq : 2 * k + 8 = 2 * (k + 1) + 6 := by omega
  rw [h_eq]
  have h := c_even_cons_drain (k + 1) 1 r [] R
  have h1 : 1 + (k + 1) + 2 = k + 4 := by omega
  have h2 : r + (k + 1) + 2 = r + k + 3 := by omega
  rw [h1, h2] at h
  exact h

/-- Pre-halting contraction on `[4, 1]`: `cfg_C_step [4, 1] 0 R` steps via `rule_C_ge4_contract`
 to the all-`2` stack `cfg_B0 [2, 2, 2] R`,
   which peels all three `2`s and halts at `cfg_C_step []`. -/
private theorem c_four_one_halts (R : List ℕ) :
    ∃ r' R', ((cfg_C_step [4, 1] 0 R) [target_tm]⊢⁺ (cfg_C_step [] r' R')) ∧
      (step target_tm (cfg_C_step [] r' R')).isNone := by
  have h1 : (cfg_C_step [4, 1] 0 R) [target_tm]⊢⁺ (cfg_B0 [2, 2, 2] R) :=
    rule_C_ge4_contract 0 [1] 0 R
  have h2 := step_B0_to_C [2, 2, 2] R
  have h3 : (cfg_C_step (List.replicate 3 2 ++ []) (headWeight R) R.tail) [target_tm]⊢⁺
      (cfg_C_step [] 0 (List.replicate 2 0 ++ (headWeight R :: R.tail))) :=
    rule_C_twos_all 2 [] (headWeight R) R.tail
  exact ⟨0, [0, 0, headWeight R] ++ R.tail,
    stepPlus_trans h1 (stepPlus_trans h2 h3), rule_C_nil _ _⟩

-- ============================================================================
-- Section 7D: Inductive `ShieldedZeroL` Grammar, Non-Halting `C`-Sweep, and Step-Closed Invariant
-- ============================================================================

/-- Inductive grammar for stacks whose only possible `0` is at the very bottom (last position). -/
private inductive OnlyBottomZero : List ℕ → Prop
  | nil : OnlyBottomZero []
  | singleton (a : ℕ) : OnlyBottomZero [a]
  | cons_pos (a : ℕ) (L : List ℕ) (ha : a ≥ 1) (hL : OnlyBottomZero L) :
      OnlyBottomZero (a :: L)

/-- Full left-stack zero-shielding invariant: every `0` in `L` is either at the very bottom
 of `L` (`OnlyBottomZero L`) or immediately behind a leading `1` (`L = 1 :: 0 :: L'` from
 `rule_C_ge4 0`), which is absorbed into `2` on the very next `C` step. -/
private def ShieldedZeroL (L : List ℕ) : Prop :=
  OnlyBottomZero L ∨ ∃ L', L = 1 :: 0 :: L' ∧ OnlyBottomZero L'

/-- Crucial unreachability helper: if `OnlyBottomZero (0 :: L)` holds, then `L = []`
 (`0 :: b :: L'` can never occur). -/
private theorem onlyBottomZero_zero_head_eq_nil {L : List ℕ} (h : OnlyBottomZero (0 :: L)) :
    L = [] := by
  cases h with
  | singleton _ => rfl
  | cons_pos _ _ ha _ => omega

private theorem onlyBottomZero_bumpHead {L : List ℕ} (h : OnlyBottomZero L) :
    OnlyBottomZero (bumpHead L) := by
  cases h with
  | nil => exact .singleton 0
  | singleton a => exact .singleton (a + 1)
  | cons_pos a L' ha hL' => exact .cons_pos (a + 1) L' (by omega) hL'

private theorem onlyBottomZero_tail {a : ℕ} {L : List ℕ} (h : OnlyBottomZero (a :: L)) :
    OnlyBottomZero L := by
  cases h with
  | singleton _ => exact .nil
  | cons_pos _ _ _ hL => exact hL

/-- Exhaustive non-`2` preservation theorems: every contracted exit from `cfg_C_step (a :: L) r R`
 under `OnlyBottomZero (a :: L)` produces a stack `L'` containing a digit `≠ 2`, except
 the unique pre-halting pattern `a = 4, r = 0, L = 1 :: ...` (`c_four_one_halts`). -/
private theorem c_zero_preserves_hasNonTwo (L : List ℕ) (r : ℕ) (R : List ℕ) :
    ∃ L', ((cfg_C_step (0 :: L) r R) [target_tm]⊢⁺ (cfg_B0 L' R)) ∧ ∃ x ∈ L', x ≠ 2 := by
  cases L with
  | nil =>
    exact
      ⟨[r + 2, 1], rule_C_zero_nil_contract r R, 1, List.Mem.tail _ (List.Mem.head _), by decide⟩
  | cons b L' =>
    exact ⟨(r + b + 3) :: bumpHead (bumpHead L'), rule_C_zero_cons_contract b r L' R,
      r + b + 3, List.Mem.head _, by omega⟩

private theorem c_one_onlyBottomZero_preserves_hasNonTwo (L : List ℕ) (h : OnlyBottomZero (1 :: L))
    (r : ℕ) (R : List ℕ) :
    ∃ L', ((cfg_C_step (1 :: L) r R) [target_tm]⊢⁺ (cfg_B0 L' R)) ∧ ∃ x ∈ L', x ≠ 2 := by
  have hL := onlyBottomZero_tail h
  cases hL with
  | nil =>
    exact
      ⟨[r + 1, 1, 0], rule_C_one_nil_contract r R, 1, List.Mem.tail _ (List.Mem.head _), by decide⟩
  | singleton b =>
    rcases b with _ | b
    · exact ⟨[r + 1, 2, 0], rule_C_one_cons_contract 0 r [] R,
        0, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), by decide⟩
    · exact ⟨[r + 1, b + 3, 0], rule_C_one_cons_contract (b + 1) r [] R,
        b + 3, List.Mem.tail _ (List.Mem.head _), by omega⟩
  | cons_pos b L' hb _ =>
    exact ⟨(r + 1) :: (b + 2) :: bumpHead L', rule_C_one_cons_contract b r L' R,
      b + 2, List.Mem.tail _ (List.Mem.head _), by omega⟩

private theorem c_three_preserves_hasNonTwo (L : List ℕ) (r : ℕ) (R : List ℕ) :
    ∃ L', ((cfg_C_step (3 :: L) r R) [target_tm]⊢⁺ (cfg_B0 L' R)) ∧ ∃ x ∈ L', x ≠ 2 :=
  ⟨(r + 2) :: 1 :: bumpHead L, rule_C_three_contract L r R,
    1, List.Mem.tail _ (List.Mem.head _), by decide⟩

private theorem c_ge5_preserves_hasNonTwo (a : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) :
    ∃ L', ((cfg_C_step ((a + 5) :: L) r R) [target_tm]⊢⁺ (cfg_B0 L' R)) ∧ ∃ x ∈ L', x ≠ 2 := by
  have h_eq : a + 5 = (a + 1) + 4 := by omega
  rw [h_eq]
  exact ⟨(r + 2) :: (a + 3) :: bumpHead L, rule_C_ge4_contract (a + 1) L r R,
    a + 3, List.Mem.tail _ (List.Mem.head _), by omega⟩

private theorem c_four_r_pos_preserves_hasNonTwo (L : List ℕ) (r : ℕ) (R : List ℕ) :
    ∃ L', ((cfg_C_step (4 :: L) (r + 1) R) [target_tm]⊢⁺ (cfg_B0 L' R)) ∧ ∃ x ∈ L', x ≠ 2 :=
  ⟨(r + 3) :: 2 :: bumpHead L, rule_C_ge4_contract 0 L (r + 1) R,
    r + 3, List.Mem.head _, by omega⟩

private theorem c_four_nil_preserves_hasNonTwo (r : ℕ) (R : List ℕ) :
    ∃ L', ((cfg_C_step [4] r R) [target_tm]⊢⁺ (cfg_B0 L' R)) ∧ ∃ x ∈ L', x ≠ 2 :=
  ⟨[r + 2, 2, 0], rule_C_ge4_contract 0 [] r R,
    0, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), by decide⟩

/-- Any `cfg_C_step L r R` whose left stack `L` contains at least one non-`2` digit
  (`∃ a ∈ L, a ≠ 2`) is guaranteed to exit the `C`-sweep in `⊢⁺` to `cfg_B0 (a' :: L') R'`
  with a non-empty left stack, never reaching the halting configuration `cfg_C_step []`. -/
private theorem c_sweep_reaches_B0_of_hasNonTwo (L : List ℕ) (h : ∃ a ∈ L, a ≠ 2) :
    ∀ (r : ℕ) (R : List ℕ),
      ∃ a' L' R', (cfg_C_step L r R) [target_tm]⊢⁺ (cfg_B0 (a' :: L') R') := by
  induction L with
  | nil =>
    rcases h with ⟨_, hmem, _⟩
    cases hmem
  | cons a L ih =>
    intro r R
    rcases a with _ | _ | _ | _ | a
    · cases L with
      | nil => exact ⟨r + 2, [1], R, rule_C_zero_nil_contract r R⟩
      | cons b L' =>
        exact ⟨r + b + 3, bumpHead (bumpHead L'), R, rule_C_zero_cons_contract b r L' R⟩
    · cases L with
      | nil => exact ⟨r + 1, [1, 0], R, rule_C_one_nil_contract r R⟩
      | cons b L' => exact ⟨r + 1, (b + 2) :: bumpHead L', R, rule_C_one_cons_contract b r L' R⟩
    · have hL : ∃ x ∈ L, x ≠ 2 := by
        rcases h with ⟨x, hx, hne⟩
        rcases List.mem_cons.mp hx with rfl | hxL
        · exact False.elim (hne rfl)
        · exact ⟨x, hxL, hne⟩
      rcases ih hL 0 (r :: R) with ⟨a', L', R', hplus⟩
      exact ⟨a', L', R', stepPlus_trans (rule_C_two_contract L r R) hplus⟩
    · exact ⟨r + 2, 1 :: bumpHead L, R, rule_C_three_contract L r R⟩
    · exact ⟨1, a :: L, r :: R, rule_C_ge4 a L r R⟩

/-- Reachable invariant on `(m, L, R)` for ``:
 - In `.B0`, `L ≠ []` and `ShieldedZeroL L` holds (`0 :: b :: L'` is unreachable in `C`).
 - In `.B3`, `ShieldedZeroL L` and `R ≠ []` hold.
 - In `.A`, `L ≠ []`, `R ≠ []` (`rule_A_nil` is unreachable), and `bumpHead L` satisfies
 `OnlyBottomZero (bumpHead L)`. -/
private def ValidStack262 (m : StackMode) (L R : List ℕ) : Prop :=
  match m with
  | .B0 => L ≠ [] ∧ ShieldedZeroL L
  | .B3 => ShieldedZeroL L ∧ R ≠ []
  | .A => L ≠ [] ∧ R ≠ [] ∧ OnlyBottomZero (bumpHead L)

private def IsInValidStackSystem262 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, ValidStack262 m L R ∧ cfg = evalStackCfg1 m L R

private theorem init_reaches_valid_stack :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ IsInValidStackSystem262 cfg₀ :=
  ⟨cfg_B0 [0] [], init_to_cfg_B0,
    ⟨.B0, [0], [], ⟨by decide, Or.inl (.singleton 0)⟩, rfl⟩⟩

/-- Single `C`-step preservation of `ValidStack262`: under `ShieldedZeroL L`, the branch
 `rule_C_zero_cons` (`0 :: b :: L'`) is impossible by `onlyBottomZero_zero_head_eq_nil`! -/
private theorem c_step_preserves_valid (L : List ℕ) (hL : ShieldedZeroL L) (r : ℕ) (R : List ℕ) :
    (step target_tm (cfg_C_step L r R)).isNone ∨
    ∃ cfg', ((cfg_C_step L r R) [target_tm]⊢⁺ cfg') ∧ IsInValidStackSystem262 cfg' := by
  rcases hL with hbot | ⟨L', rfl, hbot'⟩
  · cases hbot with
    | nil => exact Or.inl (rule_C_nil r R)
    | singleton a =>
      rcases a with _ | _ | _ | _ | a
      · exact Or.inr ⟨cfg_A [0] ((r + 1) :: R), rule_C_zero_nil r R,
          ⟨.A, [0], (r + 1) :: R, ⟨by simp, by simp, .singleton 1⟩, rfl⟩⟩
      · exact Or.inr ⟨cfg_A [0, 0] (r :: R), rule_C_one_nil r R,
          ⟨.A, [0, 0], r :: R, ⟨by simp, by simp, .cons_pos 1 [0] (by omega) (.singleton 0)⟩, rfl⟩⟩
      · exact Or.inr ⟨cfg_B3 [] (r :: R), rule_C_two [] r R,
          ⟨.B3, [], r :: R, ⟨Or.inl .nil, by simp⟩, rfl⟩⟩
      · exact Or.inr ⟨cfg_A [0, 0] ((r + 1) :: R), rule_C_three [] r R,
          ⟨.A, [0, 0], (r + 1) :: R,
            ⟨by simp, by simp, .cons_pos 1 [0] (by omega) (.singleton 0)⟩, rfl⟩⟩
      · rcases a with _ | a
        · exact Or.inr ⟨cfg_B0 [1, 0] (r :: R), rule_C_ge4 0 [] r R,
            ⟨.B0, [1, 0], r :: R, ⟨by simp, Or.inr ⟨[], rfl, .nil⟩⟩, rfl⟩⟩
        · exact Or.inr ⟨cfg_B0 [1, a + 1] (r :: R), rule_C_ge4 (a + 1) [] r R,
            ⟨.B0, [1, a + 1], r :: R,
              ⟨by simp, Or.inl (.cons_pos 1 [a + 1] (by omega) (.singleton (a + 1)))⟩, rfl⟩⟩
    | cons_pos a L ha hbotL =>
      rcases a with _ | _ | _ | _ | a
      · omega
      · cases hbotL with
        | nil =>
          exact Or.inr ⟨cfg_A [0, 0] (r :: R), rule_C_one_nil r R,
            ⟨.A, [0, 0], r :: R, ⟨by simp, by simp, .cons_pos 1 [0]
              (by omega) (.singleton 0)⟩, rfl⟩⟩
        | singleton b =>
          exact Or.inr ⟨cfg_A [b + 1, 0] (r :: R), rule_C_one_cons b r [] R,
            ⟨.A, [b + 1, 0], r :: R,
              ⟨by simp, by simp, .cons_pos (b + 2) [0] (by omega) (.singleton 0)⟩, rfl⟩⟩
        | cons_pos b L' _ hbotL' =>
          exact Or.inr ⟨cfg_A ((b + 1) :: bumpHead L') (r :: R), rule_C_one_cons b r L' R,
            ⟨.A, (b + 1) :: bumpHead L', r :: R,
              ⟨by simp, by simp,
                .cons_pos (b + 2) (bumpHead L') (by omega) (onlyBottomZero_bumpHead hbotL')⟩, rfl⟩⟩
      · exact Or.inr ⟨cfg_B3 L (r :: R), rule_C_two L r R,
          ⟨.B3, L, r :: R, ⟨Or.inl hbotL, by simp⟩, rfl⟩⟩
      · exact Or.inr ⟨cfg_A (0 :: bumpHead L) ((r + 1) :: R), rule_C_three L r R,
          ⟨.A, 0 :: bumpHead L, (r + 1) :: R,
            ⟨by simp, by simp,
              .cons_pos 1 (bumpHead L) (by omega) (onlyBottomZero_bumpHead hbotL)⟩, rfl⟩⟩
      · rcases a with _ | a
        · exact Or.inr ⟨cfg_B0 (1 :: 0 :: L) (r :: R), rule_C_ge4 0 L r R,
            ⟨.B0, 1 :: 0 :: L, r :: R, ⟨by simp, Or.inr ⟨L, rfl, hbotL⟩⟩, rfl⟩⟩
        · exact Or.inr ⟨cfg_B0 (1 :: (a + 1) :: L) (r :: R), rule_C_ge4 (a + 1) L r R,
            ⟨.B0, 1 :: (a + 1) :: L, r :: R,
              ⟨by simp, Or.inl (.cons_pos 1 _ (by omega)
                (.cons_pos (a + 1) L (by omega) hbotL))⟩, rfl⟩⟩
  · exact Or.inr ⟨cfg_A (1 :: bumpHead L') (r :: R), rule_C_one_cons 0 r L' R,
      ⟨.A, 1 :: bumpHead L', r :: R,
        ⟨by simp, by simp,
          .cons_pos 2 (bumpHead L') (by omega) (onlyBottomZero_bumpHead hbot')⟩, rfl⟩⟩

/-- Step-closure of `IsInValidStackSystem262`: eliminates `rule_A_nil` and `rule_C_zero_cons`
 as unreachable on the trajectory from `init []`. -/
private theorem valid_stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInValidStackSystem262
  cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInValidStackSystem262 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, hval, rfl⟩
  cases m with
  | A =>
    rcases hval with ⟨_, hR, hbump⟩
    cases R with
    | nil => exact False.elim (hR rfl)
    | cons d R' =>
      exact ⟨cfg_B0 ((d + 1) :: bumpHead L) R', rule_A_cons L R' d,
        Or.inl ⟨.B0, (d + 1) :: bumpHead L, R',
          ⟨by simp, Or.inl (.cons_pos (d + 1) (bumpHead L) (by omega) hbump)⟩, rfl⟩⟩
  | B0 =>
    rcases hval with ⟨_, hshield⟩
    have h1 := step_B0_to_C L R
    rcases c_step_preserves_valid L hshield (headWeight R) R.tail with hnone | ⟨cfg', h2, hsys⟩
    · exact ⟨cfg_C_step L (headWeight R) R.tail, h1, Or.inr hnone⟩
    · exact ⟨cfg', stepPlus_trans h1 h2, Or.inl hsys⟩
  | B3 =>
    rcases hval with ⟨hshield, _⟩
    have h1 := step_B3_to_C L R
    rcases c_step_preserves_valid L hshield 0 R with hnone | ⟨cfg', h2, hsys⟩
    · exact ⟨cfg_C_step L 0 R, h1, Or.inr hnone⟩
    · exact ⟨cfg', stepPlus_trans h1 h2, Or.inl hsys⟩

private theorem audit_stack_nonempty (m : StackMode) (L R : List ℕ) (h : ValidStack262 m L R) :
    L ≠ [] ∨ R ≠ [] := by
  cases m with
  | B0 => exact Or.inl h.1
  | B3 => exact Or.inr h.2
  | A => exact Or.inl h.1

private theorem audit_init_neq_cfg0 :
    (init ([] : List (Fin 2))) ≠ cfg_B0 [0] [] := by
  intro h
  have hq := congrArg Cfg.q h
  revert hq; decide

-- ============================================================================
-- Section 7E: Return-Sweep Right-Stack Drain (`drainRight`), General Pre-Halting
-- Family `4 :: 1 :: 2^k`, `ValidBlockL`, and Exact `ActiveStack262` Step Dichotomy
-- ============================================================================

/-- Unified single-step right-stack drain from `cfg_B0 ((a + 3) :: L) (r :: R)`:
 combines `rule_C_three_contract` (`a = 0`) and `rule_C_ge4_contract` (`a ≥ 1`) into a
 single closed-form rule pushing `(r + 3) :: (a + 1)` onto `bumpHead L`. -/
private theorem b0_ge3_step_cons (a r : ℕ) (L R : List ℕ) :
    (cfg_B0 ((a + 3) :: L) (r :: R)) [target_tm]⊢⁺
      (cfg_B0 ((r + 3) :: (a + 1) :: bumpHead L) R) := by
  have h1 := step_B0_to_C ((a + 3) :: L) (r :: R)
  dsimp [headWeight, List.tail] at h1
  rcases a with _ | a'
  · exact stepPlus_trans h1 (rule_C_three_contract L (r + 1) R)
  · have h_eq : a' + 1 + 3 = a' + 4 := by omega
    rw [h_eq] at h1
    exact stepPlus_trans h1 (rule_C_ge4_contract a' L (r + 1) R)

/-- Alias for `b0_ge3_step_cons`. -/
private theorem b0_ge3_step (a r : ℕ) (L R : List ℕ) :
    (cfg_B0 ((a + 3) :: L) (r :: R)) [target_tm]⊢⁺
      (cfg_B0 ((r + 3) :: (a + 1) :: bumpHead L) R) :=
  b0_ge3_step_cons a r L R

/-- Closed-form return-sweep transducer draining the entire right stack `R` into `L`
 whenever the top left digit is `(a + 3) ≥ 3`. -/
private def drainRight (a : ℕ) (L : List ℕ) : List ℕ → ℕ × List ℕ
  | [] => (a, L)
  | r :: R => drainRight r ((a + 1) :: bumpHead L) R

@[simp] private theorem drainRight_nil (a : ℕ) (L : List ℕ) : drainRight a L [] = (a, L) := rfl
@[simp] private theorem drainRight_cons (a r : ℕ) (L R : List ℕ) :
    drainRight a L (r :: R) = drainRight r ((a + 1) :: bumpHead L) R := rfl

/-- Multi-step return-sweep theorem (`⊢*`): `cfg_B0 ((a + 3) :: L) R` drains the entire
 right stack `R` to `[]` in `R.length` contracted steps. -/
private theorem b0_ge3_drain_right_loop (a : ℕ) (L R : List ℕ) :
    (cfg_B0 ((a + 3) :: L) R) [target_tm]⊢*
      (cfg_B0 (((drainRight a L R).1 + 3) :: (drainRight a L R).2) []) := by
  induction R generalizing a L with
  | nil => exact ⟨0, rfl⟩
  | cons r R ih =>
    rw [drainRight_cons]
    exact stepStar_trans (stepPlus_stepStar (b0_ge3_step_cons a r L R))
      (ih r ((a + 1) :: bumpHead L))

/-- Positive-step return-sweep theorem (`⊢⁺`) for non-empty right stack `r :: R`. -/
private theorem b0_ge3_drain_right_plus (a r : ℕ) (L R : List ℕ) :
    (cfg_B0 ((a + 3) :: L) (r :: R)) [target_tm]⊢⁺
      (cfg_B0 (((drainRight a L (r :: R)).1 + 3) :: (drainRight a L (r :: R)).2) []) := by
  rw [drainRight_cons]
  exact stepPlus_stepStar_stepPlus (b0_ge3_step_cons a r L R)
    (b0_ge3_drain_right_loop r ((a + 1) :: bumpHead L) R)

/-- `drainRight` preserves `OnlyBottomZero` on the resulting left stack. -/
private theorem onlyBottomZero_drainRight (a : ℕ) (L R : List ℕ) (hL : OnlyBottomZero L) :
    OnlyBottomZero (((drainRight a L R).1 + 3) :: (drainRight a L R).2) := by
  induction R generalizing a L with
  | nil => exact .cons_pos (a + 3) L (by omega) hL
  | cons r R ih =>
    rw [drainRight_cons]
    exact ih r ((a + 1) :: bumpHead L)
      (.cons_pos (a + 1) (bumpHead L) (by omega) (onlyBottomZero_bumpHead hL))

/-- The left stack produced by `drainRight` always contains a non-`2` digit (namely its head
 `(drainRight a L R).1 + 3 ≥ 3`). -/
private theorem hasNonTwo_drainRight (a : ℕ) (L R : List ℕ) :
    ∃ x ∈ (((drainRight a L R).1 + 3) :: (drainRight a L R).2), x ≠ 2 :=
  ⟨(drainRight a L R).1 + 3, List.Mem.head _, by omega⟩

/-- General pre-halting family `4 :: 1 :: List.replicate k 2`:
 `cfg_C_step (4 :: 1 :: List.replicate k 2) 0 R` steps via `rule_C_ge4_contract` to the
 all-`2` stack `cfg_B0 (List.replicate (k + 3) 2) R`, which peels all `k + 3` twos and
 halts at `cfg_C_step []`. -/
private theorem c_four_one_twos_halts (k : ℕ) (R : List ℕ) :
    ∃ r' R', ((cfg_C_step (4 :: 1 :: List.replicate k 2) 0 R) [target_tm]⊢⁺ (cfg_C_step [] r' R')) ∧
      (step target_tm (cfg_C_step [] r' R')).isNone := by
  have h1 : (cfg_C_step (4 :: 1 :: List.replicate k 2) 0 R) [target_tm]⊢⁺
      (cfg_B0 (2 :: 2 :: 2 :: List.replicate k 2) R) :=
    rule_C_ge4_contract 0 (1 :: List.replicate k 2) 0 R
  have h2 := step_B0_to_C (2 :: 2 :: 2 :: List.replicate k 2) R
  have h_rep : (2 :: 2 :: 2 :: List.replicate k 2) = List.replicate (k + 2 + 1) 2 ++ [] := by
    simp [List.replicate_succ]
  rw [h_rep] at h1 h2
  have h3 := rule_C_twos_all (k + 2) [] (headWeight R) R.tail
  exact ⟨0, List.replicate (k + 2) 0 ++ (headWeight R :: R.tail),
    stepPlus_trans h1 (stepPlus_trans h2 h3), rule_C_nil _ _⟩

@[simp] private theorem bumpHead_bumpHeadBy_nil (k : ℕ) :
    bumpHead (bumpHeadBy k []) = [k] := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [bumpHeadBy_succ, bumpHead, bumpHeadBy_cons]
    simp [bumpHead]

/-- Singleton even block-drain contraction (`[2*k + 4]`):
 `cfg_C_step [2*k + 4] 0 (r :: R) ⊢⁺ cfg_C_step [k] 0 (0 :: (r + k + 1) :: R)`. -/
private theorem c_singleton_even_drain (k r : ℕ) (R : List ℕ) :
    (cfg_C_step [2 * k + 4] 0 (r :: R)) [target_tm]⊢⁺
      (cfg_C_step [k] 0 (0 :: (r + k + 1) :: R)) := by
  have h_eq : 2 * k + 4 = 2 + 2 * k + 2 := by omega
  rw [h_eq]
  have h1 := countdown_C_zero_loop k 2 [] (r :: R)
  rw [bumpHeadBy_cons] at h1
  have h2 := rule_C_ge4_contract 0 (bumpHeadBy k []) 0 ((r + k) :: R)
  rw [bumpHead_bumpHeadBy_nil] at h2
  have h3 := step_B0_to_C [2, 2, k] ((r + k) :: R)
  dsimp [headWeight, List.tail] at h3
  have h4 := rule_C_two_contract [2, k] (r + k + 1) R
  have h5 := rule_C_two_contract [k] 0 ((r + k + 1) :: R)
  exact stepStar_stepPlus_stepPlus h1
    (stepPlus_trans h2 (stepPlus_trans h3 (stepPlus_trans h4 h5)))

/-- Singleton odd block-drain contraction (`[2*k + 3]`):
 `cfg_C_step [2*k + 3] 0 (r :: R) ⊢⁺ cfg_B0 [r + k + 3, k + 4, 1] R`. -/
private theorem c_singleton_odd_drain (k r : ℕ) (R : List ℕ) :
    (cfg_C_step [2 * k + 3] 0 (r :: R)) [target_tm]⊢⁺
      (cfg_B0 [r + k + 3, k + 4, 1] R) := by
  have h_eq : 2 * k + 3 = 1 + 2 * k + 2 := by omega
  rw [h_eq]
  have h1 := countdown_C_zero_loop k 1 [] (r :: R)
  rw [bumpHeadBy_cons] at h1
  have h2 := rule_C_three_zero_contract (bumpHeadBy k []) ((r + k) :: R)
  rw [bumpHead_bumpHeadBy_nil] at h2
  dsimp [bumpHead] at h2
  have h3 := rule_C_one_cons_contract k 0 [] ((r + k + 1) :: R)
  dsimp [bumpHead] at h3
  have h4 := step_B0_to_C [1, k + 2, 0] ((r + k + 1) :: R)
  dsimp [headWeight, List.tail] at h4
  have h5 := rule_C_one_cons_contract (k + 2) (r + k + 1 + 1) [0] R
  dsimp [bumpHead] at h5
  have h_r : r + k + 1 + 1 + 1 = r + k + 3 := by omega
  rw [h_r] at h5
  exact stepStar_stepPlus_stepPlus h1
    (stepPlus_trans h2 (stepPlus_trans h3 (stepPlus_trans h4 h5)))

/-- Full singleton odd drain + right-stack return sweep to `R = []` turnaround:
 `cfg_C_step [2*k + 3] 0 (r :: R)` drains `[2*k + 3]` and sweeps the entire remaining
 right stack `R` into `L` to reach `cfg_B0 L_next []`. -/
private theorem c_singleton_odd_full_return (k r : ℕ) (R : List ℕ) :
    (cfg_C_step [2 * k + 3] 0 (r :: R)) [target_tm]⊢⁺
      (cfg_B0 (((drainRight (r + k) [k + 4, 1] R).1 + 3) ::
        (drainRight (r + k) [k + 4, 1] R).2) []) :=
  stepPlus_stepStar_stepPlus (c_singleton_odd_drain k r R)
    (b0_ge3_drain_right_loop (r + k) [k + 4, 1] R)

/-- Full general odd drain + right-stack return sweep to `R = []` turnaround:
 `cfg_C_step ((2*k + 3) :: b :: L) 0 (r :: R)` drains `2*k + 3` and sweeps the entire
 remaining right stack `R` into `L` to reach `cfg_B0 L_next []`. -/
private theorem c_odd_cons_full_return (k b r : ℕ) (L R : List ℕ) :
    (cfg_C_step ((2 * k + 3) :: b :: L) 0 (r :: R)) [target_tm]⊢⁺
      (cfg_B0 (((drainRight (r + k) ((b + k + 5) :: bumpHead (bumpHead L)) R).1 + 3) ::
        (drainRight (r + k) ((b + k + 5) :: bumpHead (bumpHead L)) R).2) []) :=
  stepPlus_stepStar_stepPlus (c_odd_cons_drain k b r L R)
    (b0_ge3_drain_right_loop (r + k) ((b + k + 5) :: bumpHead (bumpHead L)) R)

/-- Complement 1 of `4 :: 1 :: 2^k` at `a = 4, r = 0`: if the second digit `b ≠ 1`,
 then `rule_C_ge4_contract` produces `2 :: 2 :: (b + 1) :: L` where `b + 1 ≠ 2`. -/
private theorem c_four_cons_ne_one_preserves_hasNonTwo (b : ℕ) (hb : b ≠ 1) (L R : List ℕ) :
    ∃ L', ((cfg_C_step (4 :: b :: L) 0 R) [target_tm]⊢⁺ (cfg_B0 L' R)) ∧ ∃ x ∈ L', x ≠ 2 :=
  ⟨2 :: 2 :: (b + 1) :: L, rule_C_ge4_contract 0 (b :: L) 0 R,
    b + 1, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), by omega⟩

/-- Complement 2 of `4 :: 1 :: 2^k` at `a = 4, r = 0, b = 1`: if `L` contains a digit `x ≠ 2`,
 then `rule_C_ge4_contract` produces `2 :: 2 :: 2 :: L` which still contains `x ≠ 2`. -/
private theorem c_four_one_hasNonTwo_preserves (L R : List ℕ) (hL : ∃ x ∈ L, x ≠ 2) :
    ∃ L', ((cfg_C_step (4 :: 1 :: L) 0 R) [target_tm]⊢⁺ (cfg_B0 L' R)) ∧ ∃ x ∈ L', x ≠ 2 := by
  rcases hL with ⟨x, hx, hne⟩
  exact ⟨2 :: 2 :: 2 :: L, rule_C_ge4_contract 0 (1 :: L) 0 R,
    x, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hx)), hne⟩

/-- Decidable split of a list at its first non-`2` element, or proof that it is `List.replicate k
  2`. -/
private theorem split_twos_or_hasNonTwo (L : List ℕ) :
    (∃ k, L = List.replicate k 2) ∨
    (∃ k a L', a ≠ 2 ∧ L = List.replicate k 2 ++ (a :: L')) := by
  induction L with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons x xs ih =>
    by_cases hx : x = 2
    · subst hx
      rcases ih with ⟨k, rfl⟩ | ⟨k, a, L', ha, rfl⟩
      · exact Or.inl ⟨k + 1, rfl⟩
      · exact Or.inr ⟨k + 1, a, L', ha, rfl⟩
    · exact Or.inr ⟨0, x, xs, hx, rfl⟩

private theorem onlyBottomZero_drop_twos {k : ℕ} {L : List ℕ}
    (h : OnlyBottomZero (List.replicate k 2 ++ L)) : OnlyBottomZero L := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append] at h
    exact ih (onlyBottomZero_tail h)

/-- Active left-stack invariant: `OnlyBottomZero L` and at least one non-`2` digit in `L`. -/
private def ActiveStack262 (L : List ℕ) : Prop :=
  OnlyBottomZero L ∧ ∃ x ∈ L, x ≠ 2

private theorem init_reaches_active_b0 :
    ((init []) [target_tm]⊢⁺ (cfg_B0 [0] [])) ∧ ActiveStack262 [0] :=
  ⟨init_to_cfg_B0, .singleton 0, 0, List.Mem.head _, by decide⟩

/-- Inductive grammar for stacks whose only possible elements `≤ 1` (`0` or `1`) are at the
 very bottom (last position): every non-bottom element is `≥ 2`. -/
private inductive OnlyBottomLeOne : List ℕ → Prop
  | nil : OnlyBottomLeOne []
  | singleton (a : ℕ) : OnlyBottomLeOne [a]
  | cons_ge2 (a : ℕ) (L : List ℕ) (ha : a ≥ 2) (hL : OnlyBottomLeOne L) :
      OnlyBottomLeOne (a :: L)

/-- Key interior-shielding helper: if `OnlyBottomZero L` and `OnlyBottomLeOne L.tail` hold,
 then `OnlyBottomLeOne (bumpHead L)` holds unconditionally. -/
private theorem onlyBottomLeOne_bumpHead {L : List ℕ}
    (h0 : OnlyBottomZero L) (h1 : OnlyBottomLeOne L.tail) :
    OnlyBottomLeOne (bumpHead L) := by
  cases h0 with
  | nil => exact .singleton 0
  | singleton a => exact .singleton (a + 1)
  | cons_pos a L' ha _ =>
    exact .cons_ge2 (a + 1) L' (by omega) h1

/-- `drainRight` preserves `OnlyBottomZero` on `L` and `OnlyBottomLeOne` on `L.tail`. -/
private theorem onlyBottomLeOne_drainRight (a : ℕ) (L R : List ℕ)
    (h0 : OnlyBottomZero L) (h1 : OnlyBottomLeOne L.tail) :
    OnlyBottomZero (((drainRight a L R).1 + 3) :: (drainRight a L R).2) ∧
    OnlyBottomLeOne ((drainRight a L R).2).tail := by
  induction R generalizing a L with
  | nil =>
    exact ⟨.cons_pos (a + 3) L (by omega) h0, h1⟩
  | cons r R ih =>
    rw [drainRight_cons]
    exact ih r ((a + 1) :: bumpHead L)
      (.cons_pos (a + 1) (bumpHead L) (by omega) (onlyBottomZero_bumpHead h0))
      (onlyBottomLeOne_bumpHead h0 h1)

/-- Under `OnlyBottomLeOne (a :: b :: c :: L).tail`, the second digit `b` is at least `2`,
 ruling out `4 :: 1 :: 2^(k+1)` (`b = 1` at depth `≥ 3`). -/
private theorem second_digit_ge2_of_onlyBottomLeOne_tail {a b c : ℕ} {L : List ℕ}
    (h : OnlyBottomLeOne (a :: b :: c :: L).tail) : b ≥ 2 := by
  cases h with
  | cons_ge2 _ _ hb _ => exact hb

private theorem onlyBottomLeOne_tail {L : List ℕ} (h : OnlyBottomLeOne L) : OnlyBottomLeOne L.tail
  := by
  cases h with
  | nil => exact .nil
  | singleton _ => exact .nil
  | cons_ge2 _ _ _ hL => exact hL

/-- Block-boundary left-stack invariant: every non-bottom digit of `L` is positive
 (`OnlyBottomZero L`) and every non-bottom interior digit of `L.tail` is at least `2`
 (`OnlyBottomLeOne L.tail`). -/
private def ValidBlockL (L : List ℕ) : Prop :=
  OnlyBottomZero L ∧ OnlyBottomLeOne L.tail

/-- `ValidBlockL` structurally rules out all multi-digit pre-halting stacks
 `4 :: 1 :: List.replicate (k + 1) 2` (`k ≥ 0`), leaving only `k = 0` (`[4, 1]`). -/
private theorem validBlockL_no_four_one_twos (k : ℕ) :
    ¬ ValidBlockL (4 :: 1 :: List.replicate (k + 1) 2) := by
  intro ⟨_, h1⟩
  rw [List.replicate_succ] at h1
  have hb := second_digit_ge2_of_onlyBottomLeOne_tail h1
  omega

/-- Preservation of `ValidBlockL` across even block drains (`c_even_cons_drain`):
 whenever the second digit is `b + 2 ≥ 2`, `((2*k + 4) :: (b + 2) :: L)` steps to
 `((b + k + 1) :: bumpHead L)` preserving `ValidBlockL`. -/
private theorem c_even_cons_drain_preserves_validBlockL (k b : ℕ) (L : List ℕ)
    (h : ValidBlockL ((2 * k + 4) :: (b + 2) :: L)) :
    ValidBlockL ((b + k + 1) :: bumpHead L) := by
  rcases h with ⟨h0, h1⟩
  have h0L : OnlyBottomZero L := onlyBottomZero_tail (onlyBottomZero_tail h0)
  have h1L : OnlyBottomLeOne L.tail := onlyBottomLeOne_tail (onlyBottomLeOne_tail h1)
  exact ⟨.cons_pos (b + k + 1) (bumpHead L) (by omega) (onlyBottomZero_bumpHead h0L),
    onlyBottomLeOne_bumpHead h0L h1L⟩

/-- Every singleton odd drain + full return sweep (`c_singleton_odd_full_return`)
 lands at an `R = []` turnaround satisfying `OnlyBottomZero` on the full stack and
 `ValidBlockL` on its tail (for arbitrary `R`), and full `ValidBlockL` whenever `r + k ≥ 1`
 and `∀ x ∈ R, x ≥ 1`. -/
private theorem c_singleton_odd_full_return_validBlockL (k r : ℕ) (R : List ℕ) :
    OnlyBottomZero (((drainRight (r + k) [k + 4, 1] R).1 + 3) ::
      (drainRight (r + k) [k + 4, 1] R).2) ∧
    OnlyBottomLeOne ((drainRight (r + k) [k + 4, 1] R).2).tail :=
  onlyBottomLeOne_drainRight (r + k) [k + 4, 1] R
    (.cons_pos (k + 4) [1] (by omega) (.singleton 1))
    (.singleton 1)

/-- Every general odd drain + full return sweep (`c_odd_cons_full_return`)
 preserves `OnlyBottomZero` on the full stack and `OnlyBottomLeOne` on the tail of `.2`
 at the resulting `R = []` turnaround. -/
private theorem c_odd_cons_full_return_preserves_validBlockL (k b r : ℕ) (L R : List ℕ)
    (h : ValidBlockL ((2 * k + 3) :: b :: L)) :
    OnlyBottomZero (((drainRight (r + k) ((b + k + 5) :: bumpHead (bumpHead L)) R).1 + 3) ::
      (drainRight (r + k) ((b + k + 5) :: bumpHead (bumpHead L)) R).2) ∧
    OnlyBottomLeOne ((drainRight (r + k) ((b + k + 5) :: bumpHead (bumpHead L)) R).2).tail := by
  rcases h with ⟨h0, h1⟩
  have h0L : OnlyBottomZero L := onlyBottomZero_tail (onlyBottomZero_tail h0)
  have h1L : OnlyBottomLeOne L := onlyBottomLeOne_tail h1
  have h_seed0 : OnlyBottomZero ((b + k + 5) :: bumpHead (bumpHead L)) :=
    .cons_pos (b + k + 5) _ (by omega) (onlyBottomZero_bumpHead (onlyBottomZero_bumpHead h0L))
  have h_seed1 : OnlyBottomLeOne (bumpHead (bumpHead L)) := by
    cases L with
    | nil => exact .singleton 1
    | cons c L' =>
      exact .cons_ge2 (c + 2) L' (by omega) (onlyBottomLeOne_tail h1L)
  exact onlyBottomLeOne_drainRight (r + k) ((b + k + 5) :: bumpHead (bumpHead L)) R
    h_seed0 h_seed1

/-- Every exit from `cfg_C_step (a :: L) r R` with `a ≠ 2` and `OnlyBottomZero (a :: L)`
 either steps to `cfg_B0 L' R` preserving `ActiveStack262 L'`, or is an instance of the
 pre-halting family `4 :: 1 :: List.replicate k 2` (with `r = 0`) and halts at `cfg_C_step []`. -/
private theorem c_exit_dichotomy (a : ℕ) (ha : a ≠ 2) (L : List ℕ)
    (hbot : OnlyBottomZero (a :: L)) (r : ℕ) (R : List ℕ) :
    (∃ L', ((cfg_C_step (a :: L) r R) [target_tm]⊢⁺ (cfg_B0 L' R)) ∧ ActiveStack262 L') ∨
    (∃ r' R', ((cfg_C_step (a :: L) r R) [target_tm]⊢⁺ (cfg_C_step [] r' R')) ∧
      (step target_tm (cfg_C_step [] r' R')).isNone) := by
  have hbotL : OnlyBottomZero L := onlyBottomZero_tail hbot
  rcases a with _ | _ | _ | _ | a
  · have hnil : L = [] := onlyBottomZero_zero_head_eq_nil hbot
    subst hnil
    exact Or.inl ⟨[r + 2, 1], rule_C_zero_nil_contract r R,
      ⟨.cons_pos (r + 2) [1] (by omega) (.singleton 1),
       1, List.Mem.tail _ (List.Mem.head _), by decide⟩⟩
  · cases hbotL with
    | nil =>
      exact Or.inl ⟨[r + 1, 1, 0], rule_C_one_nil_contract r R,
        ⟨.cons_pos (r + 1) [1, 0] (by omega) (.cons_pos 1 [0] (by omega) (.singleton 0)),
         1, List.Mem.tail _ (List.Mem.head _), by decide⟩⟩
    | singleton b =>
      rcases b with _ | b
      · exact Or.inl ⟨[r + 1, 2, 0], rule_C_one_cons_contract 0 r [] R,
          ⟨.cons_pos (r + 1) [2, 0] (by omega) (.cons_pos 2 [0] (by omega) (.singleton 0)),
           0, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), by decide⟩⟩
      · exact Or.inl ⟨[r + 1, b + 3, 0], rule_C_one_cons_contract (b + 1) r [] R,
          ⟨.cons_pos (r + 1) [b + 3, 0]
            (by omega) (.cons_pos (b + 3) [0] (by omega) (.singleton 0)),
           b + 3, List.Mem.tail _ (List.Mem.head _), by omega⟩⟩
    | cons_pos b L' hb hbotL' =>
      exact Or.inl ⟨(r + 1) :: (b + 2) :: bumpHead L', rule_C_one_cons_contract b r L' R,
        ⟨.cons_pos (r + 1) ((b + 2) :: bumpHead L') (by omega)
          (.cons_pos (b + 2) (bumpHead L') (by omega) (onlyBottomZero_bumpHead hbotL')),
         b + 2, List.Mem.tail _ (List.Mem.head _), by omega⟩⟩
  · exact False.elim (ha rfl)
  · exact Or.inl ⟨(r + 2) :: 1 :: bumpHead L, rule_C_three_contract L r R,
      ⟨.cons_pos (r + 2) _ (by omega) (.cons_pos 1 _ (by omega) (onlyBottomZero_bumpHead hbotL)),
       1, List.Mem.tail _ (List.Mem.head _), by decide⟩⟩
  · rcases a with _ | a
    · rcases r with _ | r
      · cases hbotL with
        | nil =>
          exact Or.inl ⟨[2, 2, 0], rule_C_ge4_contract 0 [] 0 R,
            ⟨.cons_pos 2 [2, 0] (by omega) (.cons_pos 2 [0] (by omega) (.singleton 0)),
             0, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), by decide⟩⟩
        | singleton b =>
          by_cases hb1 : b = 1
          · subst hb1
            exact Or.inr (c_four_one_twos_halts 0 R)
          · exact Or.inl ⟨[2, 2, b + 1], rule_C_ge4_contract 0 [b] 0 R,
              ⟨.cons_pos 2 [2, b + 1]
                (by omega) (.cons_pos 2 [b + 1] (by omega) (.singleton (b + 1))),
               b + 1, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), by omega⟩⟩
        | cons_pos b L' hb hbotL' =>
          by_cases hb1 : b = 1
          · subst hb1
            rcases split_twos_or_hasNonTwo L' with ⟨k, rfl⟩ | ⟨k, x, xs, hx, hL'_eq⟩
            · exact Or.inr (c_four_one_twos_halts k R)
            · have h_mem : x ∈ L' := by rw [hL'_eq]; exact List.mem_append_right _ (List.Mem.head _)
              exact Or.inl ⟨2 :: 2 :: 2 :: L', rule_C_ge4_contract 0 (1 :: L') 0 R,
                ⟨.cons_pos 2 _
                  (by omega) (.cons_pos 2 _ (by omega) (.cons_pos 2 L' (by omega) hbotL')),
                 x, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ h_mem)), hx⟩⟩
          · exact Or.inl ⟨2 :: 2 :: (b + 1) :: L', rule_C_ge4_contract 0 (b :: L') 0 R,
              ⟨.cons_pos 2 _
                (by omega) (.cons_pos 2 _ (by omega) (.cons_pos (b + 1) L' (by omega) hbotL')),
               b + 1, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), by omega⟩⟩
      · exact Or.inl ⟨(r + 3) :: 2 :: bumpHead L, rule_C_ge4_contract 0 L (r + 1) R,
          ⟨.cons_pos (r + 3) _
            (by omega) (.cons_pos 2 _ (by omega) (onlyBottomZero_bumpHead hbotL)),
           r + 3, List.Mem.head _, by omega⟩⟩
    · have h_eq : a + 1 + 4 = (a + 1) + 4 := rfl
      exact Or.inl ⟨(r + 2) :: (a + 3) :: bumpHead L, rule_C_ge4_contract (a + 1) L r R,
        ⟨.cons_pos (r + 2) _
          (by omega) (.cons_pos (a + 3) _ (by omega) (onlyBottomZero_bumpHead hbotL)),
         a + 3, List.Mem.tail _ (List.Mem.head _), by omega⟩⟩

/-- Full `cfg_B0` step dichotomy on `ActiveStack262 L`: every `cfg_B0 L R` with `ActiveStack262 L`
 either steps in `⊢⁺` to another `cfg_B0 L' R'` satisfying `ActiveStack262 L'`, or halts in
 `⊢⁺` at `cfg_C_step []` via the `4 :: 1 :: 2^k` funnel. -/
private theorem b0_step_dichotomy (L R : List ℕ) (hL : ActiveStack262 L) :
    (∃ L' R', ((cfg_B0 L R) [target_tm]⊢⁺ (cfg_B0 L' R')) ∧ ActiveStack262 L') ∨
    (∃ r' R', ((cfg_B0 L R) [target_tm]⊢⁺ (cfg_C_step [] r' R')) ∧
      (step target_tm (cfg_C_step [] r' R')).isNone) := by
  rcases hL with ⟨hbot, hnon2⟩
  rcases split_twos_or_hasNonTwo L with ⟨k, rfl⟩ | ⟨k, a, L_rest, ha, rfl⟩
  · exfalso
    rcases hnon2 with ⟨x, hx, hne⟩
    exact hne (List.eq_of_mem_replicate hx)
  · have hbot_rest : OnlyBottomZero (a :: L_rest) := onlyBottomZero_drop_twos hbot
    have h1 := step_B0_to_C (List.replicate k 2 ++ (a :: L_rest)) R
    rcases k with _ | k
    · simp only [List.replicate, List.nil_append] at h1
      rcases c_exit_dichotomy a ha L_rest hbot_rest (headWeight R) R.tail with
        ⟨L', h2, hact⟩ | ⟨r', R', h2, hhalt⟩
      · exact Or.inl ⟨L', R.tail, stepPlus_trans h1 h2, hact⟩
      · exact Or.inr ⟨r', R', stepPlus_trans h1 h2, hhalt⟩
    · have h_twos := rule_C_twos_all k (a :: L_rest) (headWeight R) R.tail
      have h12 := stepPlus_trans h1 h_twos
      rcases c_exit_dichotomy a ha L_rest hbot_rest 0 (List.replicate k 0 ++ (headWeight R ::
        R.tail)) with
        ⟨L', h3, hact⟩ | ⟨r', R', h3, hhalt⟩
      · exact Or.inl
          ⟨L', List.replicate k 0 ++ (headWeight R :: R.tail), stepPlus_trans h12 h3, hact⟩
      · exact Or.inr ⟨r', R', stepPlus_trans h12 h3, hhalt⟩

/-- Singleton `[8]` 2-round countdown to pre-halting `[4, 1]`:
 `cfg_C_step [8] 0 (r :: R) ⊢⁺ cfg_C_step [4, 1] 0 ((r + 2) :: R)`. -/
private theorem c_eight_to_four_one (r : ℕ) (R : List ℕ) :
    (cfg_C_step [8] 0 (r :: R)) [target_tm]⊢⁺ (cfg_C_step [4, 1] 0 ((r + 2) :: R)) :=
  stepPlus_trans (countdown_C_zero_step 4 [] (r :: R))
    (countdown_C_zero_step 2 [0] ((r + 1) :: R))

/-- Singleton `[8]` halts from `cfg_C_step [8] 0 (r :: R)` via `c_eight_to_four_one` and
  `c_four_one_halts`. -/
private theorem c_eight_halts (r : ℕ) (R : List ℕ) :
    ∃ r' R', ((cfg_C_step [8] 0 (r :: R)) [target_tm]⊢⁺ (cfg_C_step [] r' R')) ∧
      (step target_tm (cfg_C_step [] r' R')).isNone := by
  rcases c_four_one_halts ((r + 2) :: R) with ⟨r', R', hstep, hnone⟩
  exact ⟨r', R', stepPlus_trans (c_eight_to_four_one r R) hstep, hnone⟩

/-- Recursive singleton halving tower `halvingSingleton m = 12 * 2^m - 4` (`8, 20, 44, 92, ...`). -/
private def halvingSingleton : ℕ → ℕ
  | 0 => 8
  | m + 1 => 2 * halvingSingleton m + 4

/-- Every singleton in the halving tower `cfg_C_step [halvingSingleton m] 0 (r :: R)` halts. -/
private theorem c_halvingSingleton_halts (m : ℕ) :
    ∀ (r : ℕ) (R : List ℕ),
      ∃ r' R', ((cfg_C_step [halvingSingleton m] 0 (r :: R)) [target_tm]⊢⁺ (cfg_C_step [] r' R')) ∧
        (step target_tm (cfg_C_step [] r' R')).isNone := by
  induction m with
  | zero =>
    intro r R
    exact c_eight_halts r R
  | succ m ih =>
    intro r R
    dsimp [halvingSingleton]
    have h1 := c_singleton_even_drain (halvingSingleton m) r R
    rcases ih 0 ((r + halvingSingleton m + 1) :: R) with ⟨r', R', h2, hnone⟩
    exact ⟨r', R', stepPlus_trans h1 h2, hnone⟩

/-- Two-element halving-cascade preimage family `[halvingPairHead m, 1]` where
 `halvingPairHead m = 2 * halvingSingleton m - 4 = 12 * 2^(m+1) - 8` (`16, 40, 88, 184, ...`). -/
private def halvingPairHead (m : ℕ) : ℕ :=
  2 * (halvingSingleton m - 4) + 8

private theorem halvingSingleton_ge_eight (m : ℕ) : halvingSingleton m ≥ 8 := by
  induction m with
  | zero => decide
  | succ m ih => dsimp [halvingSingleton]; omega

/-- Every pair `[halvingPairHead m, 1]` satisfies both `ValidBlockL` and `ActiveStack262`,
 yet halts from `cfg_C_step [halvingPairHead m, 1] 0 (r :: R)` via `c_halving_cascade_step`
 and `c_halvingSingleton_halts`. -/
private theorem c_halvingPair_halts (m r : ℕ) (R : List ℕ) :
    ValidBlockL [halvingPairHead m, 1] ∧
    ActiveStack262 [halvingPairHead m, 1] ∧
    ∃ r' R', ((cfg_C_step [halvingPairHead m, 1] 0 (r :: R)) [target_tm]⊢⁺ (cfg_C_step [] r' R')) ∧
      (step target_tm (cfg_C_step [] r' R')).isNone := by
  have hge := halvingSingleton_ge_eight m
  have hval : ValidBlockL [halvingPairHead m, 1] :=
    ⟨.cons_pos (halvingPairHead m) [1] (by dsimp [halvingPairHead]; omega) (.singleton 1),
     .singleton 1⟩
  have hact : ActiveStack262 [halvingPairHead m, 1] :=
    ⟨hval.1, 1, List.Mem.tail _ (List.Mem.head _), by decide⟩
  have hstep1 := c_halving_cascade_step (halvingSingleton m - 4) r R
  have heq : halvingSingleton m - 4 + 4 = halvingSingleton m := by omega
  rw [heq] at hstep1
  rcases c_halvingSingleton_halts m 0 ((r + (halvingSingleton m - 4) + 3) :: R) with
    ⟨r', R', hstep2, hnone⟩
  exact ⟨hval, hact, r', R', stepPlus_trans hstep1 hstep2, hnone⟩

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List ℕ),
      ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a) := by
  have h1 := init_to_cfg_B0
  have h2 := stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar (step_B0_to_C [0] []))
  have h3 := stepPlus_stepStar_stepPlus h2 (stepPlus_stepStar (rule_C_zero_nil 0 []))
  have h4 := stepPlus_stepStar_stepPlus h3 (stepPlus_stepStar (rule_A_cons [0] [] 1))
  have h5 := stepPlus_stepStar_stepPlus h4 (stepPlus_stepStar (step_B0_to_C [2, 1] []))
  have h6 := stepPlus_stepStar_stepPlus h5 (stepPlus_stepStar (rule_C_two [1] 0 []))
  have h7 := stepPlus_stepStar_stepPlus h6 (stepPlus_stepStar (step_B3_to_C [1] [0]))
  have h8 := stepPlus_stepStar_stepPlus h7 (stepPlus_stepStar (rule_C_one_nil 0 [0]))
  have h9 := stepPlus_stepStar_stepPlus h8 (stepPlus_stepStar (rule_A_cons [0, 0] [0] 0))
  exact ⟨.B0, [1, 1, 0], [0], h9, by simp, ⟨1, by simp⟩⟩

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
  Or.inr ⟨.A, .B0, 0, id, fun L => 1 :: bumpHead L,
    fun s => by cases s <;> simp [bumpHead],
    fun z L R => rule_A_cons L (z :: R) 0⟩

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

end BusyBeaver.M_1RB1LA_1LC0RE_HHH0LD_1LA0LF_1RA1RE_1LA0LB
