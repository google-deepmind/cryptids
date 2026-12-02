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
# Busy Beaver Holdout `1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC`.

E1 sibling of `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC` in the Stack-Ladder family
(`A`/`AR`/`B`/`C`/`CR`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_HHH1RC

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 0 => none
  | 5, 1 => some (some 2, Stmt.write 1 Dir.right)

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

private theorem listblank_append_pow_add (s : ListBlank (Fin 2)) (n m : ℕ) :
    (s <+ (([1] : List (Fin 2)) ^ n)) <+ (([1] : List (Fin 2)) ^ m) =
    s <+ (([1] : List (Fin 2)) ^ (n + m)) := by
  rw [listblank_append_append, list_pow_add_comm, ← list_pow_add]

private theorem listblank_right_pow_add (s : ListBlank (Fin 2)) (n m : ℕ) :
    (([1] : List (Fin 2)) ^ n) +> ((([1] : List (Fin 2)) ^ m) +> s) =
    (([1] : List (Fin 2)) ^ (n + m)) +> s := by
  rw [← listblank_append_right_assoc, ← list_pow_add]

-- ============================================================================
-- Section 6: 2nd-Order Digit-Stack Encodings
-- ============================================================================

private def encLeft1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: L => ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))

private def encRight1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | d :: R => (([1] : List (Fin 2)) ^ (d + 1)) +> ((encRight1 R).cons 0)

@[simp] private theorem encLeft_nil : encLeft1 [] = default := rfl
@[simp] private theorem encLeft_cons (a : ℕ) (L : List ℕ) :
    encLeft1 (a :: L) = ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight1 [] = default := rfl
@[simp] private theorem encRight_cons (d : ℕ) (R : List ℕ) :
    encRight1 (d :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> ((encRight1 R).cons 0) := rfl

private def bumpHead : List ℕ → List ℕ
  | [] => [0]
  | b :: L => (b + 1) :: L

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
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head, default_tail,
      multiStep_zero]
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

private def cfg_A (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, encLeft1 L, encRight1 R⟩⟩

private def cfg_AR (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ([1, 0] +> encLeft1 L) <{{A}} (encRight1 R)

private def cfg_B (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft1 L, encRight1 R⟩⟩

private def cfg_C (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft1 L, encRight1 R⟩⟩

private def cfg_CR (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ([1, 0] +> encLeft1 L) <{{C}} (encRight1 R)

private inductive StackMode
  | A
  | AR
  | B
  | C
  | CR
  deriving DecidableEq

private def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .A, L, R => cfg_A L R
  | .AR, L, R => cfg_AR L R
  | .B, L, R => cfg_B L R
  | .C, L, R => cfg_C L R
  | .CR, L, R => cfg_CR L R

private def IsInStackSystem1 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R





-- ============================================================================
-- Section 6B: Complete Local Separator Rules across 5 Modes (`A, AR, B, C, CR`)
-- ============================================================================

-- Mode A Rules (7 Rules)

private theorem rule_A_nil (L : List ℕ) :
    (cfg_A L []) [target_tm]⊢⁺ (cfg_B (bumpHead L) []) := by
  unfold cfg_A cfg_B
  rw [encRight_nil]
  execute 1

private theorem rule_A_nil_cons (R : List ℕ) (d : ℕ) :
    (cfg_A [] (d :: R)) [target_tm]⊢⁺ (cfg_AR [] (d :: R)) := by
  unfold cfg_A cfg_AR
  rw [encLeft_nil, encRight_cons d R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_A_cons_zero_nil (L : List ℕ) (a : ℕ) :
    (cfg_A (a :: L) [0]) [target_tm]⊢⁺ (cfg_B (0 :: (a + 1) :: L) []) := by
  unfold cfg_A cfg_B
  rw [encLeft_cons 0 ((a + 1) :: L), encLeft_cons (a + 1) L, encLeft_cons a L,
    encRight_cons 0 [], encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 5

private theorem rule_A_cons_zero_cons (L R : List ℕ) (a e : ℕ) :
    (cfg_A (a :: L) (0 :: e :: R)) [target_tm]⊢⁺ (cfg_AR ((a + 1) :: L) (e :: R)) := by
  unfold cfg_A cfg_AR
  rw [encLeft_cons (a + 1) L, encLeft_cons a L, encRight_cons 0 (e :: R),
    encRight_cons e R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 6

private theorem rule_A_cons_one_nil (L : List ℕ) (a : ℕ) :
    (cfg_A (a :: L) [1]) [target_tm]⊢⁺ (cfg_AR ((a + 1) :: L) []) := by
  unfold cfg_A cfg_AR
  rw [encLeft_cons (a + 1) L, encLeft_cons a L, encRight_cons 1 [], encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_A_cons_one_cons (L R : List ℕ) (a e : ℕ) :
    (cfg_A (a :: L) (1 :: e :: R)) [target_tm]⊢⁺ (cfg_C (0 :: (a + 1) :: L) (e :: R)) := by
  unfold cfg_A cfg_C
  rw [encLeft_cons 0 ((a + 1) :: L), encLeft_cons (a + 1) L, encLeft_cons a L,
    encRight_cons 1 (e :: R), encRight_cons e R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 7

private theorem rule_A_cons_add_two (L R : List ℕ) (a d : ℕ) :
    (cfg_A (a :: L) ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_AR ((a + 1) :: L) (d :: R)) := by
  unfold cfg_A cfg_AR
  rw [encLeft_cons (a + 1) L, encLeft_cons a L, encRight_cons (d + 2) R, encRight_cons d R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

-- Mode AR Rules (6 Rules)

private theorem rule_AR_nil (L : List ℕ) :
    (cfg_AR L []) [target_tm]⊢⁺ (cfg_C (0 :: L) []) := by
  unfold cfg_AR cfg_C
  rw [encLeft_cons 0 L, encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

private theorem rule_AR_zero_nil (L : List ℕ) :
    (cfg_AR L [0]) [target_tm]⊢⁺ (cfg_B (0 :: 0 :: L) []) := by
  unfold cfg_AR cfg_B
  rw [encLeft_cons 0 (0 :: L), encLeft_cons 0 L, encRight_cons 0 [], encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

private theorem rule_AR_zero_cons (L R : List ℕ) (e : ℕ) :
    (cfg_AR L (0 :: e :: R)) [target_tm]⊢⁺ (cfg_AR (0 :: L) (e :: R)) := by
  unfold cfg_AR
  rw [encLeft_cons 0 L, encRight_cons 0 (e :: R), encRight_cons e R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_AR_one_nil (L : List ℕ) :
    (cfg_AR L [1]) [target_tm]⊢⁺ (cfg_AR (0 :: L) []) := by
  unfold cfg_AR
  rw [encLeft_cons 0 L, encRight_cons 1 [], encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_AR_one_cons (L R : List ℕ) (e : ℕ) :
    (cfg_AR L (1 :: e :: R)) [target_tm]⊢⁺ (cfg_C (0 :: 0 :: L) (e :: R)) := by
  unfold cfg_AR cfg_C
  rw [encLeft_cons 0 (0 :: L), encLeft_cons 0 L, encRight_cons 1 (e :: R),
    encRight_cons e R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 5

private theorem rule_AR_add_two (L R : List ℕ) (d : ℕ) :
    (cfg_AR L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_AR (0 :: L) (d :: R)) := by
  unfold cfg_AR
  rw [encLeft_cons 0 L, encRight_cons (d + 2) R, encRight_cons d R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

-- Mode B Rules (6 Rules)

private theorem rule_B_nil (R : List ℕ) :
    (cfg_B [] R) [target_tm]⊢⁺ (cfg_C [] (bumpHead R)) := by
  unfold cfg_B cfg_C
  rw [encLeft_nil]
  execute 1

private theorem rule_B_zero (L R : List ℕ) :
    (cfg_B (0 :: L) R) [target_tm]⊢⁺ (cfg_CR L (bumpHead R)) := by
  unfold cfg_B cfg_CR
  rw [encLeft_cons 0 L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

private def cfg_Halt_B (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨0, default, [0, 0, 0] +> encRight1 (bumpHead R)⟩⟩

private theorem rule_B_one_nil (R : List ℕ) :
    ((cfg_B [1] R) [target_tm]⊢⁺ (cfg_Halt_B R)) ∧
    (step target_tm (cfg_Halt_B R)).isNone := by
  refine ⟨?_, rfl⟩
  unfold cfg_B cfg_Halt_B
  rw [encLeft_cons 1 [], encLeft_nil, ← encRight_cons_one R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_B_one_cons (L R : List ℕ) (b : ℕ) :
    (cfg_B (1 :: b :: L) R) [target_tm]⊢⁺ (cfg_B ((b + 2) :: L) (bumpHead R)) := by
  unfold cfg_B
  rw [encLeft_cons 1 (b :: L), encLeft_cons (b + 2) L, encLeft_cons b L, ← encRight_cons_one R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 7

private theorem rule_B_two (L R : List ℕ) :
    (cfg_B (2 :: L) R) [target_tm]⊢⁺ (cfg_C L (0 :: bumpHead (bumpHead R))) := by
  unfold cfg_B cfg_C
  rw [encLeft_cons 2 L, encRight_cons 0 (bumpHead (bumpHead R)),
    ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 8

private theorem rule_B_add_three (L R : List ℕ) (a : ℕ) :
    (cfg_B ((a + 3) :: L) R) [target_tm]⊢⁺ (cfg_B (0 :: a :: L) (bumpHead R)) := by
  unfold cfg_B
  rw [encLeft_cons (a + 3) L, encLeft_cons 0 (a :: L), encLeft_cons a L, ← encRight_cons_one R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 5

-- Mode C Rules (7 Rules)

private theorem rule_C_nil (L : List ℕ) :
    (cfg_C L []) [target_tm]⊢⁺ (cfg_A (bumpHead L) []) := by
  unfold cfg_C cfg_A
  rw [encRight_nil]
  execute 1

private theorem rule_C_zero (L R : List ℕ) :
    (cfg_C L (0 :: R)) [target_tm]⊢⁺ (cfg_C (bumpHead (bumpHead L)) R) := by
  unfold cfg_C
  rw [encRight_cons 0 R, ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_C_one_nil (L : List ℕ) :
    (cfg_C L [1]) [target_tm]⊢⁺ (cfg_B (0 :: bumpHead (bumpHead L)) []) := by
  unfold cfg_C cfg_B
  rw [encLeft_cons 0 (bumpHead (bumpHead L)), ← encLeft_cons_one (bumpHead L),
    ← encLeft_cons_one L, encRight_cons 1 [], encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_C_one_cons (L R : List ℕ) (e : ℕ) :
    (cfg_C L (1 :: e :: R)) [target_tm]⊢⁺ (cfg_AR (bumpHead (bumpHead L)) (e :: R)) := by
  unfold cfg_C cfg_AR
  rw [← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L,
    encRight_cons 1 (e :: R), encRight_cons e R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 5

private theorem rule_C_two_nil (L : List ℕ) :
    (cfg_C L [2]) [target_tm]⊢⁺ (cfg_AR (bumpHead (bumpHead L)) []) := by
  unfold cfg_C cfg_AR
  rw [← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L, encRight_cons 2 [], encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

private theorem rule_C_two_cons (L R : List ℕ) (e : ℕ) :
    (cfg_C L (2 :: e :: R)) [target_tm]⊢⁺ (cfg_C (0 :: bumpHead (bumpHead L)) (e :: R)) := by
  unfold cfg_C
  rw [encLeft_cons 0 (bumpHead (bumpHead L)), ← encLeft_cons_one (bumpHead L),
    ← encLeft_cons_one L, encRight_cons 2 (e :: R), encRight_cons e R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 6

private theorem rule_C_add_three (L R : List ℕ) (d : ℕ) :
    (cfg_C L ((d + 3) :: R)) [target_tm]⊢⁺ (cfg_AR (bumpHead (bumpHead L)) (d :: R)) := by
  unfold cfg_C cfg_AR
  rw [← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L, encRight_cons (d + 3) R,
    encRight_cons d R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

-- Mode CR Rules (6 Rules)

private theorem rule_CR_nil (R : List ℕ) :
    (cfg_CR [] R) [target_tm]⊢⁺ (cfg_C [] (0 :: R)) := by
  unfold cfg_CR cfg_C
  rw [encLeft_nil, encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_CR_zero (L R : List ℕ) :
    (cfg_CR (0 :: L) R) [target_tm]⊢⁺ (cfg_CR L (0 :: R)) := by
  unfold cfg_CR
  rw [encLeft_cons 0 L, encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private def cfg_Halt_CR (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨0, default, [0, 0, 0] +> encRight1 (0 :: R)⟩⟩

private theorem rule_CR_one_nil (R : List ℕ) :
    ((cfg_CR [1] R) [target_tm]⊢⁺ (cfg_Halt_CR R)) ∧
    (step target_tm (cfg_Halt_CR R)).isNone := by
  refine ⟨?_, rfl⟩
  unfold cfg_CR cfg_Halt_CR
  rw [encLeft_cons 1 [], encLeft_nil, encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 5

private theorem rule_CR_one_cons (L R : List ℕ) (b : ℕ) :
    (cfg_CR (1 :: b :: L) R) [target_tm]⊢⁺ (cfg_B ((b + 2) :: L) (0 :: R)) := by
  unfold cfg_CR cfg_B
  rw [encLeft_cons 1 (b :: L), encLeft_cons (b + 2) L, encLeft_cons b L, encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 8

private theorem rule_CR_two (L R : List ℕ) :
    (cfg_CR (2 :: L) R) [target_tm]⊢⁺ (cfg_C L (0 :: 1 :: R)) := by
  unfold cfg_CR cfg_C
  rw [encLeft_cons 2 L, encRight_cons 0 (1 :: R), encRight_cons 1 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 9

private theorem rule_CR_add_three (L R : List ℕ) (a : ℕ) :
    (cfg_CR ((a + 3) :: L) R) [target_tm]⊢⁺ (cfg_B (0 :: a :: L) (0 :: R)) := by
  unfold cfg_CR cfg_B
  rw [encLeft_cons (a + 3) L, encLeft_cons 0 (a :: L), encLeft_cons a L, encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 6

-- ============================================================================
-- Section 6C: Blank-Tape Entry & Complete Stack Cryptid Closure
-- ============================================================================

private theorem init_to_cfg_B :
    (init ([] : List (Fin 2))) [target_tm]⊢⁺ (cfg_B [0] []) := by
  rw [init_nil]
  exact rule_A_nil []

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List ℕ),
      ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a) := by
  refine ⟨.B, [0, 2], [0], ?_, by decide, ⟨2, by decide, by decide⟩⟩
  exact init_to_cfg_B.trans
    ((rule_B_zero [] []).trans
      ((rule_CR_nil [0]).trans
        ((rule_C_zero [] [0]).trans
          ((rule_C_zero [1] []).trans
            ((rule_C_nil [3]).trans
              ((rule_A_nil [4]).trans (rule_B_add_three [] [] 2)))))))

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
  Or.inl ⟨.CR, .CR, 0, id, fun R => 0 :: R,
    fun _ => by simp,
    fun z L R => rule_CR_zero (z :: L) R⟩

/-- Multi-block `0`-chain contraction in `cfg_CR`:
 `cfg_CR (0^k ++ L) R ⊢* cfg_CR L (0^k ++ R)`. -/
private theorem rule_CR_zeros_all (L R : List ℕ) (k : ℕ) :
    (cfg_CR (List.replicate k 0 ++ L) R) [target_tm]⊢*
    (cfg_CR L (List.replicate k 0 ++ R)) := by
  induction k generalizing R with
  | zero =>
    simp only [List.replicate, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    have h1 := stepPlus_stepStar (rule_CR_zero (List.replicate k 0 ++ L) R)
    have h2 := ih (0 :: R)
    have h_rep : List.replicate k 0 ++ (0 :: R) = List.replicate (k + 1) 0 ++ R := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep] at h2
    exact stepStar_trans h1 h2

/-- Combined 0-chain sweep contraction in `cfg_CR`:
 `cfg_CR (0 :: (List.replicate k 0 ++ L)) R ⊢⁺ cfg_CR L (0 :: (List.replicate k 0 ++ R))`. -/
private theorem rule_CR_zeros_all_step (L R : List ℕ) (k : ℕ) :
    (cfg_CR (0 :: (List.replicate k 0 ++ L)) R) [target_tm]⊢⁺
    (cfg_CR L (0 :: (List.replicate k 0 ++ R))) := by
  have h_step : (cfg_CR (0 :: (List.replicate k 0 ++ L)) R) [target_tm]⊢⁺
      (cfg_CR (List.replicate k 0 ++ L) (0 :: R)) :=
    rule_CR_zero (List.replicate k 0 ++ L) R
  refine stepPlus_stepStar_stepPlus h_step ?_
  have h2 := rule_CR_zeros_all L (0 :: R) k
  have h_rep1 : List.replicate k 0 ++ (0 :: R) = List.replicate (k + 1) 0 ++ R := by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  have h_rep2 : List.replicate (k + 1) 0 ++ R = 0 :: (List.replicate k 0 ++ R) := by
    rw [List.replicate_succ, List.cons_append]
  rw [h_rep1, h_rep2] at h2
  exact h2

/-- Complete 2nd-order stack cryptid closure theorem (`stack_system_closed`). -/
private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | A =>
    cases R with
    | nil =>
      exact ⟨cfg_B (bumpHead L) [], rule_A_nil L, Or.inl ⟨.B, bumpHead L, [], rfl⟩⟩
    | cons d R' =>
      cases L with
      | nil =>
        exact ⟨cfg_AR [] (d :: R'), rule_A_nil_cons R' d, Or.inl ⟨.AR, [], d :: R', rfl⟩⟩
      | cons a L' =>
        rcases d with _ | _ | d'
        · cases R' with
          | nil =>
            exact
              ⟨cfg_B (0 :: (a + 1) :: L') [], rule_A_cons_zero_nil L' a, Or.inl
                ⟨.B, 0 :: (a + 1) :: L', [], rfl⟩⟩
          | cons e R'' =>
            exact
              ⟨cfg_AR ((a + 1) :: L') (e :: R''), rule_A_cons_zero_cons L' R'' a e, Or.inl
                ⟨.AR, (a + 1) :: L', e :: R'', rfl⟩⟩
        · cases R' with
          | nil =>
            exact
              ⟨cfg_AR ((a + 1) :: L') [], rule_A_cons_one_nil L' a, Or.inl
                ⟨.AR, (a + 1) :: L', [], rfl⟩⟩
          | cons e R'' =>
            exact
              ⟨cfg_C (0 :: (a + 1) :: L') (e :: R''), rule_A_cons_one_cons L' R'' a e, Or.inl
                ⟨.C, 0 :: (a + 1) :: L', e :: R'', rfl⟩⟩
        · exact
            ⟨cfg_AR ((a + 1) :: L') (d' :: R'), rule_A_cons_add_two L' R' a d', Or.inl
              ⟨.AR, (a + 1) :: L', d' :: R', rfl⟩⟩
  | AR =>
    rcases R with _ | ⟨_ | _ | d, R'⟩
    · exact ⟨cfg_C (0 :: L) [], rule_AR_nil L, Or.inl ⟨.C, 0 :: L, [], rfl⟩⟩
    · cases R' with
      | nil =>
        exact ⟨cfg_B (0 :: 0 :: L) [], rule_AR_zero_nil L, Or.inl ⟨.B, 0 :: 0 :: L, [], rfl⟩⟩
      | cons e R'' =>
        exact
          ⟨cfg_AR (0 :: L) (e :: R''), rule_AR_zero_cons L R'' e, Or.inl
            ⟨.AR, 0 :: L, e :: R'', rfl⟩⟩
    · cases R' with
      | nil =>
        exact ⟨cfg_AR (0 :: L) [], rule_AR_one_nil L, Or.inl ⟨.AR, 0 :: L, [], rfl⟩⟩
      | cons e R'' =>
        exact
          ⟨cfg_C (0 :: 0 :: L) (e :: R''), rule_AR_one_cons L R'' e, Or.inl
            ⟨.C, 0 :: 0 :: L, e :: R'', rfl⟩⟩
    · exact ⟨cfg_AR (0 :: L) (d :: R'), rule_AR_add_two L R' d, Or.inl ⟨.AR, 0 :: L, d :: R', rfl⟩⟩
  | B =>
    rcases L with _ | ⟨_ | _ | _ | a, L'⟩
    · exact ⟨cfg_C [] (bumpHead R), rule_B_nil R, Or.inl ⟨.C, [], bumpHead R, rfl⟩⟩
    · exact ⟨cfg_CR L' (bumpHead R), rule_B_zero L' R, Or.inl ⟨.CR, L', bumpHead R, rfl⟩⟩
    · cases L' with
      | nil =>
        obtain ⟨hstep, hnone⟩ := rule_B_one_nil R
        exact ⟨cfg_Halt_B R, hstep, Or.inr hnone⟩
      | cons b L'' =>
        exact
          ⟨cfg_B ((b + 2) :: L'') (bumpHead R), rule_B_one_cons L'' R b, Or.inl
            ⟨.B, (b + 2) :: L'', bumpHead R, rfl⟩⟩
    · exact
        ⟨cfg_C L' (0 :: bumpHead (bumpHead R)), rule_B_two L' R, Or.inl
          ⟨.C, L', 0 :: bumpHead (bumpHead R), rfl⟩⟩
    · exact
        ⟨cfg_B (0 :: a :: L') (bumpHead R), rule_B_add_three L' R a, Or.inl
          ⟨.B, 0 :: a :: L', bumpHead R, rfl⟩⟩
  | C =>
    rcases R with _ | ⟨_ | _ | _ | d, R'⟩
    · exact ⟨cfg_A (bumpHead L) [], rule_C_nil L, Or.inl ⟨.A, bumpHead L, [], rfl⟩⟩
    · exact
        ⟨cfg_C (bumpHead (bumpHead L)) R', rule_C_zero L R', Or.inl
          ⟨.C, bumpHead (bumpHead L), R', rfl⟩⟩
    · cases R' with
      | nil =>
        exact
          ⟨cfg_B (0 :: bumpHead (bumpHead L)) [], rule_C_one_nil L, Or.inl
            ⟨.B, 0 :: bumpHead (bumpHead L), [], rfl⟩⟩
      | cons e R'' =>
        exact
          ⟨cfg_AR (bumpHead (bumpHead L)) (e :: R''), rule_C_one_cons L R'' e, Or.inl
            ⟨.AR, bumpHead (bumpHead L), e :: R'', rfl⟩⟩
    · cases R' with
      | nil =>
        exact
          ⟨cfg_AR (bumpHead (bumpHead L)) [], rule_C_two_nil L, Or.inl
            ⟨.AR, bumpHead (bumpHead L), [], rfl⟩⟩
      | cons e R'' =>
        exact
          ⟨cfg_C (0 :: bumpHead (bumpHead L)) (e :: R''), rule_C_two_cons L R'' e, Or.inl
            ⟨.C, 0 :: bumpHead (bumpHead L), e :: R'', rfl⟩⟩
    · exact
        ⟨cfg_AR (bumpHead (bumpHead L)) (d :: R'), rule_C_add_three L R' d, Or.inl
          ⟨.AR, bumpHead (bumpHead L), d :: R', rfl⟩⟩
  | CR =>
    rcases L with _ | ⟨_ | _ | _ | a, L'⟩
    · exact ⟨cfg_C [] (0 :: R), rule_CR_nil R, Or.inl ⟨.C, [], 0 :: R, rfl⟩⟩
    · exact ⟨cfg_CR L' (0 :: R), rule_CR_zeros_all_step L' R 0, Or.inl ⟨.CR, L', 0 :: R, rfl⟩⟩
    · cases L' with
      | nil =>
        obtain ⟨hstep, hnone⟩ := rule_CR_one_nil R
        exact ⟨cfg_Halt_CR R, hstep, Or.inr hnone⟩
      | cons b L'' =>
        exact
          ⟨cfg_B ((b + 2) :: L'') (0 :: R), rule_CR_one_cons L'' R b, Or.inl
            ⟨.B, (b + 2) :: L'', 0 :: R, rfl⟩⟩
    · exact ⟨cfg_C L' (0 :: 1 :: R), rule_CR_two L' R, Or.inl ⟨.C, L', 0 :: 1 :: R, rfl⟩⟩
    · exact
        ⟨cfg_B (0 :: a :: L') (0 :: R), rule_CR_add_three L' R a, Or.inl
          ⟨.B, 0 :: a :: L', 0 :: R, rfl⟩⟩

-- ============================================================================
-- Section 7: Multi-Step Contractions & Top-Level Audit Theorems
-- ============================================================================

/-- Multi-step `AR` stride-2 peel contraction (`rule_AR_add_two` applied `k` times):
 `cfg_AR L ((2k + d) :: R) ⊢* cfg_AR (0^k ++ L) (d :: R)`. -/
private theorem rule_AR_add_two_all (L R : List ℕ) (d k : ℕ) :
    (cfg_AR L ((2 * k + d) :: R)) [target_tm]⊢*
    (cfg_AR (List.replicate k 0 ++ L) (d :: R)) := by
  induction k generalizing L with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, List.replicate, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_eq : 2 * (k + 1) + d = 2 * k + d + 2 := by omega
    rw [h_eq]
    refine stepStar_trans (stepPlus_stepStar (rule_AR_add_two L R (2 * k + d))) ?_
    refine stepStar_trans (ih (0 :: L)) ?_
    have h_rep : List.replicate k 0 ++ (0 :: L) = List.replicate (k + 1) 0 ++ L := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]

/-- Multi-block `0`-chain shift contraction in `cfg_AR` (`rule_AR_zero_cons` applied
 `k` times; the right stack must retain a digit `e` below the `0`-run):
 `cfg_AR L (0^k ++ e :: R) ⊢* cfg_AR (0^k ++ L) (e :: R)`. -/
private theorem rule_AR_zeros_all (L R : List ℕ) (e k : ℕ) :
    (cfg_AR L (List.replicate k 0 ++ e :: R)) [target_tm]⊢*
    (cfg_AR (List.replicate k 0 ++ L) (e :: R)) := by
  induction k generalizing L with
  | zero =>
    simp only [List.replicate, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    rcases k with _ | k
    · simp only [List.replicate, List.nil_append]
      exact stepPlus_stepStar (rule_AR_zero_cons L R e)
    · rw [List.replicate_succ, List.cons_append]
      refine stepStar_trans (stepPlus_stepStar (rule_AR_zero_cons L (List.replicate k 0 ++ e :: R)
        0)) ?_
      rw [← List.cons_append, ← List.replicate_succ]
      refine stepStar_trans (ih (0 :: L)) ?_
      have h_rep : List.replicate (k + 1) 0 ++ (0 :: L) = List.replicate (k + 1 + 1) 0 ++ L := by
        simp only [List.replicate_succ', List.append_assoc, List.cons_append, List.nil_append]
      rw [h_rep]
      exact ⟨0, rfl⟩

/-- Multi-block `0`-chain consumption in `cfg_C` (`rule_C_zero` applied `k` times,
 bumping the left head twice per block):
 `cfg_C L (0^k ++ R) ⊢* cfg_C ((bumpHead ∘ bumpHead)^[k] L) R`. -/
private theorem rule_C_zeros_all (L R : List ℕ) (k : ℕ) :
    (cfg_C L (List.replicate k 0 ++ R)) [target_tm]⊢*
    (cfg_C ((fun L => bumpHead (bumpHead L))^[k] L) R) := by
  induction k generalizing L with
  | zero =>
    simp only [List.replicate, List.nil_append, Function.iterate_zero, id_eq]
    exact ⟨0, rfl⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, Function.iterate_succ_apply]
    exact stepStar_trans (stepPlus_stepStar (rule_C_zero L (List.replicate k 0 ++ R)))
      (ih (bumpHead (bumpHead L)))

/-- Combined mod-3 peel step in `cfg_B`:
 `cfg_B ((a + 3) :: L) R ⊢⁺ cfg_CR (a :: L) (bumpHead (bumpHead R))`. -/
private theorem rule_B_add_three_step (L R : List ℕ) (a : ℕ) :
    (cfg_B ((a + 3) :: L) R) [target_tm]⊢⁺
    (cfg_CR (a :: L) (bumpHead (bumpHead R))) :=
  stepPlus_trans (rule_B_add_three L R a) (rule_B_zero (a :: L) (bumpHead R))

/-- Combined mod-3 peel step in `cfg_CR`:
 `cfg_CR ((a + 3) :: L) R ⊢⁺ cfg_CR (a :: L) (1 :: R)`. -/
private theorem rule_CR_add_three_step (L R : List ℕ) (a : ℕ) :
    (cfg_CR ((a + 3) :: L) R) [target_tm]⊢⁺
    (cfg_CR (a :: L) (1 :: R)) := by
  refine stepPlus_trans (rule_CR_add_three L R a) ?_
  have h := rule_B_zero (a :: L) (0 :: R)
  dsimp [bumpHead] at h
  exact h

/-- Structural non-empty stack invariant for this machine:
 `L ≠ []` in modes `A, AR, B`, and `R ≠ []` in mode `CR`. -/
private def ValidStack620 : StackMode → List ℕ → List ℕ → Prop
  | .A, L, _ => L ≠ []
  | .AR, L, _ => L ≠ []
  | .B, L, _ => L ≠ []
  | .C, _, _ => True
  | .CR, _, R => R ≠ []

private theorem validStack620_init : ValidStack620 .B [0] [] := by
  simp [ValidStack620]

private theorem bumpHead_ne_nil (L : List ℕ) : bumpHead L ≠ [] := by
  cases L <;> simp [bumpHead]

private theorem validStack620_A_nil (L : List ℕ) :
    ValidStack620 .B (bumpHead L) [] :=
  bumpHead_ne_nil L

private theorem validStack620_A_cons_zero_nil (L : List ℕ) (a : ℕ) :
    ValidStack620 .B (0 :: (a + 1) :: L) [] := by
  simp [ValidStack620]

private theorem validStack620_A_cons_zero_cons (L R : List ℕ) (a e : ℕ) :
    ValidStack620 .AR ((a + 1) :: L) (e :: R) := by
  simp [ValidStack620]

private theorem validStack620_A_cons_one_nil (L : List ℕ) (a : ℕ) :
    ValidStack620 .AR ((a + 1) :: L) [] := by
  simp [ValidStack620]

private theorem validStack620_A_cons_add_two (L R : List ℕ) (a d : ℕ) :
    ValidStack620 .AR ((a + 1) :: L) (d :: R) := by
  simp [ValidStack620]

private theorem validStack620_AR_zero_nil (L : List ℕ) :
    ValidStack620 .B (0 :: 0 :: L) [] := by
  simp [ValidStack620]

private theorem validStack620_AR_zero_cons (L R : List ℕ) (e : ℕ) :
    ValidStack620 .AR (0 :: L) (e :: R) := by
  simp [ValidStack620]

private theorem validStack620_AR_one_nil (L : List ℕ) :
    ValidStack620 .AR (0 :: L) [] := by
  simp [ValidStack620]

private theorem validStack620_AR_add_two (L R : List ℕ) (d : ℕ) :
    ValidStack620 .AR (0 :: L) (d :: R) := by
  simp [ValidStack620]

private theorem validStack620_B_zero (L R : List ℕ) :
    ValidStack620 .CR L (bumpHead R) :=
  bumpHead_ne_nil R

private theorem validStack620_B_one_cons (L R : List ℕ) (b : ℕ) :
    ValidStack620 .B ((b + 2) :: L) (bumpHead R) := by
  simp [ValidStack620]

private theorem validStack620_B_add_three (L R : List ℕ) (a : ℕ) :
    ValidStack620 .B (0 :: a :: L) (bumpHead R) := by
  simp [ValidStack620]

private theorem validStack620_C_nil (L : List ℕ) :
    ValidStack620 .A (bumpHead L) [] :=
  bumpHead_ne_nil L

private theorem validStack620_C_one_nil (L : List ℕ) :
    ValidStack620 .B (0 :: bumpHead (bumpHead L)) [] := by
  simp [ValidStack620]

private theorem validStack620_C_one_cons (L R : List ℕ) (e : ℕ) :
    ValidStack620 .AR (bumpHead (bumpHead L)) (e :: R) :=
  bumpHead_ne_nil (bumpHead L)

private theorem validStack620_C_two_nil (L : List ℕ) :
    ValidStack620 .AR (bumpHead (bumpHead L)) [] :=
  bumpHead_ne_nil (bumpHead L)

private theorem validStack620_C_add_three (L R : List ℕ) (d : ℕ) :
    ValidStack620 .AR (bumpHead (bumpHead L)) (d :: R) :=
  bumpHead_ne_nil (bumpHead L)

private theorem validStack620_CR_zero (L R : List ℕ) :
    ValidStack620 .CR L (0 :: R) := by
  simp [ValidStack620]

private theorem validStack620_CR_one_cons (L R : List ℕ) (b : ℕ) :
    ValidStack620 .B ((b + 2) :: L) (0 :: R) := by
  simp [ValidStack620]

private theorem validStack620_CR_add_three (L R : List ℕ) (a : ℕ) :
    ValidStack620 .B (0 :: a :: L) (0 :: R) := by
  simp [ValidStack620]

/-- Under `ValidStack620`, the empty-left-stack rules `rule_A_nil_cons` (`cfg_A [] (d :: R)`)
 and `rule_B_nil` (`cfg_B [] R`) are unconditionally dead. -/
private theorem validStack620_no_A_nil {L R : List ℕ} (h : ValidStack620 .A L R) : L ≠ [] := h
private theorem validStack620_no_B_nil {L R : List ℕ} (h : ValidStack620 .B L R) : L ≠ [] := h
private theorem validStack620_no_CR_empty_R {L R : List ℕ} (h : ValidStack620 .CR L R) : R ≠ [] := h

/-- `ValidStack620` is closed under all transitions of `target_tm`. -/
private theorem validStack620_step_closed (m : StackMode) (L R : List ℕ) (hv : ValidStack620 m L R)
  :
    ∃ cfg', ((evalStackCfg1 m L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ m' L' R', cfg' = evalStackCfg1 m' L' R' ∧ ValidStack620 m' L' R') ∨
       (step target_tm cfg').isNone) := by
  cases m with
  | A =>
    rcases R with _ | ⟨d, R'⟩
    · exact ⟨cfg_B (bumpHead L) [], rule_A_nil L,
        Or.inl ⟨.B, bumpHead L, [], rfl, bumpHead_ne_nil L⟩⟩
    · rcases L with _ | ⟨a, L'⟩
      · exact False.elim (hv rfl)
      · rcases d with _ | _ | d'
        · rcases R' with _ | ⟨e, R''⟩
          · exact ⟨cfg_B (0 :: (a + 1) :: L') [], rule_A_cons_zero_nil L' a,
              Or.inl ⟨.B, 0 :: (a + 1) :: L', [], rfl, List.cons_ne_nil _ _⟩⟩
          · exact ⟨cfg_AR ((a + 1) :: L') (e :: R''), rule_A_cons_zero_cons L' R'' a e,
              Or.inl ⟨.AR, (a + 1) :: L', e :: R'', rfl, List.cons_ne_nil _ _⟩⟩
        · rcases R' with _ | ⟨e, R''⟩
          · exact ⟨cfg_AR ((a + 1) :: L') [], rule_A_cons_one_nil L' a,
              Or.inl ⟨.AR, (a + 1) :: L', [], rfl, List.cons_ne_nil _ _⟩⟩
          · exact ⟨cfg_C (0 :: (a + 1) :: L') (e :: R''), rule_A_cons_one_cons L' R'' a e,
              Or.inl ⟨.C, 0 :: (a + 1) :: L', e :: R'', rfl, trivial⟩⟩
        · exact ⟨cfg_AR ((a + 1) :: L') (d' :: R'), rule_A_cons_add_two L' R' a d',
            Or.inl ⟨.AR, (a + 1) :: L', d' :: R', rfl, List.cons_ne_nil _ _⟩⟩
  | AR =>
    rcases R with _ | ⟨_ | _ | d, R'⟩
    · exact ⟨cfg_C (0 :: L) [], rule_AR_nil L,
        Or.inl ⟨.C, 0 :: L, [], rfl, trivial⟩⟩
    · rcases R' with _ | ⟨e, R''⟩
      · exact ⟨cfg_B (0 :: 0 :: L) [], rule_AR_zero_nil L,
          Or.inl ⟨.B, 0 :: 0 :: L, [], rfl, List.cons_ne_nil _ _⟩⟩
      · exact ⟨cfg_AR (0 :: L) (e :: R''), rule_AR_zero_cons L R'' e,
          Or.inl ⟨.AR, 0 :: L, e :: R'', rfl, List.cons_ne_nil _ _⟩⟩
    · rcases R' with _ | ⟨e, R''⟩
      · exact ⟨cfg_AR (0 :: L) [], rule_AR_one_nil L,
          Or.inl ⟨.AR, 0 :: L, [], rfl, List.cons_ne_nil _ _⟩⟩
      · exact ⟨cfg_C (0 :: 0 :: L) (e :: R''), rule_AR_one_cons L R'' e,
          Or.inl ⟨.C, 0 :: 0 :: L, e :: R'', rfl, trivial⟩⟩
    · exact ⟨cfg_AR (0 :: L) (d :: R'), rule_AR_add_two L R' d,
        Or.inl ⟨.AR, 0 :: L, d :: R', rfl, List.cons_ne_nil _ _⟩⟩
  | B =>
    rcases L with _ | ⟨_ | _ | _ | a, L'⟩
    · exact False.elim (hv rfl)
    · exact ⟨cfg_CR L' (bumpHead R), rule_B_zero L' R,
        Or.inl ⟨.CR, L', bumpHead R, rfl, bumpHead_ne_nil R⟩⟩
    · rcases L' with _ | ⟨b, L''⟩
      · obtain ⟨hstep, hnone⟩ := rule_B_one_nil R
        exact ⟨cfg_Halt_B R, hstep, Or.inr hnone⟩
      · exact ⟨cfg_B ((b + 2) :: L'') (bumpHead R), rule_B_one_cons L'' R b,
          Or.inl ⟨.B, (b + 2) :: L'', bumpHead R, rfl, List.cons_ne_nil _ _⟩⟩
    · exact ⟨cfg_C L' (0 :: bumpHead (bumpHead R)), rule_B_two L' R,
        Or.inl ⟨.C, L', 0 :: bumpHead (bumpHead R), rfl, trivial⟩⟩
    · exact ⟨cfg_B (0 :: a :: L') (bumpHead R), rule_B_add_three L' R a,
        Or.inl ⟨.B, 0 :: a :: L', bumpHead R, rfl, List.cons_ne_nil _ _⟩⟩
  | C =>
    rcases R with _ | ⟨_ | _ | _ | d, R'⟩
    · exact ⟨cfg_A (bumpHead L) [], rule_C_nil L,
        Or.inl ⟨.A, bumpHead L, [], rfl, bumpHead_ne_nil L⟩⟩
    · exact ⟨cfg_C (bumpHead (bumpHead L)) R', rule_C_zero L R',
        Or.inl ⟨.C, bumpHead (bumpHead L), R', rfl, trivial⟩⟩
    · rcases R' with _ | ⟨e, R''⟩
      · exact ⟨cfg_B (0 :: bumpHead (bumpHead L)) [], rule_C_one_nil L,
          Or.inl ⟨.B, 0 :: bumpHead (bumpHead L), [], rfl, List.cons_ne_nil _ _⟩⟩
      · exact ⟨cfg_AR (bumpHead (bumpHead L)) (e :: R''), rule_C_one_cons L R'' e,
          Or.inl ⟨.AR, bumpHead (bumpHead L), e :: R'', rfl, bumpHead_ne_nil _⟩⟩
    · rcases R' with _ | ⟨e, R''⟩
      · exact ⟨cfg_AR (bumpHead (bumpHead L)) [], rule_C_two_nil L,
          Or.inl ⟨.AR, bumpHead (bumpHead L), [], rfl, bumpHead_ne_nil _⟩⟩
      · exact ⟨cfg_C (0 :: bumpHead (bumpHead L)) (e :: R''), rule_C_two_cons L R'' e,
          Or.inl ⟨.C, 0 :: bumpHead (bumpHead L), e :: R'', rfl, trivial⟩⟩
    · exact ⟨cfg_AR (bumpHead (bumpHead L)) (d :: R'), rule_C_add_three L R' d,
        Or.inl ⟨.AR, bumpHead (bumpHead L), d :: R', rfl, bumpHead_ne_nil _⟩⟩
  | CR =>
    rcases L with _ | ⟨_ | _ | _ | a, L'⟩
    · exact ⟨cfg_C [] (0 :: R), rule_CR_nil R,
        Or.inl ⟨.C, [], 0 :: R, rfl, trivial⟩⟩
    · exact ⟨cfg_CR L' (0 :: R), rule_CR_zeros_all_step L' R 0,
        Or.inl ⟨.CR, L', 0 :: R, rfl, List.cons_ne_nil _ _⟩⟩
    · rcases L' with _ | ⟨b, L''⟩
      · obtain ⟨hstep, hnone⟩ := rule_CR_one_nil R
        exact ⟨cfg_Halt_CR R, hstep, Or.inr hnone⟩
      · exact ⟨cfg_B ((b + 2) :: L'') (0 :: R), rule_CR_one_cons L'' R b,
          Or.inl ⟨.B, (b + 2) :: L'', 0 :: R, rfl, List.cons_ne_nil _ _⟩⟩
    · exact ⟨cfg_C L' (0 :: 1 :: R), rule_CR_two L' R,
        Or.inl ⟨.C, L', 0 :: 1 :: R, rfl, trivial⟩⟩
    · exact ⟨cfg_B (0 :: a :: L') (0 :: R), rule_CR_add_three L' R a,
        Or.inl ⟨.B, 0 :: a :: L', 0 :: R, rfl, List.cons_ne_nil _ _⟩⟩

/-- Mode `A` is 100% halt-free on all `(L, R)`. -/
private theorem mode_A_nonhalting (L R : List ℕ) :
    ∃ m' L' R', (cfg_A L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R' := by
  rcases R with _ | ⟨d, R'⟩
  · exact ⟨.B, bumpHead L, [], rule_A_nil L⟩
  · rcases L with _ | ⟨a, L'⟩
    · exact ⟨.AR, [], d :: R', rule_A_nil_cons R' d⟩
    · rcases d with _ | _ | d'
      · rcases R' with _ | ⟨e, R''⟩
        · exact ⟨.B, 0 :: (a + 1) :: L', [], rule_A_cons_zero_nil L' a⟩
        · exact ⟨.AR, (a + 1) :: L', e :: R'', rule_A_cons_zero_cons L' R'' a e⟩
      · rcases R' with _ | ⟨e, R''⟩
        · exact ⟨.AR, (a + 1) :: L', [], rule_A_cons_one_nil L' a⟩
        · exact ⟨.C, 0 :: (a + 1) :: L', e :: R'', rule_A_cons_one_cons L' R'' a e⟩
      · exact ⟨.AR, (a + 1) :: L', d' :: R', rule_A_cons_add_two L' R' a d'⟩

/-- Mode `AR` is 100% halt-free on all `(L, R)`. -/
private theorem mode_AR_nonhalting (L R : List ℕ) :
    ∃ m' L' R', (cfg_AR L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R' := by
  rcases R with _ | ⟨_ | _ | d, R'⟩
  · exact ⟨.C, 0 :: L, [], rule_AR_nil L⟩
  · rcases R' with _ | ⟨e, R''⟩
    · exact ⟨.B, 0 :: 0 :: L, [], rule_AR_zero_nil L⟩
    · exact ⟨.AR, 0 :: L, e :: R'', rule_AR_zero_cons L R'' e⟩
  · rcases R' with _ | ⟨e, R''⟩
    · exact ⟨.AR, 0 :: L, [], rule_AR_one_nil L⟩
    · exact ⟨.C, 0 :: 0 :: L, e :: R'', rule_AR_one_cons L R'' e⟩
  · exact ⟨.AR, 0 :: L, d :: R', rule_AR_add_two L R' d⟩

/-- Mode `C` is 100% halt-free on all `(L, R)`. -/
private theorem mode_C_nonhalting (L R : List ℕ) :
    ∃ m' L' R', (cfg_C L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R' := by
  rcases R with _ | ⟨_ | _ | _ | d, R'⟩
  · exact ⟨.A, bumpHead L, [], rule_C_nil L⟩
  · exact ⟨.C, bumpHead (bumpHead L), R', rule_C_zero L R'⟩
  · rcases R' with _ | ⟨e, R''⟩
    · exact ⟨.B, 0 :: bumpHead (bumpHead L), [], rule_C_one_nil L⟩
    · exact ⟨.AR, bumpHead (bumpHead L), e :: R'', rule_C_one_cons L R'' e⟩
  · rcases R' with _ | ⟨e, R''⟩
    · exact ⟨.AR, bumpHead (bumpHead L), [], rule_C_two_nil L⟩
    · exact ⟨.C, 0 :: bumpHead (bumpHead L), e :: R'', rule_C_two_cons L R'' e⟩
  · exact ⟨.AR, bumpHead (bumpHead L), d :: R', rule_C_add_three L R' d⟩

/-- Mode `B` is halt-free whenever `L ≠ [1]`. -/
private theorem mode_B_safe_nonhalting (L R : List ℕ) (hsafe : L ≠ [1]) :
    ∃ m' L' R', (cfg_B L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R' := by
  rcases L with _ | ⟨_ | _ | _ | a, L'⟩
  · exact ⟨.C, [], bumpHead R, rule_B_nil R⟩
  · exact ⟨.CR, L', bumpHead R, rule_B_zero L' R⟩
  · rcases L' with _ | ⟨b, L''⟩
    · exact False.elim (hsafe rfl)
    · exact ⟨.B, (b + 2) :: L'', bumpHead R, rule_B_one_cons L'' R b⟩
  · exact ⟨.C, L', 0 :: bumpHead (bumpHead R), rule_B_two L' R⟩
  · exact ⟨.B, 0 :: a :: L', bumpHead R, rule_B_add_three L' R a⟩

/-- Mode `CR` is halt-free whenever `L ≠ [1]`. -/
private theorem mode_CR_safe_nonhalting (L R : List ℕ) (hsafe : L ≠ [1]) :
    ∃ m' L' R', (cfg_CR L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R' := by
  rcases L with _ | ⟨_ | _ | _ | a, L'⟩
  · exact ⟨.C, [], 0 :: R, rule_CR_nil R⟩
  · exact ⟨.CR, L', 0 :: R, rule_CR_zeros_all_step L' R 0⟩
  · rcases L' with _ | ⟨b, L''⟩
    · exact False.elim (hsafe rfl)
    · exact ⟨.B, (b + 2) :: L'', 0 :: R, rule_CR_one_cons L'' R b⟩
  · exact ⟨.C, L', 0 :: 1 :: R, rule_CR_two L' R⟩
  · exact ⟨.B, 0 :: a :: L', 0 :: R, rule_CR_add_three L' R a⟩

/-- Explicit 2-step preimage halting from Mode `B` on `L = [0, 1]`:
 `cfg_B [0, 1] R` steps to `cfg_CR [1] (bumpHead R)` and halts. -/
private theorem preimage_B_zero_one_nil_halts (R : List ℕ) :
    ∃ cfg', ((cfg_B [0, 1] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  obtain ⟨hstep, hnone⟩ := rule_CR_one_nil (bumpHead R)
  exact ⟨cfg_Halt_CR (bumpHead R), stepPlus_trans (rule_B_zero [1] R) hstep, hnone⟩

/-- Explicit 3-step preimage halting from Mode `B` on `L = [4]`:
 `cfg_B [4] R` steps via `rule_B_add_three_step` to `cfg_CR [1] (bumpHead (bumpHead R))` and
    halts. -/
private theorem preimage_B_four_nil_halts (R : List ℕ) :
    ∃ cfg', ((cfg_B [4] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  obtain ⟨hstep, hnone⟩ := rule_CR_one_nil (bumpHead (bumpHead R))
  exact ⟨cfg_Halt_CR (bumpHead (bumpHead R)),
    stepPlus_trans (rule_B_add_three_step [] R 1) hstep, hnone⟩

/-- Explicit 2-step preimage halting from Mode `CR` on `L = [0, 1]`:
 `cfg_CR [0, 1] R` steps to `cfg_CR [1] (0 :: R)` and halts. -/
private theorem preimage_CR_zero_one_nil_halts (R : List ℕ) :
    ∃ cfg', ((cfg_CR [0, 1] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  obtain ⟨hstep, hnone⟩ := rule_CR_one_nil (0 :: R)
  exact ⟨cfg_Halt_CR (0 :: R), stepPlus_trans (rule_CR_zeros_all_step [1] R 0) hstep, hnone⟩

/-- Explicit 3-step preimage halting from Mode `CR` on `L = [4]`:
 `cfg_CR [4] R` steps via `rule_CR_add_three_step` to `cfg_CR [1] (1 :: R)` and halts. -/
private theorem preimage_CR_four_nil_halts (R : List ℕ) :
    ∃ cfg', ((cfg_CR [4] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  obtain ⟨hstep, hnone⟩ := rule_CR_one_nil (1 :: R)
  exact ⟨cfg_Halt_CR (1 :: R),
    stepPlus_trans (rule_CR_add_three_step [] R 1) hstep, hnone⟩

/-- Constructive counterexample showing that `ValidStack620` alone does not prevent halting in `B`:
 `evalStackCfg1 .B [1] []` satisfies `ValidStack620 .B [1] []` and halts. -/
private theorem counterexample_validStack620_B_one_nil_halts :
    ValidStack620 .B [1] [] ∧
    ∃ cfg', ((evalStackCfg1 .B [1] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨List.cons_ne_nil _ _, cfg_Halt_B [], ?_⟩
  exact rule_B_one_nil []

/-- Constructive counterexample showing that `ValidStack620` alone does not prevent halting in `CR`:
 `evalStackCfg1 .CR [1] [0]` satisfies `ValidStack620 .CR [1] [0]` and halts. -/
private theorem counterexample_validStack620_CR_one_nil_halts :
    ValidStack620 .CR [1] [0] ∧
    ∃ cfg', ((evalStackCfg1 .CR [1] [0]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨List.cons_ne_nil _ _, cfg_Halt_CR [0], ?_⟩
  exact rule_CR_one_nil [0]

private theorem audit_encLeft_head (a : ℕ) (L : List ℕ) : (encLeft1 (a :: L)).head = 1 := by
  rw [encLeft_cons]; simp [list_pow_succ]
private theorem audit_encRight_head (d : ℕ) (R : List ℕ) : (encRight1 (d :: R)).head = 1 := by
  rw [encRight_cons]; simp [list_pow_succ]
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
  · intro a L; simp
  · intro d R; simp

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
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨_ | d, _ | ⟨e, R'⟩⟩
  · have h1 := congrArg ListBlank.head h
    simp at h1
  · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
    simp [encRight1, list_pow_succ] at h1
  · have h1 := congrArg (fun s => s.tail.tail.head) h
    simp [encRight1, list_pow_succ] at h1
  · have h_split : d + 1 + 1 = 2 + d := by omega
    have h1 := congrArg (fun s => s.tail.head) h
    rw [encRight_cons (d + 1), h_split, list_pow_add, listblank_append_right_assoc] at h1
    simp [list_pow_succ] at h1
  · have h_split : d + 1 + 1 = 2 + d := by omega
    have h1 := congrArg (fun s => s.tail.head) h
    rw [encRight_cons (d + 1), h_split, list_pow_add, listblank_append_right_assoc] at h1
    simp [list_pow_succ] at h1

private theorem audit_modes_finite :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.A, .AR, .B, .C, .CR], by decide, ?_⟩
  intro m; cases m <;> simp

private theorem audit_modes_valid : IsValidStackModes encLeft1 encRight1 evalStackCfg1 := by
  intro m; cases m with
  | A => exact ⟨A, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | AR => exact ⟨A, .id [1, 0], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | B => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | C => exact ⟨C, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | CR => exact ⟨C, .id [1, 0], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

-- =
-- Pair-Stack (`List (ℕ × ℕ)`) Lift of 1-Digit Stack System (`maxSep = 1`)
-- ============================================================================

private def encLeft (L : List (ℕ × ℕ)) : ListBlank (Fin 2) := encLeft1 (L.map Prod.fst)
private def encRight (R : List (ℕ × ℕ)) : ListBlank (Fin 2) := encRight1 (R.map Prod.fst)

private def evalStackCfg (m : StackMode) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  evalStackCfg1 m (L.map Prod.fst) (R.map Prod.fst)

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================

-- ============================================================================
-- Section 8: Anti-Cheat & Non-Vacuity Witnesses
-- ============================================================================

private theorem audit_stack_nonempty : ∃ cfg, IsInStackSystem1 cfg :=
  ⟨cfg_B [0] [], .B, [0], [], rfl⟩

private theorem audit_init_neq_cfg0 : (init ([] : List (Fin 2))) ≠ cfg_B [0] [] := by
  intro h
  have hq : (init ([] : List (Fin 2))).q = (cfg_B [0] []).q :=
    congrArg Cfg.q h
  revert hq; decide

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  Stack.HasStackReduction.of_oneDigit target_tm StackMode encLeft1 encRight1 evalStackCfg1
    IsInStackSystem1 ⟨
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_finite, audit_modes_valid,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_HHH1RC
