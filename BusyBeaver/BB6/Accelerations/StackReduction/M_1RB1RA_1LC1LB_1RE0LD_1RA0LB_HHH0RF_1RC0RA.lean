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
# Busy Beaver Holdout `1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA`.

In the **Halving Tower (2-Adic Stack)** family, the machine enters a compact 2-mode (`BR`, `C`)
asymmetric `(1, 2)`-separator digit-stack system (`0`-separators on the left, `00`-separators on
the right) in 4 raw steps.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_1LC1LB_1RE0LD_1RA0LB_HHH0RF_1RC0RA

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 0 => none
  | 4, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 0, Stmt.write 0 Dir.right)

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
-- Section 6: 2nd-Order Digit-Stack Encodings & Inner Walk Lemmas
-- ============================================================================

/-- Left digit stack (inside-out order: head `a` is closest to the TM head).
 Each digit `a : ℕ` encodes a separator `0` followed by `1^{a+1}`. -/
private def encLeft1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: L => ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))

/-- Right digit stack (inside-out order: head `d` is closest to the TM head).
 Each digit `d : ℕ` encodes `1^{d+1}` followed by a `00` separator. -/
private def encRight1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | d :: R => (([1] : List (Fin 2)) ^ (d + 1)) +> (((encRight1 R).cons 0).cons 0)

@[simp] private theorem encLeft_nil : encLeft1 [] = default := rfl
@[simp] private theorem encLeft_cons (a : ℕ) (L : List ℕ) :
    encLeft1 (a :: L) = ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight1 [] = default := rfl
@[simp] private theorem encRight_cons (d : ℕ) (R : List ℕ) :
    encRight1 (d :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> (((encRight1 R).cons 0).cons 0) := rfl

/-- Increment the head digit of a stack (or push `0` if empty), corresponding to `.cons 1`. -/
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

/-- Head digit of a right stack under `.tail` (`0` if empty, `d` if `d :: _`), so `(1 : Fin 2) >>
  (encRight1 R).tail = encRight1 (tailWeight R :: R.tail)`. -/
private def tailWeight : List ℕ → ℕ
  | [] => 0
  | d :: _ => d

@[simp] private theorem encRight_tail_cons_one (R : List ℕ) :
    (1 : Fin 2) >> (encRight1 R).tail = encRight1 (tailWeight R :: R.tail) := by
  cases R with
  | nil => simp [tailWeight, encRight1]
  | cons d R' => dsimp [tailWeight, List.tail]; simp

private theorem encRight_tail_decomp (R : List ℕ) :
    (encRight1 R).tail = (([1] : List (Fin 2)) ^ (tailWeight R)) +>
      (((encRight1 R.tail).cons 0).cons 0) := by
  cases R with
  | nil => simp [tailWeight, encRight1]
  | cons d R' => rw [encRight_cons, Nat.add_comm d 1]; simp [tailWeight]

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil, encLeft_cons_one, encRight_cons_one,
    encRight_tail_cons_one, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, multiStep_zero]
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

/-- Right-shifted state-`B` separator configuration: state `B` scanning the `0` separator between
  `L` and `(encRight1 R).tail`. -/
private def cfg_BR (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft1 L, (encRight1 R).tail⟩⟩

/-- State `C` separator configuration: state `C` scanning the `0` separator between `L` and `R`. -/
private def cfg_C (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft1 L, encRight1 R⟩⟩

/-- Complete 2nd-order stack configuration space `(mode, L, R)`. -/
private inductive StackMode
  | BR
  | C

private def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .BR, L, R => cfg_BR L R
  | .C, L, R => cfg_C L R

private def IsInStackSystem1 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R





/-- State `A` walks right across `1^k` (`A, 1 -> 1RA`). -/
private theorem a_walk_right (k : ℕ) (l r : ListBlank (Fin 2)) :
    (l {{A}}> ((([1] : List (Fin 2)) ^ k) +> r)) [target_tm]⊢*
    ((l <+ (([1] : List (Fin 2)) ^ k)) {{A}}> r) := by
  induction k generalizing l r with
  | zero =>
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : k + 1 = 1 + k := by omega
    rw [h_split, list_pow_add, listblank_append_right_assoc]
    have h1 : (l {{A}}> (([1] : List (Fin 2)) ^ 1 +> (([1] : List (Fin 2)) ^ k +> r)))
        [target_tm]⊢⁺
        ((l <+ (([1] : List (Fin 2)) ^ 1)) {{A}}> (([1] : List (Fin 2)) ^ k +> r)) := by
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
        listblank_append_nil, List.append]
      execute 1
    refine stepStar_trans (stepPlus_stepStar h1) ?_
    refine stepStar_trans (ih (l <+ (([1] : List (Fin 2)) ^ 1)) r) ?_
    rw [← listblank_append_right_assoc, list_pow_add_comm]

/-- State `B` walks left across `1^k` (`B, 1 -> 1LB`). -/
private theorem b_walk_left (k : ℕ) (l r : ListBlank (Fin 2)) :
    ((l <+ (([1] : List (Fin 2)) ^ k)) <{{B}} r) [target_tm]⊢*
    (l <{{B}} ((([1] : List (Fin 2)) ^ k) +> r)) := by
  induction k generalizing l r with
  | zero =>
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : k + 1 = 1 + k := by omega
    rw [h_split, list_pow_add, listblank_append_right_assoc]
    have h1 : (((l <+ (([1] : List (Fin 2)) ^ k)) <+ (([1] : List (Fin 2)) ^ 1)) <{{B}} r)
        [target_tm]⊢⁺
        ((l <+ (([1] : List (Fin 2)) ^ k)) <{{B}} (([1] : List (Fin 2)) ^ 1 +> r)) := by
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
        listblank_append_nil, List.append]
      execute 1
    refine stepStar_trans (stepPlus_stepStar h1) ?_
    refine stepStar_trans (ih l (([1] : List (Fin 2)) ^ 1 +> r)) ?_
    rw [← listblank_append_right_assoc, list_pow_add_comm]

-- ============================================================================
-- Section 6B: Complete Local Separator Rules (9 Rules across 2 Modes)
-- ============================================================================

-- 1. Mode BR rules (4 Rules)

/-- From `cfg_BR [] R`, the TM enters `cfg_C [] (tailWeight R :: R.tail)` in 1 step. -/
private theorem rule_BR_nil (R : List ℕ) :
    (cfg_BR [] R) [target_tm]⊢⁺ (cfg_C [] (tailWeight R :: R.tail)) := by
  unfold cfg_BR cfg_C
  rw [encLeft_nil]
  execute 1

/-- From `cfg_BR [0] R`, the TM bounces off the left blank and enters `cfg_BR [] ((tailWeight R +
  3) :: R.tail)` in 7 steps. -/
private theorem rule_BR_zero_nil (R : List ℕ) :
    (cfg_BR [0] R) [target_tm]⊢⁺ (cfg_BR [] ((tailWeight R + 3) :: R.tail)) := by
  unfold cfg_BR
  have h_pre : (⟨some B, ⟨0, encLeft1 [0], (encRight1 R).tail⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      (⟨some C, ⟨1, default, encRight1 (tailWeight R :: R.tail)⟩⟩ : Cfg (Fin 2) (Fin 6)) := by
    rw [encLeft_cons 0 [], encLeft_nil]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 1
  refine stepPlus_trans h_pre ?_
  rw [encLeft_nil, encRight_cons (tailWeight R) R.tail, encRight_cons (tailWeight R + 3) R.tail]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 6

/-- From `cfg_BR (0 :: b :: L) R`, the TM merges `0` and `b` onto `R` and walks left in state `B`,
 entering `cfg_BR L ((b + tailWeight R + 4) :: R.tail)` in `b + 8` steps. -/
private theorem rule_BR_zero_cons (b : ℕ) (L R : List ℕ) :
    (cfg_BR (0 :: b :: L) R) [target_tm]⊢⁺ (cfg_BR L ((b + tailWeight R + 4) :: R.tail)) := by
  unfold cfg_BR
  have h_pre : (⟨some B, ⟨0, encLeft1 (0 :: b :: L), (encRight1 R).tail⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      (((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (b + 1))) <+
        (([1] : List (Fin 2)) ^ 2)) <{{B}} encRight1 (tailWeight R :: R.tail)) := by
    rw [encLeft_cons 0 (b :: L), encLeft_cons b L, encRight_cons (tailWeight R) R.tail]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 5
  refine stepPlus_stepStar_stepPlus h_pre ?_
  rw [listblank_append_pow_add]
  refine stepStar_trans (b_walk_left (b + 1 + 2) ((encLeft1 L).cons 0) (encRight1 (tailWeight R ::
    R.tail))) ?_
  rw [encRight_cons (tailWeight R) R.tail, listblank_right_pow_add]
  have h_add : (b + 1 + 2) + (tailWeight R + 1) = b + tailWeight R + 4 := by omega
  rw [h_add]
  have h_eq : (encRight1 ((b + tailWeight R + 4) :: R.tail)).tail =
      (([1] : List (Fin 2)) ^ (b + tailWeight R + 4)) +> (((encRight1 R.tail).cons 0).cons 0) :=
    encRight_tail_decomp ((b + tailWeight R + 4) :: R.tail)
  rw [← h_eq]
  finish

/-- From `cfg_BR ((a + 1) :: L) R`, the TM decrements `a + 1` to `a`, pushes `a` onto `R` with a
  `00` separator,
 and walks left in state `B` into `cfg_BR L (a :: tailWeight R :: R.tail)` in `a + 3` steps. -/
private theorem rule_BR_succ (a : ℕ) (L R : List ℕ) :
    (cfg_BR ((a + 1) :: L) R) [target_tm]⊢⁺ (cfg_BR L (a :: tailWeight R :: R.tail)) := by
  unfold cfg_BR
  have h_pre : (⟨some B, ⟨0, encLeft1 ((a + 1) :: L), (encRight1 R).tail⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((((encLeft1 L).cons 0) <+
        (([1] : List (Fin 2)) ^ a)) <{{B}} (((encRight1 (tailWeight R :: R.tail)).cons 0).cons 0))
          := by
    rw [encLeft_cons (a + 1) L]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 3
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (b_walk_left a ((encLeft1 L).cons 0) (((encRight1 (tailWeight R ::
    R.tail)).cons 0).cons 0)) ?_
  rw [encRight_tail_decomp (a :: tailWeight R :: R.tail)]
  dsimp [tailWeight, List.tail]
  finish

-- 2. Mode C rules (5 Rules)

/-- Halting configuration reached when `cfg_C L []` steps right onto blank `0` in 1 step. -/
private def cfg_Halt_C_nil (L : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, encLeft1 (bumpHead L), default⟩⟩

/-- From `cfg_C L []`, the TM halts in 1 step at state `E` on `0`. -/
private theorem rule_C_nil (L : List ℕ) :
    ((cfg_C L []) [target_tm]⊢⁺ (cfg_Halt_C_nil L)) ∧
    (step target_tm (cfg_Halt_C_nil L)).isNone := by
  refine ⟨?_, rfl⟩
  unfold cfg_C cfg_Halt_C_nil
  rw [encRight_nil]
  execute 1

/-- From `cfg_C L (0 :: R)`, the TM increments the head of `L`, shifts `0` onto `L`, and enters
  `cfg_C (0 :: bumpHead L) R` in 3 steps. -/
private theorem rule_C_zero (L R : List ℕ) :
    (cfg_C L (0 :: R)) [target_tm]⊢⁺ (cfg_C (0 :: bumpHead L) R) := by
  unfold cfg_C
  rw [encRight_cons 0 R, encLeft_cons 0 (bumpHead L)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

/-- From `cfg_C L [1]`, the TM increments the head of `L` and enters `cfg_BR (bumpHead L) [3]` in
  11 steps. -/
private theorem rule_C_one_nil (L : List ℕ) :
    (cfg_C L [1]) [target_tm]⊢⁺ (cfg_BR (bumpHead L) [3]) := by
  unfold cfg_C cfg_BR
  rw [encRight_cons 1 [], encRight_nil, encRight_cons 3 []]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 11

/-- From `cfg_C L (1 :: e :: R)`, the TM increments the head of `L` and merges `1` into `e`,
 entering `cfg_BR (bumpHead L) ((e + 4) :: R)` in 11 steps. -/
private theorem rule_C_one_cons (L R : List ℕ) (e : ℕ) :
    (cfg_C L (1 :: e :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead L) ((e + 4) :: R)) := by
  unfold cfg_C cfg_BR
  rw [encRight_cons 1 (e :: R), encRight_cons e R, encRight_cons (e + 4) R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 11

/-- From `cfg_C L ((d + 2) :: R)`, the TM increments the head of `L`, decrements `d + 2` by 2,
 and increments the head of `R`,
   entering `cfg_C (bumpHead L) (d :: bumpHead R)` in `2 * d + 9` steps. -/
private theorem rule_C_ge2 (L R : List ℕ) (d : ℕ) :
    (cfg_C L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_C (bumpHead L) (d :: bumpHead R)) := by
  unfold cfg_C
  have h_pre : (⟨some C, ⟨0, encLeft1 L, encRight1 ((d + 2) :: R)⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((((encLeft1 (bumpHead L)).cons 0).cons 0) {{A}}> ((([1] : List (Fin 2)) ^ (d + 1)) +>
        (((encRight1 R).cons 0).cons 0))) := by
    rw [encRight_cons (d + 2) R]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 3
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (a_walk_right (d + 1) (((encLeft1 (bumpHead L)).cons 0).cons 0)
    (((encRight1 R).cons 0).cons 0)) ?_
  have h_mid : (((((encLeft1 (bumpHead L)).cons 0).cons 0) <+
    (([1] : List (Fin 2)) ^ (d + 1))) {{A}}> (((encRight1 R).cons 0).cons 0))
      [target_tm]⊢⁺
      (((((encLeft1 (bumpHead L)).cons 0).cons 0) <+
        (([1] : List (Fin 2)) ^ d)) <{{B}} (((encRight1 (bumpHead R)).cons 0).cons 0)) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 4
  refine stepStar_trans (stepPlus_stepStar h_mid) ?_
  refine stepStar_trans (b_walk_left d (((encLeft1 (bumpHead L)).cons 0).cons 0) (((encRight1
    (bumpHead R)).cons 0).cons 0)) ?_
  have h_post : ((((encLeft1 (bumpHead L)).cons 0).cons 0) <{{B}} ((([1] : List (Fin 2)) ^ d) +>
    (((encRight1 (bumpHead R)).cons 0).cons 0)))
      [target_tm]⊢⁺
      (⟨some C,
        ⟨0, encLeft1 (bumpHead L), encRight1 (d :: bumpHead R)⟩⟩ : Cfg (Fin 2) (Fin 6)) := by
    rw [encRight_cons d (bumpHead R)]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 1
  exact stepPlus_stepStar h_post

-- ============================================================================
-- Section 6C: Initial Reachability & 2nd-Order Stack Cryptid Closure
-- ============================================================================

private theorem init_to_cfg_C :
    (init []) [target_tm]⊢⁺ (cfg_C [] [3]) := by
  unfold cfg_C
  rw [init_nil, encLeft_nil, encRight_cons, encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 9

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List ℕ),
      ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a) := by
  refine ⟨.C, [0, 0], [4], ?_, by decide, ⟨4, by decide, by decide⟩⟩
  exact init_to_cfg_C.trans
    ((rule_C_ge2 [] [] 1).trans
      ((rule_C_one_cons [0] [] 0).trans
        ((rule_BR_succ 0 [] [4]).trans
          ((rule_BR_nil [0, 4]).trans (rule_C_zero [] [4])))))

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
  Or.inr ⟨.C, .C, 0, id, fun L => 0 :: bumpHead L,
    fun s => by cases s <;> simp [bumpHead],
    fun z L R => rule_C_zero L (z :: R)⟩

private theorem bumpHead_eq_cons (S : List ℕ) : bumpHead S = tailWeight (bumpHead S) :: S.tail := by
  cases S <;> rfl

/-- Inductive peel contraction in `cfg_C`: `k` iterations of `rule_C_ge2` peel `2 * k` from the top
  block of `R`,
 adding `k` to the top block of `L` and `k` to the second block of `R`. -/
private theorem rule_C_peel_all (L R : List ℕ) (a d e k : ℕ) :
    (cfg_C (a :: L) ((d + 2 * k) :: e :: R)) [target_tm]⊢*
    (cfg_C ((a + k) :: L) (d :: (e + k) :: R)) := by
  induction k generalizing a d e with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : d + 2 * (k + 1) = (d + 2 * k) + 2 := by omega
    rw [h_split]
    refine stepStar_trans (stepPlus_stepStar (rule_C_ge2 (a :: L) (e :: R) (d + 2 * k))) ?_
    dsimp [bumpHead]
    refine stepStar_trans (ih (a + 1) d (e + 1)) ?_
    have ha : a + 1 + k = a + (k + 1) := by omega
    have he : e + 1 + k = e + (k + 1) := by omega
    rw [ha, he]

/-- Complete 2nd-order stack cryptid closure theorem (`stack_system_closed`). -/
private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | BR =>
    cases L with
    | nil =>
      exact ⟨cfg_C [] (tailWeight R :: R.tail), rule_BR_nil R,
        Or.inl ⟨.C, [], tailWeight R :: R.tail, rfl⟩⟩
    | cons a L' =>
      cases a with
      | zero =>
        cases L' with
        | nil =>
          exact ⟨cfg_BR [] ((tailWeight R + 3) :: R.tail), rule_BR_zero_nil R,
            Or.inl ⟨.BR, [], (tailWeight R + 3) :: R.tail, rfl⟩⟩
        | cons b L'' =>
          exact ⟨cfg_BR L'' ((b + tailWeight R + 4) :: R.tail), rule_BR_zero_cons b L'' R,
            Or.inl ⟨.BR, L'', (b + tailWeight R + 4) :: R.tail, rfl⟩⟩
      | succ a' =>
        exact ⟨cfg_BR L' (a' :: tailWeight R :: R.tail), rule_BR_succ a' L' R,
          Or.inl ⟨.BR, L', a' :: tailWeight R :: R.tail, rfl⟩⟩
  | C =>
    cases R with
    | nil =>
      obtain ⟨hstep, hnone⟩ := rule_C_nil L
      exact ⟨cfg_Halt_C_nil L, hstep, Or.inr hnone⟩
    | cons d R' =>
      rcases d with _ | _ | d
      · -- d = 0
        exact ⟨cfg_C (0 :: bumpHead L) R', rule_C_zero L R',
          Or.inl ⟨.C, 0 :: bumpHead L, R', rfl⟩⟩
      · -- d = 1
        cases R' with
        | nil =>
          exact ⟨cfg_BR (bumpHead L) [3], rule_C_one_nil L,
            Or.inl ⟨.BR, bumpHead L, [3], rfl⟩⟩
        | cons e R'' =>
          exact ⟨cfg_BR (bumpHead L) ((e + 4) :: R''), rule_C_one_cons L R'' e,
            Or.inl ⟨.BR, bumpHead L, (e + 4) :: R'', rfl⟩⟩
      · -- d + 2
        have h_div : d = (d % 2) + 2 * (d / 2) := (Nat.mod_add_div d 2).symm
        rw [h_div]
        have h1 := rule_C_ge2 L R' ((d % 2) + 2 * (d / 2))
        rw [bumpHead_eq_cons L, bumpHead_eq_cons R'] at h1
        have h2 :=
          rule_C_peel_all L.tail R'.tail (tailWeight (bumpHead L)) (d % 2) (tailWeight (bumpHead
            R')) (d / 2)
        exact
          ⟨cfg_C ((tailWeight (bumpHead L) + d / 2) :: L.tail) ((d % 2) :: (tailWeight (bumpHead
            R') + d / 2) :: R'.tail),
          stepPlus_stepStar_stepPlus h1 h2,
          Or.inl
            ⟨.C, (tailWeight (bumpHead L) + d / 2) :: L.tail,
              (d % 2) :: (tailWeight (bumpHead R') + d / 2) :: R'.tail, rfl⟩⟩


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
    ⟨1, 1, 1, 1, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro a L; simp
  · intro d R; simp

/-- Top-level 2nd-Order Stack Cryptid Closure Theorem for this machine. -/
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

private theorem audit_modes_finite :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.BR, .C], by decide, ?_⟩
  intro m; cases m <;> simp

private theorem audit_modes_valid : IsValidStackModes encLeft1 encRight1 evalStackCfg1 := by
  intro m; cases m with
  | BR => exact ⟨B, .id [], .tail [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | C  => exact ⟨C, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩


-- ============================================================================
-- Section 8: Anti-Cheat & Non-Vacuity Witnesses
-- ============================================================================

private theorem audit_stack_nonempty : ∃ cfg, IsInStackSystem1 cfg :=
  ⟨cfg_C [] [3], .C, [], [3], rfl⟩

private theorem audit_init_neq_cfg0 : (init ([] : List (Fin 2))) ≠ cfg_C [] [3] := by
  intro h
  have hq : (init ([] : List (Fin 2))).q = (cfg_C [] [3]).q := congrArg Cfg.q h
  revert hq; decide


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
    audit_block_encoding, audit_modes_finite, audit_modes_valid,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB1RA_1LC1LB_1RE0LD_1RA0LB_HHH0RF_1RC0RA
