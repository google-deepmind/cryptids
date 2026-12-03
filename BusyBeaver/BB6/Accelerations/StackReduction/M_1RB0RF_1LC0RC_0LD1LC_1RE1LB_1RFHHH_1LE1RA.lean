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
# Busy Beaver Holdout `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA`.

In the **Quadratic / Exponential Stack-Ladder** family, the machine reduces to a 4-mode (`A`, `B`,
`C`, `E`) single-zero-separated `1`-run digit-stack system (`encLeft1`, `encRight1`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RFHHH_1LE1RA

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => none
  | 5, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 0, Stmt.write 1 Dir.right)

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

/-- Left digit stack (inside-out order: head `a` is closest to the TM head).
 Each digit `a : ℕ` encodes a separator `0` followed by `1^{a+1}`. -/
private def encLeft1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: L => ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))

/-- Right digit stack (inside-out order: head `d` is closest to the TM head).
 Each digit `d : ℕ` encodes `1^{d+1}` followed by a `0` separator. -/
private def encRight1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | d :: R => (([1] : List (Fin 2)) ^ (d + 1)) +> ((encRight1 R).cons 0)

@[simp] private theorem encLeft_nil : encLeft1 [] = default := rfl
@[simp] private theorem encLeft_cons (a : ℕ) (L : List ℕ) :
    encLeft1 (a :: L) = ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight1 [] = default := rfl
@[simp] private theorem encRight_cons (d : ℕ) (R : List ℕ) :
    encRight1 (d :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> ((encRight1 R).cons 0) := rfl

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

/-- State `A` separator configuration: state `A` scanning the `0` separator between `L` and `R`. -/
private def cfg_A (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, encLeft1 L, encRight1 R⟩⟩

/-- State `B` separator configuration: state `B` scanning the `0` separator between `L` and `R`. -/
private def cfg_B (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft1 L, encRight1 R⟩⟩

/-- State `C` separator configuration: state `C` scanning the `0` separator between `L` and `R`. -/
private def cfg_C (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft1 L, encRight1 R⟩⟩

/-- State `E` separator configuration: state `E` scanning the `0` separator between `L` and `R`. -/
private def cfg_E (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, encLeft1 L, encRight1 R⟩⟩

/-- Complete 2nd-order stack configuration space `(mode, L, R)`. -/
private inductive StackMode
  | A
  | B
  | C
  | E
  deriving DecidableEq

private def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .A, L, R => cfg_A L R
  | .B, L, R => cfg_B L R
  | .C, L, R => cfg_C L R
  | .E, L, R => cfg_E L R

private def IsInStackSystem1 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R

-- ============================================================================
-- Section 6A: Inductive Walk Lemmas
-- ============================================================================

/-- Alternating `(A, F)` stride-2 right walk across `1^{2k}` (`A, 1 -> 0RF`, `F, 1 -> 1RA`),
 pushing `k` zero digits (`0^k`) onto the left stack `L`. -/
private theorem af_walk_right (k : ℕ) (L : List ℕ) (r : ListBlank (Fin 2)) :
    ((encLeft1 L) {{A}}> ((([1] : List (Fin 2)) ^ (2 * k)) +> r)) [target_tm]⊢*
    ((encLeft1 (List.replicate k 0 ++ L)) {{A}}> r) := by
  induction k generalizing L r with
  | zero =>
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [h_split, ← listblank_right_pow_add r 2 (2 * k)]
    have h1 : ((encLeft1 L) {{A}}> ((([1] : List (Fin 2)) ^ 2) +>
      ((([1] : List (Fin 2)) ^ (2 * k)) +> r)))
        [target_tm]⊢⁺
        ((encLeft1 (0 :: L)) {{A}}> ((([1] : List (Fin 2)) ^ (2 * k)) +> r)) := by
      rw [encLeft_cons 0 L]
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
        listblank_append_nil, List.append]
      execute 2
    refine stepStar_trans (stepPlus_stepStar h1) ?_
    refine stepStar_trans (ih (0 :: L) r) ?_
    have h_rep : List.replicate k 0 ++ (0 :: L) = List.replicate (k + 1) 0 ++ L := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]

/-- State `C` unit-stride left walk across `1^k` (`C, 1 -> 1LC`). -/
private theorem c_walk_left (k : ℕ) (l r : ListBlank (Fin 2)) :
    ((l <+ (([1] : List (Fin 2)) ^ k)) <{{C}} r) [target_tm]⊢*
    (l <{{C}} ((([1] : List (Fin 2)) ^ k) +> r)) := by
  induction k generalizing l r with
  | zero =>
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : k + 1 = k + 1 := rfl
    rw [← listblank_append_pow_add l k 1]
    have h1 : (((l <+ (([1] : List (Fin 2)) ^ k)) <+ (([1] : List (Fin 2)) ^ 1)) <{{C}} r)
        [target_tm]⊢⁺
        ((l <+ (([1] : List (Fin 2)) ^ k)) <{{C}} ((([1] : List (Fin 2)) ^ 1) +> r)) := by
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
        listblank_append_nil, List.append]
      execute 1
    refine stepStar_trans (stepPlus_stepStar h1) ?_
    refine stepStar_trans (ih l ((([1] : List (Fin 2)) ^ 1) +> r)) ?_
    rw [listblank_right_pow_add]

-- ============================================================================
-- Section 6B: Complete Local Separator Rules (13 Rules across 4 Modes)
-- ============================================================================

-- Mode A Rules (3 Rules)

private theorem rule_A_nil (L : List ℕ) :
    (cfg_A L []) [target_tm]⊢⁺ (cfg_B (bumpHead L) []) := by
  unfold cfg_A cfg_B
  rw [encRight_nil]
  execute 1

private theorem rule_A_zero (L R : List ℕ) :
    (cfg_A L (0 :: R)) [target_tm]⊢⁺ (cfg_E (bumpHead (bumpHead L)) R) := by
  unfold cfg_A cfg_E
  rw [encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_A_succ (L R : List ℕ) (d : ℕ) :
    (cfg_A L ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_C (bumpHead L) (d :: R)) := by
  unfold cfg_A cfg_C
  rw [encRight_cons (d + 1) R, encRight_cons d R]
  have hd : d + 1 + 1 = 1 + (d + 1) := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 1 (d + 1)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

-- Mode B Rules (3 Rules)

private theorem rule_B_nil (R : List ℕ) :
    (cfg_B [] R) [target_tm]⊢⁺ (cfg_C [] (bumpHead R)) := by
  unfold cfg_B cfg_C
  rw [encLeft_nil]
  execute 1

private theorem rule_B_cons_nil (L : List ℕ) (a : ℕ) :
    (cfg_B (a :: L) []) [target_tm]⊢⁺ (cfg_C L [a + 1]) := by
  unfold cfg_B cfg_C
  rw [encLeft_cons a L, encRight_cons (a + 1) []]
  have h_pre : (⟨some B,
    ⟨0, ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1)),
      encRight1 []⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))) <{{C}}
        ((([1] : List (Fin 2)) ^ 1) +> (encRight1 []).cons 0)) := by
    rw [encRight_nil]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 1
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (c_walk_left (a + 1)
    ((encLeft1 L).cons 0)
    ((([1] : List (Fin 2)) ^ 1) +> (encRight1 []).cons 0)) ?_
  rw [listblank_right_pow_add]
  finish

private theorem rule_B_cons_cons (L R : List ℕ) (a d : ℕ) :
    (cfg_B (a :: L) (d :: R)) [target_tm]⊢⁺ (cfg_C L ((a + d + 2) :: R)) := by
  unfold cfg_B cfg_C
  rw [encLeft_cons a L, encRight_cons d R, encRight_cons (a + d + 2) R]
  have h_pre : (⟨some B, ⟨0, ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1)),
      (([1] : List (Fin 2)) ^ (d + 1)) +> (encRight1 R).cons 0⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))) <{{C}}
        ((([1] : List (Fin 2)) ^ 1) +>
          ((([1] : List (Fin 2)) ^ (d + 1)) +> (encRight1 R).cons 0))) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 1
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (c_walk_left (a + 1)
    ((encLeft1 L).cons 0)
    ((([1] : List (Fin 2)) ^ 1) +> ((([1] : List (Fin 2)) ^ (d + 1)) +> (encRight1 R).cons 0))) ?_
  rw [listblank_right_pow_add, listblank_right_pow_add]
  have h_sum : a + 1 + 1 + (d + 1) = a + d + 2 + 1 := by omega
  rw [h_sum]
  finish

-- Mode C Rules (4 Rules)

private theorem rule_C_nil (R : List ℕ) :
    (cfg_C [] R) [target_tm]⊢⁺ (cfg_E [0] R) := by
  unfold cfg_C cfg_E
  rw [encLeft_nil, encLeft_cons 0 [], encLeft_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_C_zero (L R : List ℕ) :
    (cfg_C (0 :: L) R) [target_tm]⊢⁺ (cfg_B L (0 :: R)) := by
  unfold cfg_C cfg_B
  rw [encLeft_cons 0 L, encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_C_one (L R : List ℕ) :
    (cfg_C (1 :: L) R) [target_tm]⊢⁺ (cfg_E (bumpHead L) (0 :: R)) := by
  unfold cfg_C cfg_E
  rw [encLeft_cons 1 L, encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 6

private theorem rule_C_add_two (L R : List ℕ) (a : ℕ) :
    (cfg_C ((a + 2) :: L) R) [target_tm]⊢⁺ (cfg_C (a :: L) (0 :: R)) := by
  unfold cfg_C
  rw [encLeft_cons (a + 2) L, encLeft_cons a L, encRight_cons 0 R]
  have ha : a + 2 + 1 = (a + 1) + 2 := by omega
  rw [ha, ← listblank_append_pow_add ((encLeft1 L).cons 0) (a + 1) 2]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

-- Mode E Rules (3 Rules)

private def cfg_Halt_E_nil (L : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨1, encLeft1 L, (1 : Fin 2) >> default⟩⟩

private theorem rule_E_nil (L : List ℕ) :
    ((cfg_E L []) [target_tm]⊢⁺ (cfg_Halt_E_nil L)) ∧
    (step target_tm (cfg_Halt_E_nil L)).isNone := by
  refine ⟨?_, rfl⟩
  unfold cfg_E cfg_Halt_E_nil
  rw [encRight_nil]
  execute 2

private theorem rule_E_even (L R : List ℕ) (k : ℕ) :
    (cfg_E L ((2 * k) :: R)) [target_tm]⊢⁺
    (cfg_A (List.replicate k 0 ++ bumpHead (bumpHead L)) R) := by
  unfold cfg_E cfg_A
  rw [encRight_cons (2 * k) R]
  have hk : 2 * k + 1 = 1 + 2 * k := by omega
  rw [hk, ← listblank_right_pow_add ((encRight1 R).cons 0) 1 (2 * k)]
  have h_pre : (⟨some E,
    ⟨0, encLeft1 L,
      ((([1] : List (Fin 2)) ^ 1) +>
        ((([1] : List (Fin 2)) ^ (2 * k)) +> (encRight1 R).cons 0))⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((encLeft1 (bumpHead (bumpHead L))) {{A}}>
        ((([1] : List (Fin 2)) ^ (2 * k)) +> (encRight1 R).cons 0)) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 2
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (af_walk_right k (bumpHead (bumpHead L)) ((encRight1 R).cons 0)) ?_
  finish

private theorem rule_E_odd (L R : List ℕ) (k : ℕ) :
    (cfg_E L ((2 * k + 1) :: R)) [target_tm]⊢⁺
    (cfg_E (List.replicate k 0 ++ bumpHead (bumpHead L)) (bumpHead R)) := by
  unfold cfg_E
  rw [encRight_cons (2 * k + 1) R]
  have hk : 2 * k + 1 + 1 = 1 + (2 * k + 1) := by omega
  rw [hk, ← listblank_right_pow_add ((encRight1 R).cons 0) 1 (2 * k + 1),
    ← listblank_right_pow_add ((encRight1 R).cons 0) (2 * k) 1]
  have h_pre : (⟨some E,
    ⟨0, encLeft1 L,
      ((([1] : List (Fin 2)) ^ 1) +>
        ((([1] : List (Fin 2)) ^ (2 * k)) +>
          ((([1] : List (Fin 2)) ^ 1) +> (encRight1 R).cons 0)))⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((encLeft1 (bumpHead (bumpHead L))) {{A}}>
        ((([1] : List (Fin 2)) ^ (2 * k)) +>
          ((([1] : List (Fin 2)) ^ 1) +> (encRight1 R).cons 0))) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 2
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (af_walk_right k (bumpHead (bumpHead L)) ((([1] : List (Fin 2)) ^ 1) +>
    (encRight1 R).cons 0)) ?_
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  refine stepPlus_stepStar ?_
  execute 2

-- ============================================================================
-- Section 6C: Initial Reachability & 2nd-Order Stack Cryptid Closure
-- ============================================================================

private theorem init_to_cfg_B :
    (init []) [target_tm]⊢⁺ (cfg_B [0] []) := by
  unfold cfg_B
  rw [encLeft_cons, encLeft_nil, encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

/-- Complete 2nd-order stack cryptid closure theorem (`stack_system_closed`). -/
private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | A =>
    rcases R with _ | ⟨_ | d, R'⟩
    · exact ⟨cfg_B (bumpHead L) [], rule_A_nil L,
        Or.inl ⟨.B, bumpHead L, [], rfl⟩⟩
    · exact ⟨cfg_E (bumpHead (bumpHead L)) R', rule_A_zero L R',
        Or.inl ⟨.E, bumpHead (bumpHead L), R', rfl⟩⟩
    · exact ⟨cfg_C (bumpHead L) (d :: R'), rule_A_succ L R' d,
        Or.inl ⟨.C, bumpHead L, d :: R', rfl⟩⟩
  | B =>
    cases L with
    | nil =>
      exact ⟨cfg_C [] (bumpHead R), rule_B_nil R,
        Or.inl ⟨.C, [], bumpHead R, rfl⟩⟩
    | cons a L' =>
      cases R with
      | nil =>
        exact ⟨cfg_C L' [a + 1], rule_B_cons_nil L' a,
          Or.inl ⟨.C, L', [a + 1], rfl⟩⟩
      | cons d R' =>
        exact ⟨cfg_C L' ((a + d + 2) :: R'), rule_B_cons_cons L' R' a d,
          Or.inl ⟨.C, L', (a + d + 2) :: R', rfl⟩⟩
  | C =>
    rcases L with _ | ⟨_ | _ | a, L'⟩
    · exact ⟨cfg_E [0] R, rule_C_nil R,
        Or.inl ⟨.E, [0], R, rfl⟩⟩
    · exact ⟨cfg_B L' (0 :: R), rule_C_zero L' R,
        Or.inl ⟨.B, L', 0 :: R, rfl⟩⟩
    · exact ⟨cfg_E (bumpHead L') (0 :: R), rule_C_one L' R,
        Or.inl ⟨.E, bumpHead L', 0 :: R, rfl⟩⟩
    · exact ⟨cfg_C (a :: L') (0 :: R), rule_C_add_two L' R a,
        Or.inl ⟨.C, a :: L', 0 :: R, rfl⟩⟩
  | E =>
    cases R with
    | nil =>
      obtain ⟨hstep, hnone⟩ := rule_E_nil L
      exact ⟨cfg_Halt_E_nil L, hstep, Or.inr hnone⟩
    | cons d R' =>
      have h_div : 2 * (d / 2) + d % 2 = d := Nat.div_add_mod d 2
      have h_mod : d % 2 = 0 ∨ d % 2 = 1 := by omega
      rcases h_mod with h0 | h1
      · have hd : d = 2 * (d / 2) := by omega
        rw [hd]
        exact ⟨cfg_A (List.replicate (d / 2) 0 ++ bumpHead (bumpHead L)) R',
          rule_E_even L R' (d / 2),
          Or.inl ⟨.A, List.replicate (d / 2) 0 ++ bumpHead (bumpHead L), R', rfl⟩⟩
      · have hd : d = 2 * (d / 2) + 1 := by omega
        rw [hd]
        exact ⟨cfg_E (List.replicate (d / 2) 0 ++ bumpHead (bumpHead L)) (bumpHead R'),
          rule_E_odd L R' (d / 2),
          Or.inl ⟨.E, List.replicate (d / 2) 0 ++ bumpHead (bumpHead L), bumpHead R', rfl⟩⟩

-- ============================================================================
-- Section 7: Multi-Step Contractions & Top-Level Audit Theorems
-- ============================================================================

/-- Multi-step stride-2 subtraction contraction in `cfg_C`:
 `cfg_C ((2 * k + a) :: L) R ⊢* cfg_C (a :: L) (0^k ++ R)`. -/
private theorem rule_C_sub_two_all (L R : List ℕ) (a k : ℕ) :
    (cfg_C ((2 * k + a) :: L) R) [target_tm]⊢*
    (cfg_C (a :: L) (List.replicate k 0 ++ R)) := by
  induction k generalizing R with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, List.replicate, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : 2 * (k + 1) + a = (2 * k + a) + 2 := by omega
    rw [h_split]
    refine stepStar_trans (stepPlus_stepStar (rule_C_add_two L R (2 * k + a))) ?_
    refine stepStar_trans (ih (0 :: R)) ?_
    have h_rep : List.replicate k 0 ++ (0 :: R) = List.replicate (k + 1) 0 ++ R := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]

/-- Two-step zero-pair contraction in `cfg_A`:
 `cfg_A (a :: L) (0 :: 0 :: R) ⊢⁺ cfg_A ((a + 4) :: L) R`. -/
private theorem rule_AE_zero_pair (L R : List ℕ) (a : ℕ) :
    (cfg_A (a :: L) (0 :: 0 :: R)) [target_tm]⊢⁺
    (cfg_A ((a + 4) :: L) R) := by
  refine stepPlus_trans (rule_A_zero (a :: L) (0 :: R)) ?_
  have h_e : (cfg_E ((a + 2) :: L) (0 :: R)) [target_tm]⊢⁺ (cfg_A ((a + 4) :: L) R) := by
    simpa [bumpHead] using rule_E_even ((a + 2) :: L) R 0
  simpa [bumpHead] using h_e

/-- Multi-block zero-pair sweep in `cfg_A`:
 `cfg_A (a :: L) (0^(2 * k) ++ R) ⊢* cfg_A ((a + 4 * k) :: L) R`. -/
private theorem rule_AE_zeros_all (L R : List ℕ) (a k : ℕ) :
    (cfg_A (a :: L) (List.replicate (2 * k) 0 ++ R)) [target_tm]⊢*
    (cfg_A ((a + 4 * k) :: L) R) := by
  induction k generalizing a with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.replicate, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_rep : List.replicate (2 * (k + 1)) 0 ++ R =
        0 :: 0 :: (List.replicate (2 * k) 0 ++ R) := by
      have h2 : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
      rw [h2, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    rw [h_rep]
    refine stepStar_trans (stepPlus_stepStar (rule_AE_zero_pair L (List.replicate (2 * k) 0 ++ R)
      a)) ?_
    refine stepStar_trans (ih (a + 4)) ?_
    have h_add : a + 4 + 4 * k = a + 4 * (k + 1) := by omega
    rw [h_add]

/-- Two-step zero-pop and merge in `cfg_C`:
 `cfg_C (0 :: a :: L) R ⊢⁺ cfg_C L ((a + 2) :: R)`. -/
private theorem rule_CB_zero_merge (L R : List ℕ) (a : ℕ) :
    (cfg_C (0 :: a :: L) R) [target_tm]⊢⁺
    (cfg_C L ((a + 2) :: R)) := by
  refine stepPlus_trans (rule_C_zero (a :: L) R) ?_
  have h_b := rule_B_cons_cons L R a 0
  have h_add : a + 0 + 2 = a + 2 := by omega
  rw [h_add] at h_b
  exact h_b

/-- Multi-block zero-pair absorption in `cfg_C`:
 `cfg_C (0^(2 * k) ++ L) R ⊢* cfg_C L (2^k ++ R)`. -/
private theorem rule_CB_zeros_all (L R : List ℕ) (k : ℕ) :
    (cfg_C (List.replicate (2 * k) 0 ++ L) R) [target_tm]⊢*
    (cfg_C L (List.replicate k 2 ++ R)) := by
  induction k generalizing R with
  | zero =>
    simp only [List.replicate, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_rep : List.replicate (2 * (k + 1)) 0 ++ L =
        0 :: 0 :: (List.replicate (2 * k) 0 ++ L) := by
      have h2 : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
      rw [h2, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    rw [h_rep]
    refine stepStar_trans (stepPlus_stepStar (rule_CB_zero_merge (List.replicate (2 * k) 0 ++ L) R
      0)) ?_
    refine stepStar_trans (ih (2 :: R)) ?_
    have h_rep2 : List.replicate k 2 ++ (2 :: R) = List.replicate (k + 1) 2 ++ R := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep2]

/-- Inner even-head round contraction in `cfg_A`:
 `cfg_A ((4 * j) :: a₁ :: L) ((d + 2) :: R) ⊢⁺ cfg_C ((4 * j + a₁ + 4) :: L) (d :: R)`. -/
private theorem a_even_round_contract (L R : List ℕ) (d j a₁ : ℕ) :
    (cfg_A ((4 * j) :: a₁ :: L) ((d + 2) :: R)) [target_tm]⊢⁺
    (cfg_C ((4 * j + a₁ + 4) :: L) (d :: R)) := by
  have h1 : (cfg_A ((4 * j) :: a₁ :: L) ((d + 2) :: R)) [target_tm]⊢⁺
      (cfg_C ((2 * (2 * j) + 1) :: a₁ :: L) ((d + 1) :: R)) := by
    have h_mul : 4 * j + 1 = 2 * (2 * j) + 1 := by omega
    simpa [bumpHead, h_mul] using rule_A_succ ((4 * j) :: a₁ :: L) R (d + 1)
  refine stepPlus_stepStar_stepPlus h1 ?_
  refine stepStar_trans (rule_C_sub_two_all (a₁ :: L) ((d + 1) :: R) 1 (2 * j)) ?_
  have h2 : (cfg_C (1 :: a₁ :: L) (List.replicate (2 * j) 0 ++ (d + 1) :: R)) [target_tm]⊢⁺
      (cfg_E ((a₁ + 1) :: L) (0 :: List.replicate (2 * j) 0 ++ (d + 1) :: R)) := by
    simpa [bumpHead] using rule_C_one (a₁ :: L) (List.replicate (2 * j) 0 ++ (d + 1) :: R)
  refine stepStar_trans (stepPlus_stepStar h2) ?_
  have h3 : (cfg_E ((a₁ + 1) :: L) (0 :: List.replicate (2 * j) 0 ++ (d + 1) :: R)) [target_tm]⊢⁺
      (cfg_A ((a₁ + 3) :: L) (List.replicate (2 * j) 0 ++ (d + 1) :: R)) := by
    simpa [bumpHead] using rule_E_even ((a₁ + 1) :: L) (List.replicate (2 * j) 0 ++ (d + 1) :: R) 0
  refine stepStar_trans (stepPlus_stepStar h3) ?_
  refine stepStar_trans (rule_AE_zeros_all L ((d + 1) :: R) (a₁ + 3) j) ?_
  have h4 : (cfg_A ((a₁ + 3 + 4 * j) :: L) ((d + 1) :: R)) [target_tm]⊢⁺
      (cfg_C ((4 * j + a₁ + 4) :: L) (d :: R)) := by
    have h_add : a₁ + 3 + 4 * j + 1 = 4 * j + a₁ + 4 := by omega
    simpa [bumpHead, h_add] using rule_A_succ ((a₁ + 3 + 4 * j) :: L) R d
  exact stepPlus_stepStar h4

/-- One full quadratic-round contraction at the left boundary:
 `cfg_C [] (4 :: 0^(2 * k) ++ (d + 2) :: R) ⊢⁺ cfg_C [] (4 :: 0^(2 * (k + 1)) ++ d :: R)`. -/
private theorem quadratic_round_step (R : List ℕ) (d k : ℕ) :
    (cfg_C [] (4 :: List.replicate (2 * k) 0 ++ (d + 2) :: R)) [target_tm]⊢⁺
    (cfg_C [] (4 :: List.replicate (2 * (k + 1)) 0 ++ d :: R)) := by
  refine stepPlus_stepStar_stepPlus (rule_C_nil (4 :: List.replicate (2 * k) 0 ++ (d + 2) :: R)) ?_
  have h_e : (cfg_E [0] (4 :: List.replicate (2 * k) 0 ++ (d + 2) :: R)) [target_tm]⊢⁺
      (cfg_A (0 :: 0 :: [2]) (List.replicate (2 * k) 0 ++ (d + 2) :: R)) := by
    simpa [bumpHead] using rule_E_even [0] (List.replicate (2 * k) 0 ++ (d + 2) :: R) 2
  refine stepStar_trans (stepPlus_stepStar h_e) ?_
  refine stepStar_trans (rule_AE_zeros_all (0 :: [2]) ((d + 2) :: R) 0 k) ?_
  have h_a : (cfg_A ((0 + 4 * k) :: 0 :: [2]) ((d + 2) :: R)) [target_tm]⊢⁺
      (cfg_C ((2 * (2 * (k + 1)) + 0) :: [2]) (d :: R)) := by
    have h_eq1 : 0 + 4 * k = 4 * k := by omega
    have h_eq2 : 4 * k + 0 + 4 = 2 * (2 * (k + 1)) + 0 := by omega
    rw [h_eq1, ← h_eq2]
    exact a_even_round_contract [2] R d k 0
  refine stepStar_trans (stepPlus_stepStar h_a) ?_
  refine stepStar_trans (rule_C_sub_two_all [2] (d :: R) 0 (2 * (k + 1))) ?_
  exact stepPlus_stepStar (rule_CB_zero_merge [] (List.replicate (2 * (k + 1)) 0 ++ d :: R) 2)

/-- Multi-round quadratic loop contraction at the left boundary:
 `cfg_C [] (4 :: 0^(2 * k) ++ (d + 2 * n) :: R) ⊢* cfg_C [] (4 :: 0^(2 * (k + n)) ++ d :: R)`. -/
private theorem quadratic_round_loop (R : List ℕ) (d k n : ℕ) :
    (cfg_C [] (4 :: List.replicate (2 * k) 0 ++ (d + 2 * n) :: R)) [target_tm]⊢*
    (cfg_C [] (4 :: List.replicate (2 * (k + n)) 0 ++ d :: R)) := by
  induction n generalizing d k with
  | zero =>
    exact ⟨0, rfl⟩
  | succ n ih =>
    have h_split : d + 2 * (n + 1) = (d + 2 * n) + 2 := by omega
    rw [h_split]
    refine stepStar_trans (stepPlus_stepStar (quadratic_round_step R (d + 2 * n) k)) ?_
    refine stepStar_trans (ih d (k + 1)) ?_
    have h_k : k + 1 + n = k + (n + 1) := by omega
    rw [h_k]

-- ============================================================================
-- Section 7B: Even-Digit Pair-Sweep & Generalized Half-Stack Round Theorems
-- ============================================================================

/-- `cfg_C` even-digit pair-sweep step: drains `2 * v0` into `v0` zeros on `R` and merges the
 next even digit `2 * v1` into `2 * v1 + 2` at the head of `R`. -/
private theorem c_even_pair_sweep (L R : List ℕ) (v0 v1 : ℕ) :
    (cfg_C ((2 * v0) :: (2 * v1) :: L) R) [target_tm]⊢⁺
    (cfg_C L ((2 * v1 + 2) :: List.replicate v0 0 ++ R)) := by
  have h_sub := rule_C_sub_two_all ((2 * v1) :: L) R 0 v0
  rw [Nat.add_zero] at h_sub
  exact stepStar_stepPlus_stepPlus h_sub
    (rule_CB_zero_merge L (List.replicate v0 0 ++ R) (2 * v1))

/-- `cfg_C` `(2, 0)`-pair pass-through: `cfg_C (2 :: 0 :: L) R ⊢⁺ cfg_C L (2 :: 0 :: R)`. -/
private theorem c_two_zero_pair (L R : List ℕ) :
    (cfg_C (2 :: 0 :: L) R) [target_tm]⊢⁺
    (cfg_C L (2 :: 0 :: R)) :=
  c_even_pair_sweep L R 1 0

/-- `cfg_C` terminal single even-digit drain into `cfg_B`:
 `cfg_C [2 * v0] R ⊢⁺ cfg_B [] (0 :: 0^v0 ++ R)`. -/
private theorem c_even_single_to_B (R : List ℕ) (v0 : ℕ) :
    (cfg_C [2 * v0] R) [target_tm]⊢⁺
    (cfg_B [] (0 :: List.replicate v0 0 ++ R)) := by
  have h_sub := rule_C_sub_two_all [] R 0 v0
  rw [Nat.add_zero] at h_sub
  exact stepStar_stepPlus_stepPlus h_sub
    (rule_C_zero [] (List.replicate v0 0 ++ R))

/-- `cfg_A` odd-length zero-run sweep (`0^(2 * k + 1) ++ (2 * b) :: R`):
 absorbs `2 * k` zeros into `a0`, pops the remaining `0` into `cfg_E`,
   and drains `2 * b` into `0^b`. -/
private theorem a_odd_zeros_sweep (L R : List ℕ) (b a0 k : ℕ) :
    (cfg_A (a0 :: L) (List.replicate (2 * k + 1) 0 ++ (2 * b) :: R)) [target_tm]⊢⁺
    (cfg_A (List.replicate b 0 ++ (a0 + 4 * k + 4) :: L) R) := by
  have h_rep : List.replicate (2 * k + 1) 0 ++ (2 * b) :: R =
      List.replicate (2 * k) 0 ++ (0 :: (2 * b) :: R) := by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [h_rep]
  refine stepStar_stepPlus_stepPlus (rule_AE_zeros_all L (0 :: (2 * b) :: R) a0 k) ?_
  refine stepPlus_trans (rule_A_zero ((a0 + 4 * k) :: L) ((2 * b) :: R)) ?_
  simpa [bumpHead, Nat.add_assoc] using rule_E_even ((a0 + 4 * k + 2) :: L) R b

/-- `cfg_A` even-length zero-run boundary turnaround into `cfg_C`:
 `cfg_A (a0 :: L) (0^(2 * k)) ⊢⁺ cfg_C L [a0 + 4 * k + 2]`. -/
private theorem a_even_zeros_end (L : List ℕ) (a0 k : ℕ) :
    (cfg_A (a0 :: L) (List.replicate (2 * k) 0)) [target_tm]⊢⁺
    (cfg_C L [a0 + 4 * k + 2]) := by
  have h_zeros := rule_AE_zeros_all L [] a0 k
  rw [List.append_nil] at h_zeros
  refine stepStar_stepPlus_stepPlus h_zeros ?_
  refine stepPlus_trans (rule_A_nil ((a0 + 4 * k) :: L)) ?_
  simpa [bumpHead, Nat.add_assoc] using rule_B_cons_nil L (a0 + 4 * k + 1)

/-- Mid-stack bounce across `0^(2 * k)` onto `(d + 2) :: rest` without reaching `cfg_B`:
 `cfg_A (0 :: a₁ :: L) (0^(2 * k) ++ (d + 2) :: rest) ⊢⁺ cfg_C ((4 * k + a₁ + 4) :: L) (d ::
   rest)`. -/
private theorem a_mid_stack_bounce (L rest : List ℕ) (d k a₁ : ℕ) :
    (cfg_A (0 :: a₁ :: L) (List.replicate (2 * k) 0 ++ (d + 2) :: rest)) [target_tm]⊢⁺
    (cfg_C ((4 * k + a₁ + 4) :: L) (d :: rest)) := by
  refine stepStar_stepPlus_stepPlus
    (rule_AE_zeros_all (a₁ :: L) ((d + 2) :: rest) 0 k) ?_
  have h_eq : 0 + 4 * k = 4 * k := by omega
  rw [h_eq]
  exact a_even_round_contract L rest d k a₁

/-- One full round from head `2` at the left boundary (`2 :: 0^(2 * k) ++ (d + 2) :: R`) to `cfg_B`:
 `cfg_C [] (2 :: 0^(2 * k) ++ (d + 2) :: R) ⊢⁺ cfg_B [] (0 :: 0^(2 * k + 3) ++ d :: R)`. -/
private theorem two_round_to_B (R : List ℕ) (d k : ℕ) :
    (cfg_C [] (2 :: List.replicate (2 * k) 0 ++ (d + 2) :: R)) [target_tm]⊢⁺
    (cfg_B [] (0 :: List.replicate (2 * k + 3) 0 ++ d :: R)) := by
  refine stepPlus_stepStar_stepPlus (rule_C_nil (2 :: List.replicate (2 * k) 0 ++ (d + 2) :: R)) ?_
  have h_e : (cfg_E [0] (2 :: List.replicate (2 * k) 0 ++ (d + 2) :: R)) [target_tm]⊢⁺
      (cfg_A (0 :: [2]) (List.replicate (2 * k) 0 ++ (d + 2) :: R)) := by
    simpa [bumpHead] using rule_E_even [0] (List.replicate (2 * k) 0 ++ (d + 2) :: R) 1
  refine stepStar_trans (stepPlus_stepStar h_e) ?_
  refine stepStar_trans (rule_AE_zeros_all [2] ((d + 2) :: R) 0 k) ?_
  have h_a : (cfg_A ((0 + 4 * k) :: [2]) ((d + 2) :: R)) [target_tm]⊢⁺
      (cfg_C [2 * (2 * k + 3)] (d :: R)) := by
    have h_eq1 : 0 + 4 * k = 4 * k := by omega
    have h_eq2 : 4 * k + 2 + 4 = 2 * (2 * k + 3) := by omega
    rw [h_eq1, ← h_eq2]
    exact a_even_round_contract [] R d k 2
  refine stepStar_trans (stepPlus_stepStar h_a) ?_
  exact stepPlus_stepStar (c_even_single_to_B (d :: R) (2 * k + 3))

/-- Generalized `0 mod 4` round contraction at the left boundary (`head = 4 * (p + 1)`):
 `cfg_C [] ((4 * (p + 1)) :: 0^(2 * k) ++ (d + 2) :: R) ⊢⁺ cfg_C [] (4 :: 2^p ++ 0^(2 * (k + 1)) ++
   d :: R)`. -/
private theorem mod4_zero_round_step (R : List ℕ) (d k p : ℕ) :
    (cfg_C [] ((4 * (p + 1)) :: List.replicate (2 * k) 0 ++ (d + 2) :: R)) [target_tm]⊢⁺
    (cfg_C [] (4 :: List.replicate p 2 ++ List.replicate (2 * (k + 1)) 0 ++ d :: R)) := by
  refine stepPlus_stepStar_stepPlus
    (rule_C_nil ((4 * (p + 1)) :: List.replicate (2 * k) 0 ++ (d + 2) :: R)) ?_
  have h_head : 4 * (p + 1) = 2 * (2 * p + 2) := by omega
  have h_e : (cfg_E [0] ((4 * (p + 1)) :: List.replicate (2 * k) 0 ++ (d + 2) :: R)) [target_tm]⊢⁺
      (cfg_A (0 :: 0 :: (List.replicate (2 * p) 0 ++ [2]))
        (List.replicate (2 * k) 0 ++ (d + 2) :: R)) := by
    rw [h_head]
    simpa [bumpHead, List.replicate_succ, List.cons_append] using
      rule_E_even [0] (List.replicate (2 * k) 0 ++ (d + 2) :: R) (2 * p + 2)
  refine stepStar_trans (stepPlus_stepStar h_e) ?_
  refine stepStar_trans
    (rule_AE_zeros_all (0 :: (List.replicate (2 * p) 0 ++ [2])) ((d + 2) :: R) 0 k) ?_
  have h_a : (cfg_A ((0 + 4 * k) :: 0 :: (List.replicate (2 * p) 0 ++ [2])) ((d + 2) :: R))
      [target_tm]⊢⁺
      (cfg_C ((2 * (2 * (k + 1)) + 0) :: (List.replicate (2 * p) 0 ++ [2])) (d :: R)) := by
    have h_eq1 : 0 + 4 * k = 4 * k := by omega
    have h_eq2 : 4 * k + 0 + 4 = 2 * (2 * (k + 1)) + 0 := by omega
    rw [h_eq1, ← h_eq2]
    exact a_even_round_contract (List.replicate (2 * p) 0 ++ [2]) R d k 0
  refine stepStar_trans (stepPlus_stepStar h_a) ?_
  refine stepStar_trans
    (rule_C_sub_two_all (List.replicate (2 * p) 0 ++ [2]) (d :: R) 0 (2 * (k + 1))) ?_
  have h_zeros : (0 : ℕ) :: (List.replicate (2 * p) 0 ++ [2]) =
      List.replicate (2 * p) 0 ++ (0 :: [2]) := by
    rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ',
      List.append_assoc, List.singleton_append]
  rw [h_zeros]
  refine stepStar_trans
    (rule_CB_zeros_all (0 :: [2]) (List.replicate (2 * (k + 1)) 0 ++ d :: R) p) ?_
  simpa [List.append_assoc] using stepPlus_stepStar
    (rule_CB_zero_merge [] (List.replicate p 2 ++ (List.replicate (2 * (k + 1)) 0 ++ d :: R)) 2)

/-- Generalized `2 mod 4` round contraction (`head = 4 * (q + 1) + 2`) at the left boundary to
  `cfg_B`:
 `cfg_C [] ((4 * (q + 1) + 2) :: 0^(2 * k) ++ (d + 2) :: R) ⊢⁺ cfg_B [] (0 :: 0 :: 2^(q + 1) ++
   0^(2 * (k + 1)) ++ d :: R)`. -/
private theorem mod4_two_succ_round_to_B (R : List ℕ) (d k q : ℕ) :
    (cfg_C [] ((4 * (q + 1) + 2) :: List.replicate (2 * k) 0 ++ (d + 2) :: R)) [target_tm]⊢⁺
    (cfg_B [] (0 :: 0 :: List.replicate (q + 1) 2 ++ List.replicate (2 * (k + 1)) 0 ++ d :: R)) :=
      by
  refine stepPlus_stepStar_stepPlus
    (rule_C_nil ((4 * (q + 1) + 2) :: List.replicate (2 * k) 0 ++ (d + 2) :: R)) ?_
  have h_head : 4 * (q + 1) + 2 = 2 * (2 * q + 3) := by omega
  have h_e : (cfg_E [0] ((4 * (q + 1) + 2) :: List.replicate (2 * k) 0 ++ (d + 2) :: R))
      [target_tm]⊢⁺
      (cfg_A (0 :: 0 :: (List.replicate (2 * q + 1) 0 ++ [2]))
        (List.replicate (2 * k) 0 ++ (d + 2) :: R)) := by
    have h_e0 := rule_E_even [0] (List.replicate (2 * k) 0 ++ (d + 2) :: R) (2 * q + 3)
    rw [← h_head] at h_e0
    have h_rep : List.replicate (2 * q + 3) 0 ++ bumpHead (bumpHead [0]) =
        0 :: 0 :: (List.replicate (2 * q + 1) 0 ++ [2]) := by
      have h_q : 2 * q + 3 = (2 * q + 1) + 1 + 1 := by omega
      rw [h_q, List.replicate_succ (n := (2 * q + 1) + 1),
        List.replicate_succ (n := 2 * q + 1), List.cons_append, List.cons_append]
      rfl
    simpa [h_rep] using h_e0
  refine stepStar_trans (stepPlus_stepStar h_e) ?_
  refine stepStar_trans
    (rule_AE_zeros_all (0 :: (List.replicate (2 * q + 1) 0 ++ [2])) ((d + 2) :: R) 0 k) ?_
  have h_a : (cfg_A ((0 + 4 * k) :: 0 :: (List.replicate (2 * q + 1) 0 ++ [2])) ((d + 2) :: R))
      [target_tm]⊢⁺
      (cfg_C ((2 * (2 * (k + 1)) + 0) :: (List.replicate (2 * q + 1) 0 ++ [2])) (d :: R)) := by
    have h_eq1 : 0 + 4 * k = 4 * k := by omega
    have h_eq2 : 4 * k + 0 + 4 = 2 * (2 * (k + 1)) + 0 := by omega
    rw [h_eq1, ← h_eq2]
    exact a_even_round_contract (List.replicate (2 * q + 1) 0 ++ [2]) R d k 0
  refine stepStar_trans (stepPlus_stepStar h_a) ?_
  refine stepStar_trans
    (rule_C_sub_two_all (List.replicate (2 * q + 1) 0 ++ [2]) (d :: R) 0 (2 * (k + 1))) ?_
  have h_zeros : (0 : ℕ) :: (List.replicate (2 * q + 1) 0 ++ [2]) =
      List.replicate (2 * (q + 1)) 0 ++ [2] := by
    have h_2q : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
    rw [h_2q, List.replicate_succ (n := 2 * q + 1), List.cons_append]
  rw [h_zeros]
  refine stepStar_trans
    (rule_CB_zeros_all [2] (List.replicate (2 * (k + 1)) 0 ++ d :: R) (q + 1)) ?_
  simpa [List.append_assoc] using stepPlus_stepStar
    (c_even_single_to_B (List.replicate (q + 1) 2 ++ (List.replicate (2 * (k + 1)) 0 ++ d :: R)) 1)

-- ============================================================================
-- Section 7C: Bottom `2^k` (`4^k`) Shield Growth, Self-Healing & Step-Closed Invariant
-- ============================================================================

/-- Alternating `(0, 2)`-pair run on `L` generated by sweeping a bottom `4^k` (`2^k` half-stack)
  shield in `cfg_E`. -/
private def zeroTwoRun : ℕ → List ℕ → List ℕ
  | 0, L => L
  | k + 1, L => 0 :: 2 :: zeroTwoRun k L

/-- Parameterized `B -> E` sweep across an arbitrary-length bottom `4^k` (`2^k` half-stack) shield:
 `cfg_E (0 :: zeroTwoRun j L) (5 :: 4^k) ⊢⁺ cfg_A (2 :: zeroTwoRun (j + k + 1) L) []`. -/
private theorem d_sweep_twos (L : List ℕ) (k j : ℕ) :
    (cfg_E (0 :: zeroTwoRun j L) (5 :: List.replicate k 4)) [target_tm]⊢⁺
    (cfg_A (2 :: zeroTwoRun (j + k + 1) L) []) := by
  induction k generalizing j with
  | zero =>
    simp only [List.replicate, Nat.add_zero]
    have h1 : (cfg_E (0 :: zeroTwoRun j L) [5]) [target_tm]⊢⁺
        (cfg_E (0 :: zeroTwoRun (j + 1) L) [0]) :=
      rule_E_odd (0 :: zeroTwoRun j L) [] 2
    refine stepPlus_trans h1 ?_
    simpa [bumpHead] using rule_E_even (0 :: zeroTwoRun (j + 1) L) [] 0
  | succ k ih =>
    have h1 : (cfg_E (0 :: zeroTwoRun j L) (5 :: List.replicate (k + 1) 4)) [target_tm]⊢⁺
        (cfg_E (0 :: zeroTwoRun (j + 1) L) (5 :: List.replicate k 4)) :=
      rule_E_odd (0 :: zeroTwoRun j L) (4 :: List.replicate k 4) 2
    refine stepPlus_trans h1 ?_
    have h_ih := ih (j + 1)
    have h_add : j + 1 + k + 1 = j + (k + 1) + 1 := by omega
    rw [h_add] at h_ih
    exact h_ih

/-- Multi-pair `C–B` absorption of `zeroTwoRun k L` into a `4^k` (`2^k` half-stack) prefix on `R`:
 `cfg_C (zeroTwoRun k L) R ⊢* cfg_C L (4^k ++ R)`. -/
private theorem c_sweep_zeroTwoRun (L R : List ℕ) (k : ℕ) :
    (cfg_C (zeroTwoRun k L) R) [target_tm]⊢*
    (cfg_C L (List.replicate k 4 ++ R)) := by
  induction k generalizing R with
  | zero =>
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_step : (cfg_C (zeroTwoRun (k + 1) L) R) [target_tm]⊢⁺
        (cfg_C (zeroTwoRun k L) (4 :: R)) :=
      rule_CB_zero_merge (zeroTwoRun k L) R 2
    refine stepStar_trans (stepPlus_stepStar h_step) ?_
    refine stepStar_trans (ih (4 :: R)) ?_
    have h_rep : List.replicate k 4 ++ (4 :: R) = List.replicate (k + 1) 4 ++ R := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]

/-- Parameterized `A -> B -> C` turnaround sweep reconstructing a bottom `4^(k+1)` (`2^(k+1)`
  half-stack) shield:
 `cfg_A (2 :: zeroTwoRun k L) [] ⊢⁺ cfg_C L (4^(k + 1))`. -/
private theorem c_sweep_twos (L : List ℕ) (k : ℕ) :
    (cfg_A (2 :: zeroTwoRun k L) []) [target_tm]⊢⁺
    (cfg_C L (List.replicate (k + 1) 4)) := by
  have h1 : (cfg_A (2 :: zeroTwoRun k L) []) [target_tm]⊢⁺
      (cfg_B (3 :: zeroTwoRun k L) []) :=
    rule_A_nil (2 :: zeroTwoRun k L)
  have h2 : (cfg_B (3 :: zeroTwoRun k L) []) [target_tm]⊢⁺
      (cfg_C (zeroTwoRun k L) [4]) :=
    rule_B_cons_nil (zeroTwoRun k L) 3
  refine stepPlus_stepStar_stepPlus (stepPlus_trans h1 h2) ?_
  refine stepStar_trans (c_sweep_zeroTwoRun L [4] k) ?_
  have h_rep : List.replicate k 4 ++ [4] = List.replicate (k + 1) 4 := by
    rw [List.replicate_succ']
  rw [h_rep]

/-- Self-Healing Theorem (`1 :: 2^(m+1) ↦ 2^(m+2)` in half-stack units, `2 :: 4^(m+1) ↦ 4^(m+2)` in
  full-stack units):
 when `E` reaches a `3 :: 4^(m+1)` suffix (`bumpHead (2 :: 4^(m+1))`),
   the `B -> A` turnaround restores
 the full `4^(m+2)` bottom shield for all `m ≥ 0`. -/
private theorem round_DC_self_heal_twos (L : List ℕ) (m a : ℕ) :
    (cfg_E (a :: L) (3 :: List.replicate (m + 1) 4)) [target_tm]⊢⁺
    (cfg_C ((a + 2) :: L) (List.replicate (m + 2) 4)) := by
  have h1 : (cfg_E (a :: L) (3 :: List.replicate (m + 1) 4)) [target_tm]⊢⁺
      (cfg_E (0 :: zeroTwoRun 0 ((a + 2) :: L)) (5 :: List.replicate m 4)) :=
    rule_E_odd (a :: L) (4 :: List.replicate m 4) 1
  have h2 : (cfg_E (0 :: zeroTwoRun 0 ((a + 2) :: L)) (5 :: List.replicate m 4)) [target_tm]⊢⁺
      (cfg_A (2 :: zeroTwoRun (m + 1) ((a + 2) :: L)) []) := by
    simpa using d_sweep_twos ((a + 2) :: L) m 0
  exact stepPlus_trans (stepPlus_trans h1 h2) (c_sweep_twos ((a + 2) :: L) (m + 1))

/-- Shield-Growth Theorem (`(x + 2) :: 2^(k+1) ↦ 2^(k+2)` in half-stack units):
 `cfg_E (a :: L) ((2 * (x + 2) + 1) :: 4^(k+1)) ⊢⁺ cfg_C (0 :: (0^x ++ (a + 2) :: L)) (4^(k+2))`. -/
private theorem c_sweep_zero_twos_growth (L : List ℕ) (k x a : ℕ) :
    (cfg_E (a :: L) ((2 * (x + 2) + 1) :: List.replicate (k + 1) 4)) [target_tm]⊢⁺
    (cfg_C (0 :: (List.replicate x 0 ++ ((a + 2) :: L))) (List.replicate (k + 2) 4)) := by
  have h1 : (cfg_E (a :: L) ((2 * (x + 2) + 1) :: List.replicate (k + 1) 4)) [target_tm]⊢⁺
      (cfg_E (0 :: zeroTwoRun 0 (0 :: (List.replicate x 0 ++ ((a + 2) :: L))))
        (5 :: List.replicate k 4)) := by
    rw [List.replicate_succ (n := k)]
    have h_e := rule_E_odd (a :: L) (4 :: List.replicate k 4) (x + 2)
    have h_rep : List.replicate (x + 2) 0 ++ bumpHead (bumpHead (a :: L)) =
        0 :: 0 :: (List.replicate x 0 ++ ((a + 2) :: L)) := by
      have hx : x + 2 = (x + 1) + 1 := by omega
      rw [hx, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
      rfl
    rw [h_rep] at h_e
    exact h_e
  have h2 : (cfg_E (0 :: zeroTwoRun 0 (0 :: (List.replicate x 0 ++ ((a + 2) :: L))))
      (5 :: List.replicate k 4)) [target_tm]⊢⁺
      (cfg_A (2 :: zeroTwoRun (k + 1) (0 :: (List.replicate x 0 ++ ((a + 2) :: L)))) []) := by
    simpa only [Nat.zero_add] using d_sweep_twos (0 :: (List.replicate x 0 ++ ((a + 2) :: L))) k 0
  exact stepPlus_trans (stepPlus_trans h1 h2)
    (c_sweep_twos (0 :: (List.replicate x 0 ++ ((a + 2) :: L))) (k + 1))

/-- Stage 1 of the 3-Stage Shield-Growth Cycle (`(d + 1) :: 0 :: 2^(k+1) ↦ 3 :: 2^(k+1)` in
  half-stack units):
 `cfg_E (a :: L) ((2 * (d + 1) + 1) :: 0 :: 4^(k+1)) ⊢⁺ cfg_C (0^d ++ (a + 2) :: L) (6 ::
   4^(k+1))`. -/
private theorem round_DC_stage1_zero_twos_to_six (L : List ℕ) (d k a : ℕ) :
    (cfg_E (a :: L) ((2 * (d + 1) + 1) :: 0 :: List.replicate (k + 1) 4)) [target_tm]⊢⁺
    (cfg_C (List.replicate d 0 ++ ((a + 2) :: L)) (6 :: List.replicate (k + 1) 4)) := by
  have h1 : (cfg_E (a :: L) ((2 * (d + 1) + 1) :: 0 :: List.replicate (k + 1) 4)) [target_tm]⊢⁺
      (cfg_E (0 :: (List.replicate d 0 ++ ((a + 2) :: L))) (1 :: List.replicate (k + 1) 4)) := by
    have h_e := rule_E_odd (a :: L) (0 :: List.replicate (k + 1) 4) (d + 1)
    have h_rep : List.replicate (d + 1) 0 ++ bumpHead (bumpHead (a :: L)) =
        0 :: (List.replicate d 0 ++ ((a + 2) :: L)) := by
      rw [List.replicate_succ, List.cons_append]
      rfl
    rw [h_rep] at h_e
    exact h_e
  have h2 : (cfg_E (0 :: (List.replicate d 0 ++ ((a + 2) :: L))) (1 :: List.replicate (k + 1) 4))
    [target_tm]⊢⁺
      (cfg_E (2 :: (List.replicate d 0 ++ ((a + 2) :: L))) (5 :: List.replicate k 4)) := by
    rw [List.replicate_succ (n := k)]
    exact rule_E_odd (0 :: (List.replicate d 0 ++ ((a + 2) :: L))) (4 :: List.replicate k 4) 0
  refine stepPlus_trans (stepPlus_trans h1 h2) ?_
  cases k with
  | zero =>
    have h3 : (cfg_E (2 :: (List.replicate d 0 ++ ((a + 2) :: L))) [5]) [target_tm]⊢⁺
        (cfg_A (2 :: zeroTwoRun 0 (0 :: 4 :: (List.replicate d 0 ++ ((a + 2) :: L)))) []) := by
      refine stepPlus_trans
        (rule_E_odd (2 :: (List.replicate d 0 ++ ((a + 2) :: L))) [] 2) ?_
      simpa [bumpHead, zeroTwoRun] using
        rule_E_even (0 :: 0 :: 4 :: (List.replicate d 0 ++ ((a + 2) :: L))) [] 0
    refine stepPlus_trans h3 ?_
    refine stepPlus_trans
      (c_sweep_twos (0 :: 4 :: (List.replicate d 0 ++ ((a + 2) :: L))) 0) ?_
    exact rule_CB_zero_merge (List.replicate d 0 ++ ((a + 2) :: L)) [4] 4
  | succ k' =>
    have h3 : (cfg_E (2 :: (List.replicate d 0 ++ ((a + 2) :: L))) (5 :: List.replicate (k' + 1)
      4)) [target_tm]⊢⁺
        (cfg_E (0 :: zeroTwoRun 0 (0 :: 4 :: (List.replicate d 0 ++ ((a + 2) :: L))))
          (5 :: List.replicate k' 4)) := by
      rw [List.replicate_succ (n := k')]
      exact rule_E_odd (2 :: (List.replicate d 0 ++ ((a + 2) :: L))) (4 :: List.replicate k' 4) 2
    have h4 : (cfg_E (0 :: zeroTwoRun 0 (0 :: 4 :: (List.replicate d 0 ++ ((a + 2) :: L))))
        (5 :: List.replicate k' 4)) [target_tm]⊢⁺
        (cfg_A (2 :: zeroTwoRun (k' + 1) (0 :: 4 :: (List.replicate d 0 ++ ((a + 2) :: L)))) []) :=
          by
      simpa only [Nat.zero_add] using
        d_sweep_twos (0 :: 4 :: (List.replicate d 0 ++ ((a + 2) :: L))) k' 0
    refine stepPlus_trans (stepPlus_trans h3 h4) ?_
    refine stepPlus_trans
      (c_sweep_twos (0 :: 4 :: (List.replicate d 0 ++ ((a + 2) :: L))) (k' + 1)) ?_
    exact rule_CB_zero_merge (List.replicate d 0 ++ ((a + 2) :: L)) (List.replicate (k' + 2) 4) 4

/-- Full `B -> A` shield growth on `7 :: 4^(k+1)` (`bumpHead (6 :: 4^(k+1))`, coming from `0 ::
  4^(k+1)`):
 `cfg_E (a :: L) (7 :: 4^(k+1)) ⊢⁺ cfg_C ((a + 2) :: L) (2 :: 4^(k+2))`. -/
private theorem round_DC_grow_twos_shield (L : List ℕ) (k a : ℕ) :
    (cfg_E (a :: L) (7 :: List.replicate (k + 1) 4)) [target_tm]⊢⁺
    (cfg_C ((a + 2) :: L) (2 :: List.replicate (k + 2) 4)) :=
  stepPlus_trans (c_sweep_zero_twos_growth L k 1 a)
    (rule_CB_zero_merge ((a + 2) :: L) (List.replicate (k + 2) 4) 0)

/-- Single `(0, 2 * b)` pair peel in `cfg_A`:
 `cfg_A (a0 :: L) (0 :: (2 * b) :: R) ⊢⁺ cfg_A (0^b ++ (a0 + 4) :: L) R`. -/
private theorem a_peel_zero_even_pair (L R : List ℕ) (b a0 : ℕ) :
    (cfg_A (a0 :: L) (0 :: (2 * b) :: R)) [target_tm]⊢⁺
    (cfg_A (List.replicate b 0 ++ (a0 + 4) :: L) R) :=
  a_odd_zeros_sweep L R b a0 0

/-- Bottom-Shielded `C`-Round Safety Theorem (Boundary Touch Case):
 when `cfg_C` sweeps `2 :: 0^(2 * m) ++ 4^(k+1)` to the bottom shield `4^(k+1)`,
   it safely transitions
 in `⊢⁺` to `cfg_B [] (0 :: 0^(2 * m + 3) ++ 2 :: 4^k)` without halting,
   leaving `2 :: 4^k` ready for
 `round_DC_self_heal_twos`. -/
private theorem e_sweep_safe_of_bottom_twos (m k : ℕ) :
    (cfg_C [] (2 :: List.replicate (2 * m) 0 ++ List.replicate (k + 1) 4)) [target_tm]⊢⁺
    (cfg_B [] (0 :: List.replicate (2 * m + 3) 0 ++ 2 :: List.replicate k 4)) := by
  rw [List.replicate_succ]
  exact two_round_to_B (List.replicate k 4) 2 m

/-- Bottom-Shielded `C`-Round Safety Theorem (Interior Barrier Case):
 when `cfg_C` stops at `(d + 2)` above `4^(k+1)`, it completes the round in `⊢⁺` with the entire
 `4^(k+1)` bottom shield untouched. -/
private theorem e_sweep_preserve_bottom_twos (d m k : ℕ) :
    (cfg_C [] (2 :: List.replicate (2 * m) 0 ++ (d + 2) :: List.replicate (k + 1) 4)) [target_tm]⊢⁺
    (cfg_B [] (0 :: List.replicate (2 * m + 3) 0 ++ d :: List.replicate (k + 1) 4)) :=
  two_round_to_B (List.replicate (k + 1) 4) d m

private theorem bumpHead_ne_nil (xs : List ℕ) : bumpHead xs ≠ [] := by
  cases xs <;> exact List.cons_ne_nil _ _

private theorem replicate_append_ne_nil (k x : ℕ) {ys : List ℕ} (h : ys ≠ []) :
    List.replicate k x ++ ys ≠ [] := by
  intro h_nil
  exact h (List.append_eq_nil_iff.mp h_nil).2

/-- Step-closed non-empty stack invariant for (Holdout this machine):
 `L ≠ []` in `.A`, `R ≠ []` in `.C`, and `L ≠ [] ∨ R ≠ []` in `.B` and `.E`. -/
private def ValidStack250 : StackMode → List ℕ → List ℕ → Prop
  | .A, L, _ => L ≠ []
  | .B, L, R => L ≠ [] ∨ R ≠ []
  | .C, _, R => R ≠ []
  | .E, L, R => L ≠ [] ∨ R ≠ []

private theorem init_reaches_validStack250 :
    ∃ m L R, ((init []) [target_tm]⊢⁺ evalStackCfg1 m L R) ∧ ValidStack250 m L R :=
  ⟨.B, [0], [], init_to_cfg_B, Or.inl (List.cons_ne_nil 0 [])⟩

private theorem no_A_nil_in_valid250 (R : List ℕ) : ¬ ValidStack250 .A [] R := by
  simp [ValidStack250]

private theorem no_C_nil_in_valid250 (L : List ℕ) : ¬ ValidStack250 .C L [] := by
  simp [ValidStack250]

/-- Bottom-Positive `A`-Sweep Safety Theorem:
 when `cfg_A` reaches a bottom suffix `[d + 1]` or `[0,
   d + 1]` with positive bottom digit `d + 1 ≥ 1`,
 it transitions in `⊢⁺` to a valid `ValidStack250` state without ever entering the halting state
   `cfg_E L' []`. -/
private theorem a_sweep_bottom_pos_safe (L : List ℕ) (d a0 : ℕ) :
    (∃ L' R', ((cfg_A (a0 :: L) [d + 1]) [target_tm]⊢⁺ (cfg_C L' R')) ∧ ValidStack250 .C L' R') ∧
    (∃ m' L' R', ((cfg_A (a0 :: L) [0, d + 1]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack250 m' L' R' ∧ ¬(m' = .E ∧ R' = [])) := by
  refine ⟨⟨(a0 + 1) :: L, [d], rule_A_succ (a0 :: L) [] d, List.cons_ne_nil d []⟩, ?_⟩
  have h_div : 2 * ((d + 1) / 2) + (d + 1) % 2 = d + 1 := Nat.div_add_mod (d + 1) 2
  have h_mod : (d + 1) % 2 = 0 ∨ (d + 1) % 2 = 1 := by omega
  rcases h_mod with h0 | h1
  · have hd : d + 1 = 2 * ((d + 1) / 2) := by omega
    dsimp [evalStackCfg1]
    rw [hd]
    exact ⟨.A, List.replicate ((d + 1) / 2) 0 ++ ((a0 + 4) :: L), [],
      a_peel_zero_even_pair L [] ((d + 1) / 2) a0,
      replicate_append_ne_nil ((d + 1) / 2) 0 (List.cons_ne_nil (a0 + 4) L), by decide⟩
  · have hd : d + 1 = 2 * ((d + 1) / 2) + 1 := by omega
    dsimp [evalStackCfg1]
    rw [hd]
    exact ⟨.E, List.replicate ((d + 1) / 2) 0 ++ ((a0 + 4) :: L), [0],
      stepPlus_trans (rule_A_zero (a0 :: L) [2 * ((d + 1) / 2) + 1])
        (rule_E_odd ((a0 + 2) :: L) [] ((d + 1) / 2)),
      Or.inr (List.cons_ne_nil 0 []), by decide⟩

/-- Step-closure of `ValidStack250` across all 4 separator modes, isolating `cfg_E L []`
 as the sole halting configuration. -/
private theorem validStack250_step_closed (m : StackMode) (L R : List ℕ) (h : ValidStack250 m L R) :
    (m = .E ∧ R = []) ∨
    ∃ m' L' R', ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack250 m' L' R' := by
  cases m with
  | A =>
    right
    rcases R with _ | ⟨_ | d, R'⟩
    · exact ⟨.B, bumpHead L, [], rule_A_nil L, Or.inl (bumpHead_ne_nil L)⟩
    · exact ⟨.E, bumpHead (bumpHead L), R', rule_A_zero L R',
        Or.inl (bumpHead_ne_nil (bumpHead L))⟩
    · exact ⟨.C, bumpHead L, d :: R', rule_A_succ L R' d, List.cons_ne_nil d R'⟩
  | B =>
    right
    cases L with
    | nil =>
      exact ⟨.C, [], bumpHead R, rule_B_nil R, bumpHead_ne_nil R⟩
    | cons a L' =>
      cases R with
      | nil =>
        exact ⟨.C, L', [a + 1], rule_B_cons_nil L' a, List.cons_ne_nil (a + 1) []⟩
      | cons d R' =>
        exact ⟨.C, L', (a + d + 2) :: R', rule_B_cons_cons L' R' a d,
          List.cons_ne_nil (a + d + 2) R'⟩
  | C =>
    right
    rcases L with _ | ⟨_ | _ | a, L'⟩
    · exact ⟨.E, [0], R, rule_C_nil R, Or.inl (List.cons_ne_nil 0 [])⟩
    · exact ⟨.B, L', 0 :: R, rule_C_zero L' R, Or.inr (List.cons_ne_nil 0 R)⟩
    · exact ⟨.E, bumpHead L', 0 :: R, rule_C_one L' R, Or.inl (bumpHead_ne_nil L')⟩
    · exact ⟨.C, a :: L', 0 :: R, rule_C_add_two L' R a, List.cons_ne_nil 0 R⟩
  | E =>
    cases R with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons d R' =>
      right
      have h_div : 2 * (d / 2) + d % 2 = d := Nat.div_add_mod d 2
      have h_mod : d % 2 = 0 ∨ d % 2 = 1 := by omega
      rcases h_mod with h0 | h1
      · have hd : d = 2 * (d / 2) := by omega
        dsimp [evalStackCfg1]
        rw [hd]
        exact ⟨.A, List.replicate (d / 2) 0 ++ bumpHead (bumpHead L), R',
          rule_E_even L R' (d / 2),
          replicate_append_ne_nil (d / 2) 0 (bumpHead_ne_nil (bumpHead L))⟩
      · have hd : d = 2 * (d / 2) + 1 := by omega
        dsimp [evalStackCfg1]
        rw [hd]
        exact ⟨.E, List.replicate (d / 2) 0 ++ bumpHead (bumpHead L), bumpHead R',
          rule_E_odd L R' (d / 2),
          Or.inr (bumpHead_ne_nil R')⟩

-- ============================================================================
-- Section 7D: Whole-Stack Parameterized Prefix & Barrier-Shielded Round Closure
-- ============================================================================

/-- Inductive prefix predicate for lists of `(0, 2 * (d + 1))` pairs peeled during the `A`-sweep. -/
private inductive ZeroEvenPairs : List ℕ → Prop where
  | nil : ZeroEvenPairs []
  | cons (d : ℕ) {P : List ℕ} (hP : ZeroEvenPairs P) :
      ZeroEvenPairs (0 :: (2 * (d + 1)) :: P)

/-- Inductive prefix predicate for lists of positive even digits `2 * (d + 1)` swept during the `B
  -> E` sweep. -/
private inductive EvenPosPrefix : List ℕ → Prop where
  | nil : EvenPosPrefix []
  | cons (d : ℕ) {P : List ℕ} (hP : EvenPosPrefix P) :
      EvenPosPrefix ((2 * (d + 1)) :: P)

/-- Inductive predicate for lists of even digits on `L`. -/
private inductive EvenList : List ℕ → Prop where
  | nil : EvenList []
  | cons (v : ℕ) {L : List ℕ} (hL : EvenList L) :
      EvenList ((2 * v) :: L)

/-- Non-empty list of even digits on `L` (`(2 * v) :: L` with `EvenList L`). -/
private inductive EvenNonEmptyList : List ℕ → Prop where
  | mk (v : ℕ) {L : List ℕ} (hL : EvenList L) :
      EvenNonEmptyList ((2 * v) :: L)

private theorem evenNonEmptyList_to_evenList {L : List ℕ} (hL : EvenNonEmptyList L) :
    EvenList L := by
  rcases hL with ⟨v, hL'⟩
  exact EvenList.cons v hL'

private theorem evenList_append_zeros (d : ℕ) {L : List ℕ} (hL : EvenList L) :
    EvenList (List.replicate d 0 ++ L) := by
  induction d with
  | zero => exact hL
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append]
    exact EvenList.cons 0 ih

private theorem evenNonEmptyList_append_zeros_four (d : ℕ) {L : List ℕ} (hL : EvenList L) :
    EvenNonEmptyList (List.replicate d 0 ++ 4 :: L) := by
  cases d with
  | zero =>
    exact EvenNonEmptyList.mk 2 hL
  | succ d =>
    rw [List.replicate_succ, List.cons_append]
    exact EvenNonEmptyList.mk 0 (evenList_append_zeros d (EvenList.cons 2 hL))

private theorem evenList_zeroTwoRun (k : ℕ) {L : List ℕ} (hL : EvenList L) :
    EvenList (zeroTwoRun k L) := by
  induction k with
  | zero => exact hL
  | succ k ih =>
    exact EvenList.cons 0 (EvenList.cons 1 ih)

private theorem evenNonEmptyList_zeroTwoRun_succ (k : ℕ) :
    EvenNonEmptyList (zeroTwoRun (k + 1) []) :=
  EvenNonEmptyList.mk 0 (EvenList.cons 1 (evenList_zeroTwoRun k EvenList.nil))

/-- By induction on `ZeroEvenPairs P`, `cfg_A` peels an arbitrary prefix `P` of `(0, 2 * (d + 1))`
  pairs
 onto `L`, maintaining `0` at the head of `L` and `EvenNonEmptyList` on the tail of `L`. -/
private theorem a_peel_zeroEvenPairs_all {P : List ℕ} (hP : ZeroEvenPairs P)
    {L : List ℕ} (hL : EvenNonEmptyList L) (R : List ℕ) :
    ∃ L', EvenNonEmptyList L' ∧
      ((cfg_A (0 :: L) (P ++ R)) [target_tm]⊢* (cfg_A (0 :: L') R)) := by
  induction hP generalizing L with
  | nil =>
    exact ⟨L, hL, 0, rfl⟩
  | @cons d P' hP' ih =>
    have h_step : (cfg_A (0 :: L) (0 :: (2 * (d + 1)) :: (P' ++ R))) [target_tm]⊢⁺
        (cfg_A (0 :: (List.replicate d 0 ++ 4 :: L)) (P' ++ R)) := by
      simpa [List.replicate_succ, List.cons_append] using
        a_peel_zero_even_pair L (P' ++ R) (d + 1) 0
    have hL_next : EvenNonEmptyList (List.replicate d 0 ++ 4 :: L) :=
      evenNonEmptyList_append_zeros_four d (evenNonEmptyList_to_evenList hL)
    rcases ih hL_next with ⟨L', hL', h_rest⟩
    exact ⟨L', hL', stepStar_trans (stepPlus_stepStar h_step) h_rest⟩

/-- Simultaneous `C`-sweep drainage of any `EvenList L` onto `R` without touching the suffix `R`. -/
private theorem c_drain_evenList_pair {L : List ℕ} (hL : EvenList L) :
    (∀ (d : ℕ) (R : List ℕ), ∃ R_out, R_out ≠ [] ∧
      ((cfg_C L (d :: R)) [target_tm]⊢⁺ (cfg_E [0] (R_out ++ R)))) ∧
    (∀ (R : List ℕ), ∃ R_out, R_out ≠ [] ∧
      ((cfg_C (0 :: L) R) [target_tm]⊢⁺ (cfg_E [0] (R_out ++ R)))) := by
  induction hL with
  | nil =>
    refine ⟨fun d R => ⟨[d], List.cons_ne_nil d [], rule_C_nil (d :: R)⟩, fun R => ?_⟩
    have h1 : (cfg_C [0] R) [target_tm]⊢⁺ (cfg_B [] (0 :: R)) := rule_C_zero [] R
    have h2 : (cfg_B [] (0 :: R)) [target_tm]⊢⁺ (cfg_C [] (1 :: R)) := rule_B_nil (0 :: R)
    have h3 : (cfg_C [] (1 :: R)) [target_tm]⊢⁺ (cfg_E [0] (1 :: R)) := rule_C_nil (1 :: R)
    exact ⟨[1], List.cons_ne_nil 1 [], stepPlus_trans (stepPlus_trans h1 h2) h3⟩
  | @cons v L_tail hL ih =>
    refine ⟨fun d R => ?_, fun R => ?_⟩
    · have h_sub : (cfg_C ((2 * v) :: L_tail) (d :: R)) [target_tm]⊢*
          (cfg_C (0 :: L_tail) (List.replicate v 0 ++ d :: R)) := by
        simpa using rule_C_sub_two_all L_tail (d :: R) 0 v
      rcases ih.2 (List.replicate v 0 ++ d :: R) with ⟨R_out, hne, h_rest⟩
      refine ⟨R_out ++ List.replicate v 0 ++ [d], ?_, ?_⟩
      · intro h_nil
        have h1 := (List.append_eq_nil_iff.mp h_nil).1
        exact hne (List.append_eq_nil_iff.mp h1).1
      · simpa [List.append_assoc] using stepStar_stepPlus_stepPlus h_sub h_rest
    · have h_merge : (cfg_C (0 :: (2 * v) :: L_tail) R) [target_tm]⊢⁺
          (cfg_C L_tail ((2 * v + 2) :: R)) :=
        rule_CB_zero_merge L_tail R (2 * v)
      rcases ih.1 (2 * v + 2) R with ⟨R_out, hne, h_rest⟩
      exact ⟨R_out, hne, stepPlus_trans h_merge h_rest⟩

/-- Barrier bounce and full `C`-drainage: when `cfg_A` reaches a barrier `(d + 2) :: R_shield`
 with `0 :: L` on the left stack (`EvenNonEmptyList L`), it bounces at `d + 2` into `cfg_C`
 and drains `L` to `cfg_E [0] (R_prefix ++ d :: R_shield)` without touching `R_shield`. -/
private theorem a_barrier_bounce_and_drain (R_shield : List ℕ) (d : ℕ)
    {L : List ℕ} (hL : EvenNonEmptyList L) :
    ∃ R_prefix, R_prefix ≠ [] ∧
      ((cfg_A (0 :: L) ((d + 2) :: R_shield)) [target_tm]⊢⁺
        (cfg_E [0] (R_prefix ++ d :: R_shield))) := by
  rcases hL with @⟨v, L_tail, hL_tail⟩
  have h_bounce : (cfg_A (0 :: (2 * v) :: L_tail) ((d + 2) :: R_shield)) [target_tm]⊢⁺
      (cfg_C ((2 * (v + 2)) :: L_tail) (d :: R_shield)) := by
    have h_a := a_even_round_contract L_tail R_shield d 0 (2 * v)
    have h_eq : 4 * 0 + 2 * v + 4 = 2 * (v + 2) := by omega
    rw [h_eq] at h_a
    exact h_a
  have h_sub : (cfg_C ((2 * (v + 2)) :: L_tail) (d :: R_shield)) [target_tm]⊢*
      (cfg_C (0 :: L_tail) (List.replicate (v + 2) 0 ++ d :: R_shield)) := by
    simpa using rule_C_sub_two_all L_tail (d :: R_shield) 0 (v + 2)
  rcases (c_drain_evenList_pair hL_tail).2 (List.replicate (v + 2) 0 ++ d :: R_shield) with
    ⟨R_out, hne, h_drain⟩
  refine ⟨R_out ++ List.replicate (v + 2) 0, ?_, ?_⟩
  · intro h_nil
    exact hne (List.append_eq_nil_iff.mp h_nil).1
  · have h_all := stepPlus_trans h_bounce (stepStar_stepPlus_stepPlus h_sub h_drain)
    simpa [List.append_assoc] using h_all

/-- Whole-Stack Barrier-Shielded Round Closure Theorem (`ZeroEvenPairs` Prefix + Countdown Barrier
  + `4^(k+1)` Shield):
 peeling an arbitrary prefix `P` of `(0,
   2 * (d + 1))` pairs above `(d + 2) :: 4^(k+1)` stops at `(d + 2)`
 and transitions in `⊢⁺` to `cfg_E [0] (R_prefix ++ d :: 4^(k+1))` (and via
   `e_sweep_preserve_bottom_twos`
 on even zero-runs), leaving the entire bottom `List.replicate (k + 1) 4` shield 100% intact. -/
private theorem full_round_zeroEvenPairs_barrier_preserves_shield {P : List ℕ} (hP : ZeroEvenPairs
  P)
    (d k : ℕ) :
    (∃ R_prefix, R_prefix ≠ [] ∧
      ((cfg_A (0 :: zeroTwoRun (k + 1) []) (P ++ (d + 2) :: List.replicate (k + 1) 4)) [target_tm]⊢⁺
        (cfg_E [0] (R_prefix ++ d :: List.replicate (k + 1) 4)))) ∧
    (∃ R_prefix, R_prefix ≠ [] ∧
      ((cfg_C [] (2 :: (P ++ (d + 2) :: List.replicate (k + 1) 4))) [target_tm]⊢⁺
        (cfg_E [0] (R_prefix ++ d :: List.replicate (k + 1) 4)))) ∧
    ((cfg_C [] (2 :: List.replicate (2 * k) 0 ++ (d + 2) :: List.replicate (k + 1) 4)) [target_tm]⊢⁺
      (cfg_E [0] (1 :: List.replicate (2 * k + 3) 0 ++ d :: List.replicate (k + 1) 4))) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases a_peel_zeroEvenPairs_all hP (evenNonEmptyList_zeroTwoRun_succ k)
        ((d + 2) :: List.replicate (k + 1) 4) with ⟨L', hL', h_peel⟩
    rcases a_barrier_bounce_and_drain (List.replicate (k + 1) 4) d hL' with
      ⟨R_prefix, hne, h_bounce⟩
    exact ⟨R_prefix, hne, stepStar_stepPlus_stepPlus h_peel h_bounce⟩
  · have h_start : (cfg_C [] (2 :: (P ++ (d + 2) :: List.replicate (k + 1) 4))) [target_tm]⊢⁺
        (cfg_A (0 :: [2]) (P ++ (d + 2) :: List.replicate (k + 1) 4)) := by
      refine stepPlus_trans (rule_C_nil (2 :: (P ++ (d + 2) :: List.replicate (k + 1) 4))) ?_
      simpa [bumpHead] using rule_E_even [0] (P ++ (d + 2) :: List.replicate (k + 1) 4) 1
    rcases a_peel_zeroEvenPairs_all hP (EvenNonEmptyList.mk 1 EvenList.nil)
        ((d + 2) :: List.replicate (k + 1) 4) with ⟨L', hL', h_peel⟩
    rcases a_barrier_bounce_and_drain (List.replicate (k + 1) 4) d hL' with
      ⟨R_prefix, hne, h_bounce⟩
    exact ⟨R_prefix, hne, stepPlus_trans h_start (stepStar_stepPlus_stepPlus h_peel h_bounce)⟩
  · have h_e := e_sweep_preserve_bottom_twos d k k
    have h_b : (cfg_B [] (0 :: List.replicate (2 * k + 3) 0 ++ d :: List.replicate (k + 1) 4))
        [target_tm]⊢⁺
        (cfg_E [0] (1 :: List.replicate (2 * k + 3) 0 ++ d :: List.replicate (k + 1) 4)) :=
      stepPlus_trans
        (rule_B_nil (0 :: List.replicate (2 * k + 3) 0 ++ d :: List.replicate (k + 1) 4))
        (rule_C_nil (1 :: List.replicate (2 * k + 3) 0 ++ d :: List.replicate (k + 1) 4))
    exact stepPlus_trans h_e h_b

/-- By induction on `EvenPosPrefix P`, `cfg_E` sweeps any positive-even prefix `P` above `R_tail`
 onto `L`, maintaining `0` at the head of `L`. -/
private theorem e_sweep_evenPosPrefix {P : List ℕ} (hP : EvenPosPrefix P) (L R_tail : List ℕ) :
    ∃ L_prefix,
      (cfg_E (0 :: L) (bumpHead (P ++ R_tail))) [target_tm]⊢*
      (cfg_E (0 :: (L_prefix ++ L)) (bumpHead R_tail)) := by
  induction hP generalizing L with
  | nil =>
    exact ⟨[], 0, rfl⟩
  | @cons d P' hP' ih =>
    have h_step : (cfg_E (0 :: L) ((2 * (d + 1) + 1) :: (P' ++ R_tail))) [target_tm]⊢⁺
        (cfg_E (0 :: (List.replicate d 0 ++ 2 :: L)) (bumpHead (P' ++ R_tail))) := by
      simpa [List.replicate_succ, List.cons_append, bumpHead] using
        rule_E_odd (0 :: L) (P' ++ R_tail) (d + 1)
    rcases ih (List.replicate d 0 ++ 2 :: L) with ⟨L_pre, h_rest⟩
    refine ⟨L_pre ++ List.replicate d 0 ++ [2], ?_⟩
    have h_all := stepStar_trans (stepPlus_stepStar h_step) h_rest
    simpa [List.append_assoc, bumpHead] using h_all

/-- Whole-Stack `B -> E` Positive-Even Prefix + Bottom Shield Sweep (`d_sweep_evenPosPrefix_all`):
 for any `EvenPosPrefix P` above `4 :: List.replicate k 4` (`bumpHead = 5 :: List.replicate k 4`),
 `cfg_E` sweeps `P` and the bottom `4^(k+1)` shield onto `L`, landing on
 `cfg_A (2 :: zeroTwoRun (k + 1) (L_prefix ++ L)) []` and reconstructing `4^(k+2)` in `cfg_C`. -/
private theorem d_sweep_evenPosPrefix_all {P : List ℕ} (hP : EvenPosPrefix P) (L : List ℕ) (k : ℕ) :
    ∃ L_prefix,
      ((cfg_E (0 :: L) (bumpHead (P ++ 4 :: List.replicate k 4))) [target_tm]⊢⁺
        (cfg_A (2 :: zeroTwoRun (k + 1) (L_prefix ++ L)) [])) ∧
      ((cfg_E (0 :: L) (bumpHead (P ++ 4 :: List.replicate k 4))) [target_tm]⊢⁺
        (cfg_C (L_prefix ++ L) (List.replicate (k + 2) 4))) := by
  rcases e_sweep_evenPosPrefix hP L (4 :: List.replicate k 4) with ⟨L_prefix, h_pre⟩
  have h_twos : (cfg_E (0 :: (L_prefix ++ L)) (5 :: List.replicate k 4)) [target_tm]⊢⁺
      (cfg_A (2 :: zeroTwoRun (k + 1) (L_prefix ++ L)) []) := by
    simpa [zeroTwoRun] using d_sweep_twos (L_prefix ++ L) k 0
  have h_to_A : (cfg_E (0 :: L) (bumpHead (P ++ 4 :: List.replicate k 4))) [target_tm]⊢⁺
      (cfg_A (2 :: zeroTwoRun (k + 1) (L_prefix ++ L)) []) :=
    stepStar_stepPlus_stepPlus h_pre h_twos
  exact ⟨L_prefix, h_to_A, stepPlus_trans h_to_A (c_sweep_twos (L_prefix ++ L) (k + 1))⟩

-- ============================================================================
-- Section 7E: Multi-Round Self-Healing & 3-Stage Shield-Growth Closures
-- ============================================================================

private theorem evenList_append {L1 L2 : List ℕ} (h1 : EvenList L1) (h2 : EvenList L2) :
    EvenList (L1 ++ L2) := by
  induction h1 with
  | nil => exact h2
  | cons v _ ih =>
    rw [List.cons_append]
    exact EvenList.cons v ih

private theorem evenPosPrefix_append {P1 P2 : List ℕ} (h1 : EvenPosPrefix P1) (h2 : EvenPosPrefix
  P2) :
    EvenPosPrefix (P1 ++ P2) := by
  induction h1 with
  | nil => exact h2
  | cons d _ ih =>
    rw [List.cons_append]
    exact EvenPosPrefix.cons d ih

private theorem evenPosPrefix_replicate_four (k : ℕ) :
    EvenPosPrefix (List.replicate k 4) := by
  induction k with
  | zero => exact EvenPosPrefix.nil
  | succ k ih =>
    rw [List.replicate_succ]
    exact EvenPosPrefix.cons 1 ih

private theorem zeroEvenPairs_append {P1 P2 : List ℕ} (h1 : ZeroEvenPairs P1) (h2 : ZeroEvenPairs
  P2) :
    ZeroEvenPairs (P1 ++ P2) := by
  induction h1 with
  | nil => exact h2
  | cons d _ ih =>
    rw [List.cons_append, List.cons_append]
    exact ZeroEvenPairs.cons d ih

private theorem evenNonEmptyList_append_zeros_two (d : ℕ) {L : List ℕ} (hL : EvenList L) :
    EvenNonEmptyList (List.replicate d 0 ++ 2 :: L) := by
  cases d with
  | zero =>
    exact EvenNonEmptyList.mk 1 hL
  | succ d =>
    rw [List.replicate_succ, List.cons_append]
    exact EvenNonEmptyList.mk 0 (evenList_append_zeros d (EvenList.cons 1 hL))

/-- Strengthened `E`-sweep over any `EvenPosPrefix P`: produces an `EvenList L_prefix` on `L`. -/
private theorem e_sweep_evenPosPrefix_evenList {P : List ℕ} (hP : EvenPosPrefix P) (L R_tail : List
  ℕ) :
    ∃ L_prefix, EvenList L_prefix ∧
      ((cfg_E (0 :: L) (bumpHead (P ++ R_tail))) [target_tm]⊢*
        (cfg_E (0 :: (L_prefix ++ L)) (bumpHead R_tail))) := by
  induction hP generalizing L with
  | nil =>
    exact ⟨[], EvenList.nil, 0, rfl⟩
  | @cons d P' hP' ih =>
    have h_step : (cfg_E (0 :: L) ((2 * (d + 1) + 1) :: (P' ++ R_tail))) [target_tm]⊢⁺
        (cfg_E (0 :: (List.replicate d 0 ++ 2 :: L)) (bumpHead (P' ++ R_tail))) := by
      simpa [List.replicate_succ, List.cons_append, bumpHead] using
        rule_E_odd (0 :: L) (P' ++ R_tail) (d + 1)
    rcases ih (List.replicate d 0 ++ 2 :: L) with ⟨L_pre, hL_pre, h_rest⟩
    refine ⟨L_pre ++ (List.replicate d 0 ++ [2]),
      evenList_append hL_pre (evenList_append_zeros d (EvenList.cons 1 EvenList.nil)), ?_⟩
    have h_all := stepStar_trans (stepPlus_stepStar h_step) h_rest
    simpa [List.append_assoc, bumpHead] using h_all

/-- Shield-preserving `C`-drainage of any `EvenNonEmptyList L`: drains `L` onto `R_shield`
 without modifying `R_shield`, landing at `cfg_E [0] (R_prefix ++ R_shield)` with
 `R_prefix ≠ []` and `ValidStack250`. -/
private theorem c_drain_evenNonEmptyList_shield (R_shield : List ℕ)
    {L : List ℕ} (hL : EvenNonEmptyList L) :
    ∃ R_prefix, R_prefix ≠ [] ∧
      ((cfg_C L R_shield) [target_tm]⊢⁺ (cfg_E [0] (R_prefix ++ R_shield))) ∧
      ValidStack250 .E [0] (R_prefix ++ R_shield) := by
  rcases hL with @⟨v, L_tail, hL_tail⟩
  have h_sub : (cfg_C ((2 * v) :: L_tail) R_shield) [target_tm]⊢*
      (cfg_C (0 :: L_tail) (List.replicate v 0 ++ R_shield)) := by
    simpa using rule_C_sub_two_all L_tail R_shield 0 v
  rcases (c_drain_evenList_pair hL_tail).2 (List.replicate v 0 ++ R_shield) with
    ⟨R_out, hne, h_drain⟩
  refine ⟨R_out ++ List.replicate v 0, ?_, ?_, Or.inl (List.cons_ne_nil 0 [])⟩
  · intro h_nil
    exact hne (List.append_eq_nil_iff.mp h_nil).1
  · simpa [List.append_assoc] using stepStar_stepPlus_stepPlus h_sub h_drain

/-- Whole-Round Self-Healing Closure (`full_round_DC_self_heal_and_drain`):
 for any `EvenPosPrefix P` above a damaged `2 :: 4^(k+1)` bottom shield, a full
 `E -> A -> B -> C -> E` sweep heals `2 :: 4^(k+1)` into an intact `4^(k+2)` bottom shield
 and drains the left stack to `cfg_E [0] (R_prefix ++ 4^(k+2))` with `R_prefix ≠ []`. -/
private theorem full_round_DC_self_heal_and_drain {P : List ℕ} (hP : EvenPosPrefix P) (k : ℕ) :
    ∃ R_prefix, R_prefix ≠ [] ∧
      ((cfg_E [0] (bumpHead (P ++ 2 :: List.replicate (k + 1) 4))) [target_tm]⊢⁺
        (cfg_E [0] (R_prefix ++ List.replicate (k + 2) 4))) ∧
      ValidStack250 .E [0] (R_prefix ++ List.replicate (k + 2) 4) := by
  rcases e_sweep_evenPosPrefix_evenList hP [] (2 :: List.replicate (k + 1) 4) with
    ⟨L_prefix, hL_prefix, h_sweep⟩
  rw [List.append_nil] at h_sweep
  have h_heal : (cfg_E (0 :: L_prefix) (3 :: List.replicate (k + 1) 4)) [target_tm]⊢⁺
      (cfg_C (2 :: L_prefix) (List.replicate (k + 2) 4)) :=
    round_DC_self_heal_twos L_prefix k 0
  rcases c_drain_evenNonEmptyList_shield (List.replicate (k + 2) 4)
      (EvenNonEmptyList.mk 1 hL_prefix) with ⟨R_prefix, hne, h_drain, hvalid⟩
  exact ⟨R_prefix, hne,
    stepStar_stepPlus_stepPlus h_sweep (stepPlus_trans h_heal h_drain), hvalid⟩

/-- Whole-Round Direct Shield Growth (`full_round_DC_direct_growth_and_drain`):
 for any `EvenPosPrefix P` above `(2 * (x + 2)) :: 4^(k+1)`, a full `E -> A -> B -> C -> E`
 round grows the bottom shield to `4^(k+2)` and drains `L` back to `cfg_E [0] (R_prefix ++
   4^(k+2))`. -/
private theorem full_round_DC_direct_growth_and_drain {P : List ℕ} (hP : EvenPosPrefix P) (k x : ℕ)
  :
    ∃ R_prefix, R_prefix ≠ [] ∧
      ((cfg_E [0] (bumpHead (P ++ (2 * (x + 2)) :: List.replicate (k + 1) 4))) [target_tm]⊢⁺
        (cfg_E [0] (R_prefix ++ List.replicate (k + 2) 4))) ∧
      ValidStack250 .E [0] (R_prefix ++ List.replicate (k + 2) 4) := by
  rcases e_sweep_evenPosPrefix_evenList hP [] ((2 * (x + 2)) :: List.replicate (k + 1) 4) with
    ⟨L_prefix, hL_prefix, h_sweep⟩
  rw [List.append_nil] at h_sweep
  have h_grow : (cfg_E (0 :: L_prefix) ((2 * (x + 2) + 1) :: List.replicate (k + 1) 4))
    [target_tm]⊢⁺
      (cfg_C (0 :: (List.replicate x 0 ++ (2 :: L_prefix))) (List.replicate (k + 2) 4)) :=
    c_sweep_zero_twos_growth L_prefix k x 0
  have hL_all : EvenNonEmptyList (0 :: (List.replicate x 0 ++ (2 :: L_prefix))) :=
    EvenNonEmptyList.mk 0 (evenList_append_zeros x (EvenList.cons 1 hL_prefix))
  rcases c_drain_evenNonEmptyList_shield (List.replicate (k + 2) 4) hL_all with
    ⟨R_prefix, hne, h_drain, hvalid⟩
  exact ⟨R_prefix, hne,
    stepStar_stepPlus_stepPlus h_sweep (stepPlus_trans h_grow h_drain), hvalid⟩

/-- Whole-Round 3-Stage Shield-Growth & Self-Healing Closure (`full_round_DC_grow_and_shield_safe`):
 couples arbitrary `EvenPosPrefix` prefixes with all three stages of the bottom shield growth cycle
 (`(2*(d+1)) :: 0 :: 4^(k+1) ↦ 6 :: 4^(k+1) ↦ 2 :: 4^(k+2) ↦ 4^(k+3)`), returning to `cfg_E [0] _`
 with a non-empty prefix and `ValidStack250` at every stage. -/
private theorem full_round_DC_grow_and_shield_safe
    {P1 P2 P3 : List ℕ} (hP1 : EvenPosPrefix P1) (hP2 : EvenPosPrefix P2) (hP3 : EvenPosPrefix P3)
    (d k : ℕ) :
    (∃ R1, R1 ≠ [] ∧
      ((cfg_E [0] (bumpHead (P1 ++ (2 * (d + 1)) :: 0 :: List.replicate (k + 1) 4))) [target_tm]⊢⁺
        (cfg_E [0] (R1 ++ 6 :: List.replicate (k + 1) 4))) ∧
      ValidStack250 .E [0] (R1 ++ 6 :: List.replicate (k + 1) 4)) ∧
    (∃ R2, R2 ≠ [] ∧
      ((cfg_E [0] (bumpHead (P2 ++ 6 :: List.replicate (k + 1) 4))) [target_tm]⊢⁺
        (cfg_E [0] (R2 ++ 2 :: List.replicate (k + 2) 4))) ∧
      ValidStack250 .E [0] (R2 ++ 2 :: List.replicate (k + 2) 4)) ∧
    (∃ R3, R3 ≠ [] ∧
      ((cfg_E [0] (bumpHead (P3 ++ 2 :: List.replicate (k + 2) 4))) [target_tm]⊢⁺
        (cfg_E [0] (R3 ++ List.replicate (k + 3) 4))) ∧
      ValidStack250 .E [0] (R3 ++ List.replicate (k + 3) 4)) := by
  refine ⟨?_, ?_, full_round_DC_self_heal_and_drain hP3 (k + 1)⟩
  · rcases e_sweep_evenPosPrefix_evenList hP1 []
        ((2 * (d + 1)) :: 0 :: List.replicate (k + 1) 4) with ⟨L1, hL1, h_sweep1⟩
    rw [List.append_nil] at h_sweep1
    have h_st1 : (cfg_E (0 :: L1) ((2 * (d + 1) + 1) :: 0 :: List.replicate (k + 1) 4))
      [target_tm]⊢⁺
        (cfg_C (List.replicate d 0 ++ (2 :: L1)) (6 :: List.replicate (k + 1) 4)) :=
      round_DC_stage1_zero_twos_to_six L1 d k 0
    rcases c_drain_evenNonEmptyList_shield (6 :: List.replicate (k + 1) 4)
        (evenNonEmptyList_append_zeros_two d hL1) with ⟨R1, hne1, h_drain1, hvalid1⟩
    exact ⟨R1, hne1, stepStar_stepPlus_stepPlus h_sweep1 (stepPlus_trans h_st1 h_drain1), hvalid1⟩
  · rcases e_sweep_evenPosPrefix_evenList hP2 [] (6 :: List.replicate (k + 1) 4) with
      ⟨L2, hL2, h_sweep2⟩
    rw [List.append_nil] at h_sweep2
    have h_st2 : (cfg_E (0 :: L2) (7 :: List.replicate (k + 1) 4)) [target_tm]⊢⁺
        (cfg_C (2 :: L2) (2 :: List.replicate (k + 2) 4)) :=
      round_DC_grow_twos_shield L2 k 0
    rcases c_drain_evenNonEmptyList_shield (2 :: List.replicate (k + 2) 4)
        (EvenNonEmptyList.mk 1 hL2) with ⟨R2, hne2, h_drain2, hvalid2⟩
    exact ⟨R2, hne2, stepStar_stepPlus_stepPlus h_sweep2 (stepPlus_trans h_st2 h_drain2), hvalid2⟩

/-- Multi-Round Quadratic Barrier Countdown & Boundary-Touch Shield Safety
  (`multi_round_quadratic_barrier_shield_loop`):
 1. Across `n + 1` consecutive rounds, an interior barrier `d + 2 * (n + 1)` above `4^(k+1)`
 counts down in `⊢⁺` to `d` while growing the zero-run from `2 * m` to `2 * (m + n + 1)` and
 preserving `4^(k+1)` intact (`ValidStack250`).
 2. When a `2 :: 0^(2*m)` sweep touches the `4^(k+1)` shield directly, it safely transitions
 to `cfg_E [0] (1 :: 0^(2*m+3) ++ 2 :: 4^k)` (`ValidStack250`),
   priming `2 :: 4^k` for self-healing. -/
private theorem multi_round_quadratic_barrier_shield_loop (d m n k : ℕ) :
    (((cfg_C [] (4 :: List.replicate (2 * m) 0 ++ (d + 2 * (n + 1)) :: List.replicate (k + 1) 4))
        [target_tm]⊢⁺
      (cfg_C [] (4 :: List.replicate (2 * (m + n + 1)) 0 ++ d :: List.replicate (k + 1) 4))) ∧
      ValidStack250 .C []
        (4 :: List.replicate (2 * (m + n + 1)) 0 ++ d :: List.replicate (k + 1) 4)) ∧
    (((cfg_C [] (2 :: List.replicate (2 * m) 0 ++ List.replicate (k + 1) 4)) [target_tm]⊢⁺
      (cfg_E [0] (1 :: List.replicate (2 * m + 3) 0 ++ 2 :: List.replicate k 4))) ∧
      ValidStack250 .E [0] (1 :: List.replicate (2 * m + 3) 0 ++ 2 :: List.replicate k 4)) := by
  refine ⟨⟨?_, List.cons_ne_nil _ _⟩, ⟨?_, Or.inl (List.cons_ne_nil 0 [])⟩⟩
  · have h_loop := quadratic_round_loop (List.replicate (k + 1) 4) (d + 2) m n
    have h_eq1 : (d + 2) + 2 * n = d + 2 * (n + 1) := by omega
    rw [h_eq1] at h_loop
    exact stepStar_stepPlus_stepPlus h_loop
      (quadratic_round_step (List.replicate (k + 1) 4) d (m + n))
  · exact stepPlus_trans (e_sweep_safe_of_bottom_twos m k)
      (stepPlus_trans
        (rule_B_nil (0 :: List.replicate (2 * m + 3) 0 ++ 2 :: List.replicate k 4))
        (rule_C_nil (1 :: List.replicate (2 * m + 3) 0 ++ 2 :: List.replicate k 4)))

/-- Direct 2-step halting from `cfg_A L [0]` when a `0` reaches the bottom of `R` in Mode `A`:
 `cfg_A L [0] ⊢⁺ cfg_E (bumpHead (bumpHead L)) [] ⊢⁺ cfg_Halt_E_nil (bumpHead (bumpHead L))`. -/
private theorem a_zero_bottom_halts (L : List ℕ) :
    ((cfg_A L [0]) [target_tm]⊢⁺ (cfg_Halt_E_nil (bumpHead (bumpHead L)))) ∧
    (step target_tm (cfg_Halt_E_nil (bumpHead (bumpHead L)))).isNone := by
  obtain ⟨hhalt, hnone⟩ := rule_E_nil (bumpHead (bumpHead L))
  exact ⟨stepPlus_trans (rule_A_zero L []) hhalt, hnone⟩

/-- Infinite family of 2-block `cfg_E L [2 * k, 0]` configurations satisfying `ValidStack250`
 that erode the top `2 * k` block into `cfg_A ... [0]` and halt via `rule_E_nil`. -/
private theorem d_even_zero_bottom_halts (k : ℕ) (L : List ℕ) :
    ((cfg_E L [2 * k, 0]) [target_tm]⊢⁺
      (cfg_Halt_E_nil (bumpHead (bumpHead (List.replicate k 0 ++ bumpHead (bumpHead L)))))) ∧
    (step target_tm
      (cfg_Halt_E_nil (bumpHead (bumpHead (List.replicate k 0 ++ bumpHead (bumpHead L)))))).isNone ∧
    ValidStack250 .E L [2 * k, 0] := by
  obtain ⟨ha, hnone⟩ := a_zero_bottom_halts (List.replicate k 0 ++ bumpHead (bumpHead L))
  exact ⟨stepPlus_trans (rule_E_even L [0] k) ha, hnone, Or.inr (List.cons_ne_nil _ _)⟩

/-- Alias for `d_even_zero_bottom_halts` under `E`-mode naming. -/
private theorem e_even_zero_bottom_halts (k : ℕ) (L : List ℕ) :
    ((cfg_E L [2 * k, 0]) [target_tm]⊢⁺
      (cfg_Halt_E_nil (bumpHead (bumpHead (List.replicate k 0 ++ bumpHead (bumpHead L)))))) ∧
    (step target_tm
      (cfg_Halt_E_nil (bumpHead (bumpHead (List.replicate k 0 ++ bumpHead (bumpHead L)))))).isNone ∧
    ValidStack250 .E L [2 * k, 0] :=
  d_even_zero_bottom_halts k L

/-- Explicit multi-round boundary-erosion counterexample (`counterexample_A_two_erodes_and_halts`):
 when a damaged singleton `[2]` bottom block (produced by eroding a singleton `[4]` shield at `k =
   0`
 in `multi_round_quadratic_barrier_shield_loop`) is hit in `cfg_A [0, 1] [2]` before self-healing,
 it erodes `[2] ↦ [1] ↦ [0]`, drains `[5]` to `cfg_E [0] [0, 0, 0, 0]`,
   sweeps the zero-pairs in `cfg_A`,
 and halts at `cfg_Halt_E_nil [8]`. -/
private theorem counterexample_A_two_erodes_and_halts :
    ((cfg_A [0, 1] [2]) [target_tm]⊢⁺ (cfg_Halt_E_nil [8])) ∧
    (step target_tm (cfg_Halt_E_nil [8])).isNone ∧
    ValidStack250 .A [0, 1] [2] := by
  have h1 : (cfg_A [0, 1] [2]) [target_tm]⊢⁺ (cfg_C [1, 1] [1]) :=
    rule_A_succ [0, 1] [] 1
  have h2 : (cfg_C [1, 1] [1]) [target_tm]⊢⁺ (cfg_E [2] [0, 1]) :=
    rule_C_one [1] [1]
  have h3 : (cfg_E [2] [0, 1]) [target_tm]⊢⁺ (cfg_A [4] [1]) :=
    rule_E_even [2] [1] 0
  have h4 : (cfg_A [4] [1]) [target_tm]⊢⁺ (cfg_C [5] [0]) :=
    rule_A_succ [4] [] 0
  have h5 : (cfg_C [5] [0]) [target_tm]⊢* (cfg_C [1] [0, 0, 0]) :=
    rule_C_sub_two_all [] [0] 1 2
  have h6 : (cfg_C [1] [0, 0, 0]) [target_tm]⊢⁺ (cfg_E [0] [0, 0, 0, 0]) :=
    rule_C_one [] [0, 0, 0]
  have h7 : (cfg_E [0] [0, 0, 0, 0]) [target_tm]⊢⁺ (cfg_A [2] [0, 0, 0]) :=
    rule_E_even [0] [0, 0, 0] 0
  have h8 : (cfg_A [2] [0, 0, 0]) [target_tm]⊢⁺ (cfg_A [6] [0]) :=
    rule_AE_zero_pair [] [0] 2
  obtain ⟨h9, hnone⟩ := a_zero_bottom_halts [6]
  exact ⟨stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3
    (stepPlus_trans h4 (stepStar_stepPlus_stepPlus h5
      (stepPlus_trans h6 (stepPlus_trans h7 (stepPlus_trans h8 h9))))))),
    hnone, List.cons_ne_nil 0 [1]⟩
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
  refine ⟨[.A, .B, .C, .E], by decide, ?_⟩
  intro m; cases m <;> simp

private theorem audit_modes_valid : IsValidStackModes encLeft1 encRight1 evalStackCfg1 := by
  intro m; cases m with
  | A => exact ⟨A, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | B => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | C => exact ⟨C, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | E => exact ⟨E, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩


-- ============================================================================
-- Pair-Stack (`List (ℕ × ℕ)`) Lift of 1-Digit Stack System (`maxSep = 1`)
-- ============================================================================

private def encLeft (L : List (ℕ × ℕ)) : ListBlank (Fin 2) := encLeft1 (L.map Prod.fst)
private def encRight (R : List (ℕ × ℕ)) : ListBlank (Fin 2) := encRight1 (R.map Prod.fst)

private def evalStackCfg (m : StackMode) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  evalStackCfg1 m (L.map Prod.fst) (R.map Prod.fst)

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List ℕ),
      ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a) := by
  have h1 := init_to_cfg_B
  have h2 := stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar (rule_B_cons_nil [] 0))
  have h3 := stepPlus_stepStar_stepPlus h2 (stepPlus_stepStar (rule_C_nil [1]))
  have h4 := stepPlus_stepStar_stepPlus h3 (stepPlus_stepStar (rule_E_odd [0] [] 0))
  have h5 := stepPlus_stepStar_stepPlus h4 (stepPlus_stepStar (rule_E_even [2] [] 0))
  have h6 := stepPlus_stepStar_stepPlus h5 (stepPlus_stepStar (rule_A_nil [4]))
  have h7 := stepPlus_stepStar_stepPlus h6 (stepPlus_stepStar (rule_B_cons_nil [] 5))
  have h8 := stepPlus_stepStar_stepPlus h7 (stepPlus_stepStar (rule_C_nil [6]))
  have h9 := stepPlus_stepStar_stepPlus h8 (stepPlus_stepStar (rule_E_even [0] [] 3))
  exact ⟨.A, [0, 0, 0, 2], [], h9, by simp, ⟨2, by simp⟩⟩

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
  Or.inl ⟨.C, .B, 0, id, fun R => 0 :: R,
    fun s => by simp, fun z L R => rule_C_zero (z :: L) R⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  Stack.HasStackReduction.of_oneDigit target_tm StackMode encLeft1 encRight1 evalStackCfg1
    IsInStackSystem1 ⟨ rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_finite, audit_modes_valid,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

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

end BusyBeaver.M_1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RFHHH_1LE1RA
