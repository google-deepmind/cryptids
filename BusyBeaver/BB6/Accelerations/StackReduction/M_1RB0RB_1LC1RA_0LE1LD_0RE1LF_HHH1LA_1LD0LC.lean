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
# Busy Beaver Holdout `1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC`.

In the **2nd-Order Stride-k Digit-Stack** family, the machine enters a 4-mode (`A`, `B`, `CR`, `F`)
single-zero-separated `1`-run digit-stack system (`encLeft1`, `encRight1`) in 1 raw step, with a
1-step closed stack invariant preserving mode side conditions.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RB_1LC1RA_0LE1LD_0RE1LF_HHH1LA_1LD0LC

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 0 => none
  | 4, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)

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

/-- Right-buffered state `C` separator configuration: state `C` scanning `0` with `0 >> encRight1
  R` on the right. -/
private def cfg_CR (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft1 L, (0 : Fin 2) >> encRight1 R⟩⟩

/-- State `F` separator configuration: state `F` scanning the `0` separator between `L` and `R`. -/
private def cfg_F (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨0, encLeft1 L, encRight1 R⟩⟩

/-- Complete 2nd-order stack configuration space `(mode, L, R)`. -/
private inductive StackMode
  | A
  | B
  | CR
  | F
  deriving DecidableEq

private def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .A, L, R => cfg_A L R
  | .B, L, R => cfg_B L R
  | .CR, L, R => cfg_CR L R
  | .F, L, R => cfg_F L R

private def IsInStackSystem1 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R




-- ============================================================================
-- Section 6A: Inductive Walk Lemmas
-- ============================================================================

/-- Alternating `(A, B)` stride-2 right walk across `1^{2k}` (`A, 1 -> 0RB`, `B, 1 -> 1RA`),
 pushing `k` zero digits (`0^k`) onto the left stack `L`. -/
private theorem ab_walk_right (k : ℕ) (L : List ℕ) (r : ListBlank (Fin 2)) :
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

/-- Period-3 `(F, C, D)` left walk across `1^{3k}` (`F, 1 -> 0LC`, `C, 1 -> 1LD`, `D, 1 -> 1LF`),
 pushing `k` ones (`1^k`) onto the right stack `R`. -/
private theorem fcd_walk_left (k : ℕ) (l : ListBlank (Fin 2)) (R : List ℕ) :
    ((l <+ (([1] : List (Fin 2)) ^ (3 * k))) <{{F}} (encRight1 R)) [target_tm]⊢*
    (l <{{F}} (encRight1 (List.replicate k 1 ++ R))) := by
  induction k generalizing l R with
  | zero =>
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [h_split, ← listblank_append_pow_add l (3 * k) 3]
    have h1 : (((l <+ (([1] : List (Fin 2)) ^ (3 * k))) <+
      (([1] : List (Fin 2)) ^ 3)) <{{F}} (encRight1 R))
        [target_tm]⊢⁺
        ((l <+ (([1] : List (Fin 2)) ^ (3 * k))) <{{F}} (encRight1 (1 :: R))) := by
      rw [encRight_cons 1 R]
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
        listblank_append_nil, List.append]
      execute 3
    refine stepStar_trans (stepPlus_stepStar h1) ?_
    refine stepStar_trans (ih l (1 :: R)) ?_
    have h_rep : List.replicate k 1 ++ (1 :: R) = List.replicate (k + 1) 1 ++ R := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]

-- ============================================================================
-- Section 6B: Complete Local Separator Rules (17 Rules across 4 Modes)
-- ============================================================================

-- Mode A Rules (4 Rules)

private theorem rule_A_nil (L : List ℕ) :
    (cfg_A L []) [target_tm]⊢⁺ (cfg_B (bumpHead L) []) := by
  unfold cfg_A cfg_B
  rw [encRight_nil]
  execute 1

private theorem rule_A_even (L R : List ℕ) (k : ℕ) :
    (cfg_A L ((2 * k) :: R)) [target_tm]⊢⁺
    (cfg_A (List.replicate k 0 ++ bumpHead (bumpHead L)) R) := by
  unfold cfg_A
  rw [encRight_cons (2 * k) R]
  have h_split : 2 * k + 1 = 1 + 2 * k := by omega
  rw [h_split, ← listblank_right_pow_add ((encRight1 R).cons 0) 1 (2 * k)]
  have h1 : (⟨some A,
    ⟨0, encLeft1 L,
      (([1] : List (Fin 2)) ^ 1) +>
        ((([1] : List (Fin 2)) ^ (2 * k)) +> ((encRight1 R).cons 0))⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((encLeft1 (bumpHead (bumpHead L))) {{A}}> ((([1] : List (Fin 2)) ^ (2 * k)) +>
        ((encRight1 R).cons 0))) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 2
  refine stepPlus_stepStar_stepPlus h1 ?_
  refine stepStar_trans (ab_walk_right k (bumpHead (bumpHead L)) ((encRight1 R).cons 0)) ?_
  finish

private theorem rule_A_one (L R : List ℕ) :
    (cfg_A L (1 :: R)) [target_tm]⊢⁺ (cfg_A (0 :: L) (bumpHead R)) := by
  unfold cfg_A
  rw [encRight_cons 1 R, encLeft_cons 0 L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 8

private theorem rule_A_odd_succ (L R : List ℕ) (k : ℕ) :
    (cfg_A L ((2 * k + 3) :: R)) [target_tm]⊢⁺
    (cfg_A (List.replicate k 0 ++ bumpHead (bumpHead L)) (0 :: bumpHead R)) := by
  unfold cfg_A
  rw [encRight_cons (2 * k + 3) R]
  have h_split : 2 * k + 3 + 1 = 1 + (2 * (k + 1) + 1) := by omega
  rw [h_split, ← listblank_right_pow_add ((encRight1 R).cons 0) 1 (2 * (k + 1) + 1),
    ← listblank_right_pow_add ((encRight1 R).cons 0) (2 * (k + 1)) 1]
  have h1 : (⟨some A,
    ⟨0, encLeft1 L,
      (([1] : List (Fin 2)) ^ 1) +>
        ((([1] : List (Fin 2)) ^ (2 * (k + 1))) +>
          ((([1] : List (Fin 2)) ^ 1) +> ((encRight1 R).cons 0)))⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((encLeft1 (bumpHead (bumpHead L))) {{A}}> ((([1] : List (Fin 2)) ^ (2 * (k + 1))) +>
        ((([1] : List (Fin 2)) ^ 1) +> ((encRight1 R).cons 0)))) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 2
  refine stepPlus_stepStar_stepPlus h1 ?_
  refine stepStar_trans (ab_walk_right (k + 1) (bumpHead (bumpHead L)) ((([1] : List (Fin 2)) ^ 1)
    +> ((encRight1 R).cons 0))) ?_
  rw [List.replicate_succ, List.cons_append,
    encLeft_cons 0 (List.replicate k 0 ++ bumpHead (bumpHead L)),
    encRight_cons 0 (bumpHead R)]
  have h2 : (((encLeft1 (List.replicate k 0 ++ bumpHead (bumpHead L))).cons 0 <+
    ([1] : List (Fin 2)) ^ (0 + 1)) {{A}}>
      ((([1] : List (Fin 2)) ^ 1) +> ((encRight1 R).cons 0)))
      [target_tm]⊢⁺
      ⟨some A, ⟨0, encLeft1 (List.replicate k 0 ++ bumpHead (bumpHead L)),
        (([1] : List (Fin 2)) ^ (0 + 1)) +> ((encRight1 (bumpHead R)).cons 0)⟩⟩ := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 4
  exact stepPlus_stepStar h2

-- Mode B Rules (5 Rules)

private def cfg_Halt_B_nil (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, default, (0 : Fin 2) >> encRight1 (bumpHead R)⟩⟩

private theorem rule_B_nil (R : List ℕ) :
    ((cfg_B [] R) [target_tm]⊢⁺ (cfg_Halt_B_nil R)) ∧
    (step target_tm (cfg_Halt_B_nil R)).isNone := by
  refine ⟨?_, rfl⟩
  unfold cfg_B cfg_Halt_B_nil
  rw [encLeft_nil]
  execute 2

private theorem rule_B_zero (L R : List ℕ) :
    (cfg_B (0 :: L) R) [target_tm]⊢⁺ (cfg_A L (bumpHead (bumpHead R))) := by
  unfold cfg_B cfg_A
  rw [encLeft_cons 0 L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_B_succ_mod0 (L R : List ℕ) (k : ℕ) :
    (cfg_B ((3 * k + 1) :: L) R) [target_tm]⊢⁺
    (cfg_F L (List.replicate k 1 ++ bumpHead (bumpHead (bumpHead R)))) := by
  unfold cfg_B cfg_F
  rw [encLeft_cons (3 * k + 1) L]
  have h_split : 3 * k + 1 + 1 = 3 * k + 2 := by omega
  rw [h_split, ← listblank_append_pow_add ((encLeft1 L).cons 0) (3 * k) 2]
  have h1 : (⟨some B,
    ⟨0, (((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (3 * k))) <+ (([1] : List (Fin 2)) ^ 2),
      encRight1 R⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((((encLeft1 L).cons 0) <+
        (([1] : List (Fin 2)) ^ (3 * k))) <{{F}} (encRight1 (bumpHead (bumpHead (bumpHead R))))) :=
          by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 3
  refine stepPlus_stepStar_stepPlus h1 ?_
  refine stepStar_trans (fcd_walk_left k ((encLeft1 L).cons 0) (bumpHead (bumpHead (bumpHead R))))
    ?_
  finish

private theorem rule_B_succ_mod1 (L R : List ℕ) (k : ℕ) :
    (cfg_B ((3 * k + 2) :: L) R) [target_tm]⊢⁺
    (cfg_CR L (List.replicate k 1 ++ bumpHead (bumpHead (bumpHead R)))) := by
  unfold cfg_B cfg_CR
  rw [encLeft_cons (3 * k + 2) L]
  have h_split : 3 * k + 2 + 1 = (1 + 3 * k) + 2 := by omega
  rw [h_split, ← listblank_append_pow_add ((encLeft1 L).cons 0) (1 + 3 * k) 2,
    ← listblank_append_pow_add ((encLeft1 L).cons 0) 1 (3 * k)]
  have h1 : (⟨some B,
    ⟨0, ((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ 1)) <+
      (([1] : List (Fin 2)) ^ (3 * k))) <+ (([1] : List (Fin 2)) ^ 2),
        encRight1 R⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      (((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ 1)) <+
        (([1] : List (Fin 2)) ^ (3 * k))) <{{F}} (encRight1 (bumpHead (bumpHead (bumpHead R))))) :=
          by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 3
  refine stepPlus_stepStar_stepPlus h1 ?_
  refine stepStar_trans (fcd_walk_left k (((encLeft1 L).cons 0) <+
    (([1] : List (Fin 2)) ^ 1)) (bumpHead (bumpHead (bumpHead R)))) ?_
  have h2 : ((((encLeft1 L).cons 0) <+
    (([1] : List (Fin 2)) ^ 1)) <{{F}} (encRight1 (List.replicate k 1 ++ bumpHead (bumpHead
      (bumpHead R)))))
      [target_tm]⊢⁺
      ⟨some C,
        ⟨0, encLeft1 L,
          (0 : Fin 2) >> encRight1 (List.replicate k 1 ++ bumpHead (bumpHead (bumpHead R)))⟩⟩ := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 1
  exact stepPlus_stepStar h2

private theorem rule_B_succ_mod2 (L R : List ℕ) (k : ℕ) :
    (cfg_B ((3 * k + 3) :: L) R) [target_tm]⊢⁺
    (cfg_A L (0 :: (List.replicate k 1 ++ bumpHead (bumpHead (bumpHead R))))) := by
  unfold cfg_B cfg_A
  rw [encLeft_cons (3 * k + 3) L]
  have h_split : 3 * k + 3 + 1 = (2 + 3 * k) + 2 := by omega
  rw [h_split, ← listblank_append_pow_add ((encLeft1 L).cons 0) (2 + 3 * k) 2,
    ← listblank_append_pow_add ((encLeft1 L).cons 0) 2 (3 * k)]
  have h1 : (⟨some B,
    ⟨0, ((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ 2)) <+
      (([1] : List (Fin 2)) ^ (3 * k))) <+ (([1] : List (Fin 2)) ^ 2),
        encRight1 R⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      (((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ 2)) <+
        (([1] : List (Fin 2)) ^ (3 * k))) <{{F}} (encRight1 (bumpHead (bumpHead (bumpHead R))))) :=
          by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 3
  refine stepPlus_stepStar_stepPlus h1 ?_
  refine stepStar_trans (fcd_walk_left k (((encLeft1 L).cons 0) <+
    (([1] : List (Fin 2)) ^ 2)) (bumpHead (bumpHead (bumpHead R)))) ?_
  rw [encRight_cons 0 (List.replicate k 1 ++ bumpHead (bumpHead (bumpHead R)))]
  have h2 : ((((encLeft1 L).cons 0) <+
    (([1] : List (Fin 2)) ^ 2)) <{{F}} (encRight1 (List.replicate k 1 ++ bumpHead (bumpHead
      (bumpHead R)))))
      [target_tm]⊢⁺
      ⟨some A,
        ⟨0, encLeft1 L,
          (([1] : List (Fin 2)) ^ (0 + 1)) +>
            ((encRight1 (List.replicate k 1 ++ bumpHead (bumpHead (bumpHead R)))).cons 0)⟩⟩ := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 4
  exact stepPlus_stepStar h2

-- Mode CR Rules (4 Rules)

private def cfg_Halt_CR_nil (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, default, (0 : Fin 2) >> ((0 : Fin 2) >> encRight1 R)⟩⟩

private theorem rule_CR_nil (R : List ℕ) :
    ((cfg_CR [] R) [target_tm]⊢⁺ (cfg_Halt_CR_nil R)) ∧
    (step target_tm (cfg_Halt_CR_nil R)).isNone := by
  refine ⟨?_, rfl⟩
  unfold cfg_CR cfg_Halt_CR_nil
  rw [encLeft_nil]
  execute 1

private theorem rule_CR_zero (L R : List ℕ) :
    (cfg_CR (0 :: L) R) [target_tm]⊢⁺ (cfg_B (bumpHead (bumpHead (bumpHead L))) R) := by
  unfold cfg_CR cfg_B
  rw [encLeft_cons 0 L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 5

private theorem rule_CR_one (L R : List ℕ) :
    (cfg_CR (1 :: L) R) [target_tm]⊢⁺
    (cfg_A L (bumpHead (bumpHead (bumpHead (bumpHead R))))) := by
  unfold cfg_CR cfg_A
  rw [encLeft_cons 1 L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 11

private theorem rule_CR_ge2 (L R : List ℕ) (b : ℕ) :
    (cfg_CR ((b + 2) :: L) R) [target_tm]⊢⁺ (cfg_B (1 :: b :: L) R) := by
  unfold cfg_CR cfg_B
  rw [encLeft_cons (b + 2) L, encLeft_cons 1 (b :: L), encLeft_cons b L]
  have h_split : b + 2 + 1 = (b + 1) + 2 := by omega
  rw [h_split, ← listblank_append_pow_add ((encLeft1 L).cons 0) (b + 1) 2]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 5

-- Mode F Rules (4 Rules)

private theorem rule_F_nil (R : List ℕ) :
    (cfg_F [] R) [target_tm]⊢⁺ (cfg_A [] (bumpHead R)) := by
  unfold cfg_F cfg_A
  rw [encLeft_nil]
  execute 3

private theorem rule_F_mod0 (L R : List ℕ) (k : ℕ) :
    (cfg_F ((3 * k) :: L) R) [target_tm]⊢⁺
    (cfg_F L (List.replicate k 1 ++ bumpHead (bumpHead R))) := by
  unfold cfg_F
  rw [encLeft_cons (3 * k) L]
  rw [← listblank_append_pow_add ((encLeft1 L).cons 0) (3 * k) 1]
  have h1 : (⟨some F,
    ⟨0, (((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (3 * k))) <+ (([1] : List (Fin 2)) ^ 1),
      encRight1 R⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((((encLeft1 L).cons 0) <+
        (([1] : List (Fin 2)) ^ (3 * k))) <{{F}} (encRight1 (bumpHead (bumpHead R)))) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 2
  refine stepPlus_stepStar_stepPlus h1 ?_
  refine stepStar_trans (fcd_walk_left k ((encLeft1 L).cons 0) (bumpHead (bumpHead R))) ?_
  finish

private theorem rule_F_mod1 (L R : List ℕ) (k : ℕ) :
    (cfg_F ((3 * k + 1) :: L) R) [target_tm]⊢⁺
    (cfg_CR L (List.replicate k 1 ++ bumpHead (bumpHead R))) := by
  unfold cfg_F cfg_CR
  rw [encLeft_cons (3 * k + 1) L]
  have h_split : 3 * k + 1 + 1 = (1 + 3 * k) + 1 := by omega
  rw [h_split, ← listblank_append_pow_add ((encLeft1 L).cons 0) (1 + 3 * k) 1,
    ← listblank_append_pow_add ((encLeft1 L).cons 0) 1 (3 * k)]
  have h1 : (⟨some F,
    ⟨0, ((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ 1)) <+
      (([1] : List (Fin 2)) ^ (3 * k))) <+ (([1] : List (Fin 2)) ^ 1),
        encRight1 R⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      (((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ 1)) <+
        (([1] : List (Fin 2)) ^ (3 * k))) <{{F}} (encRight1 (bumpHead (bumpHead R)))) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 2
  refine stepPlus_stepStar_stepPlus h1 ?_
  refine stepStar_trans (fcd_walk_left k (((encLeft1 L).cons 0) <+
    (([1] : List (Fin 2)) ^ 1)) (bumpHead (bumpHead R))) ?_
  have h2 : ((((encLeft1 L).cons 0) <+
    (([1] : List (Fin 2)) ^ 1)) <{{F}} (encRight1 (List.replicate k 1 ++ bumpHead (bumpHead R))))
      [target_tm]⊢⁺
      ⟨some C,
        ⟨0, encLeft1 L,
          (0 : Fin 2) >> encRight1 (List.replicate k 1 ++ bumpHead (bumpHead R))⟩⟩ := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 1
  exact stepPlus_stepStar h2

private theorem rule_F_mod2 (L R : List ℕ) (k : ℕ) :
    (cfg_F ((3 * k + 2) :: L) R) [target_tm]⊢⁺
    (cfg_A L (0 :: (List.replicate k 1 ++ bumpHead (bumpHead R)))) := by
  unfold cfg_F cfg_A
  rw [encLeft_cons (3 * k + 2) L]
  have h_split : 3 * k + 2 + 1 = (2 + 3 * k) + 1 := by omega
  rw [h_split, ← listblank_append_pow_add ((encLeft1 L).cons 0) (2 + 3 * k) 1,
    ← listblank_append_pow_add ((encLeft1 L).cons 0) 2 (3 * k)]
  have h1 : (⟨some F,
    ⟨0, ((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ 2)) <+
      (([1] : List (Fin 2)) ^ (3 * k))) <+ (([1] : List (Fin 2)) ^ 1),
        encRight1 R⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      (((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ 2)) <+
        (([1] : List (Fin 2)) ^ (3 * k))) <{{F}} (encRight1 (bumpHead (bumpHead R)))) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 2
  refine stepPlus_stepStar_stepPlus h1 ?_
  refine stepStar_trans (fcd_walk_left k (((encLeft1 L).cons 0) <+
    (([1] : List (Fin 2)) ^ 2)) (bumpHead (bumpHead R))) ?_
  rw [encRight_cons 0 (List.replicate k 1 ++ bumpHead (bumpHead R))]
  have h2 : ((((encLeft1 L).cons 0) <+
    (([1] : List (Fin 2)) ^ 2)) <{{F}} (encRight1 (List.replicate k 1 ++ bumpHead (bumpHead R))))
      [target_tm]⊢⁺
      ⟨some A,
        ⟨0, encLeft1 L,
          (([1] : List (Fin 2)) ^ (0 + 1)) +>
            ((encRight1 (List.replicate k 1 ++ bumpHead (bumpHead R))).cons 0)⟩⟩ := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 4
  exact stepPlus_stepStar h2

-- ============================================================================
-- Section 6C: Blank-Tape Entry and Complete Stack System Closure
-- ============================================================================

private theorem init_to_cfg_B : (init ([] : List (Fin 2))) [target_tm]⊢⁺ (cfg_B [0] []) := by
  rw [init_nil]
  exact rule_A_nil []

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List ℕ),
      ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a) := by
  refine ⟨.A, [0, 1], [4], ?_, by decide, ⟨1, by decide, by decide⟩⟩
  change (init ([] : List (Fin 2))) [target_tm]⊢⁺ cfg_A [0, 1] [4]
  rw [init_nil]; unfold cfg_A
  rw [encLeft_cons 0 [1], encLeft_cons 1 [], encLeft_nil, encRight_cons 4 [], encRight_nil]
  dsimp [HPow.hPow, List.replicate, List.flatten]; execute 45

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
          R))) := by
  refine Or.inl ⟨.B, .A, 0, id, fun R => bumpHead (bumpHead R), fun s => by
    cases s <;> simp [bumpHead], ?_⟩
  intro z L R
  exact rule_B_zero (z :: L) R

/-- Complete 2nd-order stack cryptid closure theorem (`stack_system_closed`). -/
private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | A =>
    cases R with
    | nil =>
      exact ⟨cfg_B (bumpHead L) [], rule_A_nil L,
        Or.inl ⟨.B, bumpHead L, [], rfl⟩⟩
    | cons d R' =>
      have h_div : 2 * (d / 2) + d % 2 = d := Nat.div_add_mod d 2
      have h_mod : d % 2 = 0 ∨ d % 2 = 1 := by omega
      rcases h_mod with h0 | h1
      · have hd : d = 2 * (d / 2) := by omega
        rw [hd]
        exact ⟨cfg_A (List.replicate (d / 2) 0 ++ bumpHead (bumpHead L)) R',
          rule_A_even L R' (d / 2),
          Or.inl ⟨.A, List.replicate (d / 2) 0 ++ bumpHead (bumpHead L), R', rfl⟩⟩
      · cases hm : d / 2 with
        | zero =>
          have hd : d = 1 := by omega
          rw [hd]
          exact ⟨cfg_A (0 :: L) (bumpHead R'),
            rule_A_one L R',
            Or.inl ⟨.A, 0 :: L, bumpHead R', rfl⟩⟩
        | succ k =>
          have hd : d = 2 * k + 3 := by omega
          rw [hd]
          exact ⟨cfg_A (List.replicate k 0 ++ bumpHead (bumpHead L)) (0 :: bumpHead R'),
            rule_A_odd_succ L R' k,
            Or.inl ⟨.A, List.replicate k 0 ++ bumpHead (bumpHead L), 0 :: bumpHead R', rfl⟩⟩
  | B =>
    cases L with
    | nil =>
      obtain ⟨hstep, hnone⟩ := rule_B_nil R
      exact ⟨cfg_Halt_B_nil R, hstep, Or.inr hnone⟩
    | cons a L' =>
      cases a with
      | zero =>
        exact ⟨cfg_A L' (bumpHead (bumpHead R)), rule_B_zero L' R,
          Or.inl ⟨.A, L', bumpHead (bumpHead R), rfl⟩⟩
      | succ a' =>
        have h_div : 3 * (a' / 3) + a' % 3 = a' := Nat.div_add_mod a' 3
        have h_mod : a' % 3 = 0 ∨ a' % 3 = 1 ∨ a' % 3 = 2 := by omega
        rcases h_mod with h0 | h1 | h2
        · have ha : a' + 1 = 3 * (a' / 3) + 1 := by omega
          rw [ha]
          exact ⟨cfg_F L' (List.replicate (a' / 3) 1 ++ bumpHead (bumpHead (bumpHead R))),
            rule_B_succ_mod0 L' R (a' / 3),
            Or.inl ⟨.F, L', List.replicate (a' / 3) 1 ++ bumpHead (bumpHead (bumpHead R)), rfl⟩⟩
        · have ha : a' + 1 = 3 * (a' / 3) + 2 := by omega
          rw [ha]
          exact ⟨cfg_CR L' (List.replicate (a' / 3) 1 ++ bumpHead (bumpHead (bumpHead R))),
            rule_B_succ_mod1 L' R (a' / 3),
            Or.inl ⟨.CR, L', List.replicate (a' / 3) 1 ++ bumpHead (bumpHead (bumpHead R)), rfl⟩⟩
        · have ha : a' + 1 = 3 * (a' / 3) + 3 := by omega
          rw [ha]
          exact ⟨cfg_A L' (0 :: (List.replicate (a' / 3) 1 ++ bumpHead (bumpHead (bumpHead R)))),
            rule_B_succ_mod2 L' R (a' / 3),
            Or.inl
              ⟨.A, L', 0 :: (List.replicate (a' / 3) 1 ++ bumpHead (bumpHead (bumpHead R))), rfl⟩⟩
  | CR =>
    cases L with
    | nil =>
      obtain ⟨hstep, hnone⟩ := rule_CR_nil R
      exact ⟨cfg_Halt_CR_nil R, hstep, Or.inr hnone⟩
    | cons a L' =>
      rcases a with _ | _ | b
      · exact ⟨cfg_B (bumpHead (bumpHead (bumpHead L'))) R,
          rule_CR_zero L' R,
          Or.inl ⟨.B, bumpHead (bumpHead (bumpHead L')), R, rfl⟩⟩
      · exact ⟨cfg_A L' (bumpHead (bumpHead (bumpHead (bumpHead R)))),
          rule_CR_one L' R,
          Or.inl ⟨.A, L', bumpHead (bumpHead (bumpHead (bumpHead R))), rfl⟩⟩
      · exact ⟨cfg_B (1 :: b :: L') R,
          rule_CR_ge2 L' R b,
          Or.inl ⟨.B, 1 :: b :: L', R, rfl⟩⟩
  | F =>
    cases L with
    | nil =>
      exact ⟨cfg_A [] (bumpHead R), rule_F_nil R,
        Or.inl ⟨.A, [], bumpHead R, rfl⟩⟩
    | cons a L' =>
      have h_div : 3 * (a / 3) + a % 3 = a := Nat.div_add_mod a 3
      have h_mod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases h_mod with h0 | h1 | h2
      · have ha : a = 3 * (a / 3) := by omega
        rw [ha]
        exact ⟨cfg_F L' (List.replicate (a / 3) 1 ++ bumpHead (bumpHead R)),
          rule_F_mod0 L' R (a / 3),
          Or.inl ⟨.F, L', List.replicate (a / 3) 1 ++ bumpHead (bumpHead R), rfl⟩⟩
      · have ha : a = 3 * (a / 3) + 1 := by omega
        rw [ha]
        exact ⟨cfg_CR L' (List.replicate (a / 3) 1 ++ bumpHead (bumpHead R)),
          rule_F_mod1 L' R (a / 3),
          Or.inl ⟨.CR, L', List.replicate (a / 3) 1 ++ bumpHead (bumpHead R), rfl⟩⟩
      · have ha : a = 3 * (a / 3) + 2 := by omega
        rw [ha]
        exact ⟨cfg_A L' (0 :: (List.replicate (a / 3) 1 ++ bumpHead (bumpHead R))),
          rule_F_mod2 L' R (a / 3),
          Or.inl ⟨.A, L', 0 :: (List.replicate (a / 3) 1 ++ bumpHead (bumpHead R)), rfl⟩⟩

-- ============================================================================
-- Section 7: Multi-Block Contractions & Top-Level Cryptid Theorem
-- ============================================================================

/-- Multi-block `0`-chain shift contraction in `cfg_F`:
 `cfg_F (0^k ++ L) R ⊢* cfg_F L ((bumpHead ∘ bumpHead)^[k] R)`. -/
private theorem rule_F_zeros_all (L R : List ℕ) (k : ℕ) :
    (cfg_F (List.replicate k 0 ++ L) R) [target_tm]⊢*
    (cfg_F L ((bumpHead ∘ bumpHead)^[k] R)) := by
  induction k generalizing R with
  | zero =>
    simp only [List.replicate, List.nil_append, Function.iterate_zero, id_eq]
    exact ⟨0, rfl⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, Function.iterate_succ_apply]
    have h0 : (cfg_F (0 :: (List.replicate k 0 ++ L)) R) [target_tm]⊢⁺
        (cfg_F (List.replicate k 0 ++ L) (bumpHead (bumpHead R))) := by
      simpa using rule_F_mod0 (List.replicate k 0 ++ L) R 0
    exact stepStar_trans (stepPlus_stepStar h0) (ih (bumpHead (bumpHead R)))

/-- Multi-block `0`-chain shift contraction in `cfg_A`:
 `cfg_A L (0^k ++ R) ⊢* cfg_A ((bumpHead ∘ bumpHead)^[k] L) R`. -/
private theorem rule_A_zeros_all (L R : List ℕ) (k : ℕ) :
    (cfg_A L (List.replicate k 0 ++ R)) [target_tm]⊢*
    (cfg_A ((bumpHead ∘ bumpHead)^[k] L) R) := by
  induction k generalizing L with
  | zero =>
    simp only [List.replicate, List.nil_append, Function.iterate_zero, id_eq]
    exact ⟨0, rfl⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, Function.iterate_succ_apply]
    have h0 : (cfg_A L (0 :: (List.replicate k 0 ++ R))) [target_tm]⊢⁺
        (cfg_A (bumpHead (bumpHead L)) (List.replicate k 0 ++ R)) := by
      simpa using rule_A_even L (List.replicate k 0 ++ R) 0
    exact stepStar_trans (stepPlus_stepStar h0) (ih (bumpHead (bumpHead L)))

/-- 1-Round Mode `A` pair-of-ones contraction (`round_A_pair_ones`):
 Consumes `1 :: 1` from the top of `R` without modifying the rest of `R`,
 pushing `0 :: 2` onto `L` (`⊢⁺`). -/
private theorem round_A_pair_ones (L R : List ℕ) :
    (cfg_A L (1 :: 1 :: R)) [target_tm]⊢⁺ (cfg_A (0 :: 2 :: L) R) := by
  have h1 := rule_A_one L (1 :: R)
  dsimp [bumpHead] at h1
  have h2 : (cfg_A (0 :: L) (2 :: R)) [target_tm]⊢⁺ (cfg_A (0 :: 2 :: L) R) := by
    simpa [bumpHead] using rule_A_even (0 :: L) R 1
  exact stepPlus_trans h1 h2

/-- Multi-block `1^(2*k)` contraction in `cfg_A` (`rule_A_even_ones_all`):
 Consumes `2 * k` ones from `R` in `k` rounds of `round_A_pair_ones`,
 pushing `k` pairs `0 :: 2` onto `L` (`⊢*`). -/
private theorem rule_A_even_ones_all (L R : List ℕ) (k : ℕ) :
    (cfg_A L (List.replicate (2 * k) 1 ++ R)) [target_tm]⊢*
    (cfg_A ((fun s => 0 :: 2 :: s)^[k] L) R) := by
  induction k generalizing L with
  | zero =>
    simp only [List.replicate, List.nil_append, Function.iterate_zero, id_eq]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : 2 * (k + 1) = 1 + (1 + 2 * k) := by omega
    rw [h_split, List.replicate_add, List.replicate_add, List.append_assoc, List.append_assoc]
    dsimp [List.replicate]
    exact stepStar_trans (stepPlus_stepStar (round_A_pair_ones L (List.replicate (2 * k) 1 ++ R)))
      (ih (0 :: 2 :: L))

/-- Accelerated Mode `CR` ge-2 peel + Mode `B` step (`accel_CR_ge2`):
 Peels `2` from the top of `L` in `cfg_CR` and immediately steps through `cfg_B (1 :: b :: L) R`
 into `cfg_F (b :: L) (bumpHead^[3] R)` (`⊢⁺`). -/
private theorem accel_CR_ge2 (L R : List ℕ) (b : ℕ) :
    (cfg_CR ((b + 2) :: L) R) [target_tm]⊢⁺
    (cfg_F (b :: L) (bumpHead (bumpHead (bumpHead R)))) := by
  have h1 := rule_CR_ge2 L R b
  have h2 : (cfg_B (1 :: b :: L) R) [target_tm]⊢⁺
      (cfg_F (b :: L) (bumpHead (bumpHead (bumpHead R)))) := by
    simpa using rule_B_succ_mod0 (b :: L) R 0
  exact stepPlus_trans h1 h2

-- ============================================================================
-- Section 7B: Sweep-Then-Exit Contractions & Structural Stack Invariant
-- ============================================================================

/-- Sweep-then-exit across `0^k` in `cfg_F` when `L` is exhausted (`rule_F_zeros_nil`):
 `cfg_F (0^k) R ⊢⁺ cfg_A [] (bumpHead ((bumpHead ∘ bumpHead)^[k] R))`. -/
private theorem rule_F_zeros_nil (R : List ℕ) (k : ℕ) :
    (cfg_F (List.replicate k 0) R) [target_tm]⊢⁺
    (cfg_A [] (bumpHead ((bumpHead ∘ bumpHead)^[k] R))) := by
  have h1 := rule_F_zeros_all [] R k
  rw [List.append_nil] at h1
  exact stepStar_stepPlus_stepPlus h1 (rule_F_nil ((bumpHead ∘ bumpHead)^[k] R))

/-- Sweep-then-exit across `0^k` in `cfg_F` into `cfg_CR` (`rule_F_zeros_mod1`):
 `cfg_F (0^k ++ (3m + 1) :: L) R ⊢⁺ cfg_CR L (1^m ++ bumpHead^[2] ((bumpHead ∘ bumpHead)^[k]
    R))`. -/
private theorem rule_F_zeros_mod1 (L R : List ℕ) (k m : ℕ) :
    (cfg_F (List.replicate k 0 ++ (3 * m + 1) :: L) R) [target_tm]⊢⁺
    (cfg_CR L (List.replicate m 1 ++ bumpHead (bumpHead ((bumpHead ∘ bumpHead)^[k] R)))) :=
  stepStar_stepPlus_stepPlus (rule_F_zeros_all ((3 * m + 1) :: L) R k)
    (rule_F_mod1 L ((bumpHead ∘ bumpHead)^[k] R) m)

/-- Sweep-then-exit across `0^k` in `cfg_F` into `cfg_A` (`rule_F_zeros_mod2`):
 `cfg_F (0^k ++ (3m + 2) :: L) R ⊢⁺ cfg_A L (0 :: (1^m ++ bumpHead^[2] ((bumpHead ∘ bumpHead)^[k]
   R)))`. -/
private theorem rule_F_zeros_mod2 (L R : List ℕ) (k m : ℕ) :
    (cfg_F (List.replicate k 0 ++ (3 * m + 2) :: L) R) [target_tm]⊢⁺
    (cfg_A L (0 :: (List.replicate m 1 ++ bumpHead (bumpHead ((bumpHead ∘ bumpHead)^[k] R))))) :=
  stepStar_stepPlus_stepPlus (rule_F_zeros_all ((3 * m + 2) :: L) R k)
    (rule_F_mod2 L ((bumpHead ∘ bumpHead)^[k] R) m)

private theorem bumpHead_ne_nil (s : List ℕ) : bumpHead s ≠ [] := by
  cases s <;> simp [bumpHead]

private theorem replicate_append_bumpHead_ne_nil (k x : ℕ) (s : List ℕ) :
    List.replicate k x ++ bumpHead s ≠ [] := by
  cases k <;> simp [bumpHead_ne_nil]

/-- Structural stack invariant for this machine:
 - In `.B`, `L ≠ []` (every transition entering `.B` — `init_to_cfg_B`, `rule_A_nil`,
 `rule_CR_zero`, and `rule_CR_ge2` — produces a non-empty left stack, unconditionally
 eliminating the halting branch `rule_B_nil`).
 - In `.CR` and `.F`, `R ≠ []` (every transition entering `.CR` or `.F` — `rule_B_succ_mod0`,
 `rule_B_succ_mod1`, `rule_F_mod0`, `rule_F_mod1` — appends onto `bumpHead^[2 or 3] R`). -/
@[simp] private def ValidStack718 : StackMode → List ℕ → List ℕ → Prop
  | .A, _, _ => True
  | .B, L, _ => L ≠ []
  | .CR, _, R => R ≠ []
  | .F, _, R => R ≠ []

/-- Pair-stack (`List (ℕ × ℕ)`) lift of `ValidStack718`. -/
private def ValidStack718Pair (m : StackMode) (L R : List (ℕ × ℕ)) : Prop :=
  ValidStack718 m (L.map Prod.fst) (R.map Prod.fst)

private theorem validStack718_init : ValidStack718 .B [0] [] := by simp

/-- `ValidStack718` unconditionally rules out the Mode `B` halting configuration `cfg_B [] R`
 (`rule_B_nil`). -/
private theorem validStack718_no_B_halt (R : List ℕ) (h : ValidStack718 .B [] R) : False :=
  h rfl

/-- `ValidStack718` is 1-step inductively closed across all 16 non-halting transitions of
 (outside the sole remaining halting branch `rule_CR_nil` at `m = .CR, L = []`). -/
private theorem validStack718_closed (m : StackMode) (L R : List ℕ)
    (hv : ValidStack718 m L R) (h_not_cr_nil : m = .CR → L ≠ []) :
    ∃ m' L' R', ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack718 m' L' R' := by
  cases m with
  | A =>
    cases R with
    | nil =>
      exact ⟨.B, bumpHead L, [], rule_A_nil L, bumpHead_ne_nil L⟩
    | cons d R' =>
      have h_div : 2 * (d / 2) + d % 2 = d := Nat.div_add_mod d 2
      have h_mod : d % 2 = 0 ∨ d % 2 = 1 := by omega
      rcases h_mod with h0 | h1
      · have hd : d = 2 * (d / 2) := by omega
        rw [hd]
        exact ⟨.A, List.replicate (d / 2) 0 ++ bumpHead (bumpHead L), R',
          rule_A_even L R' (d / 2), trivial⟩
      · cases hm : d / 2 with
        | zero =>
          have hd : d = 1 := by omega
          rw [hd]
          exact ⟨.A, 0 :: L, bumpHead R', rule_A_one L R', trivial⟩
        | succ k =>
          have hd : d = 2 * k + 3 := by omega
          rw [hd]
          exact ⟨.A, List.replicate k 0 ++ bumpHead (bumpHead L), 0 :: bumpHead R',
            rule_A_odd_succ L R' k, trivial⟩
  | B =>
    cases L with
    | nil => exact False.elim (hv rfl)
    | cons a L' =>
      cases a with
      | zero =>
        exact ⟨.A, L', bumpHead (bumpHead R), rule_B_zero L' R, trivial⟩
      | succ a' =>
        have h_div : 3 * (a' / 3) + a' % 3 = a' := Nat.div_add_mod a' 3
        have h_mod : a' % 3 = 0 ∨ a' % 3 = 1 ∨ a' % 3 = 2 := by omega
        rcases h_mod with h0 | h1 | h2
        · have ha : a' + 1 = 3 * (a' / 3) + 1 := by omega
          rw [ha]
          exact ⟨.F, L', List.replicate (a' / 3) 1 ++ bumpHead (bumpHead (bumpHead R)),
            rule_B_succ_mod0 L' R (a' / 3),
            replicate_append_bumpHead_ne_nil (a' / 3) 1 (bumpHead (bumpHead R))⟩
        · have ha : a' + 1 = 3 * (a' / 3) + 2 := by omega
          rw [ha]
          exact ⟨.CR, L', List.replicate (a' / 3) 1 ++ bumpHead (bumpHead (bumpHead R)),
            rule_B_succ_mod1 L' R (a' / 3),
            replicate_append_bumpHead_ne_nil (a' / 3) 1 (bumpHead (bumpHead R))⟩
        · have ha : a' + 1 = 3 * (a' / 3) + 3 := by omega
          rw [ha]
          exact ⟨.A, L', 0 :: (List.replicate (a' / 3) 1 ++ bumpHead (bumpHead (bumpHead R))),
            rule_B_succ_mod2 L' R (a' / 3), trivial⟩
  | CR =>
    cases L with
    | nil => exact False.elim (h_not_cr_nil rfl rfl)
    | cons a L' =>
      rcases a with _ | _ | b
      · exact ⟨.B, bumpHead (bumpHead (bumpHead L')), R, rule_CR_zero L' R,
          bumpHead_ne_nil (bumpHead (bumpHead L'))⟩
      · exact ⟨.A, L', bumpHead (bumpHead (bumpHead (bumpHead R))), rule_CR_one L' R, trivial⟩
      · exact ⟨.B, 1 :: b :: L', R, rule_CR_ge2 L' R b, by simp⟩
  | F =>
    cases L with
    | nil =>
      exact ⟨.A, [], bumpHead R, rule_F_nil R, trivial⟩
    | cons a L' =>
      have h_div : 3 * (a / 3) + a % 3 = a := Nat.div_add_mod a 3
      have h_mod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases h_mod with h0 | h1 | h2
      · have ha : a = 3 * (a / 3) := by omega
        rw [ha]
        exact ⟨.F, L', List.replicate (a / 3) 1 ++ bumpHead (bumpHead R),
          rule_F_mod0 L' R (a / 3),
          replicate_append_bumpHead_ne_nil (a / 3) 1 (bumpHead R)⟩
      · have ha : a = 3 * (a / 3) + 1 := by omega
        rw [ha]
        exact ⟨.CR, L', List.replicate (a / 3) 1 ++ bumpHead (bumpHead R),
          rule_F_mod1 L' R (a / 3),
          replicate_append_bumpHead_ne_nil (a / 3) 1 (bumpHead R)⟩
      · have ha : a = 3 * (a / 3) + 2 := by omega
        rw [ha]
        exact ⟨.A, L', 0 :: (List.replicate (a / 3) 1 ++ bumpHead (bumpHead R)),
          rule_F_mod2 L' R (a / 3), trivial⟩

-- ============================================================================
-- Section 7C: ValidStack718 System Invariant, Multi-Block Loops & Round Closure
-- ============================================================================

/-- Predicate characterizing TM configurations in the step-closed `ValidStack718` subsystem
 of this machine. -/
private def IsInValidStack718System (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R ∧ ValidStack718 m L R

/-- Blank-tape initialization reaches `IsInValidStack718System` in 1 step at `cfg_B [0] []`. -/
private theorem init_reaches_validStack718 :
    ∃ cfg₀, ((init ([] : List (Fin 2))) [target_tm]⊢⁺ cfg₀) ∧ IsInValidStack718System cfg₀ :=
  ⟨cfg_B [0] [], init_to_cfg_B, .B, [0], [], rfl, validStack718_init⟩

/-- Every configuration in `IsInValidStack718System` outside `cfg_CR [] R` steps in `≥ 1`
 steps to another configuration in `IsInValidStack718System` without halting. -/
private theorem validStack718_steps_without_halt (m : StackMode) (L R : List ℕ)
    (hv : ValidStack718 m L R) (h_not_cr_nil : m = .CR → L ≠ []) :
    ∃ cfg', ((evalStackCfg1 m L R) [target_tm]⊢⁺ cfg') ∧ IsInValidStack718System cfg' := by
  obtain ⟨m', L', R', hstep, hv'⟩ := validStack718_closed m L R hv h_not_cr_nil
  exact ⟨evalStackCfg1 m' L' R', hstep, m', L', R', rfl, hv'⟩

/-- Multi-block `3`-chain contraction in `cfg_F` (`rule_F_threes_all`):
 `cfg_F (3^k ++ L) R ⊢* cfg_F L ((fun s => 1 :: bumpHead (bumpHead s))^[k] R)`. -/
private theorem rule_F_threes_all (L R : List ℕ) (k : ℕ) :
    (cfg_F (List.replicate k 3 ++ L) R) [target_tm]⊢*
    (cfg_F L ((fun s => 1 :: bumpHead (bumpHead s))^[k] R)) := by
  induction k generalizing R with
  | zero =>
    simp only [List.replicate, List.nil_append, Function.iterate_zero, id_eq]
    exact ⟨0, rfl⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, Function.iterate_succ_apply]
    have h1 : (cfg_F (3 :: (List.replicate k 3 ++ L)) R) [target_tm]⊢⁺
        (cfg_F (List.replicate k 3 ++ L) (1 :: bumpHead (bumpHead R))) := by
      simpa using rule_F_mod0 (List.replicate k 3 ++ L) R 1
    exact stepStar_trans (stepPlus_stepStar h1) (ih (1 :: bumpHead (bumpHead R)))

/-- `accel_CR_ge2` preserves `ValidStack718` into `.F`. -/
private theorem accel_CR_ge2_valid (L R : List ℕ) (b : ℕ) :
    ((cfg_CR ((b + 2) :: L) R) [target_tm]⊢⁺
      (cfg_F (b :: L) (bumpHead (bumpHead (bumpHead R))))) ∧
    ValidStack718 .F (b :: L) (bumpHead (bumpHead (bumpHead R))) :=
  ⟨accel_CR_ge2 L R b, bumpHead_ne_nil (bumpHead (bumpHead R))⟩

/-- `rule_F_zeros_mod1` preserves `ValidStack718` into `.CR`. -/
private theorem rule_F_zeros_mod1_valid (L R : List ℕ) (k m : ℕ) :
    ((cfg_F (List.replicate k 0 ++ (3 * m + 1) :: L) R) [target_tm]⊢⁺
      (cfg_CR L (List.replicate m 1 ++ bumpHead (bumpHead ((bumpHead ∘ bumpHead)^[k] R))))) ∧
    ValidStack718 .CR L
      (List.replicate m 1 ++ bumpHead (bumpHead ((bumpHead ∘ bumpHead)^[k] R))) :=
  ⟨rule_F_zeros_mod1 L R k m,
    replicate_append_bumpHead_ne_nil m 1 (bumpHead ((bumpHead ∘ bumpHead)^[k] R))⟩

/-- `rule_F_zeros_mod2` preserves `ValidStack718` into `.A`. -/
private theorem rule_F_zeros_mod2_valid (L R : List ℕ) (k m : ℕ) :
    ((cfg_F (List.replicate k 0 ++ (3 * m + 2) :: L) R) [target_tm]⊢⁺
      (cfg_A L (0 :: (List.replicate m 1 ++ bumpHead (bumpHead ((bumpHead ∘ bumpHead)^[k] R)))))) ∧
    ValidStack718 .A L
      (0 :: (List.replicate m 1 ++ bumpHead (bumpHead ((bumpHead ∘ bumpHead)^[k] R)))) :=
  ⟨rule_F_zeros_mod2 L R k m, trivial⟩

/-- Multi-block `0^k` sweep in `cfg_A` followed by `rule_A_nil` turnaround into `cfg_B`,
 preserving `ValidStack718 .B` (`L ≠ []`). -/
private theorem round_A_even_zeros_to_B_valid (L : List ℕ) (k : ℕ) :
    ((cfg_A L (List.replicate k 0)) [target_tm]⊢⁺
      (cfg_B (bumpHead ((bumpHead ∘ bumpHead)^[k] L)) [])) ∧
    ValidStack718 .B (bumpHead ((bumpHead ∘ bumpHead)^[k] L)) [] := by
  refine ⟨?_, bumpHead_ne_nil ((bumpHead ∘ bumpHead)^[k] L)⟩
  have h1 := rule_A_zeros_all L [] k
  rw [List.append_nil] at h1
  exact stepStar_stepPlus_stepPlus h1 (rule_A_nil ((bumpHead ∘ bumpHead)^[k] L))

/-- Multi-block `1^(2*k)` sweep in `cfg_A` followed by `rule_A_nil` turnaround into `cfg_B`,
 preserving `ValidStack718 .B` (`L ≠ []`). -/
private theorem round_A_even_ones_to_B_valid (L : List ℕ) (k : ℕ) :
    ((cfg_A L (List.replicate (2 * k) 1)) [target_tm]⊢⁺
      (cfg_B (bumpHead ((fun s => 0 :: 2 :: s)^[k] L)) [])) ∧
    ValidStack718 .B (bumpHead ((fun s => 0 :: 2 :: s)^[k] L)) [] := by
  refine ⟨?_, bumpHead_ne_nil ((fun s => 0 :: 2 :: s)^[k] L)⟩
  have h1 := rule_A_even_ones_all L [] k
  rw [List.append_nil] at h1
  exact stepStar_stepPlus_stepPlus h1 (rule_A_nil ((fun s => 0 :: 2 :: s)^[k] L))

private theorem bumpHead_double_iter_cons (d k : ℕ) (s : List ℕ) :
    (bumpHead ∘ bumpHead)^[k] (d :: s) = (d + 2 * k) :: s := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    dsimp [Function.comp, bumpHead]
    rw [ih (d + 2)]
    have h_eq : d + 2 + 2 * k = d + 2 * (k + 1) := by omega
    rw [h_eq]

/-- Complete `F -> A -> B` round contraction across `0^k` on `L` and `[2*d + 1]` on `R`,
 returning to `.B` with a non-empty left stack (`ValidStack718 .B`). -/
private theorem full_round_718_preserves_validStack718 (d k : ℕ) :
    ((cfg_F (List.replicate k 0) [2 * d + 1]) [target_tm]⊢⁺
      (cfg_B (bumpHead (List.replicate (d + k + 1) 0 ++ [1])) [])) ∧
    ValidStack718 .B (bumpHead (List.replicate (d + k + 1) 0 ++ [1])) [] := by
  refine ⟨?_, bumpHead_ne_nil _⟩
  have h1 := rule_F_zeros_nil [2 * d + 1] k
  rw [bumpHead_double_iter_cons (2 * d + 1) k []] at h1
  dsimp [bumpHead] at h1
  have h_eq : 2 * d + 1 + 2 * k + 1 = 2 * (d + k + 1) := by omega
  rw [h_eq] at h1
  have h2 := rule_A_even [] [] (d + k + 1)
  dsimp [bumpHead] at h2
  have h3 := rule_A_nil (List.replicate (d + k + 1) 0 ++ [1])
  exact stepPlus_trans (stepPlus_trans h1 h2) h3

-- ============================================================================
-- Section 7D: Safe Preimage Shields & Constructive Halting Witnesses for `ValidStack718`
-- ============================================================================

/-- Preimage shield for Mode `B`: `L` is non-empty and not a singleton `[3 * k + 2]`
(the only Mode `B` configuration that steps directly to the halting boundary `cfg_CR [] R'`). -/
private def SafeModeB718 (L : List ℕ) : Prop :=
  L ≠ [] ∧ ∀ k, L ≠ [3 * k + 2]

/-- Under `SafeModeB718 L`, `cfg_B L R` steps to a `ValidStack718` configuration that is
also outside the halting boundary `cfg_CR [] R'` (`m' = .CR → L' ≠ []`). -/
private theorem mode_B_safe_avoids_CR_nil (L R : List ℕ) (hsafe : SafeModeB718 L) :
    ∃ m' L' R', ((cfg_B L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R') ∧
      ValidStack718 m' L' R' ∧ (m' = .CR → L' ≠ []) := by
  rcases hsafe with ⟨hL, hnot⟩
  cases L with
  | nil => exact False.elim (hL rfl)
  | cons a L' =>
    cases a with
    | zero =>
      exact ⟨.A, L', bumpHead (bumpHead R), rule_B_zero L' R, trivial, by intro h; cases h⟩
    | succ a' =>
      have h_div : 3 * (a' / 3) + a' % 3 = a' := Nat.div_add_mod a' 3
      have h_mod : a' % 3 = 0 ∨ a' % 3 = 1 ∨ a' % 3 = 2 := by omega
      rcases h_mod with h0 | h1 | h2
      · have ha : a' + 1 = 3 * (a' / 3) + 1 := by omega
        rw [ha]
        exact ⟨.F, L', List.replicate (a' / 3) 1 ++ bumpHead (bumpHead (bumpHead R)),
          rule_B_succ_mod0 L' R (a' / 3),
          replicate_append_bumpHead_ne_nil (a' / 3) 1 (bumpHead (bumpHead R)),
          by intro h; cases h⟩
      · have ha : a' + 1 = 3 * (a' / 3) + 2 := by omega
        rw [ha] at hnot ⊢
        have hL'_ne : L' ≠ [] := by
          intro hnil
          subst hnil
          exact hnot (a' / 3) rfl
        exact ⟨.CR, L', List.replicate (a' / 3) 1 ++ bumpHead (bumpHead (bumpHead R)),
          rule_B_succ_mod1 L' R (a' / 3),
          replicate_append_bumpHead_ne_nil (a' / 3) 1 (bumpHead (bumpHead R)),
          fun _ => hL'_ne⟩
      · have ha : a' + 1 = 3 * (a' / 3) + 3 := by omega
        rw [ha]
        exact ⟨.A, L', 0 :: (List.replicate (a' / 3) 1 ++ bumpHead (bumpHead (bumpHead R))),
          rule_B_succ_mod2 L' R (a' / 3), trivial, by intro h; cases h⟩

/-- Preimage shield for Mode `F`: `L` is not a singleton `[3 * k + 1]`
(the only Mode `F` configuration that steps directly to the halting boundary `cfg_CR [] R'`). -/
private def SafeModeF718 (L : List ℕ) : Prop :=
  ∀ k, L ≠ [3 * k + 1]

/-- Under `SafeModeF718 L`, `cfg_F L R` steps to a `ValidStack718` configuration that is
also outside the halting boundary `cfg_CR [] R'` (`m' = .CR → L' ≠ []`). -/
private theorem mode_F_safe_avoids_CR_nil (L R : List ℕ) (hsafe : SafeModeF718 L) :
    ∃ m' L' R', ((cfg_F L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R') ∧
      ValidStack718 m' L' R' ∧ (m' = .CR → L' ≠ []) := by
  cases L with
  | nil =>
    exact ⟨.A, [], bumpHead R, rule_F_nil R, trivial, by intro h; cases h⟩
  | cons a L' =>
    have h_div : 3 * (a / 3) + a % 3 = a := Nat.div_add_mod a 3
    have h_mod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases h_mod with h0 | h1 | h2
    · have ha : a = 3 * (a / 3) := by omega
      rw [ha]
      exact ⟨.F, L', List.replicate (a / 3) 1 ++ bumpHead (bumpHead R),
        rule_F_mod0 L' R (a / 3),
        replicate_append_bumpHead_ne_nil (a / 3) 1 (bumpHead R),
        by intro h; cases h⟩
    · have ha : a = 3 * (a / 3) + 1 := by omega
      rw [ha] at hsafe ⊢
      have hL'_ne : L' ≠ [] := by
        intro hnil
        subst hnil
        exact hsafe (a / 3) rfl
      exact ⟨.CR, L', List.replicate (a / 3) 1 ++ bumpHead (bumpHead R),
        rule_F_mod1 L' R (a / 3),
        replicate_append_bumpHead_ne_nil (a / 3) 1 (bumpHead R),
        fun _ => hL'_ne⟩
    · have ha : a = 3 * (a / 3) + 2 := by omega
      rw [ha]
      exact ⟨.A, L', 0 :: (List.replicate (a / 3) 1 ++ bumpHead (bumpHead R)),
        rule_F_mod2 L' R (a / 3), trivial, by intro h; cases h⟩

/-- Constructive halting counterexample 1 for `ValidStack718`:
`cfg_CR [] (d :: R')` satisfies `ValidStack718 .CR [] (d :: R')` (`R ≠ []`),
  yet halts in 1 TM step. -/
private theorem validStack718_halt_CR_nil (d : ℕ) (R' : List ℕ) :
    ValidStack718 .CR [] (d :: R') ∧
    ∃ cfg', ((cfg_CR [] (d :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  obtain ⟨hstep, hhalt⟩ := rule_CR_nil (d :: R')
  exact ⟨List.cons_ne_nil _ _, cfg_Halt_CR_nil (d :: R'), hstep, hhalt⟩

/-- Constructive halting preimage 2 for `ValidStack718`:
`cfg_B [3 * k + 2] R` satisfies `ValidStack718 .B [3 * k + 2] R` (`L ≠ []`), steps via
`rule_B_succ_mod1` to `cfg_CR [] R'`, and halts. -/
private theorem validStack718_halt_B_singleton_mod1 (k : ℕ) (R : List ℕ) :
    ValidStack718 .B [3 * k + 2] R ∧
    ∃ cfg', ((cfg_B [3 * k + 2] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have h1 := rule_B_succ_mod1 [] R k
  obtain ⟨h2, hhalt⟩ := rule_CR_nil (List.replicate k 1 ++ bumpHead (bumpHead (bumpHead R)))
  exact ⟨List.cons_ne_nil _ _,
    cfg_Halt_CR_nil (List.replicate k 1 ++ bumpHead (bumpHead (bumpHead R))),
    stepPlus_trans h1 h2, hhalt⟩

/-- Constructive halting preimage 3 for `ValidStack718`:
`cfg_F [3 * k + 1] (d :: R')` satisfies `ValidStack718 .F [3 * k + 1] (d :: R')` (`R ≠ []`),
steps via `rule_F_mod1` to `cfg_CR [] R''`, and halts. -/
private theorem validStack718_halt_F_singleton_mod1 (k d : ℕ) (R' : List ℕ) :
    ValidStack718 .F [3 * k + 1] (d :: R') ∧
    ∃ cfg', ((cfg_F [3 * k + 1] (d :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have h1 := rule_F_mod1 [] (d :: R') k
  obtain ⟨h2, hhalt⟩ :=
    rule_CR_nil (List.replicate k 1 ++ bumpHead (bumpHead (d :: R')))
  exact ⟨List.cons_ne_nil _ _,
    cfg_Halt_CR_nil (List.replicate k 1 ++ bumpHead (bumpHead (d :: R'))),
    stepPlus_trans h1 h2, hhalt⟩

/-- Constructive halting preimage 4 for `ValidStack718`:
`cfg_A [1] []` satisfies `ValidStack718 .A [1] []`, steps in 1 macro-step to `cfg_B [2] []`,
then to `cfg_CR [] [2]`, and halts. -/
private theorem validStack718_halt_A_one_nil :
    ValidStack718 .A [1] [] ∧
    ∃ cfg', ((cfg_A [1] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have h1 : (cfg_A [1] []) [target_tm]⊢⁺ cfg_B [2] [] := rule_A_nil [1]
  obtain ⟨_, cfg', h2, hhalt⟩ := validStack718_halt_B_singleton_mod1 0 []
  exact ⟨trivial, cfg', stepPlus_trans h1 h2, hhalt⟩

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
  refine ⟨[.A, .B, .CR, .F], by decide, ?_⟩
  intro m; cases m <;> simp

private theorem audit_modes_valid : IsValidStackModes encLeft1 encRight1 evalStackCfg1 := by
  intro m; cases m with
  | A  => exact ⟨A, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | B  => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | CR => exact ⟨C, .id [], .id [0], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | F  => exact ⟨F, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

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

end BusyBeaver.M_1RB0RB_1LC1RA_0LE1LD_0RE1LF_HHH1LA_1LD0LC
