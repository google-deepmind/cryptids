/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB6.Accelerations.Stack
public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD`.

E1 sibling of `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` in the Stack-Ladder family
(`B`/`C`/`D`/`E`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LC_1LAHHH_1LD0LA_1RE0LE_0RF1RE_1LB1RD

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 1 => none
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 3, Stmt.write 1 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
private def A : Fin 6 := 0
private def B : Fin 6 := 1
private def C : Fin 6 := 2
private def D : Fin 6 := 3
private def E : Fin 6 := 4
private def F : Fin 6 := 5

open BusyBeaver.PairStack Counter
@[simp] private theorem init_nil : (init ([] : List (Fin 2))) =
  ⟨some A, ⟨0, default, default⟩⟩ := rfl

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

/-- State `B` separator configuration: state `B` scanning the `0` separator between `L` and `R`. -/
private def cfg_B (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft1 L, encRight1 R⟩⟩

/-- State `C` separator configuration: state `C` scanning the `0` separator between `L` and `R`. -/
private def cfg_C (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft1 L, encRight1 R⟩⟩

/-- State `D` separator configuration: state `D` scanning the `0` separator between `L` and `R`. -/
private def cfg_D (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, encLeft1 L, encRight1 R⟩⟩

/-- State `E` separator configuration: state `E` scanning the `0` separator between `L` and `R`. -/
private def cfg_E (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, encLeft1 L, encRight1 R⟩⟩

/-- Complete 2nd-order stack configuration space `(mode, L, R)`. -/
private inductive StackMode
  | B
  | C
  | D
  | E
  deriving DecidableEq

private def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .B, L, R => cfg_B L R
  | .C, L, R => cfg_C L R
  | .D, L, R => cfg_D L R
  | .E, L, R => cfg_E L R

private def IsInStackSystem1 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R

-- ============================================================================
-- Section 6A: Inductive Walk Lemmas
-- ============================================================================

/-- Alternating `(C, A)` stride-2 left walk across `1^{2k}` (`C, 1 -> 0LA`, `A, 1 -> 1LC`),
 pushing `k` zero digits (`0^k`) onto the right stack `R`. -/
private theorem ca_walk_left (k : ℕ) (l : ListBlank (Fin 2)) (R : List ℕ) :
    ((l <+ (([1] : List (Fin 2)) ^ (2 * k))) <{{C}} (encRight1 R)) [target_tm]⊢*
    (l <{{C}} (encRight1 (List.replicate k 0 ++ R))) := by
  induction k generalizing l R with
  | zero =>
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h_split, ← listblank_append_pow_add l (2 * k) 2]
    have h1 : (((l <+ (([1] : List (Fin 2)) ^ (2 * k))) <+
      (([1] : List (Fin 2)) ^ 2)) <{{C}} (encRight1 R))
        [target_tm]⊢⁺
        ((l <+ (([1] : List (Fin 2)) ^ (2 * k))) <{{C}} (encRight1 (0 :: R))) := by
      rw [encRight_cons 0 R]
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
        listblank_append_nil, List.append]
      execute 2
    refine stepStar_trans (stepPlus_stepStar h1) ?_
    refine stepStar_trans (ih l (0 :: R)) ?_
    have h_rep : List.replicate k 0 ++ (0 :: R) = List.replicate (k + 1) 0 ++ R := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]

/-- State `E` unit-stride right walk across `1^k` (`E, 1 -> 1RE`). -/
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
    rw [h_split, ← listblank_right_pow_add r 1 k]
    have h1 : (l {{E}}> ((([1] : List (Fin 2)) ^ 1) +> ((([1] : List (Fin 2)) ^ k) +> r)))
        [target_tm]⊢⁺
        ((l <+ (([1] : List (Fin 2)) ^ 1)) {{E}}> ((([1] : List (Fin 2)) ^ k) +> r)) := by
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
        listblank_append_nil, List.append]
      execute 1
    refine stepStar_trans (stepPlus_stepStar h1) ?_
    refine stepStar_trans (ih (l <+ (([1] : List (Fin 2)) ^ 1)) r) ?_
    rw [listblank_append_pow_add]

-- ============================================================================
-- Section 6B: Complete Local Separator Rules (13 Rules across 4 Modes)
-- ============================================================================

-- Mode B Rules (3 Rules)

private def cfg_Halt_B_nil (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨1, (1 : Fin 2) >> default, encRight1 R⟩⟩

private theorem rule_B_nil (R : List ℕ) :
    ((cfg_B [] R) [target_tm]⊢⁺ (cfg_Halt_B_nil R)) ∧
    (step target_tm (cfg_Halt_B_nil R)).isNone := by
  refine ⟨?_, rfl⟩
  unfold cfg_B cfg_Halt_B_nil
  rw [encLeft_nil]
  execute 2

private theorem rule_B_even (L R : List ℕ) (k : ℕ) :
    (cfg_B ((2 * k) :: L) R) [target_tm]⊢⁺
    (cfg_C L (List.replicate k 0 ++ bumpHead (bumpHead R))) := by
  unfold cfg_B cfg_C
  rw [encLeft_cons (2 * k) L, ← listblank_append_pow_add ((encLeft1 L).cons 0) (2 * k) 1]
  have h_pre : (⟨some B,
    ⟨0, (((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (2 * k))) <+ (([1] : List (Fin 2)) ^ 1),
      encRight1 R⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (2 * k))) <{{C}}
        (encRight1 (bumpHead (bumpHead R)))) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 2
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (ca_walk_left k ((encLeft1 L).cons 0) (bumpHead (bumpHead R))) ?_
  finish

private theorem rule_B_odd (L R : List ℕ) (k : ℕ) :
    (cfg_B ((2 * k + 1) :: L) R) [target_tm]⊢⁺
    (cfg_B (bumpHead L) (List.replicate k 0 ++ bumpHead (bumpHead R))) := by
  unfold cfg_B
  rw [encLeft_cons (2 * k + 1) L]
  have hk : 2 * k + 1 + 1 = (1 + 2 * k) + 1 := by omega
  rw [hk, ← listblank_append_pow_add ((encLeft1 L).cons 0) (1 + 2 * k) 1,
    ← listblank_append_pow_add ((encLeft1 L).cons 0) 1 (2 * k)]
  have h_pre : (⟨some B,
    ⟨0, ((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ 1)) <+
      (([1] : List (Fin 2)) ^ (2 * k))) <+ (([1] : List (Fin 2)) ^ 1),
      encRight1 R⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      (((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ 1)) <+
        (([1] : List (Fin 2)) ^ (2 * k))) <{{C}}
        (encRight1 (bumpHead (bumpHead R)))) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 2
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (ca_walk_left k (((encLeft1 L).cons 0) <+
    (([1] : List (Fin 2)) ^ 1)) (bumpHead (bumpHead R))) ?_
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  refine stepPlus_stepStar ?_
  execute 2

-- Mode C Rules (3 Rules)

private theorem rule_C_nil (R : List ℕ) :
    (cfg_C [] R) [target_tm]⊢⁺ (cfg_D [] (bumpHead R)) := by
  unfold cfg_C cfg_D
  rw [encLeft_nil]
  execute 1

private theorem rule_C_zero (L R : List ℕ) :
    (cfg_C (0 :: L) R) [target_tm]⊢⁺ (cfg_B L (bumpHead (bumpHead R))) := by
  unfold cfg_C cfg_B
  rw [encLeft_cons 0 L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_C_succ (L R : List ℕ) (a : ℕ) :
    (cfg_C ((a + 1) :: L) R) [target_tm]⊢⁺ (cfg_E (a :: L) (bumpHead R)) := by
  unfold cfg_C cfg_E
  rw [encLeft_cons (a + 1) L, encLeft_cons a L]
  rw [← listblank_append_pow_add ((encLeft1 L).cons 0) (a + 1) 1]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

-- Mode D Rules (3 Rules)

private theorem rule_D_nil (L : List ℕ) :
    (cfg_D L []) [target_tm]⊢⁺ (cfg_E (bumpHead L) []) := by
  unfold cfg_D cfg_E
  rw [encRight_nil]
  execute 1

private theorem rule_D_nil_cons (R : List ℕ) (d : ℕ) :
    (cfg_D [] (d :: R)) [target_tm]⊢⁺ (cfg_E [d + 1] R) := by
  unfold cfg_D cfg_E
  rw [encRight_cons d R, encLeft_cons (d + 1) []]
  have h_pre : (⟨some D,
    ⟨0, encLeft1 [],
      (([1] : List (Fin 2)) ^ (d + 1)) +> (encRight1 R).cons 0⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((((encLeft1 []).cons 0) <+ (([1] : List (Fin 2)) ^ 1)) {{E}}>
        ((([1] : List (Fin 2)) ^ (d + 1)) +> (encRight1 R).cons 0)) := by
    rw [encLeft_nil]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 1
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (e_walk_right (d + 1)
    (((encLeft1 []).cons 0) <+ (([1] : List (Fin 2)) ^ 1))
    ((encRight1 R).cons 0)) ?_
  rw [listblank_append_pow_add]
  have h_sum : 1 + (d + 1) = d + 1 + 1 := by omega
  rw [h_sum]
  finish

private theorem rule_D_cons_cons (L R : List ℕ) (a d : ℕ) :
    (cfg_D (a :: L) (d :: R)) [target_tm]⊢⁺ (cfg_E ((a + d + 2) :: L) R) := by
  unfold cfg_D cfg_E
  rw [encLeft_cons a L, encRight_cons d R, encLeft_cons (a + d + 2) L]
  have h_pre : (⟨some D, ⟨0, ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1)),
      (([1] : List (Fin 2)) ^ (d + 1)) +> (encRight1 R).cons 0⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      (((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))) <+
        (([1] : List (Fin 2)) ^ 1)) {{E}}>
        ((([1] : List (Fin 2)) ^ (d + 1)) +> (encRight1 R).cons 0)) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 1
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (e_walk_right (d + 1)
    ((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))) <+ (([1] : List (Fin 2)) ^ 1))
    ((encRight1 R).cons 0)) ?_
  rw [listblank_append_pow_add, listblank_append_pow_add]
  have h_sum : a + 1 + (1 + (d + 1)) = a + d + 2 + 1 := by omega
  rw [h_sum]
  finish

-- Mode E Rules (4 Rules)

private theorem rule_E_nil (L : List ℕ) :
    (cfg_E L []) [target_tm]⊢⁺ (cfg_B L [0]) := by
  unfold cfg_E cfg_B
  rw [encRight_nil, encRight_cons 0 [], encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_E_zero (L R : List ℕ) :
    (cfg_E L (0 :: R)) [target_tm]⊢⁺ (cfg_D (0 :: L) R) := by
  unfold cfg_E cfg_D
  rw [encRight_cons 0 R, encLeft_cons 0 L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_E_one (L R : List ℕ) :
    (cfg_E L (1 :: R)) [target_tm]⊢⁺ (cfg_B (0 :: L) (bumpHead R)) := by
  unfold cfg_E cfg_B
  rw [encRight_cons 1 R, encLeft_cons 0 L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 6

private theorem rule_E_add_two (L R : List ℕ) (d : ℕ) :
    (cfg_E L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_E (0 :: L) (d :: R)) := by
  unfold cfg_E
  rw [encRight_cons (d + 2) R, encRight_cons d R, encLeft_cons 0 L]
  have hd : d + 2 + 1 = 2 + (d + 1) := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 2 (d + 1)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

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
  | B =>
    cases L with
    | nil =>
      obtain ⟨hstep, hnone⟩ := rule_B_nil R
      exact ⟨cfg_Halt_B_nil R, hstep, Or.inr hnone⟩
    | cons a L' =>
      have h_div : 2 * (a / 2) + a % 2 = a := Nat.div_add_mod a 2
      have h_mod : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases h_mod with h0 | h1
      · have ha : a = 2 * (a / 2) := by omega
        rw [ha]
        exact ⟨cfg_C L' (List.replicate (a / 2) 0 ++ bumpHead (bumpHead R)),
          rule_B_even L' R (a / 2),
          Or.inl ⟨.C, L', List.replicate (a / 2) 0 ++ bumpHead (bumpHead R), rfl⟩⟩
      · have ha : a = 2 * (a / 2) + 1 := by omega
        rw [ha]
        exact ⟨cfg_B (bumpHead L') (List.replicate (a / 2) 0 ++ bumpHead (bumpHead R)),
          rule_B_odd L' R (a / 2),
          Or.inl ⟨.B, bumpHead L', List.replicate (a / 2) 0 ++ bumpHead (bumpHead R), rfl⟩⟩
  | C =>
    rcases L with _ | ⟨_ | a, L'⟩
    · exact ⟨cfg_D [] (bumpHead R), rule_C_nil R,
        Or.inl ⟨.D, [], bumpHead R, rfl⟩⟩
    · exact ⟨cfg_B L' (bumpHead (bumpHead R)), rule_C_zero L' R,
        Or.inl ⟨.B, L', bumpHead (bumpHead R), rfl⟩⟩
    · exact ⟨cfg_E (a :: L') (bumpHead R), rule_C_succ L' R a,
        Or.inl ⟨.E, a :: L', bumpHead R, rfl⟩⟩
  | D =>
    cases R with
    | nil =>
      exact ⟨cfg_E (bumpHead L) [], rule_D_nil L,
        Or.inl ⟨.E, bumpHead L, [], rfl⟩⟩
    | cons d R' =>
      cases L with
      | nil =>
        exact ⟨cfg_E [d + 1] R', rule_D_nil_cons R' d,
          Or.inl ⟨.E, [d + 1], R', rfl⟩⟩
      | cons a L' =>
        exact ⟨cfg_E ((a + d + 2) :: L') R', rule_D_cons_cons L' R' a d,
          Or.inl ⟨.E, (a + d + 2) :: L', R', rfl⟩⟩
  | E =>
    rcases R with _ | ⟨_ | _ | d, R'⟩
    · exact ⟨cfg_B L [0], rule_E_nil L,
        Or.inl ⟨.B, L, [0], rfl⟩⟩
    · exact ⟨cfg_D (0 :: L) R', rule_E_zero L R',
        Or.inl ⟨.D, 0 :: L, R', rfl⟩⟩
    · exact ⟨cfg_B (0 :: L) (bumpHead R'), rule_E_one L R',
        Or.inl ⟨.B, 0 :: L, bumpHead R', rfl⟩⟩
    · exact ⟨cfg_E (0 :: L) (d :: R'), rule_E_add_two L R' d,
        Or.inl ⟨.E, 0 :: L, d :: R', rfl⟩⟩

-- ============================================================================
-- Section 7: Multi-Step Contractions & Top-Level Audit Theorems
-- ============================================================================

/-- Multi-step stride-2 subtraction contraction in `cfg_E`:
 `cfg_E L ((2 * k + d) :: R) ⊢* cfg_E (0^k ++ L) (d :: R)`. -/
private theorem rule_E_sub_two_all (L R : List ℕ) (d k : ℕ) :
    (cfg_E L ((2 * k + d) :: R)) [target_tm]⊢*
    (cfg_E (List.replicate k 0 ++ L) (d :: R)) := by
  induction k generalizing L with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, List.replicate, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : 2 * (k + 1) + d = (2 * k + d) + 2 := by omega
    rw [h_split]
    refine stepStar_trans (stepPlus_stepStar (rule_E_add_two L R (2 * k + d))) ?_
    refine stepStar_trans (ih (0 :: L)) ?_
    have h_rep : List.replicate k 0 ++ (0 :: L) = List.replicate (k + 1) 0 ++ L := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]

/-- Two-step zero-pair contraction in `cfg_C`:
 `cfg_C (0 :: 0 :: L) (d :: R) ⊢⁺ cfg_C L ((d + 4) :: R)`. -/
private theorem rule_CB_zero_pair (L R : List ℕ) (d : ℕ) :
    (cfg_C (0 :: 0 :: L) (d :: R)) [target_tm]⊢⁺
    (cfg_C L ((d + 4) :: R)) := by
  refine stepPlus_trans (rule_C_zero (0 :: L) (d :: R)) ?_
  have h_b : (cfg_B (0 :: L) ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_C L ((d + 4) :: R)) := by
    simpa [bumpHead] using rule_B_even L ((d + 2) :: R) 0
  simpa [bumpHead] using h_b

/-- Multi-block zero-pair sweep in `cfg_C`:
 `cfg_C (0^(2 * k) ++ L) (d :: R) ⊢* cfg_C L ((d + 4 * k) :: R)`. -/
private theorem rule_CB_zeros_all (L R : List ℕ) (d k : ℕ) :
    (cfg_C (List.replicate (2 * k) 0 ++ L) (d :: R)) [target_tm]⊢*
    (cfg_C L ((d + 4 * k) :: R)) := by
  induction k generalizing d with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.replicate, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_rep : List.replicate (2 * (k + 1)) 0 ++ L =
        0 :: 0 :: (List.replicate (2 * k) 0 ++ L) := by
      have h2 : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
      rw [h2, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    rw [h_rep]
    refine stepStar_trans (stepPlus_stepStar (rule_CB_zero_pair (List.replicate (2 * k) 0 ++ L) R
      d)) ?_
    refine stepStar_trans (ih (d + 4)) ?_
    have h_add : d + 4 + 4 * k = d + 4 * (k + 1) := by omega
    rw [h_add]

/-- Two-step zero-pop and merge in `cfg_E`:
 `cfg_E L (0 :: d :: R) ⊢⁺ cfg_E ((d + 2) :: L) R`. -/
private theorem rule_ED_zero_merge (L R : List ℕ) (d : ℕ) :
    (cfg_E L (0 :: d :: R)) [target_tm]⊢⁺
    (cfg_E ((d + 2) :: L) R) := by
  refine stepPlus_trans (rule_E_zero L (d :: R)) ?_
  simpa using rule_D_cons_cons L R 0 d

/-- Multi-block zero-pair absorption in `cfg_E`:
 `cfg_E L (0^(2 * k) ++ R) ⊢* cfg_E (2^k ++ L) R`. -/
private theorem rule_ED_zeros_all (L R : List ℕ) (k : ℕ) :
    (cfg_E L (List.replicate (2 * k) 0 ++ R)) [target_tm]⊢*
    (cfg_E (List.replicate k 2 ++ L) R) := by
  induction k generalizing L with
  | zero =>
    simp only [List.replicate, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_rep : List.replicate (2 * (k + 1)) 0 ++ R =
        0 :: 0 :: (List.replicate (2 * k) 0 ++ R) := by
      have h2 : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
      rw [h2, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    rw [h_rep]
    refine stepStar_trans (stepPlus_stepStar (rule_ED_zero_merge L (List.replicate (2 * k) 0 ++ R)
      0)) ?_
    refine stepStar_trans (ih (2 :: L)) ?_
    have h_rep2 : List.replicate k 2 ++ (2 :: L) = List.replicate (k + 1) 2 ++ L := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep2]

/-- Inner even-head round contraction in `cfg_C`:
 `cfg_C ((a + 2) :: L) ((4 * j) :: d₁ :: R) ⊢⁺ cfg_E (a :: L) ((4 * j + d₁ + 4) :: R)`. -/
private theorem c_even_round_contract (L R : List ℕ) (a j d₁ : ℕ) :
    (cfg_C ((a + 2) :: L) ((4 * j) :: d₁ :: R)) [target_tm]⊢⁺
    (cfg_E (a :: L) ((4 * j + d₁ + 4) :: R)) := by
  have h1 : (cfg_C ((a + 2) :: L) ((4 * j) :: d₁ :: R)) [target_tm]⊢⁺
      (cfg_E ((a + 1) :: L) ((2 * (2 * j) + 1) :: d₁ :: R)) := by
    have h_mul : 4 * j + 1 = 2 * (2 * j) + 1 := by omega
    simpa [bumpHead, h_mul] using rule_C_succ L ((4 * j) :: d₁ :: R) (a + 1)
  refine stepPlus_stepStar_stepPlus h1 ?_
  refine stepStar_trans (rule_E_sub_two_all ((a + 1) :: L) (d₁ :: R) 1 (2 * j)) ?_
  have h2 : (cfg_E (List.replicate (2 * j) 0 ++ (a + 1) :: L) (1 :: d₁ :: R)) [target_tm]⊢⁺
      (cfg_B (0 :: List.replicate (2 * j) 0 ++ (a + 1) :: L) ((d₁ + 1) :: R)) := by
    simpa [bumpHead] using rule_E_one (List.replicate (2 * j) 0 ++ (a + 1) :: L) (d₁ :: R)
  refine stepStar_trans (stepPlus_stepStar h2) ?_
  have h3 : (cfg_B (0 :: List.replicate (2 * j) 0 ++ (a + 1) :: L) ((d₁ + 1) :: R)) [target_tm]⊢⁺
      (cfg_C (List.replicate (2 * j) 0 ++ (a + 1) :: L) ((d₁ + 3) :: R)) := by
    simpa [bumpHead] using rule_B_even (List.replicate (2 * j) 0 ++ (a + 1) :: L) ((d₁ + 1) :: R) 0
  refine stepStar_trans (stepPlus_stepStar h3) ?_
  refine stepStar_trans (rule_CB_zeros_all ((a + 1) :: L) R (d₁ + 3) j) ?_
  have h4 : (cfg_C ((a + 1) :: L) ((d₁ + 3 + 4 * j) :: R)) [target_tm]⊢⁺
      (cfg_E (a :: L) ((4 * j + d₁ + 4) :: R)) := by
    have h_add : d₁ + 3 + 4 * j + 1 = 4 * j + d₁ + 4 := by omega
    simpa [bumpHead, h_add] using rule_C_succ L ((d₁ + 3 + 4 * j) :: R) a
  exact stepPlus_stepStar h4

/-- One full quadratic-round contraction at the right boundary:
 `cfg_E (4 :: 0^(2 * k) ++ (a + 2) :: L) [] ⊢⁺ cfg_E (4 :: 0^(2 * (k + 1)) ++ a :: L) []`. -/
private theorem quadratic_round_step (L : List ℕ) (a k : ℕ) :
    (cfg_E (4 :: List.replicate (2 * k) 0 ++ (a + 2) :: L) []) [target_tm]⊢⁺
    (cfg_E (4 :: List.replicate (2 * (k + 1)) 0 ++ a :: L) []) := by
  refine stepPlus_stepStar_stepPlus (rule_E_nil (4 :: List.replicate (2 * k) 0 ++ (a + 2) :: L)) ?_
  have h_b : (cfg_B (4 :: List.replicate (2 * k) 0 ++ (a + 2) :: L) [0]) [target_tm]⊢⁺
      (cfg_C (List.replicate (2 * k) 0 ++ (a + 2) :: L) (0 :: 0 :: [2])) := by
    simpa [bumpHead] using rule_B_even (List.replicate (2 * k) 0 ++ (a + 2) :: L) [0] 2
  refine stepStar_trans (stepPlus_stepStar h_b) ?_
  refine stepStar_trans (rule_CB_zeros_all ((a + 2) :: L) (0 :: [2]) 0 k) ?_
  have h_c : (cfg_C ((a + 2) :: L) ((0 + 4 * k) :: 0 :: [2])) [target_tm]⊢⁺
      (cfg_E (a :: L) ((2 * (2 * (k + 1)) + 0) :: [2])) := by
    have h_eq1 : 0 + 4 * k = 4 * k := by omega
    have h_eq2 : 4 * k + 0 + 4 = 2 * (2 * (k + 1)) + 0 := by omega
    rw [h_eq1, ← h_eq2]
    exact c_even_round_contract L [2] a k 0
  refine stepStar_trans (stepPlus_stepStar h_c) ?_
  refine stepStar_trans (rule_E_sub_two_all (a :: L) [2] 0 (2 * (k + 1))) ?_
  exact stepPlus_stepStar (rule_ED_zero_merge (List.replicate (2 * (k + 1)) 0 ++ a :: L) [] 2)

/-- Multi-round quadratic loop contraction at the right boundary:
 `cfg_E (4 :: 0^(2 * k) ++ (a + 2 * n) :: L) [] ⊢* cfg_E (4 :: 0^(2 * (k + n)) ++ a :: L) []`. -/
private theorem quadratic_round_loop (L : List ℕ) (a k n : ℕ) :
    (cfg_E (4 :: List.replicate (2 * k) 0 ++ (a + 2 * n) :: L) []) [target_tm]⊢*
    (cfg_E (4 :: List.replicate (2 * (k + n)) 0 ++ a :: L) []) := by
  induction n generalizing a k with
  | zero =>
    exact ⟨0, rfl⟩
  | succ n ih =>
    have h_split : a + 2 * (n + 1) = (a + 2 * n) + 2 := by omega
    rw [h_split]
    refine stepStar_trans (stepPlus_stepStar (quadratic_round_step L (a + 2 * n) k)) ?_
    refine stepStar_trans (ih a (k + 1)) ?_
    have h_k : k + 1 + n = k + (n + 1) := by omega
    rw [h_k]

-- ============================================================================
-- Section 7B: Even-Digit Pair-Sweep & Generalized Half-Stack Round Theorems
-- ============================================================================

/-- `cfg_E` even-digit pair-sweep step: drains `2 * v0` into `v0` zeros on `L` and merges the
 next even digit `2 * v1` into `2 * v1 + 2` at the head of `L`. -/
private theorem e_even_pair_sweep (L R : List ℕ) (v0 v1 : ℕ) :
    (cfg_E L ((2 * v0) :: (2 * v1) :: R)) [target_tm]⊢⁺
    (cfg_E ((2 * v1 + 2) :: List.replicate v0 0 ++ L) R) := by
  have h_sub := rule_E_sub_two_all L ((2 * v1) :: R) 0 v0
  rw [Nat.add_zero] at h_sub
  exact stepStar_stepPlus_stepPlus h_sub
    (rule_ED_zero_merge (List.replicate v0 0 ++ L) R (2 * v1))

/-- `cfg_E` `(2, 0)`-pair pass-through: `cfg_E L (2 :: 0 :: R) ⊢⁺ cfg_E (2 :: 0 :: L) R`. -/
private theorem e_two_zero_pair (L R : List ℕ) :
    (cfg_E L (2 :: 0 :: R)) [target_tm]⊢⁺
    (cfg_E (2 :: 0 :: L) R) :=
  e_even_pair_sweep L R 1 0

/-- `cfg_E` terminal single even-digit drain into `cfg_D`:
 `cfg_E L [2 * v0] ⊢⁺ cfg_D (0 :: 0^v0 ++ L) []`. -/
private theorem e_even_single_to_D (L : List ℕ) (v0 : ℕ) :
    (cfg_E L [2 * v0]) [target_tm]⊢⁺
    (cfg_D (0 :: List.replicate v0 0 ++ L) []) := by
  have h_sub := rule_E_sub_two_all L [] 0 v0
  rw [Nat.add_zero] at h_sub
  exact stepStar_stepPlus_stepPlus h_sub
    (rule_E_zero (List.replicate v0 0 ++ L) [])

/-- `cfg_C` odd-length zero-run sweep (`0^(2 * k + 1) ++ (2 * b) :: L`):
 absorbs `2 * k` zeros into `r0`, pops the remaining `0` into `cfg_B`,
   and drains `2 * b` into `0^b`. -/
private theorem c_odd_zeros_sweep (L R : List ℕ) (b r0 k : ℕ) :
    (cfg_C (List.replicate (2 * k + 1) 0 ++ (2 * b) :: L) (r0 :: R)) [target_tm]⊢⁺
    (cfg_C L (List.replicate b 0 ++ (r0 + 4 * k + 4) :: R)) := by
  have h_rep : List.replicate (2 * k + 1) 0 ++ (2 * b) :: L =
      List.replicate (2 * k) 0 ++ (0 :: (2 * b) :: L) := by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [h_rep]
  refine stepStar_stepPlus_stepPlus (rule_CB_zeros_all (0 :: (2 * b) :: L) R r0 k) ?_
  refine stepPlus_trans (rule_C_zero ((2 * b) :: L) ((r0 + 4 * k) :: R)) ?_
  simpa [bumpHead, Nat.add_assoc] using rule_B_even L ((r0 + 4 * k + 2) :: R) b

/-- `cfg_C` even-length zero-run boundary turnaround into `cfg_E`:
 `cfg_C (0^(2 * k)) (r0 :: R) ⊢⁺ cfg_E [r0 + 4 * k + 2] R`. -/
private theorem c_even_zeros_end (R : List ℕ) (r0 k : ℕ) :
    (cfg_C (List.replicate (2 * k) 0) (r0 :: R)) [target_tm]⊢⁺
    (cfg_E [r0 + 4 * k + 2] R) := by
  have h_zeros := rule_CB_zeros_all [] R r0 k
  rw [List.append_nil] at h_zeros
  refine stepStar_stepPlus_stepPlus h_zeros ?_
  refine stepPlus_trans (rule_C_nil ((r0 + 4 * k) :: R)) ?_
  simpa [bumpHead, Nat.add_assoc] using rule_D_nil_cons R (r0 + 4 * k + 1)

/-- Mid-stack bounce across `0^(2 * k)` onto `(a + 2) :: rest` without reaching `cfg_D`:
 `cfg_C (0^(2 * k) ++ (a + 2) :: rest) (0 :: d₁ :: R) ⊢⁺ cfg_E (a :: rest) ((4 * k + d₁ + 4) ::
   R)`. -/
private theorem c_mid_stack_bounce (rest R : List ℕ) (a k d₁ : ℕ) :
    (cfg_C (List.replicate (2 * k) 0 ++ (a + 2) :: rest) (0 :: d₁ :: R)) [target_tm]⊢⁺
    (cfg_E (a :: rest) ((4 * k + d₁ + 4) :: R)) := by
  refine stepStar_stepPlus_stepPlus
    (rule_CB_zeros_all ((a + 2) :: rest) (d₁ :: R) 0 k) ?_
  have h_eq : 0 + 4 * k = 4 * k := by omega
  rw [h_eq]
  exact c_even_round_contract rest R a k d₁

/-- One full round from head `2` at the right boundary (`2 :: 0^(2 * k) ++ (a + 2) :: L`) to
  `cfg_D`:
 `cfg_E (2 :: 0^(2 * k) ++ (a + 2) :: L) [] ⊢⁺ cfg_D (0 :: 0^(2 * k + 3) ++ a :: L) []`. -/
private theorem two_round_to_D (L : List ℕ) (a k : ℕ) :
    (cfg_E (2 :: List.replicate (2 * k) 0 ++ (a + 2) :: L) []) [target_tm]⊢⁺
    (cfg_D (0 :: List.replicate (2 * k + 3) 0 ++ a :: L) []) := by
  refine stepPlus_stepStar_stepPlus (rule_E_nil (2 :: List.replicate (2 * k) 0 ++ (a + 2) :: L)) ?_
  have h_b : (cfg_B (2 :: List.replicate (2 * k) 0 ++ (a + 2) :: L) [0]) [target_tm]⊢⁺
      (cfg_C (List.replicate (2 * k) 0 ++ (a + 2) :: L) (0 :: [2])) := by
    simpa [bumpHead] using rule_B_even (List.replicate (2 * k) 0 ++ (a + 2) :: L) [0] 1
  refine stepStar_trans (stepPlus_stepStar h_b) ?_
  refine stepStar_trans (rule_CB_zeros_all ((a + 2) :: L) [2] 0 k) ?_
  have h_c : (cfg_C ((a + 2) :: L) ((0 + 4 * k) :: [2])) [target_tm]⊢⁺
      (cfg_E (a :: L) [2 * (2 * k + 3)]) := by
    have h_eq1 : 0 + 4 * k = 4 * k := by omega
    have h_eq2 : 4 * k + 2 + 4 = 2 * (2 * k + 3) := by omega
    rw [h_eq1, ← h_eq2]
    exact c_even_round_contract L [] a k 2
  refine stepStar_trans (stepPlus_stepStar h_c) ?_
  exact stepPlus_stepStar (e_even_single_to_D (a :: L) (2 * k + 3))

/-- Generalized `0 mod 4` round contraction at the right boundary (`head = 4 * (p + 1)`):
 `cfg_E ((4 * (p + 1)) :: 0^(2 * k) ++ (a + 2) :: L) [] ⊢⁺ cfg_E (4 :: 2^p ++ 0^(2 * (k + 1)) ++ a
   :: L) []`. -/
private theorem mod4_zero_round_step (L : List ℕ) (a k p : ℕ) :
    (cfg_E ((4 * (p + 1)) :: List.replicate (2 * k) 0 ++ (a + 2) :: L) []) [target_tm]⊢⁺
    (cfg_E (4 :: List.replicate p 2 ++ List.replicate (2 * (k + 1)) 0 ++ a :: L) []) := by
  refine stepPlus_stepStar_stepPlus
    (rule_E_nil ((4 * (p + 1)) :: List.replicate (2 * k) 0 ++ (a + 2) :: L)) ?_
  have h_head : 4 * (p + 1) = 2 * (2 * p + 2) := by omega
  have h_b : (cfg_B ((4 * (p + 1)) :: List.replicate (2 * k) 0 ++ (a + 2) :: L) [0]) [target_tm]⊢⁺
      (cfg_C (List.replicate (2 * k) 0 ++ (a + 2) :: L)
        (0 :: 0 :: (List.replicate (2 * p) 0 ++ [2]))) := by
    rw [h_head]
    simpa [bumpHead, List.replicate_succ, List.cons_append] using
      rule_B_even (List.replicate (2 * k) 0 ++ (a + 2) :: L) [0] (2 * p + 2)
  refine stepStar_trans (stepPlus_stepStar h_b) ?_
  refine stepStar_trans
    (rule_CB_zeros_all ((a + 2) :: L) (0 :: (List.replicate (2 * p) 0 ++ [2])) 0 k) ?_
  have h_c : (cfg_C ((a + 2) :: L) ((0 + 4 * k) :: 0 :: (List.replicate (2 * p) 0 ++ [2])))
      [target_tm]⊢⁺
      (cfg_E (a :: L) ((2 * (2 * (k + 1)) + 0) :: (List.replicate (2 * p) 0 ++ [2]))) := by
    have h_eq1 : 0 + 4 * k = 4 * k := by omega
    have h_eq2 : 4 * k + 0 + 4 = 2 * (2 * (k + 1)) + 0 := by omega
    rw [h_eq1, ← h_eq2]
    exact c_even_round_contract L (List.replicate (2 * p) 0 ++ [2]) a k 0
  refine stepStar_trans (stepPlus_stepStar h_c) ?_
  refine stepStar_trans
    (rule_E_sub_two_all (a :: L) (List.replicate (2 * p) 0 ++ [2]) 0 (2 * (k + 1))) ?_
  have h_zeros : (0 : ℕ) :: (List.replicate (2 * p) 0 ++ [2]) =
      List.replicate (2 * p) 0 ++ (0 :: [2]) := by
    rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ',
      List.append_assoc, List.singleton_append]
  rw [h_zeros]
  refine stepStar_trans
    (rule_ED_zeros_all (List.replicate (2 * (k + 1)) 0 ++ a :: L) (0 :: [2]) p) ?_
  simpa [List.append_assoc] using stepPlus_stepStar
    (rule_ED_zero_merge (List.replicate p 2 ++ (List.replicate (2 * (k + 1)) 0 ++ a :: L)) [] 2)

/-- Generalized `2 mod 4` round contraction (`head = 4 * (q + 1) + 2`) at the right boundary to
  `cfg_D`:
 `cfg_E ((4 * (q + 1) + 2) :: 0^(2 * k) ++ (a + 2) :: L) [] ⊢⁺ cfg_D (0 :: 0 :: 2^(q + 1) ++ 0^(2 *
   (k + 1)) ++ a :: L) []`. -/
private theorem mod4_two_succ_round_to_D (L : List ℕ) (a k q : ℕ) :
    (cfg_E ((4 * (q + 1) + 2) :: List.replicate (2 * k) 0 ++ (a + 2) :: L) []) [target_tm]⊢⁺
    (cfg_D (0 :: 0 :: List.replicate (q + 1) 2 ++ List.replicate (2 * (k + 1)) 0 ++ a :: L) []) :=
      by
  refine stepPlus_stepStar_stepPlus
    (rule_E_nil ((4 * (q + 1) + 2) :: List.replicate (2 * k) 0 ++ (a + 2) :: L)) ?_
  have h_head : 4 * (q + 1) + 2 = 2 * (2 * q + 3) := by omega
  have h_b : (cfg_B ((4 * (q + 1) + 2) :: List.replicate (2 * k) 0 ++ (a + 2) :: L) [0])
      [target_tm]⊢⁺
      (cfg_C (List.replicate (2 * k) 0 ++ (a + 2) :: L)
        (0 :: 0 :: (List.replicate (2 * q + 1) 0 ++ [2]))) := by
    have h_b0 := rule_B_even (List.replicate (2 * k) 0 ++ (a + 2) :: L) [0] (2 * q + 3)
    rw [← h_head] at h_b0
    have h_rep : List.replicate (2 * q + 3) 0 ++ bumpHead (bumpHead [0]) =
        0 :: 0 :: (List.replicate (2 * q + 1) 0 ++ [2]) := by
      have h_q : 2 * q + 3 = (2 * q + 1) + 1 + 1 := by omega
      rw [h_q, List.replicate_succ (n := (2 * q + 1) + 1),
        List.replicate_succ (n := 2 * q + 1), List.cons_append, List.cons_append]
      rfl
    simpa [h_rep] using h_b0
  refine stepStar_trans (stepPlus_stepStar h_b) ?_
  refine stepStar_trans
    (rule_CB_zeros_all ((a + 2) :: L) (0 :: (List.replicate (2 * q + 1) 0 ++ [2])) 0 k) ?_
  have h_c : (cfg_C ((a + 2) :: L) ((0 + 4 * k) :: 0 :: (List.replicate (2 * q + 1) 0 ++ [2])))
      [target_tm]⊢⁺
      (cfg_E (a :: L) ((2 * (2 * (k + 1)) + 0) :: (List.replicate (2 * q + 1) 0 ++ [2]))) := by
    have h_eq1 : 0 + 4 * k = 4 * k := by omega
    have h_eq2 : 4 * k + 0 + 4 = 2 * (2 * (k + 1)) + 0 := by omega
    rw [h_eq1, ← h_eq2]
    exact c_even_round_contract L (List.replicate (2 * q + 1) 0 ++ [2]) a k 0
  refine stepStar_trans (stepPlus_stepStar h_c) ?_
  refine stepStar_trans
    (rule_E_sub_two_all (a :: L) (List.replicate (2 * q + 1) 0 ++ [2]) 0 (2 * (k + 1))) ?_
  have h_zeros : (0 : ℕ) :: (List.replicate (2 * q + 1) 0 ++ [2]) =
      List.replicate (2 * (q + 1)) 0 ++ [2] := by
    have h_2q : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
    rw [h_2q, List.replicate_succ (n := 2 * q + 1), List.cons_append]
  rw [h_zeros]
  refine stepStar_trans
    (rule_ED_zeros_all (List.replicate (2 * (k + 1)) 0 ++ a :: L) [2] (q + 1)) ?_
  simpa [List.append_assoc] using stepPlus_stepStar
    (e_even_single_to_D (List.replicate (q + 1) 2 ++ (List.replicate (2 * (k + 1)) 0 ++ a :: L)) 1)

-- ============================================================================
-- Section 7C: Bottom `2^k` (`4^k`) Shield Growth, Self-Healing & Step-Closed Invariant
-- ============================================================================

/-- Alternating `(0, 2)`-pair run on `R` generated by sweeping a bottom `4^k` (`2^k` half-stack)
  shield in `cfg_B`. -/
private def zeroTwoRun : ℕ → List ℕ → List ℕ
  | 0, R => R
  | k + 1, R => 0 :: 2 :: zeroTwoRun k R

/-- Parameterized `D -> B` sweep across an arbitrary-length bottom `4^k` (`2^k` half-stack) shield:
 `cfg_B (5 :: 4^k) (0 :: zeroTwoRun j R) ⊢⁺ cfg_C [] (2 :: zeroTwoRun (j + k + 1) R)`. -/
private theorem d_sweep_twos (R : List ℕ) (k j : ℕ) :
    (cfg_B (5 :: List.replicate k 4) (0 :: zeroTwoRun j R)) [target_tm]⊢⁺
    (cfg_C [] (2 :: zeroTwoRun (j + k + 1) R)) := by
  induction k generalizing j with
  | zero =>
    simp only [List.replicate, Nat.add_zero]
    have h1 : (cfg_B [5] (0 :: zeroTwoRun j R)) [target_tm]⊢⁺
        (cfg_B [0] (0 :: zeroTwoRun (j + 1) R)) :=
      rule_B_odd [] (0 :: zeroTwoRun j R) 2
    refine stepPlus_trans h1 ?_
    simpa [bumpHead] using rule_B_even [] (0 :: zeroTwoRun (j + 1) R) 0
  | succ k ih =>
    have h1 : (cfg_B (5 :: List.replicate (k + 1) 4) (0 :: zeroTwoRun j R)) [target_tm]⊢⁺
        (cfg_B (5 :: List.replicate k 4) (0 :: zeroTwoRun (j + 1) R)) :=
      rule_B_odd (4 :: List.replicate k 4) (0 :: zeroTwoRun j R) 2
    refine stepPlus_trans h1 ?_
    have h_ih := ih (j + 1)
    have h_add : j + 1 + k + 1 = j + (k + 1) + 1 := by omega
    rw [h_add] at h_ih
    exact h_ih

/-- Multi-pair `E–D` absorption of `zeroTwoRun k R` into a `4^k` (`2^k` half-stack) prefix on `L`:
 `cfg_E L (zeroTwoRun k R) ⊢* cfg_E (4^k ++ L) R`. -/
private theorem e_sweep_zeroTwoRun (L R : List ℕ) (k : ℕ) :
    (cfg_E L (zeroTwoRun k R)) [target_tm]⊢*
    (cfg_E (List.replicate k 4 ++ L) R) := by
  induction k generalizing L with
  | zero =>
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_step : (cfg_E L (zeroTwoRun (k + 1) R)) [target_tm]⊢⁺
        (cfg_E (4 :: L) (zeroTwoRun k R)) :=
      rule_ED_zero_merge L (zeroTwoRun k R) 2
    refine stepStar_trans (stepPlus_stepStar h_step) ?_
    refine stepStar_trans (ih (4 :: L)) ?_
    have h_rep : List.replicate k 4 ++ (4 :: L) = List.replicate (k + 1) 4 ++ L := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]

/-- Parameterized `C -> D -> E` turnaround sweep reconstructing a bottom `4^(k+1)` (`2^(k+1)`
  half-stack) shield:
 `cfg_C [] (2 :: zeroTwoRun k R) ⊢⁺ cfg_E (4^(k + 1)) R`. -/
private theorem c_sweep_twos (R : List ℕ) (k : ℕ) :
    (cfg_C [] (2 :: zeroTwoRun k R)) [target_tm]⊢⁺
    (cfg_E (List.replicate (k + 1) 4) R) := by
  have h1 : (cfg_C [] (2 :: zeroTwoRun k R)) [target_tm]⊢⁺
      (cfg_D [] (3 :: zeroTwoRun k R)) :=
    rule_C_nil (2 :: zeroTwoRun k R)
  have h2 : (cfg_D [] (3 :: zeroTwoRun k R)) [target_tm]⊢⁺
      (cfg_E [4] (zeroTwoRun k R)) :=
    rule_D_nil_cons (zeroTwoRun k R) 3
  refine stepPlus_stepStar_stepPlus (stepPlus_trans h1 h2) ?_
  refine stepStar_trans (e_sweep_zeroTwoRun [4] R k) ?_
  have h_rep : List.replicate k 4 ++ [4] = List.replicate (k + 1) 4 := by
    rw [List.replicate_succ']
  rw [h_rep]

/-- Self-Healing Theorem (`1 :: 2^(m+1) ↦ 2^(m+2)` in half-stack units, `2 :: 4^(m+1) ↦ 4^(m+2)` in
  full-stack units):
 when `B` reaches a `3 :: 4^(m+1)` suffix (`bumpHead (2 :: 4^(m+1))`),
   the `D -> C` turnaround restores
 the full `4^(m+2)` bottom shield for all `m ≥ 0`. -/
private theorem round_DC_self_heal_twos (R : List ℕ) (m d : ℕ) :
    (cfg_B (3 :: List.replicate (m + 1) 4) (d :: R)) [target_tm]⊢⁺
    (cfg_E (List.replicate (m + 2) 4) ((d + 2) :: R)) := by
  have h1 : (cfg_B (3 :: List.replicate (m + 1) 4) (d :: R)) [target_tm]⊢⁺
      (cfg_B (5 :: List.replicate m 4) (0 :: zeroTwoRun 0 ((d + 2) :: R))) :=
    rule_B_odd (4 :: List.replicate m 4) (d :: R) 1
  have h2 : (cfg_B (5 :: List.replicate m 4) (0 :: zeroTwoRun 0 ((d + 2) :: R))) [target_tm]⊢⁺
      (cfg_C [] (2 :: zeroTwoRun (m + 1) ((d + 2) :: R))) := by
    simpa using d_sweep_twos ((d + 2) :: R) m 0
  exact stepPlus_trans (stepPlus_trans h1 h2) (c_sweep_twos ((d + 2) :: R) (m + 1))

/-- Shield-Growth Theorem (`(x + 2) :: 2^(k+1) ↦ 2^(k+2)` in half-stack units):
 `cfg_B ((2 * (x + 2) + 1) :: 4^(k+1)) (d :: R) ⊢⁺ cfg_E (4^(k+2)) (0 :: (0^x ++ (d + 2) :: R))`. -/
private theorem c_sweep_zero_twos_growth (R : List ℕ) (k x d : ℕ) :
    (cfg_B ((2 * (x + 2) + 1) :: List.replicate (k + 1) 4) (d :: R)) [target_tm]⊢⁺
    (cfg_E (List.replicate (k + 2) 4) (0 :: (List.replicate x 0 ++ ((d + 2) :: R)))) := by
  have h1 : (cfg_B ((2 * (x + 2) + 1) :: List.replicate (k + 1) 4) (d :: R)) [target_tm]⊢⁺
      (cfg_B (5 :: List.replicate k 4)
        (0 :: zeroTwoRun 0 (0 :: (List.replicate x 0 ++ ((d + 2) :: R))))) := by
    rw [List.replicate_succ (n := k)]
    have h_b := rule_B_odd (4 :: List.replicate k 4) (d :: R) (x + 2)
    have h_rep : List.replicate (x + 2) 0 ++ bumpHead (bumpHead (d :: R)) =
        0 :: 0 :: (List.replicate x 0 ++ ((d + 2) :: R)) := by
      have hx : x + 2 = (x + 1) + 1 := by omega
      rw [hx, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
      rfl
    rw [h_rep] at h_b
    exact h_b
  have h2 : (cfg_B (5 :: List.replicate k 4)
      (0 :: zeroTwoRun 0 (0 :: (List.replicate x 0 ++ ((d + 2) :: R))))) [target_tm]⊢⁺
      (cfg_C [] (2 :: zeroTwoRun (k + 1) (0 :: (List.replicate x 0 ++ ((d + 2) :: R))))) := by
    simpa only [Nat.zero_add] using d_sweep_twos (0 :: (List.replicate x 0 ++ ((d + 2) :: R))) k 0
  exact stepPlus_trans (stepPlus_trans h1 h2)
    (c_sweep_twos (0 :: (List.replicate x 0 ++ ((d + 2) :: R))) (k + 1))

/-- Stage 1 of the 3-Stage Shield-Growth Cycle (`(a + 1) :: 0 :: 2^(k+1) ↦ 3 :: 2^(k+1)` in
  half-stack units):
 `cfg_B ((2 * (a + 1) + 1) :: 0 :: 4^(k+1)) (d :: R) ⊢⁺ cfg_E (6 :: 4^(k+1)) (0^a ++ (d + 2) ::
   R)`. -/
private theorem round_DC_stage1_zero_twos_to_six (R : List ℕ) (a k d : ℕ) :
    (cfg_B ((2 * (a + 1) + 1) :: 0 :: List.replicate (k + 1) 4) (d :: R)) [target_tm]⊢⁺
    (cfg_E (6 :: List.replicate (k + 1) 4) (List.replicate a 0 ++ ((d + 2) :: R))) := by
  have h1 : (cfg_B ((2 * (a + 1) + 1) :: 0 :: List.replicate (k + 1) 4) (d :: R)) [target_tm]⊢⁺
      (cfg_B (1 :: List.replicate (k + 1) 4) (0 :: (List.replicate a 0 ++ ((d + 2) :: R)))) := by
    have h_b := rule_B_odd (0 :: List.replicate (k + 1) 4) (d :: R) (a + 1)
    have h_rep : List.replicate (a + 1) 0 ++ bumpHead (bumpHead (d :: R)) =
        0 :: (List.replicate a 0 ++ ((d + 2) :: R)) := by
      rw [List.replicate_succ, List.cons_append]
      rfl
    rw [h_rep] at h_b
    exact h_b
  have h2 : (cfg_B (1 :: List.replicate (k + 1) 4) (0 :: (List.replicate a 0 ++ ((d + 2) :: R))))
    [target_tm]⊢⁺
      (cfg_B (5 :: List.replicate k 4) (2 :: (List.replicate a 0 ++ ((d + 2) :: R)))) := by
    rw [List.replicate_succ (n := k)]
    exact rule_B_odd (4 :: List.replicate k 4) (0 :: (List.replicate a 0 ++ ((d + 2) :: R))) 0
  refine stepPlus_trans (stepPlus_trans h1 h2) ?_
  cases k with
  | zero =>
    have h3 : (cfg_B [5] (2 :: (List.replicate a 0 ++ ((d + 2) :: R)))) [target_tm]⊢⁺
        (cfg_C [] (2 :: zeroTwoRun 0 (0 :: 4 :: (List.replicate a 0 ++ ((d + 2) :: R))))) := by
      refine stepPlus_trans
        (rule_B_odd [] (2 :: (List.replicate a 0 ++ ((d + 2) :: R))) 2) ?_
      simpa [bumpHead, zeroTwoRun] using
        rule_B_even [] (0 :: 0 :: 4 :: (List.replicate a 0 ++ ((d + 2) :: R))) 0
    refine stepPlus_trans h3 ?_
    refine stepPlus_trans
      (c_sweep_twos (0 :: 4 :: (List.replicate a 0 ++ ((d + 2) :: R))) 0) ?_
    exact rule_ED_zero_merge [4] (List.replicate a 0 ++ ((d + 2) :: R)) 4
  | succ k' =>
    have h3 : (cfg_B (5 :: List.replicate (k' + 1) 4) (2 :: (List.replicate a 0 ++ ((d + 2) ::
      R)))) [target_tm]⊢⁺
        (cfg_B (5 :: List.replicate k' 4)
          (0 :: zeroTwoRun 0 (0 :: 4 :: (List.replicate a 0 ++ ((d + 2) :: R))))) := by
      rw [List.replicate_succ (n := k')]
      exact rule_B_odd (4 :: List.replicate k' 4) (2 :: (List.replicate a 0 ++ ((d + 2) :: R))) 2
    have h4 : (cfg_B (5 :: List.replicate k' 4)
        (0 :: zeroTwoRun 0 (0 :: 4 :: (List.replicate a 0 ++ ((d + 2) :: R))))) [target_tm]⊢⁺
        (cfg_C [] (2 :: zeroTwoRun (k' + 1) (0 :: 4 :: (List.replicate a 0 ++ ((d + 2) :: R))))) :=
          by
      simpa only [Nat.zero_add] using
        d_sweep_twos (0 :: 4 :: (List.replicate a 0 ++ ((d + 2) :: R))) k' 0
    refine stepPlus_trans (stepPlus_trans h3 h4) ?_
    refine stepPlus_trans
      (c_sweep_twos (0 :: 4 :: (List.replicate a 0 ++ ((d + 2) :: R))) (k' + 1)) ?_
    exact rule_ED_zero_merge (List.replicate (k' + 2) 4) (List.replicate a 0 ++ ((d + 2) :: R)) 4

/-- Full `D -> C` shield growth on `7 :: 4^(k+1)` (`bumpHead (6 :: 4^(k+1))`, coming from `0 ::
  4^(k+1)`):
 `cfg_B (7 :: 4^(k+1)) (d :: R) ⊢⁺ cfg_E (2 :: 4^(k+2)) ((d + 2) :: R)`. -/
private theorem round_DC_grow_twos_shield (R : List ℕ) (k d : ℕ) :
    (cfg_B (7 :: List.replicate (k + 1) 4) (d :: R)) [target_tm]⊢⁺
    (cfg_E (2 :: List.replicate (k + 2) 4) ((d + 2) :: R)) :=
  stepPlus_trans (c_sweep_zero_twos_growth R k 1 d)
    (rule_ED_zero_merge (List.replicate (k + 2) 4) ((d + 2) :: R) 0)

/-- Single `(0, 2 * b)` pair peel in `cfg_C`:
 `cfg_C (0 :: (2 * b) :: L) (r0 :: R) ⊢⁺ cfg_C L (0^b ++ (r0 + 4) :: R)`. -/
private theorem c_peel_zero_even_pair (L R : List ℕ) (b r0 : ℕ) :
    (cfg_C (0 :: (2 * b) :: L) (r0 :: R)) [target_tm]⊢⁺
    (cfg_C L (List.replicate b 0 ++ (r0 + 4) :: R)) :=
  c_odd_zeros_sweep L R b r0 0

/-- Bottom-Shielded `E`-Round Safety Theorem (Boundary Touch Case):
 when `cfg_E` sweeps `2 :: 0^(2 * m) ++ 4^(k+1)` to the bottom shield `4^(k+1)`,
   it safely transitions
 in `⊢⁺` to `cfg_D (0 :: 0^(2 * m + 3) ++ 2 :: 4^k) []` without halting,
   leaving `2 :: 4^k` ready for
 `round_DC_self_heal_twos`. -/
private theorem e_sweep_safe_of_bottom_twos (m k : ℕ) :
    (cfg_E (2 :: List.replicate (2 * m) 0 ++ List.replicate (k + 1) 4) []) [target_tm]⊢⁺
    (cfg_D (0 :: List.replicate (2 * m + 3) 0 ++ 2 :: List.replicate k 4) []) := by
  rw [List.replicate_succ]
  exact two_round_to_D (List.replicate k 4) 2 m

/-- Bottom-Shielded `E`-Round Safety Theorem (Interior Barrier Case):
 when `cfg_E` stops at `(a + 2)` above `4^(k+1)`, it completes the round in `⊢⁺` with the entire
 `4^(k+1)` bottom shield untouched. -/
private theorem e_sweep_preserve_bottom_twos (a m k : ℕ) :
    (cfg_E (2 :: List.replicate (2 * m) 0 ++ (a + 2) :: List.replicate (k + 1) 4) []) [target_tm]⊢⁺
    (cfg_D (0 :: List.replicate (2 * m + 3) 0 ++ a :: List.replicate (k + 1) 4) []) :=
  two_round_to_D (List.replicate (k + 1) 4) a m

private theorem bumpHead_ne_nil (xs : List ℕ) : bumpHead xs ≠ [] := by
  cases xs <;> exact List.cons_ne_nil _ _

private theorem replicate_append_ne_nil (k x : ℕ) {ys : List ℕ} (h : ys ≠ []) :
    List.replicate k x ++ ys ≠ [] := by
  intro h_nil
  exact h (List.append_eq_nil_iff.mp h_nil).2

/-- Step-closed non-empty stack invariant for (Holdout this machine):
 `R ≠ []` in `.C`, `L ≠ []` in `.E`, and `L ≠ [] ∨ R ≠ []` in `.B` and `.D`. -/
private def ValidStack675 : StackMode → List ℕ → List ℕ → Prop
  | .B, L, R => L ≠ [] ∨ R ≠ []
  | .C, _, R => R ≠ []
  | .D, L, R => L ≠ [] ∨ R ≠ []
  | .E, L, _ => L ≠ []

private theorem init_reaches_validStack675 :
    ∃ m L R, ((init []) [target_tm]⊢⁺ evalStackCfg1 m L R) ∧ ValidStack675 m L R :=
  ⟨.B, [0], [], init_to_cfg_B, Or.inl (List.cons_ne_nil 0 [])⟩

private theorem no_C_nil_in_valid675 (L : List ℕ) : ¬ ValidStack675 .C L [] := by
  simp [ValidStack675]

private theorem no_E_nil_in_valid675 (R : List ℕ) : ¬ ValidStack675 .E [] R := by
  simp [ValidStack675]

/-- Bottom-Positive `C`-Sweep Safety Theorem:
 when `cfg_C` reaches a bottom suffix `[a + 1]` or `[0,
   a + 1]` with positive bottom digit `a + 1 ≥ 1`,
 it transitions in `⊢⁺` to a valid `ValidStack675` state without ever entering the halting state
   `cfg_B [] R'`. -/
private theorem c_sweep_bottom_pos_safe (R : List ℕ) (a r0 : ℕ) :
    (∃ L' R', ((cfg_C [a + 1] (r0 :: R)) [target_tm]⊢⁺ (cfg_E L' R')) ∧ ValidStack675 .E L' R') ∧
    (∃ m' L' R', ((cfg_C [0, a + 1] (r0 :: R)) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack675 m' L' R' ∧ ¬(m' = .B ∧ L' = [])) := by
  refine ⟨⟨[a], (r0 + 1) :: R, rule_C_succ [] (r0 :: R) a, List.cons_ne_nil a []⟩, ?_⟩
  have h_div : 2 * ((a + 1) / 2) + (a + 1) % 2 = a + 1 := Nat.div_add_mod (a + 1) 2
  have h_mod : (a + 1) % 2 = 0 ∨ (a + 1) % 2 = 1 := by omega
  rcases h_mod with h0 | h1
  · have ha : a + 1 = 2 * ((a + 1) / 2) := by omega
    dsimp [evalStackCfg1]
    rw [ha]
    exact ⟨.C, [], List.replicate ((a + 1) / 2) 0 ++ ((r0 + 4) :: R),
      c_peel_zero_even_pair [] R ((a + 1) / 2) r0,
      replicate_append_ne_nil ((a + 1) / 2) 0 (List.cons_ne_nil (r0 + 4) R), by decide⟩
  · have ha : a + 1 = 2 * ((a + 1) / 2) + 1 := by omega
    dsimp [evalStackCfg1]
    rw [ha]
    exact ⟨.B, [0], List.replicate ((a + 1) / 2) 0 ++ ((r0 + 4) :: R),
      stepPlus_trans (rule_C_zero [2 * ((a + 1) / 2) + 1] (r0 :: R))
        (rule_B_odd [] ((r0 + 2) :: R) ((a + 1) / 2)),
      Or.inl (List.cons_ne_nil 0 []), by decide⟩

/-- Step-closure of `ValidStack675` across all 4 separator modes, isolating `cfg_B [] R`
 as the sole halting configuration. -/
private theorem validStack675_step_closed (m : StackMode) (L R : List ℕ) (h : ValidStack675 m L R) :
    (m = .B ∧ L = []) ∨
    ∃ m' L' R', ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack675 m' L' R' := by
  cases m with
  | B =>
    cases L with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons a L' =>
      right
      have h_div : 2 * (a / 2) + a % 2 = a := Nat.div_add_mod a 2
      have h_mod : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases h_mod with h0 | h1
      · have ha : a = 2 * (a / 2) := by omega
        dsimp [evalStackCfg1]
        rw [ha]
        exact ⟨.C, L', List.replicate (a / 2) 0 ++ bumpHead (bumpHead R),
          rule_B_even L' R (a / 2),
          replicate_append_ne_nil (a / 2) 0 (bumpHead_ne_nil (bumpHead R))⟩
      · have ha : a = 2 * (a / 2) + 1 := by omega
        dsimp [evalStackCfg1]
        rw [ha]
        exact ⟨.B, bumpHead L', List.replicate (a / 2) 0 ++ bumpHead (bumpHead R),
          rule_B_odd L' R (a / 2),
          Or.inl (bumpHead_ne_nil L')⟩
  | C =>
    right
    rcases L with _ | ⟨_ | a, L'⟩
    · exact ⟨.D, [], bumpHead R, rule_C_nil R, Or.inr (bumpHead_ne_nil R)⟩
    · exact ⟨.B, L', bumpHead (bumpHead R), rule_C_zero L' R,
        Or.inr (bumpHead_ne_nil (bumpHead R))⟩
    · exact ⟨.E, a :: L', bumpHead R, rule_C_succ L' R a, List.cons_ne_nil a L'⟩
  | D =>
    right
    cases R with
    | nil =>
      exact ⟨.E, bumpHead L, [], rule_D_nil L, bumpHead_ne_nil L⟩
    | cons d R' =>
      cases L with
      | nil =>
        exact ⟨.E, [d + 1], R', rule_D_nil_cons R' d, List.cons_ne_nil (d + 1) []⟩
      | cons a L' =>
        exact ⟨.E, (a + d + 2) :: L', R', rule_D_cons_cons L' R' a d,
          List.cons_ne_nil (a + d + 2) L'⟩
  | E =>
    right
    rcases R with _ | ⟨_ | _ | d, R'⟩
    · exact ⟨.B, L, [0], rule_E_nil L, Or.inl h⟩
    · exact ⟨.D, 0 :: L, R', rule_E_zero L R', Or.inl (List.cons_ne_nil 0 L)⟩
    · exact ⟨.B, 0 :: L, bumpHead R', rule_E_one L R', Or.inl (List.cons_ne_nil 0 L)⟩
    · exact ⟨.E, 0 :: L, d :: R', rule_E_add_two L R' d, List.cons_ne_nil 0 L⟩

-- ============================================================================
-- Section 7D: Whole-Stack Parameterized Prefix & Barrier-Shielded Round Closure
-- ============================================================================

/-- Inductive prefix predicate for lists of `(0, 2 * (d + 1))` pairs peeled during the `C`-sweep. -/
private inductive ZeroEvenPairs : List ℕ → Prop where
  | nil : ZeroEvenPairs []
  | cons (d : ℕ) {P : List ℕ} (hP : ZeroEvenPairs P) :
      ZeroEvenPairs (0 :: (2 * (d + 1)) :: P)

/-- Inductive prefix predicate for lists of positive even digits `2 * (d + 1)` swept during the `D
  -> B` sweep. -/
private inductive EvenPosPrefix : List ℕ → Prop where
  | nil : EvenPosPrefix []
  | cons (d : ℕ) {P : List ℕ} (hP : EvenPosPrefix P) :
      EvenPosPrefix ((2 * (d + 1)) :: P)

/-- Inductive predicate for lists of even digits on `R`. -/
private inductive EvenList : List ℕ → Prop where
  | nil : EvenList []
  | cons (v : ℕ) {R : List ℕ} (hR : EvenList R) :
      EvenList ((2 * v) :: R)

/-- Non-empty list of even digits on `R` (`(2 * v) :: R` with `EvenList R`). -/
private inductive EvenNonEmptyList : List ℕ → Prop where
  | mk (v : ℕ) {R : List ℕ} (hR : EvenList R) :
      EvenNonEmptyList ((2 * v) :: R)

private theorem evenNonEmptyList_to_evenList {R : List ℕ} (hR : EvenNonEmptyList R) :
    EvenList R := by
  rcases hR with ⟨v, hR'⟩
  exact EvenList.cons v hR'

private theorem evenList_append_zeros (d : ℕ) {R : List ℕ} (hR : EvenList R) :
    EvenList (List.replicate d 0 ++ R) := by
  induction d with
  | zero => exact hR
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append]
    exact EvenList.cons 0 ih

private theorem evenNonEmptyList_append_zeros_four (d : ℕ) {R : List ℕ} (hR : EvenList R) :
    EvenNonEmptyList (List.replicate d 0 ++ 4 :: R) := by
  cases d with
  | zero =>
    exact EvenNonEmptyList.mk 2 hR
  | succ d =>
    rw [List.replicate_succ, List.cons_append]
    exact EvenNonEmptyList.mk 0 (evenList_append_zeros d (EvenList.cons 2 hR))

private theorem evenList_zeroTwoRun (k : ℕ) {R : List ℕ} (hR : EvenList R) :
    EvenList (zeroTwoRun k R) := by
  induction k with
  | zero => exact hR
  | succ k ih =>
    exact EvenList.cons 0 (EvenList.cons 1 ih)

private theorem evenNonEmptyList_zeroTwoRun_succ (k : ℕ) :
    EvenNonEmptyList (zeroTwoRun (k + 1) []) :=
  EvenNonEmptyList.mk 0 (EvenList.cons 1 (evenList_zeroTwoRun k EvenList.nil))

/-- By induction on `ZeroEvenPairs P`, `cfg_C` peels an arbitrary prefix `P` of `(0, 2 * (d + 1))`
  pairs
 onto `R`, maintaining `0` at the head of `R` and `EvenNonEmptyList` on the tail of `R`. -/
private theorem c_peel_zeroEvenPairs_all {P : List ℕ} (hP : ZeroEvenPairs P) (L : List ℕ)
    {R : List ℕ} (hR : EvenNonEmptyList R) :
    ∃ R', EvenNonEmptyList R' ∧
      ((cfg_C (P ++ L) (0 :: R)) [target_tm]⊢* (cfg_C L (0 :: R'))) := by
  induction hP generalizing R with
  | nil =>
    exact ⟨R, hR, 0, rfl⟩
  | @cons d P' hP' ih =>
    have h_step : (cfg_C (0 :: (2 * (d + 1)) :: (P' ++ L)) (0 :: R)) [target_tm]⊢⁺
        (cfg_C (P' ++ L) (0 :: (List.replicate d 0 ++ 4 :: R))) := by
      simpa [List.replicate_succ, List.cons_append] using
        c_peel_zero_even_pair (P' ++ L) R (d + 1) 0
    have hR_next : EvenNonEmptyList (List.replicate d 0 ++ 4 :: R) :=
      evenNonEmptyList_append_zeros_four d (evenNonEmptyList_to_evenList hR)
    rcases ih hR_next with ⟨R', hR', h_rest⟩
    exact ⟨R', hR', stepStar_trans (stepPlus_stepStar h_step) h_rest⟩

/-- Simultaneous `E`-sweep drainage of any `EvenList R` onto `L` without touching the suffix `L`. -/
private theorem e_drain_evenList_pair {R : List ℕ} (hR : EvenList R) :
    (∀ (a : ℕ) (L : List ℕ), ∃ L_out, L_out ≠ [] ∧
      ((cfg_E (a :: L) R) [target_tm]⊢⁺ (cfg_B (L_out ++ L) [0]))) ∧
    (∀ (L : List ℕ), ∃ L_out, L_out ≠ [] ∧
      ((cfg_E L (0 :: R)) [target_tm]⊢⁺ (cfg_B (L_out ++ L) [0]))) := by
  induction hR with
  | nil =>
    refine ⟨fun a L => ⟨[a], List.cons_ne_nil a [], rule_E_nil (a :: L)⟩, fun L => ?_⟩
    have h1 : (cfg_E L [0]) [target_tm]⊢⁺ (cfg_D (0 :: L) []) := rule_E_zero L []
    have h2 : (cfg_D (0 :: L) []) [target_tm]⊢⁺ (cfg_E (1 :: L) []) := rule_D_nil (0 :: L)
    have h3 : (cfg_E (1 :: L) []) [target_tm]⊢⁺ (cfg_B (1 :: L) [0]) := rule_E_nil (1 :: L)
    exact ⟨[1], List.cons_ne_nil 1 [], stepPlus_trans (stepPlus_trans h1 h2) h3⟩
  | @cons v R_tail hR ih =>
    refine ⟨fun a L => ?_, fun L => ?_⟩
    · have h_sub : (cfg_E (a :: L) ((2 * v) :: R_tail)) [target_tm]⊢*
          (cfg_E (List.replicate v 0 ++ a :: L) (0 :: R_tail)) := by
        simpa using rule_E_sub_two_all (a :: L) R_tail 0 v
      rcases ih.2 (List.replicate v 0 ++ a :: L) with ⟨L_out, hne, h_rest⟩
      refine ⟨L_out ++ List.replicate v 0 ++ [a], ?_, ?_⟩
      · intro h_nil
        have h1 := (List.append_eq_nil_iff.mp h_nil).1
        exact hne (List.append_eq_nil_iff.mp h1).1
      · simpa [List.append_assoc] using stepStar_stepPlus_stepPlus h_sub h_rest
    · have h_merge : (cfg_E L (0 :: (2 * v) :: R_tail)) [target_tm]⊢⁺
          (cfg_E ((2 * v + 2) :: L) R_tail) :=
        rule_ED_zero_merge L R_tail (2 * v)
      rcases ih.1 (2 * v + 2) L with ⟨L_out, hne, h_rest⟩
      exact ⟨L_out, hne, stepPlus_trans h_merge h_rest⟩

/-- Barrier bounce and full `E`-drainage: when `cfg_C` reaches a barrier `(a + 2) :: L_shield`
 with `0 :: R` on the right stack (`EvenNonEmptyList R`), it bounces at `a + 2` into `cfg_E`
 and drains `R` to `cfg_B (L_prefix ++ a :: L_shield) [0]` without touching `L_shield`. -/
private theorem c_barrier_bounce_and_drain (L_shield : List ℕ) (a : ℕ)
    {R : List ℕ} (hR : EvenNonEmptyList R) :
    ∃ L_prefix, L_prefix ≠ [] ∧
      ((cfg_C ((a + 2) :: L_shield) (0 :: R)) [target_tm]⊢⁺
        (cfg_B (L_prefix ++ a :: L_shield) [0])) := by
  rcases hR with @⟨v, R_tail, hR_tail⟩
  have h_bounce : (cfg_C ((a + 2) :: L_shield) (0 :: (2 * v) :: R_tail)) [target_tm]⊢⁺
      (cfg_E (a :: L_shield) ((2 * (v + 2)) :: R_tail)) := by
    have h_c := c_even_round_contract L_shield R_tail a 0 (2 * v)
    have h_eq : 4 * 0 + 2 * v + 4 = 2 * (v + 2) := by omega
    rw [h_eq] at h_c
    exact h_c
  have h_sub : (cfg_E (a :: L_shield) ((2 * (v + 2)) :: R_tail)) [target_tm]⊢*
      (cfg_E (List.replicate (v + 2) 0 ++ a :: L_shield) (0 :: R_tail)) := by
    simpa using rule_E_sub_two_all (a :: L_shield) R_tail 0 (v + 2)
  rcases (e_drain_evenList_pair hR_tail).2 (List.replicate (v + 2) 0 ++ a :: L_shield) with
    ⟨L_out, hne, h_drain⟩
  refine ⟨L_out ++ List.replicate (v + 2) 0, ?_, ?_⟩
  · intro h_nil
    exact hne (List.append_eq_nil_iff.mp h_nil).1
  · have h_all := stepPlus_trans h_bounce (stepStar_stepPlus_stepPlus h_sub h_drain)
    simpa [List.append_assoc] using h_all

/-- Whole-Stack Barrier-Shielded Round Closure Theorem (`ZeroEvenPairs` Prefix + Countdown Barrier
  + `4^(k+1)` Shield):
 peeling an arbitrary prefix `P` of `(0,
   2 * (d + 1))` pairs above `(a + 2) :: 4^(k+1)` stops at `(a + 2)`
 and transitions in `⊢⁺` to `cfg_B (L_prefix ++ a :: 4^(k+1)) [0]` (and via
   `e_sweep_preserve_bottom_twos`
 on even zero-runs), leaving the entire bottom `List.replicate (k + 1) 4` shield 100% intact. -/
private theorem full_round_zeroEvenPairs_barrier_preserves_shield {P : List ℕ} (hP : ZeroEvenPairs
  P)
    (a k : ℕ) :
    (∃ L_prefix, L_prefix ≠ [] ∧
      ((cfg_C (P ++ (a + 2) :: List.replicate (k + 1) 4) (0 :: zeroTwoRun (k + 1) [])) [target_tm]⊢⁺
        (cfg_B (L_prefix ++ a :: List.replicate (k + 1) 4) [0]))) ∧
    (∃ L_prefix, L_prefix ≠ [] ∧
      ((cfg_E (2 :: (P ++ (a + 2) :: List.replicate (k + 1) 4)) []) [target_tm]⊢⁺
        (cfg_B (L_prefix ++ a :: List.replicate (k + 1) 4) [0]))) ∧
    ((cfg_E (2 :: List.replicate (2 * k) 0 ++ (a + 2) :: List.replicate (k + 1) 4) []) [target_tm]⊢⁺
      (cfg_B (1 :: List.replicate (2 * k + 3) 0 ++ a :: List.replicate (k + 1) 4) [0])) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases c_peel_zeroEvenPairs_all hP ((a + 2) :: List.replicate (k + 1) 4)
        (evenNonEmptyList_zeroTwoRun_succ k) with ⟨R', hR', h_peel⟩
    rcases c_barrier_bounce_and_drain (List.replicate (k + 1) 4) a hR' with
      ⟨L_prefix, hne, h_bounce⟩
    exact ⟨L_prefix, hne, stepStar_stepPlus_stepPlus h_peel h_bounce⟩
  · have h_start : (cfg_E (2 :: (P ++ (a + 2) :: List.replicate (k + 1) 4)) []) [target_tm]⊢⁺
        (cfg_C (P ++ (a + 2) :: List.replicate (k + 1) 4) (0 :: [2])) := by
      refine stepPlus_trans (rule_E_nil (2 :: (P ++ (a + 2) :: List.replicate (k + 1) 4))) ?_
      simpa [bumpHead] using rule_B_even (P ++ (a + 2) :: List.replicate (k + 1) 4) [0] 1
    rcases c_peel_zeroEvenPairs_all hP ((a + 2) :: List.replicate (k + 1) 4)
        (EvenNonEmptyList.mk 1 EvenList.nil) with ⟨R', hR', h_peel⟩
    rcases c_barrier_bounce_and_drain (List.replicate (k + 1) 4) a hR' with
      ⟨L_prefix, hne, h_bounce⟩
    exact ⟨L_prefix, hne, stepPlus_trans h_start (stepStar_stepPlus_stepPlus h_peel h_bounce)⟩
  · have h_e := e_sweep_preserve_bottom_twos a k k
    have h_d : (cfg_D (0 :: List.replicate (2 * k + 3) 0 ++ a :: List.replicate (k + 1) 4) [])
        [target_tm]⊢⁺
        (cfg_B (1 :: List.replicate (2 * k + 3) 0 ++ a :: List.replicate (k + 1) 4) [0]) :=
      stepPlus_trans
        (rule_D_nil (0 :: List.replicate (2 * k + 3) 0 ++ a :: List.replicate (k + 1) 4))
        (rule_E_nil (1 :: List.replicate (2 * k + 3) 0 ++ a :: List.replicate (k + 1) 4))
    exact stepPlus_trans h_e h_d

/-- By induction on `EvenPosPrefix P`, `cfg_B` sweeps any positive-even prefix `P` above `L_tail`
 onto `R`, maintaining `0` at the head of `R`. -/
private theorem b_sweep_evenPosPrefix {P : List ℕ} (hP : EvenPosPrefix P) (L_tail R : List ℕ) :
    ∃ R_prefix,
      (cfg_B (bumpHead (P ++ L_tail)) (0 :: R)) [target_tm]⊢*
      (cfg_B (bumpHead L_tail) (0 :: (R_prefix ++ R))) := by
  induction hP generalizing R with
  | nil =>
    exact ⟨[], 0, rfl⟩
  | @cons d P' hP' ih =>
    have h_step : (cfg_B ((2 * (d + 1) + 1) :: (P' ++ L_tail)) (0 :: R)) [target_tm]⊢⁺
        (cfg_B (bumpHead (P' ++ L_tail)) (0 :: (List.replicate d 0 ++ 2 :: R))) := by
      simpa [List.replicate_succ, List.cons_append, bumpHead] using
        rule_B_odd (P' ++ L_tail) (0 :: R) (d + 1)
    rcases ih (List.replicate d 0 ++ 2 :: R) with ⟨R_pre, h_rest⟩
    refine ⟨R_pre ++ List.replicate d 0 ++ [2], ?_⟩
    have h_all := stepStar_trans (stepPlus_stepStar h_step) h_rest
    simpa [List.append_assoc, bumpHead] using h_all

/-- Whole-Stack `D -> B` Positive-Even Prefix + Bottom Shield Sweep (`d_sweep_evenPosPrefix_all`):
 for any `EvenPosPrefix P` above `4 :: List.replicate k 4` (`bumpHead = 5 :: List.replicate k 4`),
 `cfg_B` sweeps `P` and the bottom `4^(k+1)` shield onto `R`, landing on
 `cfg_C [] (2 :: zeroTwoRun (k + 1) (R_prefix ++ R))` and reconstructing `4^(k+2)` in `cfg_E`. -/
private theorem d_sweep_evenPosPrefix_all {P : List ℕ} (hP : EvenPosPrefix P) (R : List ℕ) (k : ℕ) :
    ∃ R_prefix,
      ((cfg_B (bumpHead (P ++ 4 :: List.replicate k 4)) (0 :: R)) [target_tm]⊢⁺
        (cfg_C [] (2 :: zeroTwoRun (k + 1) (R_prefix ++ R)))) ∧
      ((cfg_B (bumpHead (P ++ 4 :: List.replicate k 4)) (0 :: R)) [target_tm]⊢⁺
        (cfg_E (List.replicate (k + 2) 4) (R_prefix ++ R))) := by
  rcases b_sweep_evenPosPrefix hP (4 :: List.replicate k 4) R with ⟨R_prefix, h_pre⟩
  have h_twos : (cfg_B (5 :: List.replicate k 4) (0 :: (R_prefix ++ R))) [target_tm]⊢⁺
      (cfg_C [] (2 :: zeroTwoRun (k + 1) (R_prefix ++ R))) := by
    simpa [zeroTwoRun] using d_sweep_twos (R_prefix ++ R) k 0
  have h_to_C : (cfg_B (bumpHead (P ++ 4 :: List.replicate k 4)) (0 :: R)) [target_tm]⊢⁺
      (cfg_C [] (2 :: zeroTwoRun (k + 1) (R_prefix ++ R))) :=
    stepStar_stepPlus_stepPlus h_pre h_twos
  exact ⟨R_prefix, h_to_C, stepPlus_trans h_to_C (c_sweep_twos (R_prefix ++ R) (k + 1))⟩

-- ============================================================================
-- Section 7E: Multi-Round Self-Healing & 3-Stage Shield-Growth Closures
-- ============================================================================

private theorem evenList_append {R1 R2 : List ℕ} (h1 : EvenList R1) (h2 : EvenList R2) :
    EvenList (R1 ++ R2) := by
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

private theorem evenNonEmptyList_append_zeros_two (a : ℕ) {R : List ℕ} (hR : EvenList R) :
    EvenNonEmptyList (List.replicate a 0 ++ 2 :: R) := by
  cases a with
  | zero =>
    exact EvenNonEmptyList.mk 1 hR
  | succ a =>
    rw [List.replicate_succ, List.cons_append]
    exact EvenNonEmptyList.mk 0 (evenList_append_zeros a (EvenList.cons 1 hR))

/-- Strengthened `B`-sweep over any `EvenPosPrefix P`: produces an `EvenList R_prefix` on `R`. -/
private theorem b_sweep_evenPosPrefix_evenList {P : List ℕ} (hP : EvenPosPrefix P) (L_tail R : List
  ℕ) :
    ∃ R_prefix, EvenList R_prefix ∧
      ((cfg_B (bumpHead (P ++ L_tail)) (0 :: R)) [target_tm]⊢*
        (cfg_B (bumpHead L_tail) (0 :: (R_prefix ++ R)))) := by
  induction hP generalizing R with
  | nil =>
    exact ⟨[], EvenList.nil, 0, rfl⟩
  | @cons d P' hP' ih =>
    have h_step : (cfg_B ((2 * (d + 1) + 1) :: (P' ++ L_tail)) (0 :: R)) [target_tm]⊢⁺
        (cfg_B (bumpHead (P' ++ L_tail)) (0 :: (List.replicate d 0 ++ 2 :: R))) := by
      simpa [List.replicate_succ, List.cons_append, bumpHead] using
        rule_B_odd (P' ++ L_tail) (0 :: R) (d + 1)
    rcases ih (List.replicate d 0 ++ 2 :: R) with ⟨R_pre, hR_pre, h_rest⟩
    refine ⟨R_pre ++ (List.replicate d 0 ++ [2]),
      evenList_append hR_pre (evenList_append_zeros d (EvenList.cons 1 EvenList.nil)), ?_⟩
    have h_all := stepStar_trans (stepPlus_stepStar h_step) h_rest
    simpa [List.append_assoc, bumpHead] using h_all

/-- Shield-preserving `E`-drainage of any `EvenNonEmptyList R`: drains `R` onto `L_shield`
 without modifying `L_shield`, landing at `cfg_B (L_prefix ++ L_shield) [0]` with
 `L_prefix ≠ []` and `ValidStack675`. -/
private theorem e_drain_evenNonEmptyList_shield (L_shield : List ℕ)
    {R : List ℕ} (hR : EvenNonEmptyList R) :
    ∃ L_prefix, L_prefix ≠ [] ∧
      ((cfg_E L_shield R) [target_tm]⊢⁺ (cfg_B (L_prefix ++ L_shield) [0])) ∧
      ValidStack675 .B (L_prefix ++ L_shield) [0] := by
  rcases hR with @⟨v, R_tail, hR_tail⟩
  have h_sub : (cfg_E L_shield ((2 * v) :: R_tail)) [target_tm]⊢*
      (cfg_E (List.replicate v 0 ++ L_shield) (0 :: R_tail)) := by
    simpa using rule_E_sub_two_all L_shield R_tail 0 v
  rcases (e_drain_evenList_pair hR_tail).2 (List.replicate v 0 ++ L_shield) with
    ⟨L_out, hne, h_drain⟩
  refine ⟨L_out ++ List.replicate v 0, ?_, ?_, Or.inr (List.cons_ne_nil 0 [])⟩
  · intro h_nil
    exact hne (List.append_eq_nil_iff.mp h_nil).1
  · simpa [List.append_assoc] using stepStar_stepPlus_stepPlus h_sub h_drain

/-- Whole-Round Self-Healing Closure (`full_round_DC_self_heal_and_drain`):
 for any `EvenPosPrefix P` above a damaged `2 :: 4^(k+1)` bottom shield, a full
 `B -> C -> D -> E -> B` sweep heals `2 :: 4^(k+1)` into an intact `4^(k+2)` bottom shield
 and drains the right stack to `cfg_B (L_prefix ++ 4^(k+2)) [0]` with `L_prefix ≠ []`. -/
private theorem full_round_DC_self_heal_and_drain {P : List ℕ} (hP : EvenPosPrefix P) (k : ℕ) :
    ∃ L_prefix, L_prefix ≠ [] ∧
      ((cfg_B (bumpHead (P ++ 2 :: List.replicate (k + 1) 4)) [0]) [target_tm]⊢⁺
        (cfg_B (L_prefix ++ List.replicate (k + 2) 4) [0])) ∧
      ValidStack675 .B (L_prefix ++ List.replicate (k + 2) 4) [0] := by
  rcases b_sweep_evenPosPrefix_evenList hP (2 :: List.replicate (k + 1) 4) [] with
    ⟨R_prefix, hR_prefix, h_sweep⟩
  rw [List.append_nil] at h_sweep
  have h_heal : (cfg_B (3 :: List.replicate (k + 1) 4) (0 :: R_prefix)) [target_tm]⊢⁺
      (cfg_E (List.replicate (k + 2) 4) (2 :: R_prefix)) :=
    round_DC_self_heal_twos R_prefix k 0
  rcases e_drain_evenNonEmptyList_shield (List.replicate (k + 2) 4)
      (EvenNonEmptyList.mk 1 hR_prefix) with ⟨L_prefix, hne, h_drain, hvalid⟩
  exact ⟨L_prefix, hne,
    stepStar_stepPlus_stepPlus h_sweep (stepPlus_trans h_heal h_drain), hvalid⟩

/-- Whole-Round Direct Shield Growth (`full_round_DC_direct_growth_and_drain`):
 for any `EvenPosPrefix P` above `(2 * (x + 2)) :: 4^(k+1)`, a full `B -> C -> D -> E -> B`
 round grows the bottom shield to `4^(k+2)` and drains `R` back to `cfg_B (L_prefix ++ 4^(k+2))
   [0]`. -/
private theorem full_round_DC_direct_growth_and_drain {P : List ℕ} (hP : EvenPosPrefix P) (k x : ℕ)
  :
    ∃ L_prefix, L_prefix ≠ [] ∧
      ((cfg_B (bumpHead (P ++ (2 * (x + 2)) :: List.replicate (k + 1) 4)) [0]) [target_tm]⊢⁺
        (cfg_B (L_prefix ++ List.replicate (k + 2) 4) [0])) ∧
      ValidStack675 .B (L_prefix ++ List.replicate (k + 2) 4) [0] := by
  rcases b_sweep_evenPosPrefix_evenList hP ((2 * (x + 2)) :: List.replicate (k + 1) 4) [] with
    ⟨R_prefix, hR_prefix, h_sweep⟩
  rw [List.append_nil] at h_sweep
  have h_grow : (cfg_B ((2 * (x + 2) + 1) :: List.replicate (k + 1) 4) (0 :: R_prefix))
    [target_tm]⊢⁺
      (cfg_E (List.replicate (k + 2) 4) (0 :: (List.replicate x 0 ++ (2 :: R_prefix)))) :=
    c_sweep_zero_twos_growth R_prefix k x 0
  have hR_all : EvenNonEmptyList (0 :: (List.replicate x 0 ++ (2 :: R_prefix))) :=
    EvenNonEmptyList.mk 0 (evenList_append_zeros x (EvenList.cons 1 hR_prefix))
  rcases e_drain_evenNonEmptyList_shield (List.replicate (k + 2) 4) hR_all with
    ⟨L_prefix, hne, h_drain, hvalid⟩
  exact ⟨L_prefix, hne,
    stepStar_stepPlus_stepPlus h_sweep (stepPlus_trans h_grow h_drain), hvalid⟩

/-- Whole-Round 3-Stage Shield-Growth & Self-Healing Closure (`full_round_DC_grow_and_shield_safe`):
 couples arbitrary `EvenPosPrefix` prefixes with all three stages of the bottom shield growth cycle
 (`(2*(a+1)) :: 0 :: 4^(k+1) ↦ 6 :: 4^(k+1) ↦ 2 :: 4^(k+2) ↦ 4^(k+3)`), returning to `cfg_B _ [0]`
 with a non-empty prefix and `ValidStack675` at every stage. -/
private theorem full_round_DC_grow_and_shield_safe
    {P1 P2 P3 : List ℕ} (hP1 : EvenPosPrefix P1) (hP2 : EvenPosPrefix P2) (hP3 : EvenPosPrefix P3)
    (a k : ℕ) :
    (∃ L1, L1 ≠ [] ∧
      ((cfg_B (bumpHead (P1 ++ (2 * (a + 1)) :: 0 :: List.replicate (k + 1) 4)) [0]) [target_tm]⊢⁺
        (cfg_B (L1 ++ 6 :: List.replicate (k + 1) 4) [0])) ∧
      ValidStack675 .B (L1 ++ 6 :: List.replicate (k + 1) 4) [0]) ∧
    (∃ L2, L2 ≠ [] ∧
      ((cfg_B (bumpHead (P2 ++ 6 :: List.replicate (k + 1) 4)) [0]) [target_tm]⊢⁺
        (cfg_B (L2 ++ 2 :: List.replicate (k + 2) 4) [0])) ∧
      ValidStack675 .B (L2 ++ 2 :: List.replicate (k + 2) 4) [0]) ∧
    (∃ L3, L3 ≠ [] ∧
      ((cfg_B (bumpHead (P3 ++ 2 :: List.replicate (k + 2) 4)) [0]) [target_tm]⊢⁺
        (cfg_B (L3 ++ List.replicate (k + 3) 4) [0])) ∧
      ValidStack675 .B (L3 ++ List.replicate (k + 3) 4) [0]) := by
  refine ⟨?_, ?_, full_round_DC_self_heal_and_drain hP3 (k + 1)⟩
  · rcases b_sweep_evenPosPrefix_evenList hP1
        ((2 * (a + 1)) :: 0 :: List.replicate (k + 1) 4) [] with ⟨R1, hR1, h_sweep1⟩
    rw [List.append_nil] at h_sweep1
    have h_st1 : (cfg_B ((2 * (a + 1) + 1) :: 0 :: List.replicate (k + 1) 4) (0 :: R1))
      [target_tm]⊢⁺
        (cfg_E (6 :: List.replicate (k + 1) 4) (List.replicate a 0 ++ (2 :: R1))) :=
      round_DC_stage1_zero_twos_to_six R1 a k 0
    rcases e_drain_evenNonEmptyList_shield (6 :: List.replicate (k + 1) 4)
        (evenNonEmptyList_append_zeros_two a hR1) with ⟨L1, hne1, h_drain1, hvalid1⟩
    exact ⟨L1, hne1, stepStar_stepPlus_stepPlus h_sweep1 (stepPlus_trans h_st1 h_drain1), hvalid1⟩
  · rcases b_sweep_evenPosPrefix_evenList hP2 (6 :: List.replicate (k + 1) 4) [] with
      ⟨R2, hR2, h_sweep2⟩
    rw [List.append_nil] at h_sweep2
    have h_st2 : (cfg_B (7 :: List.replicate (k + 1) 4) (0 :: R2)) [target_tm]⊢⁺
        (cfg_E (2 :: List.replicate (k + 2) 4) (2 :: R2)) :=
      round_DC_grow_twos_shield R2 k 0
    rcases e_drain_evenNonEmptyList_shield (2 :: List.replicate (k + 2) 4)
        (EvenNonEmptyList.mk 1 hR2) with ⟨L2, hne2, h_drain2, hvalid2⟩
    exact ⟨L2, hne2, stepStar_stepPlus_stepPlus h_sweep2 (stepPlus_trans h_st2 h_drain2), hvalid2⟩

/-- Multi-Round Quadratic Barrier Countdown & Boundary-Touch Shield Safety
  (`multi_round_quadratic_barrier_shield_loop`):
 1. Across `n + 1` consecutive rounds, an interior barrier `a + 2 * (n + 1)` above `4^(k+1)`
 counts down in `⊢⁺` to `a` while growing the zero-run from `2 * m` to `2 * (m + n + 1)` and
 preserving `4^(k+1)` intact (`ValidStack675`).
 2. When a `2 :: 0^(2*m)` sweep touches the `4^(k+1)` shield directly, it safely transitions
 to `cfg_B (1 :: 0^(2*m+3) ++ 2 :: 4^k) [0]` (`ValidStack675`),
   priming `2 :: 4^k` for self-healing. -/
private theorem multi_round_quadratic_barrier_shield_loop (a m n k : ℕ) :
    (((cfg_E (4 :: List.replicate (2 * m) 0 ++ (a + 2 * (n + 1)) :: List.replicate (k + 1) 4) [])
        [target_tm]⊢⁺
      (cfg_E (4 :: List.replicate (2 * (m + n + 1)) 0 ++ a :: List.replicate (k + 1) 4) [])) ∧
      ValidStack675 .E
        (4 :: List.replicate (2 * (m + n + 1)) 0 ++ a :: List.replicate (k + 1) 4) []) ∧
    (((cfg_E (2 :: List.replicate (2 * m) 0 ++ List.replicate (k + 1) 4) []) [target_tm]⊢⁺
      (cfg_B (1 :: List.replicate (2 * m + 3) 0 ++ 2 :: List.replicate k 4) [0])) ∧
      ValidStack675 .B (1 :: List.replicate (2 * m + 3) 0 ++ 2 :: List.replicate k 4) [0]) := by
  refine ⟨⟨?_, List.cons_ne_nil _ _⟩, ⟨?_, Or.inl (List.cons_ne_nil _ _)⟩⟩
  · have h_loop := quadratic_round_loop (List.replicate (k + 1) 4) (a + 2) m n
    have h_eq1 : (a + 2) + 2 * n = a + 2 * (n + 1) := by omega
    rw [h_eq1] at h_loop
    exact stepStar_stepPlus_stepPlus h_loop
      (quadratic_round_step (List.replicate (k + 1) 4) a (m + n))
  · exact stepPlus_trans (e_sweep_safe_of_bottom_twos m k)
      (stepPlus_trans
        (rule_D_nil (0 :: List.replicate (2 * m + 3) 0 ++ 2 :: List.replicate k 4))
        (rule_E_nil (1 :: List.replicate (2 * m + 3) 0 ++ 2 :: List.replicate k 4)))

/-- Direct 2-step halting from `cfg_C [0] R` when a `0` reaches the bottom of `L` in Mode `C`:
 `cfg_C [0] R ⊢⁺ cfg_B [] (bumpHead (bumpHead R)) ⊢⁺ cfg_Halt_B_nil (bumpHead (bumpHead R))`. -/
private theorem c_zero_bottom_halts (R : List ℕ) :
    ((cfg_C [0] R) [target_tm]⊢⁺ (cfg_Halt_B_nil (bumpHead (bumpHead R)))) ∧
    (step target_tm (cfg_Halt_B_nil (bumpHead (bumpHead R)))).isNone := by
  obtain ⟨hhalt, hnone⟩ := rule_B_nil (bumpHead (bumpHead R))
  exact ⟨stepPlus_trans (rule_C_zero [] R) hhalt, hnone⟩

/-- Infinite family of 2-block `cfg_B [2 * k, 0] R` configurations satisfying `ValidStack675`
 that erode the top `2 * k` block into `cfg_C [0] ...` and halt via `rule_B_nil`. -/
private theorem b_even_zero_bottom_halts (k : ℕ) (R : List ℕ) :
    ((cfg_B [2 * k, 0] R) [target_tm]⊢⁺
      (cfg_Halt_B_nil (bumpHead (bumpHead (List.replicate k 0 ++ bumpHead (bumpHead R)))))) ∧
    (step target_tm
      (cfg_Halt_B_nil (bumpHead (bumpHead (List.replicate k 0 ++ bumpHead (bumpHead R)))))).isNone ∧
    ValidStack675 .B [2 * k, 0] R := by
  obtain ⟨hc, hnone⟩ := c_zero_bottom_halts (List.replicate k 0 ++ bumpHead (bumpHead R))
  exact ⟨stepPlus_trans (rule_B_even [0] R k) hc, hnone, Or.inl (List.cons_ne_nil _ _)⟩

/-- Explicit multi-round boundary-erosion counterexample (`counterexample_C_two_erodes_and_halts`):
 when a damaged singleton `[2]` bottom block (produced by eroding a singleton `[4]` shield at `k =
   0`
 in `multi_round_quadratic_barrier_shield_loop`) is hit in `cfg_C [2] [0, 1]` before self-healing,
 it erodes `[2] ↦ [1] ↦ [0]`, drains `[5]` to `cfg_B [0, 0, 0, 0] [0]`,
   sweeps the zero-pairs in `cfg_C`,
 and halts at `cfg_Halt_B_nil [8]`. -/
private theorem counterexample_C_two_erodes_and_halts :
    ((cfg_C [2] [0, 1]) [target_tm]⊢⁺ (cfg_Halt_B_nil [8])) ∧
    (step target_tm (cfg_Halt_B_nil [8])).isNone ∧
    ValidStack675 .C [2] [0, 1] := by
  have h1 : (cfg_C [2] [0, 1]) [target_tm]⊢⁺ (cfg_E [1] [1, 1]) :=
    rule_C_succ [] [0, 1] 1
  have h2 : (cfg_E [1] [1, 1]) [target_tm]⊢⁺ (cfg_B [0, 1] [2]) :=
    rule_E_one [1] [1]
  have h3 : (cfg_B [0, 1] [2]) [target_tm]⊢⁺ (cfg_C [1] [4]) :=
    rule_B_even [1] [2] 0
  have h4 : (cfg_C [1] [4]) [target_tm]⊢⁺ (cfg_E [0] [5]) :=
    rule_C_succ [] [4] 0
  have h5 : (cfg_E [0] [5]) [target_tm]⊢* (cfg_E [0, 0, 0] [1]) :=
    rule_E_sub_two_all [0] [] 1 2
  have h6 : (cfg_E [0, 0, 0] [1]) [target_tm]⊢⁺ (cfg_B [0, 0, 0, 0] [0]) :=
    rule_E_one [0, 0, 0] []
  have h7 : (cfg_B [0, 0, 0, 0] [0]) [target_tm]⊢⁺ (cfg_C [0, 0, 0] [2]) :=
    rule_B_even [0, 0, 0] [0] 0
  have h8 : (cfg_C [0, 0, 0] [2]) [target_tm]⊢⁺ (cfg_C [0] [6]) :=
    rule_CB_zero_pair [0] [] 2
  obtain ⟨h9, hnone⟩ := c_zero_bottom_halts [6]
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
  refine ⟨[.B, .C, .D, .E], by decide, ?_⟩
  intro m; cases m <;> simp

private theorem audit_modes_valid : IsValidStackModes encLeft1 encRight1 evalStackCfg1 := by
  intro m; cases m with
  | B => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | C => exact ⟨C, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | D => exact ⟨D, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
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
  have h2 := stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar (rule_B_even [] [] 0))
  have h3 := stepPlus_stepStar_stepPlus h2 (stepPlus_stepStar (rule_C_nil [1]))
  have h4 := stepPlus_stepStar_stepPlus h3 (stepPlus_stepStar (rule_D_nil_cons [] 2))
  have h5 := stepPlus_stepStar_stepPlus h4 (stepPlus_stepStar (rule_E_nil [3]))
  have h6 := stepPlus_stepStar_stepPlus h5 (stepPlus_stepStar (rule_B_odd [] [0] 1))
  exact ⟨.B, [0], [0, 2], h6, by simp, ⟨2, by simp⟩⟩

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
  Or.inr ⟨.E, .D, 0, id, fun L => 0 :: L,
    fun s => by simp, fun z L R => rule_E_zero L (z :: R)⟩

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

end BusyBeaver.M_1RB1LC_1LAHHH_1LD0LA_1RE0LE_0RF1RE_1LB1RD
