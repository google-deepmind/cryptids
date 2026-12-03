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
# Busy Beaver Holdout `1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC`.

E1 sibling of `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB` in the 2nd-Order Stride-k Digit-Stack
family (`B1`/`E1`/`E0`/`C1`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_HHH1LC

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 5, 0 => none
  | 5, 1 => some (some 2, Stmt.write 1 Dir.left)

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

/-- Iterated `bumpHead` by `k` steps. -/
private def bumpHeadN : ℕ → List ℕ → List ℕ
  | 0, L => L
  | k + 1, L => bumpHeadN k (bumpHead L)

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

/-- Right-moving separator mode `B1`: state `B` scanning `1` between `encLeft1 L` and `encRight1
  R`. -/
private def cfg_B1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨1, encLeft1 L, encRight1 R⟩⟩

/-- Right-moving split mode `E1`: state `E` scanning `1` between `encLeft1 L` and `encRight1 R`. -/
private def cfg_E1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨1, encLeft1 L, encRight1 R⟩⟩

/-- Left-moving peel mode `E0`: state `E` scanning `0` between `encLeft1 L` and `encRight1 R`. -/
private def cfg_E0 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, encLeft1 L, encRight1 R⟩⟩

/-- Left-moving block-scan mode `C1`: state `C` stepping onto `encLeft1 L` with `encRight1 R` on
  the right. -/
private def cfg_C1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  encLeft1 L <{{C}} encRight1 R

/-- Halting configuration reached from `cfg_C1 (1 :: L) R` in 2 steps at state `F` on `0`. -/
private def cfg_Halt (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨0, encLeft1 L, encRight1 (bumpHead (bumpHead R))⟩⟩

/-- Complete 2nd-order stack configuration space `(mode, L, R)`. -/
private inductive StackMode
  | B1
  | E1
  | E0
  | C1
  deriving DecidableEq

private def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .B1, L, R => cfg_B1 L R
  | .E1, L, R => cfg_E1 L R
  | .E0, L, R => cfg_E0 L R
  | .C1, L, R => cfg_C1 L R

private def IsInStackSystem1 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R





-- ============================================================================
-- Section 6B: Complete 2nd-Order Stack Transition Rules
-- ============================================================================

-- Mode B1 Rules

private theorem rule_B1_nil (L : List ℕ) :
    (cfg_B1 L []) [target_tm]⊢⁺ (cfg_E0 (bumpHead L) []) := by
  unfold cfg_B1 cfg_E0
  rw [encRight_nil]
  execute 1

private theorem rule_B1_zero (L R : List ℕ) :
    (cfg_B1 L (0 :: R)) [target_tm]⊢⁺ (cfg_B1 (bumpHead (bumpHead L)) R) := by
  unfold cfg_B1
  rw [encRight_cons 0 R]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 4

private theorem rule_B1_succ (d : ℕ) (L R : List ℕ) :
    (cfg_B1 L ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_E1 (bumpHead L) (d :: R)) := by
  unfold cfg_B1 cfg_E1
  have h_right : encRight1 ((d + 1) :: R) = (1 : Fin 2) >> encRight1 (d :: R) := rfl
  rw [h_right]
  execute 1

-- Mode E1 Rules

private theorem rule_E1_nil (L : List ℕ) :
    (cfg_E1 L []) [target_tm]⊢⁺ (cfg_B1 (bumpHead L) []) := by
  unfold cfg_E1 cfg_B1
  rw [encRight_nil]
  execute 3

private theorem rule_E1_zero (L R : List ℕ) :
    (cfg_E1 L (0 :: R)) [target_tm]⊢⁺ (cfg_E0 (0 :: L) R) := by
  unfold cfg_E1 cfg_E0
  rw [encRight_cons 0 R, encLeft_cons 0 L]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 4

private theorem rule_E1_one (L R : List ℕ) :
    (cfg_E1 L (1 :: R)) [target_tm]⊢⁺ (cfg_B1 (1 :: L) R) := by
  unfold cfg_E1 cfg_B1
  rw [encRight_cons 1 R, encLeft_cons 1 L]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 7

private theorem rule_E1_add2 (d : ℕ) (L R : List ℕ) :
    (cfg_E1 L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_E1 (0 :: L) (d :: R)) := by
  unfold cfg_E1
  have h_right : encRight1 ((d + 2) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> encRight1 (d :: R) := rfl
  rw [h_right, encLeft_cons 0 L]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 4

-- Mode E0 Rules

private theorem rule_E0_nil (R : List ℕ) :
    (cfg_E0 [] R) [target_tm]⊢⁺ (cfg_B1 [0] R) := by
  unfold cfg_E0 cfg_B1
  rw [encLeft_nil, encLeft_cons 0 [], encLeft_nil]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 2

private theorem rule_E0_zero (L R : List ℕ) :
    (cfg_E0 (0 :: L) R) [target_tm]⊢⁺ (cfg_C1 L (0 :: bumpHead R)) := by
  unfold cfg_E0 cfg_C1
  rw [encLeft_cons 0 L, encRight_cons 0 (bumpHead R)]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 3

private theorem rule_E0_succ (a : ℕ) (L R : List ℕ) :
    (cfg_E0 ((a + 1) :: L) R) [target_tm]⊢⁺ (cfg_E0 (a :: L) (bumpHead R)) := by
  unfold cfg_E0
  have h_left : encLeft1 ((a + 1) :: L) = (1 : Fin 2) >> encLeft1 (a :: L) := rfl
  have h_left' : encLeft1 (a :: L) = (1 : Fin 2) >> ((encLeft1 L).cons 0 <+
    (([1] : List (Fin 2)) ^ a)) := by
    rw [encLeft_cons a L]
    have ha : a + 1 = 1 + a := by omega
    rw [ha, list_pow_add ([1] : List (Fin 2)) 1 a, listblank_append_right_assoc]
    rfl
  rw [h_left, h_left']
  execute 3

-- Mode C1 Rules

private theorem rule_C1_nil (R : List ℕ) :
    (cfg_C1 [] R) [target_tm]⊢⁺ (cfg_B1 [0] R) := by
  unfold cfg_C1 cfg_B1
  rw [encLeft_nil, encLeft_cons 0 [], encLeft_nil]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 2

private theorem rule_C1_zero_nil (L : List ℕ) :
    (cfg_C1 (0 :: L) []) [target_tm]⊢⁺ (cfg_E0 (0 :: L) []) := by
  unfold cfg_C1 cfg_E0
  rw [encRight_nil, encLeft_cons 0 L]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 3

private theorem rule_C1_zero_zero (L R : List ℕ) :
    (cfg_C1 (0 :: L) (0 :: R)) [target_tm]⊢⁺ (cfg_B1 (1 :: L) R) := by
  unfold cfg_C1 cfg_B1
  rw [encRight_cons 0 R, encLeft_cons 0 L, encLeft_cons 1 L]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 6

private theorem rule_C1_zero_succ (d : ℕ) (L R : List ℕ) :
    (cfg_C1 (0 :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_E1 (0 :: L) (d :: R)) := by
  unfold cfg_C1 cfg_E1
  have h_right : encRight1 ((d + 1) :: R) = (1 : Fin 2) >> encRight1 (d :: R) := rfl
  rw [h_right, encLeft_cons 0 L]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 3

private theorem rule_C1_one (L R : List ℕ) :
    ((cfg_C1 (1 :: L) R) [target_tm]⊢⁺ (cfg_Halt L R)) ∧
    (step target_tm (cfg_Halt L R)).isNone := by
  refine ⟨?_, rfl⟩
  unfold cfg_C1 cfg_Halt
  rw [encLeft_cons 1 L]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 2

private theorem rule_C1_two_nil (R : List ℕ) :
    (cfg_C1 [2] R) [target_tm]⊢⁺ (cfg_B1 [0] (bumpHead (bumpHead (bumpHead R)))) := by
  unfold cfg_C1 cfg_B1
  rw [encLeft_cons 2 [], encLeft_nil, encLeft_cons 0 [], encLeft_nil]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 5

private theorem rule_C1_two_zero (L R : List ℕ) :
    (cfg_C1 (2 :: 0 :: L) R) [target_tm]⊢⁺
    (cfg_C1 L (0 :: bumpHead (bumpHead (bumpHead (bumpHead R))))) := by
  unfold cfg_C1
  rw [encLeft_cons 2 (0 :: L), encLeft_cons 0 L,
    encRight_cons 0 (bumpHead (bumpHead (bumpHead (bumpHead R))))]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 6

private theorem rule_C1_two_succ (b : ℕ) (L R : List ℕ) :
    (cfg_C1 (2 :: (b + 1) :: L) R) [target_tm]⊢⁺
    (cfg_E0 (b :: L) (bumpHead (bumpHead (bumpHead (bumpHead R))))) := by
  unfold cfg_C1 cfg_E0
  have h_l : encLeft1 ((b + 1) :: L) = (1 : Fin 2) >> encLeft1 (b :: L) := rfl
  rw [encLeft_cons 2 ((b + 1) :: L), h_l]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 6

private theorem rule_C1_add3 (a : ℕ) (L R : List ℕ) :
    (cfg_C1 ((a + 3) :: L) R) [target_tm]⊢⁺
    (cfg_C1 (a :: L) (bumpHead (bumpHead (bumpHead R)))) := by
  unfold cfg_C1
  have h_l : encLeft1 ((a + 3) :: L) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft1 (a :: L) := rfl
  rw [h_l]
  execute 3

-- ============================================================================
-- Section 7: Target Theorems for this machine
-- ============================================================================

/-- Universal left-block peel theorem in `cfg_E0`:
 `cfg_E0 ((k + 1) :: L) R ⊢⁺ cfg_E0 (0 :: L) (bumpHeadN (k + 1) R)`. -/
private theorem rule_E0_peel_plus (k : ℕ) (L R : List ℕ) :
    (cfg_E0 ((k + 1) :: L) R) [target_tm]⊢⁺
    (cfg_E0 (0 :: L) (bumpHeadN (k + 1) R)) := by
  induction k generalizing R with
  | zero =>
    dsimp [bumpHeadN]
    exact rule_E0_succ 0 L R
  | succ k ih =>
    dsimp [bumpHeadN]
    exact stepPlus_trans (rule_E0_succ (k + 1) L R) (ih (bumpHead R))

/-- Universal right-block stride-2 drain theorem in `cfg_E1`:
 `cfg_E1 L ((d + 2 * (k + 1)) :: R) ⊢⁺ cfg_E1 (0^(k+1) ++ L) (d :: R)`. -/
private theorem rule_E1_drain (k d : ℕ) (L R : List ℕ) :
    (cfg_E1 L ((d + 2 * (k + 1)) :: R)) [target_tm]⊢⁺
    (cfg_E1 (List.replicate (k + 1) 0 ++ L) (d :: R)) := by
  induction k generalizing L with
  | zero =>
    simp only [Nat.reduceAdd, Nat.mul_one, List.replicate_one, List.singleton_append]
    exact rule_E1_add2 d L R
  | succ k ih =>
    have h_split : d + 2 * (k + 1 + 1) = (d + 2 * (k + 1)) + 2 := by omega
    rw [h_split]
    refine stepPlus_trans (rule_E1_add2 (d + 2 * (k + 1)) L R) ?_
    have h_rep : List.replicate (k + 1 + 1) 0 ++ L = List.replicate (k + 1) 0 ++ (0 :: L) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]
    exact ih (0 :: L)

private theorem init_to_cfg_B1 :
    (init []) [target_tm]⊢⁺ (cfg_B1 [] [0]) := by
  unfold cfg_B1
  rw [init_nil, encLeft_nil, encRight_cons 0 [], encRight_nil]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  execute 4

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List ℕ),
      ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a) := by
  refine ⟨.B1, [0], [0, 2], ?_, by decide, ⟨2, by decide, by decide⟩⟩
  have h1 : (cfg_B1 [] [0]) [target_tm]⊢⁺ (cfg_B1 [1] []) := rule_B1_zero [] []
  have h2 : (cfg_B1 [1] []) [target_tm]⊢⁺ (cfg_E0 [2] []) := rule_B1_nil [1]
  have h3 : (cfg_E0 [2] []) [target_tm]⊢⁺ (cfg_E0 [1] [0]) := rule_E0_succ 1 [] []
  have h4 : (cfg_E0 [1] [0]) [target_tm]⊢⁺ (cfg_E0 [0] [1]) := rule_E0_succ 0 [] [0]
  have h5 : (cfg_E0 [0] [1]) [target_tm]⊢⁺ (cfg_C1 [] [0, 2]) := rule_E0_zero [] [1]
  have h6 : (cfg_C1 [] [0, 2]) [target_tm]⊢⁺ (cfg_B1 [0] [0, 2]) := rule_C1_nil [0, 2]
  exact stepPlus_trans init_to_cfg_B1 (stepPlus_trans h1 (stepPlus_trans h2
    (stepPlus_trans h3 (stepPlus_trans h4 (stepPlus_trans h5 h6)))))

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
  Or.inl ⟨.E0, .C1, 0, id, fun R => 0 :: bumpHead R,
    fun s => by cases s <;> simp [bumpHead],
    fun z L R => rule_E0_zero (z :: L) R⟩

/-- Complete 2nd-order stack cryptid closure theorem (`stack_system_closed`). -/
private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | B1 =>
    rcases R with _ | ⟨_ | d, R'⟩
    · exact ⟨cfg_E0 (bumpHead L) [], rule_B1_nil L, Or.inl ⟨.E0, bumpHead L, [], rfl⟩⟩
    · exact ⟨cfg_B1 (bumpHead (bumpHead L)) R', rule_B1_zero L R',
        Or.inl ⟨.B1, bumpHead (bumpHead L), R', rfl⟩⟩
    · exact ⟨cfg_E1 (bumpHead L) (d :: R'), rule_B1_succ d L R',
        Or.inl ⟨.E1, bumpHead L, d :: R', rfl⟩⟩
  | E1 =>
    rcases R with _ | ⟨_ | _ | d, R'⟩
    · exact ⟨cfg_B1 (bumpHead L) [], rule_E1_nil L, Or.inl ⟨.B1, bumpHead L, [], rfl⟩⟩
    · exact ⟨cfg_E0 (0 :: L) R', rule_E1_zero L R', Or.inl ⟨.E0, 0 :: L, R', rfl⟩⟩
    · exact ⟨cfg_B1 (1 :: L) R', rule_E1_one L R', Or.inl ⟨.B1, 1 :: L, R', rfl⟩⟩
    · exact ⟨cfg_E1 (0 :: L) (d :: R'), rule_E1_drain 0 d L R',
        Or.inl ⟨.E1, 0 :: L, d :: R', rfl⟩⟩
  | E0 =>
    rcases L with _ | ⟨_ | k, L'⟩
    · exact ⟨cfg_B1 [0] R, rule_E0_nil R, Or.inl ⟨.B1, [0], R, rfl⟩⟩
    · exact ⟨cfg_C1 L' (0 :: bumpHead R), rule_E0_zero L' R,
        Or.inl ⟨.C1, L', 0 :: bumpHead R, rfl⟩⟩
    · exact ⟨cfg_E0 (0 :: L') (bumpHeadN (k + 1) R), rule_E0_peel_plus k L' R,
        Or.inl ⟨.E0, 0 :: L', bumpHeadN (k + 1) R, rfl⟩⟩
  | C1 =>
    rcases L with _ | ⟨_ | _ | _ | a, L'⟩
    · exact ⟨cfg_B1 [0] R, rule_C1_nil R, Or.inl ⟨.B1, [0], R, rfl⟩⟩
    · rcases R with _ | ⟨_ | d, R'⟩
      · exact ⟨cfg_E0 (0 :: L') [], rule_C1_zero_nil L', Or.inl ⟨.E0, 0 :: L', [], rfl⟩⟩
      · exact ⟨cfg_B1 (1 :: L') R', rule_C1_zero_zero L' R', Or.inl ⟨.B1, 1 :: L', R', rfl⟩⟩
      · exact ⟨cfg_E1 (0 :: L') (d :: R'), rule_C1_zero_succ d L' R',
          Or.inl ⟨.E1, 0 :: L', d :: R', rfl⟩⟩
    · obtain ⟨hstep, hnone⟩ := rule_C1_one L' R
      exact ⟨cfg_Halt L' R, hstep, Or.inr hnone⟩
    · rcases L' with _ | ⟨_ | b, L''⟩
      · exact ⟨cfg_B1 [0] (bumpHead (bumpHead (bumpHead R))), rule_C1_two_nil R,
          Or.inl ⟨.B1, [0], bumpHead (bumpHead (bumpHead R)), rfl⟩⟩
      · exact ⟨cfg_C1 L'' (0 :: bumpHead (bumpHead (bumpHead (bumpHead R)))),
          rule_C1_two_zero L'' R,
          Or.inl ⟨.C1, L'', 0 :: bumpHead (bumpHead (bumpHead (bumpHead R))), rfl⟩⟩
      · exact ⟨cfg_E0 (b :: L'') (bumpHead (bumpHead (bumpHead (bumpHead R)))),
          rule_C1_two_succ b L'' R,
          Or.inl ⟨.E0, b :: L'', bumpHead (bumpHead (bumpHead (bumpHead R))), rfl⟩⟩
    · exact ⟨cfg_C1 (a :: L') (bumpHead (bumpHead (bumpHead R))), rule_C1_add3 a L' R,
        Or.inl ⟨.C1, a :: L', bumpHead (bumpHead (bumpHead R)), rfl⟩⟩

-- ============================================================================
-- Section 8: Anti-Cheat & Non-Vacuity Witnesses
-- ============================================================================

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

private theorem audit_modes_finite :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.B1, .E1, .E0, .C1], by decide, ?_⟩
  intro m; cases m <;> simp

private theorem audit_modes_valid : IsValidStackModes encLeft1 encRight1 evalStackCfg1 := by
  intro m
  cases m with
  | B1 => exact
    ⟨B, .id [], .id [1], by decide, by decide, Or.inr (Or.inr (fun _ _ => by
      simp [evalStackCfg1, cfg_B1, applyView, -encRight_cons_one]))⟩
  | E1 => exact
    ⟨E, .id [], .id [1], by decide, by decide, Or.inr (Or.inr (fun _ _ => by
      simp [evalStackCfg1, cfg_E1, applyView, -encRight_cons_one]))⟩
  | E0 => exact ⟨E, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | C1 => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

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

-- =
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
    IsInStackSystem1 ⟨ rfl, rfl, audit_encLeft_head, audit_encRight_head,
   audit_encLeft_not_surjective, audit_encRight_not_surjective,
   audit_block_encoding, audit_modes_finite, audit_modes_valid, fun _ => Iff.rfl,
   fun m L R => ⟨m, L, R, rfl⟩,
   init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_HHH1LC
