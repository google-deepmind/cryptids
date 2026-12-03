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
# Busy Beaver Holdout `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD`.

In the **Unary-Binary Bounded Stack Counter** family, this machine implements a **Base-4
Separator Odometer** over digit blocks q_i in {[0], [2], [0, 2], [3]} admitting a
4^(m+1)-sweep era map `[a_0, ..., a_m] |-> [a_0 - 9, a_1 - 24, ..., a_m - 6*4^m,
6*4^(m+1) + 3]` certified via buffered carry propagation (`odom_full_cycle_buffered`).
Mirrored twin of `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_HHH1LD

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 3, Stmt.write 1 Dir.left)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open Counter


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

/-- State `A` separator configuration: state `A` scanning the `0` separator between `L` and `R`. -/
private def cfg_A (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, encLeft1 L, encRight1 R⟩⟩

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
  | A
  | B
  | C
  | D
  | E
  deriving DecidableEq

private def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .A, L, R => cfg_A L R
  | .B, L, R => cfg_B L R
  | .C, L, R => cfg_C L R
  | .D, L, R => cfg_D L R
  | .E, L, R => cfg_E L R

private def IsInStackSystem1 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R

-- ============================================================================
-- Section 6A: Inductive Walk Lemma (`daf_walk_left`) & Master `<{{D}}` Helpers
-- ============================================================================

/-- Cyclic `(D, A, F)` stride-3 left walk across `1^{3k}`
 (`D, 1 -> 0LA`, `A, 1 -> 1LF`, `F, 1 -> 1LD`), pushing `k` ones (`1^k`) onto `R`. -/
private theorem daf_walk_left (k : ℕ) (l : ListBlank (Fin 2)) (R : List ℕ) :
    ((l <+ (([1] : List (Fin 2)) ^ (3 * k))) <{{D}} (encRight1 R)) [target_tm]⊢*
    (l <{{D}} (encRight1 (List.replicate k 1 ++ R))) := by
  induction k generalizing l R with
  | zero =>
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [h_split, ← listblank_append_pow_add l (3 * k) 3]
    have h1 : (((l <+ (([1] : List (Fin 2)) ^ (3 * k))) <+
      (([1] : List (Fin 2)) ^ 3)) <{{D}} (encRight1 R))
        [target_tm]⊢⁺
        ((l <+ (([1] : List (Fin 2)) ^ (3 * k))) <{{D}} (encRight1 (1 :: R))) := by
      rw [encRight_cons 1 R]
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
        listblank_append_nil, List.append]
      execute 3
    refine stepStar_trans (stepPlus_stepStar h1) ?_
    refine stepStar_trans (ih l (1 :: R)) ?_
    have h_rep : List.replicate k 1 ++ (1 :: R) = List.replicate (k + 1) 1 ++ R := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]

private theorem d_block_mod0 (L R₁ : List ℕ) (k : ℕ) :
    ((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (3 * k))) <{{D}} (encRight1 R₁))
      [target_tm]⊢*
    (cfg_D L (List.replicate k 1 ++ R₁)) := by
  refine stepStar_trans (daf_walk_left k ((encLeft1 L).cons 0) R₁) ?_
  finish

private theorem d_block_mod1 (L R₁ : List ℕ) (k : ℕ) :
    ((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (3 * k + 1))) <{{D}} (encRight1 R₁))
      [target_tm]⊢⁺
    (cfg_B (bumpHead L) (List.replicate k 1 ++ R₁)) := by
  have hk : 3 * k + 1 = 1 + 3 * k := by omega
  rw [hk, ← listblank_append_pow_add ((encLeft1 L).cons 0) 1 (3 * k)]
  refine stepStar_stepPlus_stepPlus
    (daf_walk_left k (((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ 1)) R₁) ?_
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  unfold cfg_B
  execute 2

private def cfg_Halt_F (L R₁ : List ℕ) (k : ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨0, encLeft1 L, (1 : Fin 2) >> (0 : Fin 2) >> encRight1 (List.replicate k 1 ++ R₁)⟩⟩

private theorem d_block_mod2 (L R₁ : List ℕ) (k : ℕ) :
    (((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (3 * k + 2))) <{{D}} (encRight1 R₁))
      [target_tm]⊢⁺ (cfg_Halt_F L R₁ k)) ∧
    (step target_tm (cfg_Halt_F L R₁ k)).isNone := by
  refine ⟨?_, rfl⟩
  have hk : 3 * k + 2 = 2 + 3 * k := by omega
  rw [hk, ← listblank_append_pow_add ((encLeft1 L).cons 0) 2 (3 * k)]
  refine stepStar_stepPlus_stepPlus
    (daf_walk_left k (((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ 2)) R₁) ?_
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  unfold cfg_Halt_F
  execute 2

-- ============================================================================
-- Section 6B: Complete Local Separator Rules across 5 Modes (`A, B, C, D, E`)
-- ============================================================================

-- Mode A Rules (7 Rules)

private theorem rule_A_nil (L : List ℕ) :
    (cfg_A L []) [target_tm]⊢⁺ (cfg_B (bumpHead L) []) := by
  unfold cfg_A cfg_B
  rw [encRight_nil]
  execute 1

private theorem rule_A_zero (L R : List ℕ) :
    (cfg_A L (0 :: R)) [target_tm]⊢⁺ (cfg_C (bumpHead (bumpHead L)) R) := by
  unfold cfg_A cfg_C
  rw [encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_A_one_nil (L : List ℕ) :
    (cfg_A L [1]) [target_tm]⊢⁺ (cfg_E (bumpHead (bumpHead L)) []) := by
  unfold cfg_A cfg_E
  rw [encRight_cons 1 [], encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_A_one_cons (L R : List ℕ) (d₂ : ℕ) :
    (cfg_A L (1 :: d₂ :: R)) [target_tm]⊢⁺
    (cfg_A (bumpHead (bumpHead (bumpHead L))) (d₂ :: R)) := by
  unfold cfg_A
  rw [encRight_cons 1 (d₂ :: R), encRight_cons d₂ R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 5

private theorem rule_A_two_nil (L : List ℕ) :
    (cfg_A L [2]) [target_tm]⊢⁺ (cfg_A (bumpHead (bumpHead L)) []) := by
  unfold cfg_A
  rw [encRight_cons 2 [], encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_A_two_cons (L R : List ℕ) (d₂ : ℕ) :
    (cfg_A L (2 :: d₂ :: R)) [target_tm]⊢⁺
    (cfg_D (bumpHead (bumpHead (bumpHead L))) ((d₂ + 1) :: R)) := by
  unfold cfg_A cfg_D
  rw [encRight_cons 2 (d₂ :: R), encRight_cons d₂ R, encRight_cons (d₂ + 1) R]
  have hd : d₂ + 1 + 1 = 1 + (d₂ + 1) := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 1 (d₂ + 1)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 7

private theorem rule_A_add_three (L R : List ℕ) (d : ℕ) :
    (cfg_A L ((d + 3) :: R)) [target_tm]⊢⁺
    (cfg_B (bumpHead (bumpHead (bumpHead L))) (d :: R)) := by
  unfold cfg_A cfg_B
  rw [encRight_cons (d + 3) R, encRight_cons d R]
  have hd : d + 3 + 1 = 3 + (d + 1) := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 3 (d + 1)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 5

-- Mode B Rules (8 Rules)

private theorem rule_B_nil_nil :
    (cfg_B [] []) [target_tm]⊢⁺ (cfg_C [] []) := by
  unfold cfg_B cfg_C
  rw [encLeft_nil, encRight_nil]
  execute 1

private theorem rule_B_cons_nil (L : List ℕ) (a : ℕ) :
    (cfg_B (a :: L) []) [target_tm]⊢⁺ (cfg_D (a :: L) [0]) := by
  unfold cfg_B cfg_D
  rw [encRight_nil, encRight_cons 0 [], encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_B_nil_zero (R : List ℕ) :
    (cfg_B [] (0 :: R)) [target_tm]⊢⁺ (cfg_D [] R) := by
  unfold cfg_B cfg_D
  rw [encLeft_nil, encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_B_cons_zero (L R : List ℕ) (a : ℕ) :
    (cfg_B (a :: L) (0 :: R)) [target_tm]⊢⁺ (cfg_A (0 :: a :: L) R) := by
  unfold cfg_B cfg_A
  rw [encRight_cons 0 R, encLeft_cons 0 (a :: L), encLeft_cons a L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_B_nil_one_nil :
    (cfg_B [] [1]) [target_tm]⊢⁺ (cfg_A [] []) := by
  unfold cfg_B cfg_A
  rw [encLeft_nil, encRight_cons 1 [], encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

private theorem rule_B_cons_one_nil (L : List ℕ) (a : ℕ) :
    (cfg_B (a :: L) [1]) [target_tm]⊢⁺ (cfg_B (0 :: a :: L) []) := by
  unfold cfg_B
  rw [encRight_cons 1 [], encRight_nil, encLeft_cons 0 (a :: L), encLeft_cons a L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_B_one_cons (L R : List ℕ) (d₂ : ℕ) :
    (cfg_B L (1 :: d₂ :: R)) [target_tm]⊢⁺
    (cfg_D (0 :: L) ((d₂ + 1) :: R)) := by
  unfold cfg_B cfg_D
  rw [encRight_cons 1 (d₂ :: R), encRight_cons d₂ R, encLeft_cons 0 L, encRight_cons (d₂ + 1) R]
  have hd : d₂ + 1 + 1 = 1 + (d₂ + 1) := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 1 (d₂ + 1)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 6

private theorem rule_B_add_two (L R : List ℕ) (d : ℕ) :
    (cfg_B L ((d + 2) :: R)) [target_tm]⊢⁺
    (cfg_B (0 :: L) (d :: R)) := by
  unfold cfg_B
  rw [encRight_cons (d + 2) R, encRight_cons d R, encLeft_cons 0 L]
  have hd : d + 2 + 1 = 2 + (d + 1) := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 2 (d + 1)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

-- Mode C Rules (4 Rules)

private theorem rule_C_nil (R : List ℕ) :
    (cfg_C [] R) [target_tm]⊢⁺ (cfg_D [] (bumpHead R)) := by
  unfold cfg_C cfg_D
  rw [encLeft_nil]
  execute 1

private theorem c_cons_pre (L R : List ℕ) (a : ℕ) :
    (cfg_C (a :: L) R) [target_tm]⊢⁺
    ((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))) <{{D}} (encRight1 (bumpHead R))) :=
      by
  unfold cfg_C
  rw [encLeft_cons a L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

private theorem rule_C_mod0 (L R : List ℕ) (k : ℕ) :
    (cfg_C ((3 * k) :: L) R) [target_tm]⊢⁺
    (cfg_B (bumpHead L) (List.replicate k 1 ++ bumpHead R)) :=
  stepPlus_trans (c_cons_pre L R (3 * k)) (d_block_mod1 L (bumpHead R) k)

private theorem rule_C_mod1 (L R : List ℕ) (k : ℕ) :
    ((cfg_C ((3 * k + 1) :: L) R) [target_tm]⊢⁺ (cfg_Halt_F L (bumpHead R) k)) ∧
    (step target_tm (cfg_Halt_F L (bumpHead R) k)).isNone := by
  obtain ⟨hstep, hnone⟩ := d_block_mod2 L (bumpHead R) k
  exact ⟨stepPlus_trans (c_cons_pre L R (3 * k + 1)) hstep, hnone⟩

private theorem rule_C_mod2 (L R : List ℕ) (k : ℕ) :
    (cfg_C ((3 * k + 2) :: L) R) [target_tm]⊢⁺
    (cfg_D L (List.replicate (k + 1) 1 ++ bumpHead R)) := by
  have h_pre := c_cons_pre L R (3 * k + 2)
  have hk : 3 * k + 2 + 1 = 3 * (k + 1) := by omega
  rw [hk] at h_pre
  exact stepPlus_stepStar_stepPlus h_pre (d_block_mod0 L (bumpHead R) (k + 1))

-- Mode D Rules (7 Rules)

private theorem rule_D_nil_nil :
    (cfg_D [] []) [target_tm]⊢⁺ (cfg_E [] []) := by
  unfold cfg_D cfg_E
  rw [encLeft_nil, encRight_nil]
  execute 1

private theorem rule_D_zero_nil (L : List ℕ) :
    (cfg_D (0 :: L) []) [target_tm]⊢⁺ (cfg_B L []) := by
  unfold cfg_D cfg_B
  rw [encLeft_cons 0 L, encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_D_succ_nil (L : List ℕ) (a : ℕ) :
    (cfg_D ((a + 1) :: L) []) [target_tm]⊢⁺ (cfg_C (a :: L) []) := by
  unfold cfg_D cfg_C
  rw [encLeft_cons (a + 1) L, encLeft_cons a L, encRight_nil,
    ← listblank_append_pow_add ((encLeft1 L).cons 0) (a + 1) 1]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

private theorem rule_D_nil_cons (R : List ℕ) (d : ℕ) :
    (cfg_D [] (d :: R)) [target_tm]⊢⁺ (cfg_A [0] (d :: R)) := by
  unfold cfg_D cfg_A
  rw [encLeft_nil, encLeft_cons 0 [], encLeft_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem d_cons_cons_pre (L R : List ℕ) (a d : ℕ) :
    (cfg_D (a :: L) (d :: R)) [target_tm]⊢⁺
    ((((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ a)) <{{D}} (encRight1 (0 :: d :: R))) := by
  cases a with
  | zero =>
    unfold cfg_D
    rw [encLeft_cons 0 L, encRight_cons 0 (d :: R), encRight_cons d R]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 4
  | succ a =>
    unfold cfg_D
    rw [encLeft_cons (a + 1) L, encRight_cons 0 (d :: R), encRight_cons d R,
      ← listblank_append_pow_add ((encLeft1 L).cons 0) a 2,
      ← listblank_append_pow_add ((encLeft1 L).cons 0) a 1]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 4

private theorem rule_D_mod0 (L R : List ℕ) (k d : ℕ) :
    (cfg_D ((3 * k) :: L) (d :: R)) [target_tm]⊢⁺
    (cfg_D L (List.replicate k 1 ++ (0 :: d :: R))) :=
  stepPlus_stepStar_stepPlus (d_cons_cons_pre L R (3 * k) d) (d_block_mod0 L (0 :: d :: R) k)

private theorem rule_D_mod1 (L R : List ℕ) (k d : ℕ) :
    (cfg_D ((3 * k + 1) :: L) (d :: R)) [target_tm]⊢⁺
    (cfg_B (bumpHead L) (List.replicate k 1 ++ (0 :: d :: R))) :=
  stepPlus_trans (d_cons_cons_pre L R (3 * k + 1) d) (d_block_mod1 L (0 :: d :: R) k)

private theorem rule_D_mod2 (L R : List ℕ) (k d : ℕ) :
    ((cfg_D ((3 * k + 2) :: L) (d :: R)) [target_tm]⊢⁺ (cfg_Halt_F L (0 :: d :: R) k)) ∧
    (step target_tm (cfg_Halt_F L (0 :: d :: R) k)).isNone := by
  obtain ⟨hstep, hnone⟩ := d_block_mod2 L (0 :: d :: R) k
  exact ⟨stepPlus_trans (d_cons_cons_pre L R (3 * k + 2) d) hstep, hnone⟩

-- Mode E Rules (5 Rules)

private theorem rule_E_nil (L : List ℕ) :
    (cfg_E L []) [target_tm]⊢⁺ (cfg_A (bumpHead L) []) := by
  unfold cfg_E cfg_A
  rw [encRight_nil]
  execute 1

private theorem rule_E_nil_cons (R : List ℕ) (d : ℕ) :
    (cfg_E [] (d :: R)) [target_tm]⊢⁺ (cfg_D [] ((d + 1) :: R)) := by
  unfold cfg_E cfg_D
  rw [encLeft_nil, encRight_cons d R, encRight_cons (d + 1) R]
  have hd : d + 1 + 1 = 1 + (d + 1) := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 1 (d + 1)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

private theorem e_cons_cons_pre (L R : List ℕ) (a d : ℕ) :
    (cfg_E (a :: L) (d :: R)) [target_tm]⊢⁺
    ((((encLeft1 L).cons 0) <+
      (([1] : List (Fin 2)) ^ (a + 1))) <{{D}} (encRight1 ((d + 1) :: R))) := by
  unfold cfg_E
  rw [encLeft_cons a L, encRight_cons d R, encRight_cons (d + 1) R]
  have hd : d + 1 + 1 = 1 + (d + 1) := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 1 (d + 1)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

private theorem rule_E_mod0 (L R : List ℕ) (k d : ℕ) :
    (cfg_E ((3 * k) :: L) (d :: R)) [target_tm]⊢⁺
    (cfg_B (bumpHead L) (List.replicate k 1 ++ ((d + 1) :: R))) :=
  stepPlus_trans (e_cons_cons_pre L R (3 * k) d) (d_block_mod1 L ((d + 1) :: R) k)

private theorem rule_E_mod1 (L R : List ℕ) (k d : ℕ) :
    ((cfg_E ((3 * k + 1) :: L) (d :: R)) [target_tm]⊢⁺ (cfg_Halt_F L ((d + 1) :: R) k)) ∧
    (step target_tm (cfg_Halt_F L ((d + 1) :: R) k)).isNone := by
  obtain ⟨hstep, hnone⟩ := d_block_mod2 L ((d + 1) :: R) k
  exact ⟨stepPlus_trans (e_cons_cons_pre L R (3 * k + 1) d) hstep, hnone⟩

private theorem rule_E_mod2 (L R : List ℕ) (k d : ℕ) :
    (cfg_E ((3 * k + 2) :: L) (d :: R)) [target_tm]⊢⁺
    (cfg_D L (List.replicate (k + 1) 1 ++ ((d + 1) :: R))) := by
  have h_pre := e_cons_cons_pre L R (3 * k + 2) d
  have hk : 3 * k + 2 + 1 = 3 * (k + 1) := by omega
  rw [hk] at h_pre
  exact stepPlus_stepStar_stepPlus h_pre (d_block_mod0 L ((d + 1) :: R) (k + 1))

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
    rcases R with _ | ⟨_ | _ | _ | d, R'⟩
    · exact ⟨cfg_B (bumpHead L) [], rule_A_nil L,
        Or.inl ⟨.B, bumpHead L, [], rfl⟩⟩
    · exact ⟨cfg_C (bumpHead (bumpHead L)) R', rule_A_zero L R',
        Or.inl ⟨.C, bumpHead (bumpHead L), R', rfl⟩⟩
    · cases R' with
      | nil =>
        exact ⟨cfg_E (bumpHead (bumpHead L)) [], rule_A_one_nil L,
          Or.inl ⟨.E, bumpHead (bumpHead L), [], rfl⟩⟩
      | cons d₂ R'' =>
        exact ⟨cfg_A (bumpHead (bumpHead (bumpHead L))) (d₂ :: R''),
          rule_A_one_cons L R'' d₂,
          Or.inl ⟨.A, bumpHead (bumpHead (bumpHead L)), d₂ :: R'', rfl⟩⟩
    · cases R' with
      | nil =>
        exact ⟨cfg_A (bumpHead (bumpHead L)) [], rule_A_two_nil L,
          Or.inl ⟨.A, bumpHead (bumpHead L), [], rfl⟩⟩
      | cons d₂ R'' =>
        exact ⟨cfg_D (bumpHead (bumpHead (bumpHead L))) ((d₂ + 1) :: R''),
          rule_A_two_cons L R'' d₂,
          Or.inl ⟨.D, bumpHead (bumpHead (bumpHead L)), (d₂ + 1) :: R'', rfl⟩⟩
    · exact ⟨cfg_B (bumpHead (bumpHead (bumpHead L))) (d :: R'),
        rule_A_add_three L R' d,
        Or.inl ⟨.B, bumpHead (bumpHead (bumpHead L)), d :: R', rfl⟩⟩
  | B =>
    rcases R with _ | ⟨_ | _ | d, R'⟩
    · cases L with
      | nil =>
        exact ⟨cfg_C [] [], rule_B_nil_nil,
          Or.inl ⟨.C, [], [], rfl⟩⟩
      | cons a L' =>
        exact ⟨cfg_D (a :: L') [0], rule_B_cons_nil L' a,
          Or.inl ⟨.D, a :: L', [0], rfl⟩⟩
    · cases L with
      | nil =>
        exact ⟨cfg_D [] R', rule_B_nil_zero R',
          Or.inl ⟨.D, [], R', rfl⟩⟩
      | cons a L' =>
        exact ⟨cfg_A (0 :: a :: L') R', rule_B_cons_zero L' R' a,
          Or.inl ⟨.A, 0 :: a :: L', R', rfl⟩⟩
    · cases R' with
      | nil =>
        cases L with
        | nil =>
          exact ⟨cfg_A [] [], rule_B_nil_one_nil,
            Or.inl ⟨.A, [], [], rfl⟩⟩
        | cons a L' =>
          exact ⟨cfg_B (0 :: a :: L') [], rule_B_cons_one_nil L' a,
            Or.inl ⟨.B, 0 :: a :: L', [], rfl⟩⟩
      | cons d₂ R'' =>
        exact ⟨cfg_D (0 :: L) ((d₂ + 1) :: R''), rule_B_one_cons L R'' d₂,
          Or.inl ⟨.D, 0 :: L, (d₂ + 1) :: R'', rfl⟩⟩
    · exact ⟨cfg_B (0 :: L) (d :: R'), rule_B_add_two L R' d,
        Or.inl ⟨.B, 0 :: L, d :: R', rfl⟩⟩
  | C =>
    cases L with
    | nil =>
      exact ⟨cfg_D [] (bumpHead R), rule_C_nil R,
        Or.inl ⟨.D, [], bumpHead R, rfl⟩⟩
    | cons a L' =>
      have h_div : 3 * (a / 3) + a % 3 = a := Nat.div_add_mod a 3
      have h_mod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases h_mod with h0 | h1 | h2
      · have ha : a = 3 * (a / 3) := by omega
        rw [ha]
        exact ⟨cfg_B (bumpHead L') (List.replicate (a / 3) 1 ++ bumpHead R),
          rule_C_mod0 L' R (a / 3),
          Or.inl ⟨.B, bumpHead L', List.replicate (a / 3) 1 ++ bumpHead R, rfl⟩⟩
      · have ha : a = 3 * (a / 3) + 1 := by omega
        rw [ha]
        obtain ⟨hstep, hnone⟩ := rule_C_mod1 L' R (a / 3)
        exact ⟨cfg_Halt_F L' (bumpHead R) (a / 3), hstep, Or.inr hnone⟩
      · have ha : a = 3 * (a / 3) + 2 := by omega
        rw [ha]
        exact ⟨cfg_D L' (List.replicate (a / 3 + 1) 1 ++ bumpHead R),
          rule_C_mod2 L' R (a / 3),
          Or.inl ⟨.D, L', List.replicate (a / 3 + 1) 1 ++ bumpHead R, rfl⟩⟩
  | D =>
    cases R with
    | nil =>
      rcases L with _ | ⟨_ | a, L'⟩
      · exact ⟨cfg_E [] [], rule_D_nil_nil,
          Or.inl ⟨.E, [], [], rfl⟩⟩
      · exact ⟨cfg_B L' [], rule_D_zero_nil L',
          Or.inl ⟨.B, L', [], rfl⟩⟩
      · exact ⟨cfg_C (a :: L') [], rule_D_succ_nil L' a,
          Or.inl ⟨.C, a :: L', [], rfl⟩⟩
    | cons d R' =>
      cases L with
      | nil =>
        exact ⟨cfg_A [0] (d :: R'), rule_D_nil_cons R' d,
          Or.inl ⟨.A, [0], d :: R', rfl⟩⟩
      | cons a L' =>
        have h_div : 3 * (a / 3) + a % 3 = a := Nat.div_add_mod a 3
        have h_mod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
        rcases h_mod with h0 | h1 | h2
        · have ha : a = 3 * (a / 3) := by omega
          rw [ha]
          exact ⟨cfg_D L' (List.replicate (a / 3) 1 ++ (0 :: d :: R')),
            rule_D_mod0 L' R' (a / 3) d,
            Or.inl ⟨.D, L', List.replicate (a / 3) 1 ++ (0 :: d :: R'), rfl⟩⟩
        · have ha : a = 3 * (a / 3) + 1 := by omega
          rw [ha]
          exact ⟨cfg_B (bumpHead L') (List.replicate (a / 3) 1 ++ (0 :: d :: R')),
            rule_D_mod1 L' R' (a / 3) d,
            Or.inl ⟨.B, bumpHead L', List.replicate (a / 3) 1 ++ (0 :: d :: R'), rfl⟩⟩
        · have ha : a = 3 * (a / 3) + 2 := by omega
          rw [ha]
          obtain ⟨hstep, hnone⟩ := rule_D_mod2 L' R' (a / 3) d
          exact ⟨cfg_Halt_F L' (0 :: d :: R') (a / 3), hstep, Or.inr hnone⟩
  | E =>
    cases R with
    | nil =>
      exact ⟨cfg_A (bumpHead L) [], rule_E_nil L,
        Or.inl ⟨.A, bumpHead L, [], rfl⟩⟩
    | cons d R' =>
      cases L with
      | nil =>
        exact ⟨cfg_D [] ((d + 1) :: R'), rule_E_nil_cons R' d,
          Or.inl ⟨.D, [], (d + 1) :: R', rfl⟩⟩
      | cons a L' =>
        have h_div : 3 * (a / 3) + a % 3 = a := Nat.div_add_mod a 3
        have h_mod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
        rcases h_mod with h0 | h1 | h2
        · have ha : a = 3 * (a / 3) := by omega
          rw [ha]
          exact ⟨cfg_B (bumpHead L') (List.replicate (a / 3) 1 ++ ((d + 1) :: R')),
            rule_E_mod0 L' R' (a / 3) d,
            Or.inl ⟨.B, bumpHead L', List.replicate (a / 3) 1 ++ ((d + 1) :: R'), rfl⟩⟩
        · have ha : a = 3 * (a / 3) + 1 := by omega
          rw [ha]
          obtain ⟨hstep, hnone⟩ := rule_E_mod1 L' R' (a / 3) d
          exact ⟨cfg_Halt_F L' ((d + 1) :: R') (a / 3), hstep, Or.inr hnone⟩
        · have ha : a = 3 * (a / 3) + 2 := by omega
          rw [ha]
          exact ⟨cfg_D L' (List.replicate (a / 3 + 1) 1 ++ ((d + 1) :: R')),
            rule_E_mod2 L' R' (a / 3) d,
            Or.inl ⟨.D, L', List.replicate (a / 3 + 1) 1 ++ ((d + 1) :: R'), rfl⟩⟩

-- ============================================================================
-- Section 7: Multi-Step Contractions & Top-Level Audit Theorems
-- ============================================================================

/-- Multi-step stride-2 subtraction contraction in `cfg_B`:
 `cfg_B L ((2 * k + d) :: R) ⊢* cfg_B (0^k ++ L) (d :: R)`. -/
private theorem rule_B_sub_two_all (L R : List ℕ) (d k : ℕ) :
    (cfg_B L ((2 * k + d) :: R)) [target_tm]⊢*
    (cfg_B (List.replicate k 0 ++ L) (d :: R)) := by
  induction k generalizing L with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, List.replicate, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : 2 * (k + 1) + d = (2 * k + d) + 2 := by omega
    rw [h_split]
    refine stepStar_trans (stepPlus_stepStar (rule_B_add_two L R (2 * k + d))) ?_
    refine stepStar_trans (ih (0 :: L)) ?_
    have h_rep : List.replicate k 0 ++ (0 :: L) = List.replicate (k + 1) 0 ++ L := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]

/-- Multi-block chain-of-ones sweep in `cfg_A`:
 `cfg_A (a :: L) (1^k ++ d₂ :: R) ⊢* cfg_A ((a + 3 * k) :: L) (d₂ :: R)`. -/
private theorem rule_A_ones_all (L R : List ℕ) (a d₂ k : ℕ) :
    (cfg_A (a :: L) (List.replicate k 1 ++ d₂ :: R)) [target_tm]⊢*
    (cfg_A ((a + 3 * k) :: L) (d₂ :: R)) := by
  induction k generalizing a with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.replicate, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    have h_step : (cfg_A (a :: L) (1 :: (List.replicate k 1 ++ d₂ :: R))) [target_tm]⊢⁺
        (cfg_A ((a + 3) :: L) (List.replicate k 1 ++ d₂ :: R)) := by
      cases h_rep : List.replicate k 1 ++ d₂ :: R with
      | nil =>
        have h_len := congrArg List.length h_rep
        simp at h_len
      | cons head tail =>
        simpa [bumpHead, h_rep] using rule_A_one_cons (a :: L) tail head
    refine stepStar_trans (stepPlus_stepStar h_step) ?_
    refine stepStar_trans (ih (a + 3)) ?_
    have h_add : a + 3 + 3 * k = a + 3 * (k + 1) := by omega
    rw [h_add]

/-- Left-boundary bounce and full `1^k` sweep from `cfg_D []` into `cfg_A [3 * k]`:
 `cfg_D [] (1^k ++ d :: R) ⊢⁺ cfg_A [3 * k] (d :: R)`. -/
private theorem da_ones_sweep (R : List ℕ) (d k : ℕ) :
    (cfg_D [] (List.replicate k 1 ++ d :: R)) [target_tm]⊢⁺
    (cfg_A [3 * k] (d :: R)) := by
  have h_pre : (cfg_D [] (List.replicate k 1 ++ d :: R)) [target_tm]⊢⁺
      (cfg_A [0] (List.replicate k 1 ++ d :: R)) := by
    cases h_rep : List.replicate k 1 ++ d :: R with
    | nil =>
      have h_len := congrArg List.length h_rep
      simp at h_len
    | cons head tail =>
      exact rule_D_nil_cons tail head
  refine stepPlus_stepStar_stepPlus h_pre ?_
  simpa using rule_A_ones_all [] R 0 d k

/-- One full 2-block stride-3 countdown round in `cfg_C`:
 `cfg_C [3 * (k + 1) + 2, 3 * m] [] ⊢⁺ cfg_C [3 * k + 2, 3 * (m + 4)] []`. -/
private theorem c_countdown_step (k m : ℕ) :
    (cfg_C [3 * (k + 1) + 2, 3 * m] []) [target_tm]⊢⁺
    (cfg_C [3 * k + 2, 3 * (m + 4)] []) := by
  have h1 : (cfg_C [3 * (k + 1) + 2, 3 * m] []) [target_tm]⊢⁺
      (cfg_D [3 * m] (1 :: (List.replicate (k + 1) 1 ++ [0]))) := by
    have h_rep : List.replicate (k + 2) 1 ++ [0] = 1 :: (List.replicate (k + 1) 1 ++ [0]) := by
      rw [List.replicate_succ, List.cons_append]
    rw [← h_rep]
    simpa [bumpHead] using rule_C_mod2 [3 * m] [] (k + 1)
  refine stepPlus_trans h1 ?_
  refine stepPlus_trans (rule_D_mod0 [] (List.replicate (k + 1) 1 ++ [0]) m 1) ?_
  refine stepPlus_trans (da_ones_sweep (1 :: (List.replicate (k + 1) 1 ++ [0])) 0 m) ?_
  have h3 : (cfg_A [3 * m] (0 :: 1 :: (List.replicate (k + 1) 1 ++ [0]))) [target_tm]⊢⁺
      (cfg_C [3 * m + 2] (1 :: (List.replicate (k + 1) 1 ++ [0]))) := by
    simpa [bumpHead] using rule_A_zero [3 * m] (1 :: (List.replicate (k + 1) 1 ++ [0]))
  refine stepPlus_trans h3 ?_
  have h4 : (cfg_C [3 * m + 2] (1 :: (List.replicate (k + 1) 1 ++ [0]))) [target_tm]⊢⁺
      (cfg_D [] (List.replicate (m + 1) 1 ++ (2 :: 1 :: (List.replicate k 1 ++ [0])))) := by
    have h_rep : List.replicate (k + 1) 1 ++ [0] = 1 :: (List.replicate k 1 ++ [0]) := by
      rw [List.replicate_succ, List.cons_append]
    rw [h_rep]
    simpa [bumpHead] using rule_C_mod2 [] (1 :: 1 :: (List.replicate k 1 ++ [0])) m
  refine stepPlus_trans h4 ?_
  refine stepPlus_trans (da_ones_sweep (1 :: (List.replicate k 1 ++ [0])) 2 (m + 1)) ?_
  have h5 : (cfg_A [3 * (m + 1)] (2 :: 1 :: (List.replicate k 1 ++ [0]))) [target_tm]⊢⁺
      (cfg_D [3 * (m + 2)] (2 :: (List.replicate k 1 ++ [0]))) := by
    have hm : 3 * (m + 1) + 1 + 1 + 1 = 3 * (m + 2) := by omega
    simpa [bumpHead, hm] using rule_A_two_cons [3 * (m + 1)] (List.replicate k 1 ++ [0]) 1
  refine stepPlus_trans h5 ?_
  refine stepPlus_trans (rule_D_mod0 [] (List.replicate k 1 ++ [0]) (m + 2) 2) ?_
  refine stepPlus_trans (da_ones_sweep (2 :: (List.replicate k 1 ++ [0])) 0 (m + 2)) ?_
  have h6 : (cfg_A [3 * (m + 2)] (0 :: 2 :: (List.replicate k 1 ++ [0]))) [target_tm]⊢⁺
      (cfg_C [3 * (m + 2) + 2] (2 :: (List.replicate k 1 ++ [0]))) := by
    simpa [bumpHead] using rule_A_zero [3 * (m + 2)] (2 :: (List.replicate k 1 ++ [0]))
  refine stepPlus_trans h6 ?_
  have h7 : (cfg_C [3 * (m + 2) + 2] (2 :: (List.replicate k 1 ++ [0]))) [target_tm]⊢⁺
      (cfg_D [] (List.replicate (m + 3) 1 ++ (3 :: (List.replicate k 1 ++ [0])))) := by
    simpa [bumpHead] using rule_C_mod2 [] (2 :: (List.replicate k 1 ++ [0])) (m + 2)
  refine stepPlus_trans h7 ?_
  refine stepPlus_trans (da_ones_sweep (List.replicate k 1 ++ [0]) 3 (m + 3)) ?_
  have h8 : (cfg_A [3 * (m + 3)] (3 :: (List.replicate k 1 ++ [0]))) [target_tm]⊢⁺
      (cfg_B [3 * (m + 4)] (0 :: (List.replicate k 1 ++ [0]))) := by
    have hm : 3 * (m + 3) + 1 + 1 + 1 = 3 * (m + 4) := by omega
    simpa [bumpHead, hm] using rule_A_add_three [3 * (m + 3)] (List.replicate k 1 ++ [0]) 0
  refine stepPlus_trans h8 ?_
  refine stepPlus_stepStar_stepPlus (rule_B_cons_zero [] (List.replicate k 1 ++ [0]) (3 * (m + 4)))
    ?_
  refine stepStar_trans (rule_A_ones_all [3 * (m + 4)] [] 0 0 k) ?_
  have h9 : (cfg_A [0 + 3 * k, 3 * (m + 4)] [0]) [target_tm]⊢⁺
      (cfg_C [3 * k + 2, 3 * (m + 4)] []) := by
    have hk : 0 + 3 * k + 1 + 1 = 3 * k + 2 := by omega
    simpa [bumpHead, hk] using rule_A_zero [0 + 3 * k, 3 * (m + 4)] []
  exact stepPlus_stepStar h9

/-- Multi-round 2-block stride-3 countdown loop in `cfg_C`:
 `cfg_C [3 * (k + n) + 2, 3 * m] [] ⊢* cfg_C [3 * k + 2, 3 * (m + 4 * n)] []`. -/
private theorem c_countdown_loop (k m n : ℕ) :
    (cfg_C [3 * (k + n) + 2, 3 * m] []) [target_tm]⊢*
    (cfg_C [3 * k + 2, 3 * (m + 4 * n)] []) := by
  induction n generalizing k m with
  | zero =>
    exact ⟨0, rfl⟩
  | succ n ih =>
    have h_split : k + (n + 1) = (k + n) + 1 := by omega
    rw [h_split]
    refine stepStar_trans (stepPlus_stepStar (c_countdown_step (k + n) m)) ?_
    refine stepStar_trans (ih k (m + 4)) ?_
    have hm : m + 4 + 4 * n = m + 4 * (n + 1) := by omega
    rw [hm]

/-- Non-empty property of `bumpHead L` for any stack `L`. -/
private theorem bumpHead_ne_nil (L : List ℕ) : bumpHead L ≠ [] := by
  cases L <;> simp [bumpHead]

/-- Unconditional 1-step mode-head invariant `Inv0` for `` (``):
 holds without any digit bound on `R` and eliminates `rule_C_mod1` (`C`-halt),
 `rule_E_mod1` (`E`-halt), and 11 dead empty-stack branches, leaving `rule_D_mod2`
 as the sole remaining halting transition. -/
private def Inv0 : StackMode → List ℕ → List ℕ → Prop
  | .A, L, R => ∃ a L', L = a :: L' ∧ (R ≠ [] → a % 3 = 0) ∧ (R = [] → a % 3 = 0 ∨ a % 3 = 2)
  | .B, L, _ => L ≠ []
  | .C, L, _ => ∃ a L', L = a :: L' ∧ a % 3 = 2
  | .D, _, R => R ≠ []
  | .E, L, R => R = [] ∧ ∃ a L', L = a :: L' ∧ a % 3 = 2

private theorem init_inv0 : Inv0 .B [0] [] := by
  simp [Inv0]

/-- Unconditional 1-Step `Inv0` Closure & Dead-Halt Elimination Theorem:
 from any stack state `(m, L, R)` satisfying `Inv0 m L R`, either `m = .D` with
 `L = (3 * k + 2) :: L'` and `R = d :: R'` (`rule_D_mod2`), or `(m, L, R)` steps in `⊢⁺`
 to a state `(m', L', R')` preserving `Inv0 m' L' R'`. -/
private theorem inv0_step_or_d_mod2 (m : StackMode) (L R : List ℕ) (h : Inv0 m L R) :
    (m = .D ∧ ∃ k L' d R', L = (3 * k + 2) :: L' ∧ R = d :: R') ∨
    ∃ m' L' R', ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ Inv0 m' L' R' := by
  cases m with
  | A =>
    rcases h with ⟨a, L', rfl, hne, _⟩
    rcases R with _ | ⟨_ | _ | _ | d, R'⟩
    · refine Or.inr ⟨.B, (a + 1) :: L', [], rule_A_nil (a :: L'), ?_⟩
      simp [Inv0]
    · have ha : a % 3 = 0 := hne (by simp)
      refine Or.inr ⟨.C, (a + 2) :: L', R', rule_A_zero (a :: L') R', a + 2, L', rfl, ?_⟩
      omega
    · have ha : a % 3 = 0 := hne (by simp)
      cases R' with
      | nil =>
        refine Or.inr ⟨.E, (a + 2) :: L', [], rule_A_one_nil (a :: L'), rfl, a + 2, L', rfl, ?_⟩
        omega
      | cons d₂ R'' =>
        refine Or.inr ⟨.A, (a + 3) :: L', d₂ :: R'', rule_A_one_cons (a :: L') R'' d₂,
          a + 3, L', rfl, ?_, ?_⟩
        · intro _; omega
        · intro h_nil; nomatch h_nil
    · have ha : a % 3 = 0 := hne (by simp)
      cases R' with
      | nil =>
        refine Or.inr ⟨.A, (a + 2) :: L', [], rule_A_two_nil (a :: L'),
          a + 2, L', rfl, ?_, ?_⟩
        · intro h_ne; exact False.elim (h_ne rfl)
        · intro _; right; omega
      | cons d₂ R'' =>
        refine Or.inr ⟨.D, (a + 3) :: L', (d₂ + 1) :: R'', rule_A_two_cons (a :: L') R'' d₂, ?_⟩
        simp [Inv0]
    · refine Or.inr ⟨.B, (a + 3) :: L', d :: R', rule_A_add_three (a :: L') R' d, ?_⟩
      simp [Inv0]
  | B =>
    cases L with
    | nil => exact False.elim (h rfl)
    | cons a L' =>
      rcases R with _ | ⟨_ | _ | d, R'⟩
      · refine Or.inr ⟨.D, a :: L', [0], rule_B_cons_nil L' a, ?_⟩
        simp [Inv0]
      · refine Or.inr ⟨.A, 0 :: a :: L', R', rule_B_cons_zero L' R' a,
          0, a :: L', rfl, fun _ => rfl, fun _ => Or.inl rfl⟩
      · cases R' with
        | nil =>
          refine Or.inr ⟨.B, 0 :: a :: L', [], rule_B_cons_one_nil L' a, ?_⟩
          simp [Inv0]
        | cons d₂ R'' =>
          refine Or.inr ⟨.D, 0 :: a :: L', (d₂ + 1) :: R'', rule_B_one_cons (a :: L') R'' d₂, ?_⟩
          simp [Inv0]
      · refine Or.inr ⟨.B, 0 :: a :: L', d :: R', rule_B_add_two (a :: L') R' d, ?_⟩
        simp [Inv0]
  | C =>
    rcases h with ⟨a, L', rfl, ha⟩
    have h_eq : a = 3 * (a / 3) + 2 := by omega
    rw [h_eq]
    refine Or.inr ⟨.D, L', List.replicate (a / 3 + 1) 1 ++ bumpHead R,
      rule_C_mod2 L' R (a / 3), ?_⟩
    simp [Inv0]
  | D =>
    cases R with
    | nil => exact False.elim (h rfl)
    | cons d R' =>
      cases L with
      | nil =>
        refine Or.inr ⟨.A, [0], d :: R', rule_D_nil_cons R' d,
          0, [], rfl, fun _ => rfl, fun h_nil => nomatch h_nil⟩
      | cons a L' =>
        have h_mod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
        rcases h_mod with h0 | h1 | h2
        · have ha : a = 3 * (a / 3) := by omega
          rw [ha]
          refine Or.inr ⟨.D, L', List.replicate (a / 3) 1 ++ (0 :: d :: R'),
            rule_D_mod0 L' R' (a / 3) d, ?_⟩
          simp [Inv0]
        · have ha : a = 3 * (a / 3) + 1 := by omega
          rw [ha]
          refine Or.inr ⟨.B, bumpHead L', List.replicate (a / 3) 1 ++ (0 :: d :: R'),
            rule_D_mod1 L' R' (a / 3) d, bumpHead_ne_nil L'⟩
        · refine Or.inl ⟨rfl, a / 3, L', d, R', congrArg (· :: L') (by omega), rfl⟩
  | E =>
    rcases h with ⟨rfl, a, L', rfl, ha⟩
    refine Or.inr ⟨.A, (a + 1) :: L', [], rule_E_nil (a :: L'),
      a + 1, L', rfl, fun h_ne => False.elim (h_ne rfl), fun _ => Or.inl (by omega)⟩

/-- Left-tail structural predicate `NoZeroZero`: no two consecutive `0`s occur in the tail,
 and every non-zero element is a positive multiple of `3` (`≥ 3` and `≡ 0 (mod 3)`). -/
private inductive NoZeroZero : List ℕ → Prop
  | nil : NoZeroZero []
  | single (a : ℕ) : (a = 0 ∨ (a ≥ 3 ∧ a % 3 = 0)) → NoZeroZero [a]
  | cons_pos (a b : ℕ) (L : List ℕ) :
      a ≥ 3 → a % 3 = 0 → NoZeroZero (b :: L) → NoZeroZero (a :: b :: L)
  | cons_zero (b : ℕ) (L : List ℕ) :
      b ≥ 3 → b % 3 = 0 → NoZeroZero (b :: L) → NoZeroZero (0 :: b :: L)

/-- Phase-1 turnaround safety for `a = 3 * k + 2` arriving at `R = [2]` in `cfg_A`:
 `rule_A_two_nil` bumps `3 * k` to `3 * k + 2` at `R = []`, `rule_A_nil` bumps it to
 `3 * (k + 1)` in `cfg_B`, and `rule_B_cons_nil` + `rule_D_mod0` transition cleanly at
 `R = [0]` without firing `rule_D_mod2`. -/
private theorem turnaround_A_two_nil_safe (k : ℕ) (L' : List ℕ) :
    (cfg_A ((3 * k) :: L') [2]) [target_tm]⊢⁺
    (cfg_D L' (List.replicate (k + 1) 1 ++ [0, 0])) := by
  have h1 : (cfg_A ((3 * k) :: L') [2]) [target_tm]⊢⁺ (cfg_A ((3 * k + 2) :: L') []) :=
    rule_A_two_nil ((3 * k) :: L')
  have h2 : (cfg_A ((3 * k + 2) :: L') []) [target_tm]⊢⁺ (cfg_B ((3 * (k + 1)) :: L') []) := by
    have hk : 3 * k + 2 + 1 = 3 * (k + 1) := by omega
    simpa [bumpHead, hk] using rule_A_nil ((3 * k + 2) :: L')
  have h3 : (cfg_B ((3 * (k + 1)) :: L') []) [target_tm]⊢⁺ (cfg_D ((3 * (k + 1)) :: L') [0]) :=
    rule_B_cons_nil L' (3 * (k + 1))
  have h4 : (cfg_D ((3 * (k + 1)) :: L') [0]) [target_tm]⊢⁺
      (cfg_D L' (List.replicate (k + 1) 1 ++ [0, 0])) :=
    rule_D_mod0 L' [] (k + 1) 0
  exact stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3 h4))

/-- Phase-1 turnaround safety for `a = 3 * (k + 1) + 1` in `cfg_B ((3 * (k + 1) + 1) :: L') []`:
 transitions via `rule_B_cons_nil`, `rule_D_mod1`, `rule_B_one_cons`, and `rule_D_mod0`
 directly to `cfg_D (bumpHead L') (0 :: bumpHead (List.replicate k 1 ++ [0, 0]))` without
 leaving `0` at the head of `L`. -/
private theorem turnaround_B_mod1_succ_safe (k : ℕ) (L' : List ℕ) :
    (cfg_B ((3 * (k + 1) + 1) :: L') []) [target_tm]⊢⁺
    (cfg_D (bumpHead L') (0 :: bumpHead (List.replicate k 1 ++ [0, 0]))) := by
  have h1 : (cfg_B ((3 * (k + 1) + 1) :: L') []) [target_tm]⊢⁺
      (cfg_D ((3 * (k + 1) + 1) :: L') [0]) :=
    rule_B_cons_nil L' (3 * (k + 1) + 1)
  have h2 : (cfg_D ((3 * (k + 1) + 1) :: L') [0]) [target_tm]⊢⁺
      (cfg_B (bumpHead L') (1 :: (List.replicate k 1 ++ [0, 0]))) := by
    simpa [List.replicate_succ, List.cons_append] using rule_D_mod1 L' [] (k + 1) 0
  have h3 : (cfg_B (bumpHead L') (1 :: (List.replicate k 1 ++ [0, 0]))) [target_tm]⊢⁺
      (cfg_D (0 :: bumpHead L') (bumpHead (List.replicate k 1 ++ [0, 0]))) := by
    cases h_rep : List.replicate k 1 ++ [0, 0] with
    | nil =>
      have h_len := congrArg List.length h_rep
      simp at h_len
    | cons d₂ R'' =>
      simpa [bumpHead, h_rep] using rule_B_one_cons (bumpHead L') R'' d₂
  have h4 : (cfg_D (0 :: bumpHead L') (bumpHead (List.replicate k 1 ++ [0, 0]))) [target_tm]⊢⁺
      (cfg_D (bumpHead L') (0 :: bumpHead (List.replicate k 1 ++ [0, 0]))) := by
    cases h_bump : bumpHead (List.replicate k 1 ++ [0, 0]) with
    | nil =>
      exact False.elim (bumpHead_ne_nil _ h_bump)
    | cons d R'' =>
      simpa using rule_D_mod0 (bumpHead L') R'' 0 d
  exact stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3 h4))

/-- 1-Sweep transient zero absorption in `cfg_A (0 :: 0 :: L') (1 :: d₂ :: R')`:
 the single macro-step `rule_A_one_cons` immediately absorbs `L[0] = 0` into `3`,
 restoring `NoZeroZero (3 :: 0 :: L')`. -/
private theorem absorb_zero_A_one_cons (L' R' : List ℕ) (d₂ : ℕ) :
    (cfg_A (0 :: 0 :: L') (1 :: d₂ :: R')) [target_tm]⊢⁺
    (cfg_A (3 :: 0 :: L') (d₂ :: R')) :=
  rule_A_one_cons (0 :: 0 :: L') R' d₂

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
  refine ⟨[.A, .B, .C, .D, .E], by decide, ?_⟩
  intro m; cases m <;> simp

private theorem audit_modes_valid : IsValidStackModes encLeft1 encRight1 evalStackCfg1 := by
  intro m; cases m with
  | A => exact ⟨A, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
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
  refine ⟨.A, [0], [1, 1], ?_, by decide, ⟨1, by decide, by decide⟩⟩
  have h1 : (cfg_B [0] []) [target_tm]⊢⁺ (cfg_D [0] [0]) := rule_B_cons_nil [] 0
  have h2 : (cfg_D [0] [0]) [target_tm]⊢⁺ (cfg_D [] [0, 0]) := rule_D_mod0 [] [] 0 0
  have h3 : (cfg_D [] [0, 0]) [target_tm]⊢⁺ (cfg_A [0] [0, 0]) := rule_D_nil_cons [0] 0
  have h4 : (cfg_A [0] [0, 0]) [target_tm]⊢⁺ (cfg_C [2] [0]) := rule_A_zero [0] [0]
  have h5 : (cfg_C [2] [0]) [target_tm]⊢⁺ (cfg_D [] [1, 1]) := rule_C_mod2 [] [0] 0
  have h6 : (cfg_D [] [1, 1]) [target_tm]⊢⁺ (cfg_A [0] [1, 1]) := rule_D_nil_cons [1] 1
  exact stepPlus_trans init_to_cfg_B (stepPlus_trans h1 (stepPlus_trans h2
    (stepPlus_trans h3 (stepPlus_trans h4 (stepPlus_trans h5 h6)))))

/-- Fixed-top-frame transfer rule: in mode `A`, a right stack `1 :: z :: R` pops its top frame
`1` (bumping the left head three times), exposing `z` unchanged (`g = id`). -/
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
  Or.inr ⟨.A, .A, 1, id, fun L => bumpHead (bumpHead (bumpHead L)),
    fun s => by rcases s with _ | ⟨a, s⟩ <;> simp [bumpHead],
    fun z L R => rule_A_one_cons L R z⟩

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

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  Stack.HasStackReduction.of_oneDigit target_tm StackMode encLeft1 encRight1 evalStackCfg1
    IsInStackSystem1 ⟨ rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_finite, audit_modes_valid,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_HHH1LD
