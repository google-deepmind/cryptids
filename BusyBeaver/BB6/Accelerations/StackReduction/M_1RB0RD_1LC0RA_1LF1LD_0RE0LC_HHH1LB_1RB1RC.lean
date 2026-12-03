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
# Busy Beaver Holdout `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC`.

In the **Quadratic / Exponential Stack-Ladder** family, the machine enters a 5-mode (`AR`, `B`,
`BL`, `CL`, `F`) single-zero-separated `1`-run digit-stack system in 1 raw step.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RD_1LC0RA_1LF1LD_0RE0LC_HHH1LB_1RB1RC

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 0 => none
  | 4, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 2, Stmt.write 1 Dir.right)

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
  simp only [listblank_append_cons, listblank_append_nil, zero_cons_default, encLeft_nil,
    encRight_nil, encLeft_cons_one, encRight_cons_one, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, multiStep_zero]
  try rfl))
local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
    zero_cons_default, default_head, default_tail]))
local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

/-- Mode `AR` configuration: state `A` scanning `1` with `0 >> encLeft1 L` on the left and
  `encRight1 R` on the right. -/
private def cfg_AR (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (([1, 0] : List (Fin 2)) +> encLeft1 L) <{{A}} (encRight1 R)

/-- Mode `B` separator configuration: state `B` scanning the `0` separator between `L` and `R`. -/
private def cfg_B (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft1 L, encRight1 R⟩⟩

/-- Mode `BL` configuration: state `B` scanning `1` with `encLeft1 L` on the left and `0 >>
  encRight1 R` on the right. -/
private def cfg_BL (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft1 L) {{B}}> (([1, 0] : List (Fin 2)) +> encRight1 R)

/-- Mode `CL` configuration: state `C` scanning `1` with `encLeft1 L` on the left and `0 >>
  encRight1 R` on the right. -/
private def cfg_CL (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft1 L) {{C}}> (([1, 0] : List (Fin 2)) +> encRight1 R)

/-- Mode `F` separator configuration: state `F` scanning the `0` separator between `L` and `R`. -/
private def cfg_F (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨0, encLeft1 L, encRight1 R⟩⟩

/-- Complete 2nd-order stack configuration space `(mode, L, R)`. -/
private inductive StackMode
  | AR
  | B
  | BL
  | CL
  | F
  deriving DecidableEq

private def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .AR, L, R => cfg_AR L R
  | .B, L, R => cfg_B L R
  | .BL, L, R => cfg_BL L R
  | .CL, L, R => cfg_CL L R
  | .F, L, R => cfg_F L R

private def IsInStackSystem1 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R





-- ============================================================================
-- Section 6A: Complete Local Separator Rules (25 Rules across 5 Modes)
-- ============================================================================

-- Mode AR Rules (4 Rules)

private def cfg_Halt_AR_nil (L : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encLeft1 L)), default⟩⟩

private theorem rule_AR_nil (L : List ℕ) :
    ((cfg_AR L []) [target_tm]⊢⁺ (cfg_Halt_AR_nil L)) ∧
    (step target_tm (cfg_Halt_AR_nil L)).isNone := by
  refine ⟨?_, rfl⟩
  unfold cfg_AR cfg_Halt_AR_nil
  rw [encRight_nil]
  execute 2

private theorem rule_AR_zero_nil (L : List ℕ) :
    (cfg_AR L [0]) [target_tm]⊢⁺ (cfg_F L [0]) := by
  unfold cfg_AR cfg_F
  rw [encRight_cons 0 [], encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

private theorem rule_AR_zero_cons (L R : List ℕ) (e : ℕ) :
    (cfg_AR L (0 :: e :: R)) [target_tm]⊢⁺ (cfg_B (0 :: bumpHead L) (e :: R)) := by
  unfold cfg_AR cfg_B
  rw [encRight_cons 0 (e :: R), encRight_cons e R, encLeft_cons 0 (bumpHead L)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 6

private theorem rule_AR_add_one (L R : List ℕ) (d : ℕ) :
    (cfg_AR L ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_F L (0 :: d :: R)) := by
  unfold cfg_AR cfg_F
  rw [encRight_cons (d + 1) R, encRight_cons 0 (d :: R), encRight_cons d R]
  have hd : d + 1 + 1 = 1 + (d + 1) := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 1 (d + 1)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

-- Mode B Rules (6 Rules)

private theorem rule_B_nil (R : List ℕ) :
    (cfg_B [] R) [target_tm]⊢⁺ (cfg_F [] (bumpHead (bumpHead R))) := by
  unfold cfg_B cfg_F
  rw [encLeft_nil]
  execute 2

private theorem rule_B_zero (L R : List ℕ) :
    (cfg_B (0 :: L) R) [target_tm]⊢⁺ (cfg_B L (bumpHead (bumpHead R))) := by
  unfold cfg_B
  rw [encLeft_cons 0 L, ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_B_one_nil (R : List ℕ) :
    (cfg_B [1] R) [target_tm]⊢⁺ (cfg_F [] (0 :: bumpHead (bumpHead R))) := by
  unfold cfg_B cfg_F
  rw [encLeft_cons 1 [], encLeft_nil, encRight_cons 0 (bumpHead (bumpHead R))]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_B_one_cons (L R : List ℕ) (b : ℕ) :
    (cfg_B (1 :: b :: L) R) [target_tm]⊢⁺ (cfg_CL (b :: L) (bumpHead (bumpHead R))) := by
  unfold cfg_B cfg_CL
  rw [encLeft_cons 1 (b :: L), encLeft_cons b L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 5

private theorem rule_B_two (L R : List ℕ) :
    (cfg_B (2 :: L) R) [target_tm]⊢⁺ (cfg_B L (0 :: bumpHead (bumpHead R))) := by
  unfold cfg_B
  rw [encLeft_cons 2 L, encRight_cons 0 (bumpHead (bumpHead R))]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 6

private theorem rule_B_add_three (L R : List ℕ) (a : ℕ) :
    (cfg_B ((a + 3) :: L) R) [target_tm]⊢⁺ (cfg_CL (a :: L) (bumpHead (bumpHead R))) := by
  unfold cfg_B cfg_CL
  rw [encLeft_cons (a + 3) L, encLeft_cons a L]
  have ha : a + 3 + 1 = (a + 1) + 3 := by omega
  rw [ha, ← listblank_append_pow_add ((encLeft1 L).cons 0) (a + 1) 3]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

-- Mode BL Rules (5 Rules)

private theorem rule_BL_nil (L : List ℕ) :
    (cfg_BL L []) [target_tm]⊢⁺ (cfg_B (0 :: L) []) := by
  unfold cfg_BL cfg_B
  rw [encRight_nil, encLeft_cons 0 L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_BL_zero (L R : List ℕ) :
    (cfg_BL L (0 :: R)) [target_tm]⊢⁺ (cfg_BL (0 :: L) R) := by
  unfold cfg_BL
  rw [encRight_cons 0 R, encLeft_cons 0 L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_BL_one_nil (L : List ℕ) :
    (cfg_BL L [1]) [target_tm]⊢⁺ (cfg_AR (0 :: L) []) := by
  unfold cfg_BL cfg_AR
  rw [encRight_cons 1 [], encRight_nil, encLeft_cons 0 L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

private theorem rule_BL_one_cons (L R : List ℕ) (e : ℕ) :
    (cfg_BL L (1 :: e :: R)) [target_tm]⊢⁺ (cfg_F (0 :: L) ((e + 2) :: R)) := by
  unfold cfg_BL cfg_F
  rw [encRight_cons 1 (e :: R), encRight_cons e R, encLeft_cons 0 L, encRight_cons (e + 2) R]
  have he : e + 2 + 1 = 2 + (e + 1) := by omega
  rw [he, ← listblank_right_pow_add ((encRight1 R).cons 0) 2 (e + 1)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 8

private theorem rule_BL_add_two (L R : List ℕ) (d : ℕ) :
    (cfg_BL L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_AR (0 :: L) (d :: R)) := by
  unfold cfg_BL cfg_AR
  rw [encRight_cons (d + 2) R, encLeft_cons 0 L, encRight_cons d R]
  have hd : d + 2 + 1 = 2 + (d + 1) := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 2 (d + 1)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

-- Mode CL Rules (5 Rules)

private theorem rule_CL_nil (R : List ℕ) :
    (cfg_CL [] R) [target_tm]⊢⁺ (cfg_B [] (0 :: R)) := by
  unfold cfg_CL cfg_B
  rw [encLeft_nil, encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

private theorem rule_CL_zero_nil (R : List ℕ) :
    (cfg_CL [0] R) [target_tm]⊢⁺ (cfg_F [] (0 :: 0 :: R)) := by
  unfold cfg_CL cfg_F
  rw [encLeft_cons 0 [], encLeft_nil, encRight_cons 0 (0 :: R), encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

private theorem rule_CL_zero_cons (L R : List ℕ) (b : ℕ) :
    (cfg_CL (0 :: b :: L) R) [target_tm]⊢⁺ (cfg_CL (b :: L) (0 :: R)) := by
  unfold cfg_CL
  rw [encLeft_cons 0 (b :: L), encLeft_cons b L, encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_CL_one (L R : List ℕ) :
    (cfg_CL (1 :: L) R) [target_tm]⊢⁺ (cfg_B L (0 :: 0 :: R)) := by
  unfold cfg_CL cfg_B
  rw [encLeft_cons 1 L, encRight_cons 0 (0 :: R), encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 5

private theorem rule_CL_add_two (L R : List ℕ) (a : ℕ) :
    (cfg_CL ((a + 2) :: L) R) [target_tm]⊢⁺ (cfg_CL (a :: L) (0 :: R)) := by
  unfold cfg_CL
  rw [encLeft_cons (a + 2) L, encLeft_cons a L, encRight_cons 0 R]
  have ha : a + 2 + 1 = (a + 1) + 2 := by omega
  rw [ha, ← listblank_append_pow_add ((encLeft1 L).cons 0) (a + 1) 2]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

-- Mode F Rules (5 Rules)

private theorem rule_F_nil (L : List ℕ) :
    (cfg_F L []) [target_tm]⊢⁺ (cfg_B (bumpHead L) []) := by
  unfold cfg_F cfg_B
  rw [encRight_nil]
  execute 1

private theorem rule_F_zero (L R : List ℕ) :
    (cfg_F L (0 :: R)) [target_tm]⊢⁺ (cfg_BL (bumpHead L) R) := by
  unfold cfg_F cfg_BL
  rw [encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

private theorem rule_F_one_nil (L : List ℕ) :
    (cfg_F L [1]) [target_tm]⊢⁺ (cfg_AR (bumpHead L) []) := by
  unfold cfg_F cfg_AR
  rw [encRight_cons 1 [], encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_F_one_cons (L R : List ℕ) (e : ℕ) :
    (cfg_F L (1 :: e :: R)) [target_tm]⊢⁺ (cfg_F (bumpHead L) ((e + 2) :: R)) := by
  unfold cfg_F
  rw [encRight_cons 1 (e :: R), encRight_cons e R, encRight_cons (e + 2) R]
  have he : e + 2 + 1 = 2 + (e + 1) := by omega
  rw [he, ← listblank_right_pow_add ((encRight1 R).cons 0) 2 (e + 1)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 7

private theorem rule_F_add_two (L R : List ℕ) (d : ℕ) :
    (cfg_F L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_AR (bumpHead L) (d :: R)) := by
  unfold cfg_F cfg_AR
  rw [encRight_cons (d + 2) R, encRight_cons d R]
  have hd : d + 2 + 1 = 2 + (d + 1) := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 2 (d + 1)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

-- ============================================================================
-- Section 6B: Initial Reachability & 2nd-Order Stack Cryptid Closure
-- ============================================================================

private theorem init_to_cfg_B :
    (init []) [target_tm]⊢⁺ (cfg_B [0] []) := by
  unfold cfg_B
  rw [encLeft_cons, encLeft_nil, encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List ℕ),
      ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a) := by
  refine ⟨.B, [0, 0, 1], [], ?_, by decide, ⟨1, by decide, by decide⟩⟩
  change (init ([] : List (Fin 2))) [target_tm]⊢⁺ cfg_B [0, 0, 1] []
  unfold cfg_B
  rw [encLeft_cons 0 [0, 1], encLeft_cons 0 [1], encLeft_cons 1 [], encLeft_nil, encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 17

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
  refine Or.inl ⟨.B, .B, 0, id, fun R => bumpHead (bumpHead R), fun s => by
    cases s <;> simp [bumpHead], ?_⟩
  intro z L R
  exact rule_B_zero (z :: L) R

/-- Multi-step stride-2 countdown contraction in `cfg_CL`:
 `cfg_CL ((a + 2 * k) :: L) R ⊢* cfg_CL (a :: L) (0^k ++ R)`. -/
private theorem rule_CL_sub_two_all (L R : List ℕ) (a k : ℕ) :
    (cfg_CL ((a + 2 * k) :: L) R) [target_tm]⊢*
    (cfg_CL (a :: L) (List.replicate k 0 ++ R)) := by
  induction k generalizing R with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.replicate, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : a + 2 * (k + 1) = (a + 2 * k) + 2 := by omega
    rw [h_split]
    refine stepStar_trans (stepPlus_stepStar (rule_CL_add_two L R (a + 2 * k))) ?_
    refine stepStar_trans (ih (0 :: R)) ?_
    have h_rep : List.replicate k 0 ++ (0 :: R) = List.replicate (k + 1) 0 ++ R := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]

/-- Combined stride-2 peel contraction in `cfg_CL`:
 `cfg_CL ((a + 2 * k + 2) :: L) R ⊢⁺ cfg_CL (a :: L) (0 :: (List.replicate k 0 ++ R))`. -/
private theorem rule_CL_add_two_all_step (L R : List ℕ) (a k : ℕ) :
    (cfg_CL ((a + 2 * k + 2) :: L) R) [target_tm]⊢⁺
    (cfg_CL (a :: L) (0 :: (List.replicate k 0 ++ R))) := by
  have h_step : (cfg_CL ((a + 2 * k + 2) :: L) R) [target_tm]⊢⁺
      (cfg_CL ((a + 2 * k) :: L) (0 :: R)) :=
    rule_CL_add_two L R (a + 2 * k)
  refine stepPlus_stepStar_stepPlus h_step ?_
  have h2 := rule_CL_sub_two_all L (0 :: R) a k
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
  | AR =>
    rcases R with _ | ⟨_ | d, _ | ⟨e, R'⟩⟩
    · obtain ⟨hstep, hnone⟩ := rule_AR_nil L
      exact ⟨cfg_Halt_AR_nil L, hstep, Or.inr hnone⟩
    · exact ⟨cfg_F L [0], rule_AR_zero_nil L,
        Or.inl ⟨.F, L, [0], rfl⟩⟩
    · exact ⟨cfg_B (0 :: bumpHead L) (e :: R'), rule_AR_zero_cons L R' e,
        Or.inl ⟨.B, 0 :: bumpHead L, e :: R', rfl⟩⟩
    · exact ⟨cfg_F L [0, d], rule_AR_add_one L [] d,
        Or.inl ⟨.F, L, [0, d], rfl⟩⟩
    · exact ⟨cfg_F L (0 :: d :: e :: R'), rule_AR_add_one L (e :: R') d,
        Or.inl ⟨.F, L, 0 :: d :: e :: R', rfl⟩⟩
  | B =>
    rcases L with _ | ⟨_ | _ | _ | a, L'⟩
    · exact ⟨cfg_F [] (bumpHead (bumpHead R)), rule_B_nil R,
        Or.inl ⟨.F, [], bumpHead (bumpHead R), rfl⟩⟩
    · exact ⟨cfg_B L' (bumpHead (bumpHead R)), rule_B_zero L' R,
        Or.inl ⟨.B, L', bumpHead (bumpHead R), rfl⟩⟩
    · rcases L' with _ | ⟨b, L''⟩
      · exact ⟨cfg_F [] (0 :: bumpHead (bumpHead R)), rule_B_one_nil R,
          Or.inl ⟨.F, [], 0 :: bumpHead (bumpHead R), rfl⟩⟩
      · exact ⟨cfg_CL (b :: L'') (bumpHead (bumpHead R)), rule_B_one_cons L'' R b,
          Or.inl ⟨.CL, b :: L'', bumpHead (bumpHead R), rfl⟩⟩
    · exact ⟨cfg_B L' (0 :: bumpHead (bumpHead R)), rule_B_two L' R,
        Or.inl ⟨.B, L', 0 :: bumpHead (bumpHead R), rfl⟩⟩
    · exact ⟨cfg_CL (a :: L') (bumpHead (bumpHead R)), rule_B_add_three L' R a,
        Or.inl ⟨.CL, a :: L', bumpHead (bumpHead R), rfl⟩⟩
  | BL =>
    rcases R with _ | ⟨_ | _ | d, R'⟩
    · exact ⟨cfg_B (0 :: L) [], rule_BL_nil L,
        Or.inl ⟨.B, 0 :: L, [], rfl⟩⟩
    · exact ⟨cfg_BL (0 :: L) R', rule_BL_zero L R',
        Or.inl ⟨.BL, 0 :: L, R', rfl⟩⟩
    · rcases R' with _ | ⟨e, R''⟩
      · exact ⟨cfg_AR (0 :: L) [], rule_BL_one_nil L,
          Or.inl ⟨.AR, 0 :: L, [], rfl⟩⟩
      · exact ⟨cfg_F (0 :: L) ((e + 2) :: R''), rule_BL_one_cons L R'' e,
          Or.inl ⟨.F, 0 :: L, (e + 2) :: R'', rfl⟩⟩
    · exact ⟨cfg_AR (0 :: L) (d :: R'), rule_BL_add_two L R' d,
        Or.inl ⟨.AR, 0 :: L, d :: R', rfl⟩⟩
  | CL =>
    rcases L with _ | ⟨_ | _ | a, L'⟩
    · exact ⟨cfg_B [] (0 :: R), rule_CL_nil R,
        Or.inl ⟨.B, [], 0 :: R, rfl⟩⟩
    · rcases L' with _ | ⟨b, L''⟩
      · exact ⟨cfg_F [] (0 :: 0 :: R), rule_CL_zero_nil R,
          Or.inl ⟨.F, [], 0 :: 0 :: R, rfl⟩⟩
      · exact ⟨cfg_CL (b :: L'') (0 :: R), rule_CL_zero_cons L'' R b,
          Or.inl ⟨.CL, b :: L'', 0 :: R, rfl⟩⟩
    · exact ⟨cfg_B L' (0 :: 0 :: R), rule_CL_one L' R,
        Or.inl ⟨.B, L', 0 :: 0 :: R, rfl⟩⟩
    · exact ⟨cfg_CL (a :: L') (0 :: R), rule_CL_add_two_all_step L' R a 0,
        Or.inl ⟨.CL, a :: L', 0 :: R, rfl⟩⟩
  | F =>
    rcases R with _ | ⟨_ | _ | d, R'⟩
    · exact ⟨cfg_B (bumpHead L) [], rule_F_nil L,
        Or.inl ⟨.B, bumpHead L, [], rfl⟩⟩
    · exact ⟨cfg_BL (bumpHead L) R', rule_F_zero L R',
        Or.inl ⟨.BL, bumpHead L, R', rfl⟩⟩
    · rcases R' with _ | ⟨e, R''⟩
      · exact ⟨cfg_AR (bumpHead L) [], rule_F_one_nil L,
          Or.inl ⟨.AR, bumpHead L, [], rfl⟩⟩
      · exact ⟨cfg_F (bumpHead L) ((e + 2) :: R''), rule_F_one_cons L R'' e,
          Or.inl ⟨.F, bumpHead L, (e + 2) :: R'', rfl⟩⟩
    · exact ⟨cfg_AR (bumpHead L) (d :: R'), rule_F_add_two L R' d,
        Or.inl ⟨.AR, bumpHead L, d :: R', rfl⟩⟩

-- ============================================================================
-- Section 7: Multi-Block Contractions & Top-Level Audit Theorems
-- ============================================================================

/-- Multi-block `0`-chain shift contraction in `cfg_B`:
 `cfg_B (0^k ++ L) R ⊢* cfg_B L ((bumpHead ∘ bumpHead)^[k] R)`. -/
private theorem rule_B_zeros_all (L R : List ℕ) (k : ℕ) :
    (cfg_B (List.replicate k 0 ++ L) R) [target_tm]⊢*
    (cfg_B L ((bumpHead ∘ bumpHead)^[k] R)) := by
  induction k generalizing R with
  | zero =>
    simp only [List.replicate, List.nil_append, Function.iterate_zero, id_eq]
    exact ⟨0, rfl⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, Function.iterate_succ_apply]
    refine stepStar_trans (stepPlus_stepStar (rule_B_zero (List.replicate k 0 ++ L) R)) ?_
    exact ih (bumpHead (bumpHead R))

private theorem bumpHead_ne_nil (L : List ℕ) : bumpHead L ≠ [] := by
  cases L <;> simp [bumpHead]

/-- Multi-block `0`-run rightward sweep in `cfg_BL`:
 `cfg_BL L (0^k ++ R) ⊢* cfg_BL (0^k ++ L) R`. -/
private theorem rule_BL_zeros_all (L R : List ℕ) (k : ℕ) :
    (cfg_BL L (List.replicate k 0 ++ R)) [target_tm]⊢*
    (cfg_BL (List.replicate k 0 ++ L) R) := by
  induction k generalizing L with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have h_step : (cfg_BL L (List.replicate (k + 1) 0 ++ R)) [target_tm]⊢⁺
        (cfg_BL (0 :: L) (List.replicate k 0 ++ R)) := by
      rw [List.replicate_succ, List.cons_append]
      exact rule_BL_zero L (List.replicate k 0 ++ R)
    refine stepStar_trans (stepPlus_stepStar h_step) ?_
    refine stepStar_trans (ih (0 :: L)) ?_
    have h_rep : List.replicate k 0 ++ (0 :: L) = List.replicate (k + 1) 0 ++ L := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]

/-- Multi-block `0`-run leftward sweep in `cfg_CL` above a non-empty stack tail `b :: L`:
 `cfg_CL (0^k ++ b :: L) R ⊢* cfg_CL (b :: L) (0^k ++ R)`. -/
private theorem rule_CL_zeros_cons_all (L R : List ℕ) (b k : ℕ) :
    (cfg_CL (List.replicate k 0 ++ b :: L) R) [target_tm]⊢*
    (cfg_CL (b :: L) (List.replicate k 0 ++ R)) := by
  induction k generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    cases k with
    | zero =>
      rw [List.replicate_succ, List.cons_append, List.replicate, List.nil_append]
      exact stepPlus_stepStar (rule_CL_zero_cons L R b)
    | succ k' =>
      have h_step : (cfg_CL (List.replicate (k' + 1 + 1) 0 ++ b :: L) R) [target_tm]⊢⁺
          (cfg_CL (List.replicate (k' + 1) 0 ++ b :: L) (0 :: R)) := by
        rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append]
        exact rule_CL_zero_cons (List.replicate k' 0 ++ b :: L) R 0
      refine stepStar_trans (stepPlus_stepStar h_step) ?_
      refine stepStar_trans (ih (0 :: R)) ?_
      have h_rep : List.replicate (k' + 1) 0 ++ (0 :: R) = List.replicate (k' + 1 + 1) 0 ++ R := by
        have h1 : List.replicate (k' + 1 + 1) 0 = List.replicate (k' + 1) 0 ++ [0] :=
          List.replicate_succ'
        rw [h1, List.append_assoc, List.singleton_append]
      rw [h_rep]

/-- Right-boundary turnaround in `BL`:
 `cfg_BL L [] ⊢⁺ cfg_B L [1]` (`bumpHead (bumpHead []) = [1]`). -/
private theorem turnaround_BL_nil (L : List ℕ) :
    (cfg_BL L []) [target_tm]⊢⁺ (cfg_B L [1]) :=
  stepPlus_trans (rule_BL_nil L) (rule_B_zero L [])

/-- Step-closed stack invariant (`ValidStack376`):
 - In `AR` and `BL`, `L ≠ []` always holds.
 - In `B`, at least one stack is non-empty (`L ≠ [] ∨ R ≠ []`).
 - In `CL` and `F`, `R ≠ []` always holds, eliminating the vacuous boundary rule
 `rule_F_nil : cfg_F L []`! -/
private def ValidStack376 : StackMode → List ℕ → List ℕ → Prop
  | .AR, L, _ => L ≠ []
  | .B, L, R => L ≠ [] ∨ R ≠ []
  | .BL, L, _ => L ≠ []
  | .CL, _, R => R ≠ []
  | .F, _, R => R ≠ []

/-- Initial entry `cfg_B [0] []` satisfies `ValidStack376`. -/
private theorem init_reaches_validStack376 : ValidStack376 .B [0] [] :=
  Or.inl (List.cons_ne_nil _ _)

/-- In any reachable `ValidStack376` configuration in `F`, `R ≠ []` holds
 (so `rule_F_nil : cfg_F L []` is unreachable). -/
private theorem no_F_nil_in_valid376 {L R : List ℕ} (hv : ValidStack376 .F L R) : R ≠ [] := hv

/-- `ValidStack376` is closed under the macro-transition rules of `target_tm`. -/
private theorem validStack376_step_closed (m : StackMode) (L R : List ℕ) (hv : ValidStack376 m L R)
  :
    ∃ cfg', ((evalStackCfg1 m L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ m' L' R', cfg' = evalStackCfg1 m' L' R' ∧ ValidStack376 m' L' R') ∨
       (step target_tm cfg').isNone) := by
  cases m with
  | AR =>
    rcases R with _ | ⟨_ | d, _ | ⟨e, R'⟩⟩
    · obtain ⟨hstep, hnone⟩ := rule_AR_nil L
      exact ⟨cfg_Halt_AR_nil L, hstep, Or.inr hnone⟩
    · exact ⟨cfg_F L [0], rule_AR_zero_nil L,
        Or.inl ⟨.F, L, [0], rfl, List.cons_ne_nil _ _⟩⟩
    · exact ⟨cfg_B (0 :: bumpHead L) (e :: R'), rule_AR_zero_cons L R' e,
        Or.inl ⟨.B, 0 :: bumpHead L, e :: R', rfl, Or.inl (List.cons_ne_nil _ _)⟩⟩
    · exact ⟨cfg_F L [0, d], rule_AR_add_one L [] d,
        Or.inl ⟨.F, L, [0, d], rfl, List.cons_ne_nil _ _⟩⟩
    · exact ⟨cfg_F L (0 :: d :: e :: R'), rule_AR_add_one L (e :: R') d,
        Or.inl ⟨.F, L, 0 :: d :: e :: R', rfl, List.cons_ne_nil _ _⟩⟩
  | B =>
    rcases L with _ | ⟨_ | _ | _ | a, L'⟩
    · exact ⟨cfg_F [] (bumpHead (bumpHead R)), rule_B_nil R,
        Or.inl ⟨.F, [], bumpHead (bumpHead R), rfl, bumpHead_ne_nil _⟩⟩
    · exact ⟨cfg_B L' (bumpHead (bumpHead R)), rule_B_zero L' R,
        Or.inl ⟨.B, L', bumpHead (bumpHead R), rfl, Or.inr (bumpHead_ne_nil _)⟩⟩
    · rcases L' with _ | ⟨b, L''⟩
      · exact ⟨cfg_F [] (0 :: bumpHead (bumpHead R)), rule_B_one_nil R,
          Or.inl ⟨.F, [], 0 :: bumpHead (bumpHead R), rfl, List.cons_ne_nil _ _⟩⟩
      · exact ⟨cfg_CL (b :: L'') (bumpHead (bumpHead R)), rule_B_one_cons L'' R b,
          Or.inl ⟨.CL, b :: L'', bumpHead (bumpHead R), rfl, bumpHead_ne_nil _⟩⟩
    · exact ⟨cfg_B L' (0 :: bumpHead (bumpHead R)), rule_B_two L' R,
        Or.inl ⟨.B, L', 0 :: bumpHead (bumpHead R), rfl, Or.inr (List.cons_ne_nil _ _)⟩⟩
    · exact ⟨cfg_CL (a :: L') (bumpHead (bumpHead R)), rule_B_add_three L' R a,
        Or.inl ⟨.CL, a :: L', bumpHead (bumpHead R), rfl, bumpHead_ne_nil _⟩⟩
  | BL =>
    rcases R with _ | ⟨_ | _ | d, R'⟩
    · exact ⟨cfg_B (0 :: L) [], rule_BL_nil L,
        Or.inl ⟨.B, 0 :: L, [], rfl, Or.inl (List.cons_ne_nil _ _)⟩⟩
    · exact ⟨cfg_BL (0 :: L) R', rule_BL_zero L R',
        Or.inl ⟨.BL, 0 :: L, R', rfl, List.cons_ne_nil _ _⟩⟩
    · rcases R' with _ | ⟨e, R''⟩
      · exact ⟨cfg_AR (0 :: L) [], rule_BL_one_nil L,
          Or.inl ⟨.AR, 0 :: L, [], rfl, List.cons_ne_nil _ _⟩⟩
      · exact ⟨cfg_F (0 :: L) ((e + 2) :: R''), rule_BL_one_cons L R'' e,
          Or.inl ⟨.F, 0 :: L, (e + 2) :: R'', rfl, List.cons_ne_nil _ _⟩⟩
    · exact ⟨cfg_AR (0 :: L) (d :: R'), rule_BL_add_two L R' d,
        Or.inl ⟨.AR, 0 :: L, d :: R', rfl, List.cons_ne_nil _ _⟩⟩
  | CL =>
    rcases L with _ | ⟨_ | _ | a, L'⟩
    · exact ⟨cfg_B [] (0 :: R), rule_CL_nil R,
        Or.inl ⟨.B, [], 0 :: R, rfl, Or.inr (List.cons_ne_nil _ _)⟩⟩
    · rcases L' with _ | ⟨b, L''⟩
      · exact ⟨cfg_F [] (0 :: 0 :: R), rule_CL_zero_nil R,
          Or.inl ⟨.F, [], 0 :: 0 :: R, rfl, List.cons_ne_nil _ _⟩⟩
      · exact ⟨cfg_CL (b :: L'') (0 :: R), rule_CL_zero_cons L'' R b,
          Or.inl ⟨.CL, b :: L'', 0 :: R, rfl, List.cons_ne_nil _ _⟩⟩
    · exact ⟨cfg_B L' (0 :: 0 :: R), rule_CL_one L' R,
        Or.inl ⟨.B, L', 0 :: 0 :: R, rfl, Or.inr (List.cons_ne_nil _ _)⟩⟩
    · exact ⟨cfg_CL (a :: L') (0 :: R), rule_CL_add_two_all_step L' R a 0,
        Or.inl ⟨.CL, a :: L', 0 :: R, rfl, List.cons_ne_nil _ _⟩⟩
  | F =>
    rcases R with _ | ⟨_ | _ | d, R'⟩
    · exact False.elim (hv rfl)
    · exact ⟨cfg_BL (bumpHead L) R', rule_F_zero L R',
        Or.inl ⟨.BL, bumpHead L, R', rfl, bumpHead_ne_nil L⟩⟩
    · rcases R' with _ | ⟨e, R''⟩
      · exact ⟨cfg_AR (bumpHead L) [], rule_F_one_nil L,
          Or.inl ⟨.AR, bumpHead L, [], rfl, bumpHead_ne_nil L⟩⟩
      · exact ⟨cfg_F (bumpHead L) ((e + 2) :: R''), rule_F_one_cons L R'' e,
          Or.inl ⟨.F, bumpHead L, (e + 2) :: R'', rfl, List.cons_ne_nil _ _⟩⟩
    · exact ⟨cfg_AR (bumpHead L) (d :: R'), rule_F_add_two L R' d,
        Or.inl ⟨.AR, bumpHead L, d :: R', rfl, bumpHead_ne_nil L⟩⟩

/-- Mode `B` is 100% halt-free on all `(L, R)`. -/
private theorem mode_B_nonhalting (L R : List ℕ) :
    ∃ m' L' R', (cfg_B L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R' := by
  rcases L with _ | ⟨_ | _ | _ | a, L'⟩
  · exact ⟨.F, [], bumpHead (bumpHead R), rule_B_nil R⟩
  · exact ⟨.B, L', bumpHead (bumpHead R), rule_B_zero L' R⟩
  · rcases L' with _ | ⟨b, L''⟩
    · exact ⟨.F, [], 0 :: bumpHead (bumpHead R), rule_B_one_nil R⟩
    · exact ⟨.CL, b :: L'', bumpHead (bumpHead R), rule_B_one_cons L'' R b⟩
  · exact ⟨.B, L', 0 :: bumpHead (bumpHead R), rule_B_two L' R⟩
  · exact ⟨.CL, a :: L', bumpHead (bumpHead R), rule_B_add_three L' R a⟩

/-- Mode `BL` is 100% halt-free on all `(L, R)`. -/
private theorem mode_BL_nonhalting (L R : List ℕ) :
    ∃ m' L' R', (cfg_BL L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R' := by
  rcases R with _ | ⟨_ | _ | d, R'⟩
  · exact ⟨.B, 0 :: L, [], rule_BL_nil L⟩
  · exact ⟨.BL, 0 :: L, R', rule_BL_zero L R'⟩
  · rcases R' with _ | ⟨e, R''⟩
    · exact ⟨.AR, 0 :: L, [], rule_BL_one_nil L⟩
    · exact ⟨.F, 0 :: L, (e + 2) :: R'', rule_BL_one_cons L R'' e⟩
  · exact ⟨.AR, 0 :: L, d :: R', rule_BL_add_two L R' d⟩

/-- Mode `CL` is 100% halt-free on all `(L, R)`. -/
private theorem mode_CL_nonhalting (L R : List ℕ) :
    ∃ m' L' R', (cfg_CL L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R' := by
  rcases L with _ | ⟨_ | _ | a, L'⟩
  · exact ⟨.B, [], 0 :: R, rule_CL_nil R⟩
  · rcases L' with _ | ⟨b, L''⟩
    · exact ⟨.F, [], 0 :: 0 :: R, rule_CL_zero_nil R⟩
    · exact ⟨.CL, b :: L'', 0 :: R, rule_CL_zero_cons L'' R b⟩
  · exact ⟨.B, L', 0 :: 0 :: R, rule_CL_one L' R⟩
  · exact ⟨.CL, a :: L', 0 :: R, rule_CL_add_two_all_step L' R a 0⟩

/-- Mode `F` is 100% halt-free on all `(L, R)`. -/
private theorem mode_F_nonhalting (L R : List ℕ) :
    ∃ m' L' R', (cfg_F L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R' := by
  rcases R with _ | ⟨_ | _ | d, R'⟩
  · exact ⟨.B, bumpHead L, [], rule_F_nil L⟩
  · exact ⟨.BL, bumpHead L, R', rule_F_zero L R'⟩
  · rcases R' with _ | ⟨e, R''⟩
    · exact ⟨.AR, bumpHead L, [], rule_F_one_nil L⟩
    · exact ⟨.F, bumpHead L, (e + 2) :: R'', rule_F_one_cons L R'' e⟩
  · exact ⟨.AR, bumpHead L, d :: R', rule_F_add_two L R' d⟩

/-- Mode `AR` is halt-free on any non-empty right stack `d :: R'`. -/
private theorem mode_AR_cons_nonhalting (L : List ℕ) (d : ℕ) (R' : List ℕ) :
    ∃ m' L' R'', (cfg_AR L (d :: R')) [target_tm]⊢⁺ evalStackCfg1 m' L' R'' := by
  rcases d with _ | d1 <;> rcases R' with _ | ⟨e, R''⟩
  · exact ⟨.F, L, [0], rule_AR_zero_nil L⟩
  · exact ⟨.B, 0 :: bumpHead L, e :: R'', rule_AR_zero_cons L R'' e⟩
  · exact ⟨.F, L, [0, d1], rule_AR_add_one L [] d1⟩
  · exact ⟨.F, L, 0 :: d1 :: e :: R'', rule_AR_add_one L (e :: R'') d1⟩

/-- 2-step turnaround composition at `L = [], R = []` in Mode `B`:
 `cfg_B [] [] ⊢⁺ cfg_AR [0] []`. -/
private theorem turnaround_B_nil_F_one :
    (cfg_B [] []) [target_tm]⊢⁺ cfg_AR [0] [] :=
  stepPlus_trans (rule_B_nil []) (rule_F_one_nil [])

/-- 2-step turnaround composition at `L = []` in Mode `CL`:
 `cfg_CL [] R ⊢⁺ cfg_F [] (bumpHead (bumpHead (0 :: R)))`. -/
private theorem turnaround_CL_nil_B (R : List ℕ) :
    (cfg_CL [] R) [target_tm]⊢⁺ cfg_F [] (bumpHead (bumpHead (0 :: R))) :=
  stepPlus_trans (rule_CL_nil R) (rule_B_nil (0 :: R))

/-- Explicit 2-step preimage halting from Mode `BL` on `R = [1]`:
 `cfg_BL L [1]` steps to `cfg_AR (0 :: L) []` and halts. -/
private theorem preimage_BL_one_nil_halts (L : List ℕ) :
    ∃ cfg', ((cfg_BL L [1]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  obtain ⟨hstep, hnone⟩ := rule_AR_nil (0 :: L)
  exact ⟨cfg_Halt_AR_nil (0 :: L), stepPlus_trans (rule_BL_one_nil L) hstep, hnone⟩

/-- Explicit 2-step preimage halting from Mode `F` on `R = [1]`:
 `cfg_F L [1]` steps to `cfg_AR (bumpHead L) []` and halts. -/
private theorem preimage_F_one_nil_halts (L : List ℕ) :
    ∃ cfg', ((cfg_F L [1]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  obtain ⟨hstep, hnone⟩ := rule_AR_nil (bumpHead L)
  exact ⟨cfg_Halt_AR_nil (bumpHead L), stepPlus_trans (rule_F_one_nil L) hstep, hnone⟩

/-- Explicit 3-step preimage halting from Mode `BL` on `R = [0, 1]`:
 `cfg_BL L [0, 1]` steps to `cfg_BL (0 :: L) [1]` and halts. -/
private theorem preimage_BL_zero_one_nil_halts (L : List ℕ) :
    ∃ cfg', ((cfg_BL L [0, 1]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  obtain ⟨cfg', hstep, hnone⟩ := preimage_BL_one_nil_halts (0 :: L)
  exact ⟨cfg', stepPlus_trans (rule_BL_zero L [1]) hstep, hnone⟩

/-- Explicit 3-step preimage halting from Mode `F` on `R = [0, 1]`:
 `cfg_F L [0, 1]` steps to `cfg_BL (bumpHead L) [1]` and halts. -/
private theorem preimage_F_zero_one_nil_halts (L : List ℕ) :
    ∃ cfg', ((cfg_F L [0, 1]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  obtain ⟨cfg', hstep, hnone⟩ := preimage_BL_one_nil_halts (bumpHead L)
  exact ⟨cfg', stepPlus_trans (rule_F_zero L [1]) hstep, hnone⟩

/-- Constructive counterexample showing that `ValidStack376` alone does not prevent halting in `AR`:
 `evalStackCfg1 .AR [0] []` satisfies `ValidStack376 .AR [0] []` and halts. -/
private theorem counterexample_validStack376_AR_nil_halts :
    ValidStack376 .AR [0] [] ∧
    ∃ cfg', ((evalStackCfg1 .AR [0] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨List.cons_ne_nil _ _, cfg_Halt_AR_nil [0], ?_⟩
  exact rule_AR_nil [0]

/-- Constructive counterexample showing that `ValidStack376` alone does not prevent halting in `F`:
 `evalStackCfg1 .F [0] [1]` satisfies `ValidStack376 .F [0] [1]` and halts. -/
private theorem counterexample_validStack376_F_one_nil_halts :
    ValidStack376 .F [0] [1] ∧
    ∃ cfg', ((evalStackCfg1 .F [0] [1]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone :=
  ⟨List.cons_ne_nil _ _, preimage_F_one_nil_halts [0]⟩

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
  refine ⟨[.AR, .B, .BL, .CL, .F], by decide, ?_⟩
  intro m; cases m <;> simp

private theorem audit_modes_valid : IsValidStackModes encLeft1 encRight1 evalStackCfg1 := by
  intro m; cases m with
  | AR => exact ⟨A, .id [1, 0], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | B => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | BL => exact ⟨B, .id [], .id [1, 0], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | CL => exact ⟨C, .id [], .id [1, 0], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | F => exact ⟨F, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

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
-- Section 7B: Mod-3 Right-Stack Peel Steps, Bottom-`{3, 5}` Turnarounds & Parity Shield (this
-- machine)
-- ============================================================================

/-- Combined mod-3 peel step in `cfg_F`:
 `cfg_F L ((d + 3) :: R) ⊢⁺ cfg_BL (bumpHead (bumpHead L)) (d :: R)`. -/
private theorem rule_F_add_three_step (L R : List ℕ) (d : ℕ) :
    (cfg_F L ((d + 3) :: R)) [target_tm]⊢⁺
    (cfg_BL (bumpHead (bumpHead L)) (d :: R)) := by
  have h1 : (cfg_F L ((d + 3) :: R)) [target_tm]⊢⁺ (cfg_AR (bumpHead L) ((d + 1) :: R)) :=
    rule_F_add_two L R (d + 1)
  have h2 : (cfg_AR (bumpHead L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_F (bumpHead L) (0 :: d :: R)) :=
    rule_AR_add_one (bumpHead L) R d
  have h3 : (cfg_F (bumpHead L) (0 :: d :: R)) [target_tm]⊢⁺
      (cfg_BL (bumpHead (bumpHead L)) (d :: R)) :=
    rule_F_zero (bumpHead L) (d :: R)
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

/-- Combined mod-3 peel step in `cfg_BL`:
 `cfg_BL L ((d + 3) :: R) ⊢⁺ cfg_BL (1 :: L) (d :: R)`. -/
private theorem rule_BL_add_three_step (L R : List ℕ) (d : ℕ) :
    (cfg_BL L ((d + 3) :: R)) [target_tm]⊢⁺
    (cfg_BL (1 :: L) (d :: R)) := by
  have h1 : (cfg_BL L ((d + 3) :: R)) [target_tm]⊢⁺ (cfg_AR (0 :: L) ((d + 1) :: R)) :=
    rule_BL_add_two L R (d + 1)
  have h2 : (cfg_AR (0 :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_F (0 :: L) (0 :: d :: R)) :=
    rule_AR_add_one (0 :: L) R d
  have h3 : (cfg_F (0 :: L) (0 :: d :: R)) [target_tm]⊢⁺ (cfg_BL (1 :: L) (d :: R)) :=
    rule_F_zero (0 :: L) (d :: R)
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

/-- 2-step `Mode B` entry from `cfg_F L (2 :: e :: R)`:
 `cfg_F L (2 :: e :: R) ⊢⁺ cfg_B (0 :: bumpHead (bumpHead L)) (e :: R)`. -/
private theorem rule_F_two_cons (L R : List ℕ) (e : ℕ) :
    (cfg_F L (2 :: e :: R)) [target_tm]⊢⁺ (cfg_B (0 :: bumpHead (bumpHead L)) (e :: R)) :=
  stepPlus_trans (rule_F_add_two L (e :: R) 0) (rule_AR_zero_cons (bumpHead L) R e)

/-- 2-step `Mode B` entry from `cfg_BL L (2 :: e :: R)`:
 `cfg_BL L (2 :: e :: R) ⊢⁺ cfg_B (0 :: 1 :: L) (e :: R)`. -/
private theorem rule_BL_two_cons (L R : List ℕ) (e : ℕ) :
    (cfg_BL L (2 :: e :: R)) [target_tm]⊢⁺ (cfg_B (0 :: 1 :: L) (e :: R)) :=
  stepPlus_trans (rule_BL_add_two L (e :: R) 0) (rule_AR_zero_cons (0 :: L) R e)

/-- 5-step right-boundary turnaround contraction from `cfg_F L [2]`:
 `cfg_F L [2] ⊢⁺ cfg_B (bumpHead (bumpHead L)) [1]`. -/
private theorem turnaround_F_two_nil (L : List ℕ) :
    (cfg_F L [2]) [target_tm]⊢⁺ (cfg_B (bumpHead (bumpHead L)) [1]) := by
  have h1 : (cfg_F L [2]) [target_tm]⊢⁺ (cfg_AR (bumpHead L) [0]) :=
    rule_F_add_two L [] 0
  have h2 : (cfg_AR (bumpHead L) [0]) [target_tm]⊢⁺ (cfg_F (bumpHead L) [0]) :=
    rule_AR_zero_nil (bumpHead L)
  have h3 : (cfg_F (bumpHead L) [0]) [target_tm]⊢⁺ (cfg_BL (bumpHead (bumpHead L)) []) :=
    rule_F_zero (bumpHead L) []
  exact stepPlus_trans h1 (stepPlus_trans h2
    (stepPlus_trans h3 (turnaround_BL_nil (bumpHead (bumpHead L)))))

/-- 5-step right-boundary turnaround contraction from `cfg_BL L [2]`:
 `cfg_BL L [2] ⊢⁺ cfg_B (1 :: L) [1]`. -/
private theorem turnaround_BL_two_nil (L : List ℕ) :
    (cfg_BL L [2]) [target_tm]⊢⁺ (cfg_B (1 :: L) [1]) := by
  have h1 : (cfg_BL L [2]) [target_tm]⊢⁺ (cfg_AR (0 :: L) [0]) :=
    rule_BL_add_two L [] 0
  have h2 : (cfg_AR (0 :: L) [0]) [target_tm]⊢⁺ (cfg_F (0 :: L) [0]) :=
    rule_AR_zero_nil (0 :: L)
  have h3 : (cfg_F (0 :: L) [0]) [target_tm]⊢⁺ (cfg_BL (1 :: L) []) :=
    rule_F_zero (0 :: L) []
  exact stepPlus_trans h1 (stepPlus_trans h2
    (stepPlus_trans h3 (turnaround_BL_nil (1 :: L))))

/-- 8-step right-boundary turnaround contraction from `cfg_F L [5]`:
 `cfg_F L [5] ⊢⁺ cfg_B (1 :: bumpHead (bumpHead L)) [1]`. -/
private theorem turnaround_F_five_nil (L : List ℕ) :
    (cfg_F L [5]) [target_tm]⊢⁺ (cfg_B (1 :: bumpHead (bumpHead L)) [1]) :=
  stepPlus_trans (rule_F_add_three_step L [] 2) (turnaround_BL_two_nil (bumpHead (bumpHead L)))

/-- 8-step right-boundary turnaround contraction from `cfg_BL L [5]`:
 `cfg_BL L [5] ⊢⁺ cfg_B (1 :: 1 :: L) [1]`. -/
private theorem turnaround_BL_five_nil (L : List ℕ) :
    (cfg_BL L [5]) [target_tm]⊢⁺ (cfg_B (1 :: 1 :: L) [1]) :=
  stepPlus_trans (rule_BL_add_three_step L [] 2) (turnaround_BL_two_nil (1 :: L))

/-- 6-step right-boundary turnaround contraction from `cfg_F L [3]`:
 `cfg_F L [3] ⊢⁺ cfg_B (0 :: bumpHead (bumpHead L)) [1]`. -/
private theorem turnaround_F_three_nil (L : List ℕ) :
    (cfg_F L [3]) [target_tm]⊢⁺ (cfg_B (0 :: bumpHead (bumpHead L)) [1]) := by
  have h1 : (cfg_F L [3]) [target_tm]⊢⁺ (cfg_BL (bumpHead (bumpHead L)) [0]) :=
    rule_F_add_three_step L [] 0
  have h2 : (cfg_BL (bumpHead (bumpHead L)) [0]) [target_tm]⊢⁺
      (cfg_BL (0 :: bumpHead (bumpHead L)) []) :=
    rule_BL_zero (bumpHead (bumpHead L)) []
  exact stepPlus_trans h1 (stepPlus_trans h2 (turnaround_BL_nil (0 :: bumpHead (bumpHead L))))

/-- 6-step right-boundary turnaround contraction from `cfg_BL L [3]`:
 `cfg_BL L [3] ⊢⁺ cfg_B (0 :: 1 :: L) [1]`. -/
private theorem turnaround_BL_three_nil (L : List ℕ) :
    (cfg_BL L [3]) [target_tm]⊢⁺ (cfg_B (0 :: 1 :: L) [1]) := by
  have h1 : (cfg_BL L [3]) [target_tm]⊢⁺ (cfg_BL (1 :: L) [0]) :=
    rule_BL_add_three_step L [] 0
  have h2 : (cfg_BL (1 :: L) [0]) [target_tm]⊢⁺ (cfg_BL (0 :: 1 :: L) []) :=
    rule_BL_zero (1 :: L) []
  exact stepPlus_trans h1 (stepPlus_trans h2 (turnaround_BL_nil (0 :: 1 :: L)))

/-- Right-stack parity and bottom-`{3, 5}` shield for this machine in `Mode B` and `Mode CL`:
 `R = P ++ [c]` where `P ≠ []`, every element of `P` is even (`x % 2 = 0`),
 and the bottom element is `c ∈ {3, 5}`. -/
private def EvenPrefixRight35 (R : List ℕ) : Prop :=
  ∃ (P : List ℕ) (c : ℕ), P ≠ [] ∧ (∀ x ∈ P, x % 2 = 0) ∧ (c = 3 ∨ c = 5) ∧ R = P ++ [c]

/-- Right-stack tail-parity and bottom-`{3, 5}` shield for this machine during `Mode F` and `Mode
BL`
 sweeps: `R = d :: (P ++ [c])` where every element `x ∈ P` below the active head `d` is even
 (`x % 2 = 0`) and the bottom element is `c ∈ {3, 5}`. -/
private def EvenTailRight35 (R : List ℕ) : Prop :=
  ∃ (d : ℕ) (P : List ℕ) (c : ℕ), (∀ x ∈ P, x % 2 = 0) ∧ (c = 3 ∨ c = 5) ∧ R = d :: (P ++ [c])

/-- Every `EvenPrefixRight35` right stack is also an `EvenTailRight35` right stack. -/
private theorem evenPrefixRight35_to_evenTailRight35 {R : List ℕ}
    (h : EvenPrefixRight35 R) : EvenTailRight35 R := by
  rcases h with ⟨_ | ⟨d, P'⟩, c, hne, hev, hc, rfl⟩
  · exact False.elim (hne rfl)
  · exact ⟨d, P', c, fun x hx => hev x (List.mem_cons_of_mem d hx), hc, rfl⟩

/-- Any right stack satisfying `EvenTailRight35` has length at least 2 and therefore
 never equals `[1]`, blocking both `rule_F_one_nil` and `rule_BL_one_nil`. -/
private theorem evenTailRight35_ne_one_nil {R : List ℕ} (h : EvenTailRight35 R) : R ≠ [1] := by
  rcases h with ⟨d, P, c, _, _, rfl⟩
  intro h1
  have hlen := congrArg List.length h1
  simp at hlen

/-- Any right stack satisfying `EvenPrefixRight35` never equals `[1]`. -/
private theorem evenPrefixRight35_ne_one_nil {R : List ℕ} (h : EvenPrefixRight35 R) : R ≠ [1] :=
  evenTailRight35_ne_one_nil (evenPrefixRight35_to_evenTailRight35 h)

/-- Prepending `0` preserves `EvenPrefixRight35`. -/
private theorem evenPrefixRight35_cons_zero {R : List ℕ}
    (h : EvenPrefixRight35 R) : EvenPrefixRight35 (0 :: R) := by
  rcases h with ⟨P, c, _, hev, hc, rfl⟩
  refine ⟨0 :: P, c, List.cons_ne_nil _ _, ?_, hc, rfl⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · rfl
  · exact hev x hx'

/-- Applying `bumpHead (bumpHead R)` (`+2` to the head of `R`) preserves `EvenPrefixRight35`. -/
private theorem evenPrefixRight35_bumpHead_two {R : List ℕ} (h : EvenPrefixRight35 R) :
    EvenPrefixRight35 (bumpHead (bumpHead R)) := by
  rcases h with ⟨_ | ⟨d, P'⟩, c, hne, hev, hc, rfl⟩
  · exact False.elim (hne rfl)
  · refine ⟨(d + 2) :: P', c, List.cons_ne_nil _ _, ?_, hc, rfl⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hd : d % 2 = 0 := hev d List.mem_cons_self
      omega
    · exact hev x (List.mem_cons_of_mem d hx')

/-- Every `Mode B` transition unconditionally preserves `EvenPrefixRight35 R` (`⊢⁺`). -/
private theorem evenPrefixRight35_mode_B_closed (L R : List ℕ) (h : EvenPrefixRight35 R) :
    ∃ m' L' R', (m' = .B ∨ m' = .CL ∨ m' = .F) ∧
      ((cfg_B L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have hb := evenPrefixRight35_bumpHead_two h
  rcases L with _ | ⟨_ | _ | _ | a, L'⟩
  · exact ⟨.F, [], bumpHead (bumpHead R), Or.inr (Or.inr rfl), rule_B_nil R, hb⟩
  · exact ⟨.B, L', bumpHead (bumpHead R), Or.inl rfl, rule_B_zero L' R, hb⟩
  · rcases L' with _ | ⟨b, L''⟩
    · exact ⟨.F, [], 0 :: bumpHead (bumpHead R), Or.inr (Or.inr rfl),
        rule_B_one_nil R, evenPrefixRight35_cons_zero hb⟩
    · exact ⟨.CL, b :: L'', bumpHead (bumpHead R), Or.inr (Or.inl rfl),
        rule_B_one_cons L'' R b, hb⟩
  · exact ⟨.B, L', 0 :: bumpHead (bumpHead R), Or.inl rfl,
      rule_B_two L' R, evenPrefixRight35_cons_zero hb⟩
  · exact ⟨.CL, a :: L', bumpHead (bumpHead R), Or.inr (Or.inl rfl),
      rule_B_add_three L' R a, hb⟩

/-- Every `Mode CL` transition unconditionally preserves `EvenPrefixRight35 R` (`⊢⁺`). -/
private theorem evenPrefixRight35_mode_CL_closed (L R : List ℕ) (h : EvenPrefixRight35 R) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((cfg_CL L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have h0 := evenPrefixRight35_cons_zero h
  rcases L with _ | ⟨_ | _ | a, L'⟩
  · exact ⟨.B, [], 0 :: R, Or.inr (Or.inl rfl), rule_CL_nil R, h0⟩
  · rcases L' with _ | ⟨b, L''⟩
    · exact ⟨.F, [], 0 :: 0 :: R, Or.inr (Or.inr rfl), rule_CL_zero_nil R,
        evenPrefixRight35_cons_zero h0⟩
    · exact ⟨.CL, b :: L'', 0 :: R, Or.inl rfl, rule_CL_zero_cons L'' R b, h0⟩
  · exact ⟨.B, L', 0 :: 0 :: R, Or.inr (Or.inl rfl), rule_CL_one L' R,
      evenPrefixRight35_cons_zero h0⟩
  · exact ⟨.CL, a :: L', 0 :: R, Or.inl rfl, rule_CL_add_two_all_step L' R a 0, h0⟩

/-- In `Mode F` and `Mode BL`, `rule_F_one_cons` and `rule_BL_one_cons` on `1 :: (P ++ [c])`
 with non-empty even prefix `P = e :: P'` preserve `EvenPrefixRight35` (`(e + 2) % 2 = 0`). -/
private theorem evenTailRight35_one_cons_preserves_evenPrefixRight35 {e : ℕ} {P' : List ℕ} {c : ℕ}
    (hev : ∀ x ∈ e :: P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    EvenPrefixRight35 ((e + 2) :: (P' ++ [c])) := by
  refine ⟨(e + 2) :: P', c, List.cons_ne_nil _ _, ?_, hc, rfl⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · have he : e % 2 = 0 := hev e List.mem_cons_self
    omega
  · exact hev x (List.mem_cons_of_mem e hx')

/-- In `Mode F` and `Mode BL`, popping `0` or exiting on `2` above `e :: (P' ++ [c])`
 with `(∀ x ∈ e :: P', x % 2 = 0)` and `c ∈ {3,
   5}` yields `EvenPrefixRight35 (e :: (P' ++ [c]))`. -/
private theorem evenTailRight35_pop_preserves_evenPrefixRight35 {e : ℕ} {P' : List ℕ} {c : ℕ}
    (hev : ∀ x ∈ e :: P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    EvenPrefixRight35 (e :: (P' ++ [c])) :=
  ⟨e :: P', c, List.cons_ne_nil _ _, hev, hc, rfl⟩

/-- Complete step closure for `Mode F` on `d :: e :: (P' ++ [c])` with non-empty even prefix
 `e :: P'` and bottom shield `c ∈ {3, 5}`:
 Either exits to `Mode B` with `EvenPrefixRight35`, transitions to `Mode F` / `Mode BL`
 with `EvenPrefixRight35`, or peels `3` into `Mode BL` preserving `EvenTailRight35` (`⊢⁺`). -/
private theorem evenTailRight35_mode_F_cons_step (L P' : List ℕ) (d e c : ℕ)
    (hev : ∀ x ∈ e :: P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    ∃ m' L' R', (m' = .F ∨ m' = .BL ∨ m' = .B) ∧
      ((cfg_F L (d :: e :: (P' ++ [c]))) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenTailRight35 R' := by
  rcases d with _ | _ | _ | d'
  · exact ⟨.BL, bumpHead L, e :: (P' ++ [c]), Or.inr (Or.inl rfl),
      rule_F_zero L (e :: (P' ++ [c])),
      evenPrefixRight35_to_evenTailRight35 (evenTailRight35_pop_preserves_evenPrefixRight35 hev hc)⟩
  · exact ⟨.F, bumpHead L, (e + 2) :: (P' ++ [c]), Or.inl rfl,
      rule_F_one_cons L (P' ++ [c]) e,
      evenPrefixRight35_to_evenTailRight35 (evenTailRight35_one_cons_preserves_evenPrefixRight35
        hev hc)⟩
  · exact ⟨.B, 0 :: bumpHead (bumpHead L), e :: (P' ++ [c]), Or.inr (Or.inr rfl),
      rule_F_two_cons L (P' ++ [c]) e,
      evenPrefixRight35_to_evenTailRight35 (evenTailRight35_pop_preserves_evenPrefixRight35 hev hc)⟩
  · exact ⟨.BL, bumpHead (bumpHead L), d' :: e :: (P' ++ [c]), Or.inr (Or.inl rfl),
      rule_F_add_three_step L (e :: (P' ++ [c])) d',
      ⟨d', e :: P', c, hev, hc, rfl⟩⟩

/-- Complete step closure for `Mode BL` on `d :: e :: (P' ++ [c])` with non-empty even prefix
 `e :: P'` and bottom shield `c ∈ {3, 5}`:
 Either exits to `Mode B` with `EvenPrefixRight35`, transitions to `Mode F` / `Mode BL`
 with `EvenPrefixRight35`, or peels `3` in `Mode BL` preserving `EvenTailRight35` (`⊢⁺`). -/
private theorem evenTailRight35_mode_BL_cons_step (L P' : List ℕ) (d e c : ℕ)
    (hev : ∀ x ∈ e :: P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    ∃ m' L' R', (m' = .F ∨ m' = .BL ∨ m' = .B) ∧
      ((cfg_BL L (d :: e :: (P' ++ [c]))) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenTailRight35 R' := by
  rcases d with _ | _ | _ | d'
  · exact ⟨.BL, 0 :: L, e :: (P' ++ [c]), Or.inr (Or.inl rfl),
      rule_BL_zero L (e :: (P' ++ [c])),
      evenPrefixRight35_to_evenTailRight35 (evenTailRight35_pop_preserves_evenPrefixRight35 hev hc)⟩
  · exact ⟨.F, 0 :: L, (e + 2) :: (P' ++ [c]), Or.inl rfl,
      rule_BL_one_cons L (P' ++ [c]) e,
      evenPrefixRight35_to_evenTailRight35 (evenTailRight35_one_cons_preserves_evenPrefixRight35
        hev hc)⟩
  · exact ⟨.B, 0 :: 1 :: L, e :: (P' ++ [c]), Or.inr (Or.inr rfl),
      rule_BL_two_cons L (P' ++ [c]) e,
      evenPrefixRight35_to_evenTailRight35 (evenTailRight35_pop_preserves_evenPrefixRight35 hev hc)⟩
  · exact ⟨.BL, 1 :: L, d' :: e :: (P' ++ [c]), Or.inr (Or.inl rfl),
      rule_BL_add_three_step L (e :: (P' ++ [c])) d',
      ⟨d', e :: P', c, hev, hc, rfl⟩⟩

/-- 7-step right-boundary turnaround from `cfg_F L [3]` restoring `[3]` in `Mode B`:
 `cfg_F L [3] ⊢⁺ cfg_B (bumpHead (bumpHead L)) [3]`. -/
private theorem turnaround_F_three_to_B_three (L : List ℕ) :
    (cfg_F L [3]) [target_tm]⊢⁺ (cfg_B (bumpHead (bumpHead L)) [3]) :=
  stepPlus_trans (turnaround_F_three_nil L) (rule_B_zero (bumpHead (bumpHead L)) [1])

/-- 7-step right-boundary turnaround from `cfg_BL L [3]` restoring `[3]` in `Mode B`:
 `cfg_BL L [3] ⊢⁺ cfg_B (1 :: L) [3]`. -/
private theorem turnaround_BL_three_to_B_three (L : List ℕ) :
    (cfg_BL L [3]) [target_tm]⊢⁺ (cfg_B (1 :: L) [3]) :=
  stepPlus_trans (turnaround_BL_three_nil L) (rule_B_zero (1 :: L) [1])

/-- 9-step right-boundary turnaround from `cfg_F (a :: L') [5]` restoring `[3]` in `Mode CL`:
 `cfg_F (a :: L') [5] ⊢⁺ cfg_CL ((a + 2) :: L') [3]`. -/
private theorem turnaround_F_five_to_CL_three (a : ℕ) (L' : List ℕ) :
    (cfg_F (a :: L') [5]) [target_tm]⊢⁺ (cfg_CL ((a + 2) :: L') [3]) :=
  stepPlus_trans (turnaround_F_five_nil (a :: L')) (rule_B_one_cons L' [1] (a + 2))

/-- 9-step right-boundary turnaround from `cfg_BL L [5]` restoring `[3]` in `Mode CL`:
 `cfg_BL L [5] ⊢⁺ cfg_CL (1 :: L) [3]`. -/
private theorem turnaround_BL_five_to_CL_three (L : List ℕ) :
    (cfg_BL L [5]) [target_tm]⊢⁺ (cfg_CL (1 :: L) [3]) :=
  stepPlus_trans (turnaround_BL_five_nil L) (rule_B_one_cons L [1] 1)

/-- Entering `Mode CL` at the singleton bottom shield `[c]` (`c ∈ {3, 5}`) immediately
 restores `EvenPrefixRight35` on the very next macro step (`⊢⁺`). -/
private theorem mode_CL_bottom_35_restores_evenPrefixRight35 (L : List ℕ) (c : ℕ) (hc : c = 3 ∨
  c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((cfg_CL L [c]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have h0 : EvenPrefixRight35 [0, c] :=
    ⟨[0], c, List.cons_ne_nil _ _, fun x hx => by simp at hx; omega, hc, rfl⟩
  rcases L with _ | ⟨_ | _ | a, L'⟩
  · exact ⟨.B, [], [0, c], Or.inr (Or.inl rfl), rule_CL_nil [c], h0⟩
  · rcases L' with _ | ⟨b, L''⟩
    · exact ⟨.F, [], [0, 0, c], Or.inr (Or.inr rfl), rule_CL_zero_nil [c],
        evenPrefixRight35_cons_zero h0⟩
    · exact ⟨.CL, b :: L'', [0, c], Or.inl rfl, rule_CL_zero_cons L'' [c] b, h0⟩
  · exact ⟨.B, L', [0, 0, c], Or.inr (Or.inl rfl), rule_CL_one L' [c],
      evenPrefixRight35_cons_zero h0⟩
  · exact ⟨.CL, a :: L', [0, c], Or.inl rfl, rule_CL_add_two_all_step L' [c] a 0, h0⟩

/-- Multi-step mod-3 peel in `Mode BL`:
 `cfg_BL L ((3 * k + d) :: R) ⊢* cfg_BL (List.replicate k 1 ++ L) (d :: R)`. -/
private theorem rule_BL_add_three_all (L R : List ℕ) (d k : ℕ) :
    (cfg_BL L ((3 * k + d) :: R)) [target_tm]⊢*
    (cfg_BL (List.replicate k 1 ++ L) (d :: R)) := by
  induction k generalizing L with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, List.replicate_zero, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h1 : 3 * (k + 1) + d = (3 * k + d) + 3 := by omega
    have hrep : List.replicate (k + 1) 1 ++ L = List.replicate k 1 ++ (1 :: L) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h1, hrep]
    exact stepStar_trans
      (stepPlus_stepStar (rule_BL_add_three_step L R (3 * k + d)))
      (ih (1 :: L))

/-- Multi-step mod-3 peel from `Mode F` (`k + 1` steps):
 `cfg_F L ((3 * (k + 1) + d) :: R) ⊢⁺ cfg_BL (List.replicate k 1 ++ bumpHead (bumpHead L)) (d ::
   R)`. -/
private theorem rule_F_add_three_all_succ (L R : List ℕ) (d k : ℕ) :
    (cfg_F L ((3 * (k + 1) + d) :: R)) [target_tm]⊢⁺
    (cfg_BL (List.replicate k 1 ++ bumpHead (bumpHead L)) (d :: R)) := by
  have h1 : 3 * (k + 1) + d = (3 * k + d) + 3 := by omega
  rw [h1]
  exact stepPlus_stepStar_stepPlus
    (rule_F_add_three_step L R (3 * k + d))
    (rule_BL_add_three_all (bumpHead (bumpHead L)) R d k)

/-- Full multi-step mod-3 drain for `Mode BL` on `d :: e :: (P' ++ [c])`:
 For every `d : ℕ` and every non-empty even prefix `e :: P'` above `c ∈ {3, 5}`,
 `cfg_BL L (d :: e :: (P' ++ [c]))` drains `d` mod 3 in `⊢⁺` directly to a configuration
 `(m', L', R')` (`m' ∈ {.F, .BL, .B}`) satisfying `EvenPrefixRight35 R'` (eliminating all
 intermediate odd heads `d - 3 * j`). -/
private theorem drain_BL_cons_to_evenPrefixRight35 (L P' : List ℕ) (d e c : ℕ)
    (hev : ∀ x ∈ e :: P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    ∃ m' L' R', (m' = .F ∨ m' = .BL ∨ m' = .B) ∧
      ((cfg_BL L (d :: e :: (P' ++ [c]))) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have hdiv : d = 3 * (d / 3) + d % 3 := by omega
  have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  have hstar := rule_BL_add_three_all L (e :: (P' ++ [c])) (d % 3) (d / 3)
  rw [← hdiv] at hstar
  rcases hmod with h0 | h1 | h2
  · rw [h0] at hstar
    exact ⟨.BL, 0 :: (List.replicate (d / 3) 1 ++ L), e :: (P' ++ [c]), Or.inr (Or.inl rfl),
      stepStar_stepPlus_stepPlus hstar
        (rule_BL_zero (List.replicate (d / 3) 1 ++ L) (e :: (P' ++ [c]))),
      evenTailRight35_pop_preserves_evenPrefixRight35 hev hc⟩
  · rw [h1] at hstar
    exact ⟨.F, 0 :: (List.replicate (d / 3) 1 ++ L), (e + 2) :: (P' ++ [c]), Or.inl rfl,
      stepStar_stepPlus_stepPlus hstar
        (rule_BL_one_cons (List.replicate (d / 3) 1 ++ L) (P' ++ [c]) e),
      evenTailRight35_one_cons_preserves_evenPrefixRight35 hev hc⟩
  · rw [h2] at hstar
    exact ⟨.B, 0 :: 1 :: (List.replicate (d / 3) 1 ++ L), e :: (P' ++ [c]), Or.inr (Or.inr rfl),
      stepStar_stepPlus_stepPlus hstar
        (rule_BL_two_cons (List.replicate (d / 3) 1 ++ L) (P' ++ [c]) e),
      evenTailRight35_pop_preserves_evenPrefixRight35 hev hc⟩

/-- Full multi-step mod-3 drain for `Mode F` on `d :: e :: (P' ++ [c])`:
 For every `d : ℕ` and every non-empty even prefix `e :: P'` above `c ∈ {3, 5}`,
 `cfg_F L (d :: e :: (P' ++ [c]))` drains `d` mod 3 in `⊢⁺` directly to a configuration
 `(m', L', R')` (`m' ∈ {.F, .BL, .B}`) satisfying `EvenPrefixRight35 R'`. -/
private theorem drain_F_cons_to_evenPrefixRight35 (L P' : List ℕ) (d e c : ℕ)
    (hev : ∀ x ∈ e :: P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    ∃ m' L' R', (m' = .F ∨ m' = .BL ∨ m' = .B) ∧
      ((cfg_F L (d :: e :: (P' ++ [c]))) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  rcases d with _ | _ | _ | d'
  · exact ⟨.BL, bumpHead L, e :: (P' ++ [c]), Or.inr (Or.inl rfl),
      rule_F_zero L (e :: (P' ++ [c])), evenTailRight35_pop_preserves_evenPrefixRight35 hev hc⟩
  · exact ⟨.F, bumpHead L, (e + 2) :: (P' ++ [c]), Or.inl rfl,
      rule_F_one_cons L (P' ++ [c]) e, evenTailRight35_one_cons_preserves_evenPrefixRight35 hev hc⟩
  · exact ⟨.B, 0 :: bumpHead (bumpHead L), e :: (P' ++ [c]), Or.inr (Or.inr rfl),
      rule_F_two_cons L (P' ++ [c]) e, evenTailRight35_pop_preserves_evenPrefixRight35 hev hc⟩
  · have h1 := rule_F_add_three_step L (e :: (P' ++ [c])) d'
    obtain ⟨m', L', R', hm', h2, hev'⟩ :=
      drain_BL_cons_to_evenPrefixRight35 (bumpHead (bumpHead L)) P' d' e c hev hc
    exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev'⟩

/-- Whenever `Mode B` is entered at the singleton bottom shield `[3]` with a positive left-stack
 head `a₀ + 1` (`L = (a₀ + 1) :: L_tail`, as always holds after `turnaround_F_three_to_B_three`
 or `turnaround_BL_three_to_B_three`), it avoids `rule_B_nil` and `rule_B_zero` and restores
 `EvenPrefixRight35` in 1 or 2 macro steps (`⊢⁺`). -/
private theorem mode_B_pos_three_restores_evenPrefixRight35 (a₀ : ℕ) (L_tail : List ℕ) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((cfg_B ((a₀ + 1) :: L_tail) [3]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have h05 : EvenPrefixRight35 [0, 5] :=
    ⟨[0], 5, List.cons_ne_nil _ _, fun x hx => by simp at hx; omega, Or.inr rfl, rfl⟩
  rcases a₀ with _ | _ | a'
  · rcases L_tail with _ | ⟨b, L''⟩
    · exact ⟨.F, [], [0, 5], Or.inr (Or.inr rfl), rule_B_one_nil [3], h05⟩
    · have h1 : (cfg_B (1 :: b :: L'') [3]) [target_tm]⊢⁺ (cfg_CL (b :: L'') [5]) :=
        rule_B_one_cons L'' [3] b
      obtain ⟨m', L', R', hm', h2, hev⟩ :=
        mode_CL_bottom_35_restores_evenPrefixRight35 (b :: L'') 5 (Or.inr rfl)
      exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev⟩
  · exact ⟨.B, L_tail, [0, 5], Or.inr (Or.inl rfl), rule_B_two L_tail [3], h05⟩
  · have h1 : (cfg_B ((a' + 3) :: L_tail) [3]) [target_tm]⊢⁺ (cfg_CL (a' :: L_tail) [5]) :=
      rule_B_add_three L_tail [3] a'
    obtain ⟨m', L', R', hm', h2, hev⟩ :=
      mode_CL_bottom_35_restores_evenPrefixRight35 (a' :: L_tail) 5 (Or.inr rfl)
    exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev⟩

/-- Complete right-boundary turnaround restoration for `Mode F` at `R = [c]` (`c ∈ {3, 5}`):
 For every left stack `L : List ℕ`, `cfg_F L [c]` reflects off `[c]` without halting and
 restores `EvenPrefixRight35 R'` in `⊢⁺`. -/
private theorem turnaround_F_35_restores_evenPrefixRight35 (L : List ℕ) (c : ℕ) (hc : c = 3 ∨
  c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((cfg_F L [c]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  rcases hc with rfl | rfl
  · have h1 := turnaround_F_three_to_B_three L
    rcases L with _ | ⟨a, L'⟩
    · obtain ⟨m', L', R', hm', h2, hev⟩ := mode_B_pos_three_restores_evenPrefixRight35 0 []
      exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev⟩
    · obtain ⟨m', L', R', hm', h2, hev⟩ := mode_B_pos_three_restores_evenPrefixRight35 (a + 1) L'
      exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev⟩
  · rcases L with _ | ⟨a, L'⟩
    · have h1 : (cfg_F [] [5]) [target_tm]⊢⁺ (cfg_CL [1] [3]) :=
        stepPlus_trans (turnaround_F_five_nil []) (rule_B_one_cons [] [1] 1)
      obtain ⟨m', L', R', hm', h2, hev⟩ :=
        mode_CL_bottom_35_restores_evenPrefixRight35 [1] 3 (Or.inl rfl)
      exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev⟩
    · have h1 := turnaround_F_five_to_CL_three a L'
      obtain ⟨m', L', R', hm', h2, hev⟩ :=
        mode_CL_bottom_35_restores_evenPrefixRight35 ((a + 2) :: L') 3 (Or.inl rfl)
      exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev⟩

/-- Complete right-boundary turnaround restoration for `Mode BL` at `R = [c]` (`c ∈ {3, 5}`):
 For every left stack `L : List ℕ`, `cfg_BL L [c]` reflects off `[c]` without halting and
 restores `EvenPrefixRight35 R'` in `⊢⁺`. -/
private theorem turnaround_BL_35_restores_evenPrefixRight35 (L : List ℕ) (c : ℕ) (hc : c = 3 ∨
  c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((cfg_BL L [c]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  rcases hc with rfl | rfl
  · have h1 := turnaround_BL_three_to_B_three L
    obtain ⟨m', L', R', hm', h2, hev⟩ := mode_B_pos_three_restores_evenPrefixRight35 0 L
    exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev⟩
  · have h1 := turnaround_BL_five_to_CL_three L
    obtain ⟨m', L', R', hm', h2, hev⟩ :=
      mode_CL_bottom_35_restores_evenPrefixRight35 (1 :: L) 3 (Or.inl rfl)
    exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev⟩

/-- Multi-step mod-3 drain + bottom turnaround for `cfg_BL L [3 * k + 1, 3]`:
 drains `3 * k` in `Mode BL`, merges `1 :: [3]` into `[5]` in `Mode F`, and reflects off `[5]`
 to restore `EvenPrefixRight35` (`⊢⁺`). -/
private theorem drain_BL_mod3_one_three_restores_evenPrefixRight35 (L : List ℕ) (k : ℕ) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((cfg_BL L [3 * k + 1, 3]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have h1 := rule_BL_add_three_all L [3] 1 k
  have h2 := rule_BL_one_cons (List.replicate k 1 ++ L) [] 3
  obtain ⟨m', L', R', hm', h3, hev⟩ :=
    turnaround_F_35_restores_evenPrefixRight35 (0 :: (List.replicate k 1 ++ L)) 5 (Or.inr rfl)
  exact ⟨m', L', R', hm', stepStar_stepPlus_stepPlus h1 (stepPlus_trans h2 h3), hev⟩

/-- Multi-step mod-3 drain + bottom turnaround for `cfg_BL L [3 * k, c]` (`c ∈ {3, 5}`):
 drains `3 * k` in `Mode BL`, pops `0`,
   and reflects off `[c]` to restore `EvenPrefixRight35` (`⊢⁺`). -/
private theorem drain_BL_mod3_zero_35_restores_evenPrefixRight35 (L : List ℕ) (c k : ℕ) (hc : c = 3
  ∨ c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((cfg_BL L [3 * k, c]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have h1 : (cfg_BL L [3 * k, c]) [target_tm]⊢* (cfg_BL (List.replicate k 1 ++ L) [0, c]) := by
    simpa [Nat.add_zero] using rule_BL_add_three_all L [c] 0 k
  have h2 := rule_BL_zero (List.replicate k 1 ++ L) [c]
  obtain ⟨m', L', R', hm', h3, hev⟩ :=
    turnaround_BL_35_restores_evenPrefixRight35 (0 :: (List.replicate k 1 ++ L)) c hc
  exact ⟨m', L', R', hm', stepStar_stepPlus_stepPlus h1 (stepPlus_trans h2 h3), hev⟩

/-- Multi-step mod-3 drain + bottom turnaround for `cfg_F L [3 * k, c]` (`c ∈ {3, 5}`):
 drains `3 * k` from `Mode F` and reflects off `[c]` to restore `EvenPrefixRight35` (`⊢⁺`). -/
private theorem drain_F_mod3_zero_35_restores_evenPrefixRight35 (L : List ℕ) (c k : ℕ) (hc : c = 3 ∨
  c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((cfg_F L [3 * k, c]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  cases k with
  | zero =>
    rw [Nat.mul_zero]
    have h1 := rule_F_zero L [c]
    obtain
      ⟨m', L', R', hm', h2, hev⟩ := turnaround_BL_35_restores_evenPrefixRight35 (bumpHead L) c hc
    exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev⟩
  | succ k' =>
    have hk : 3 * (k' + 1) = 3 * k' + 3 := by omega
    rw [hk]
    have h1 := rule_F_add_three_step L [c] (3 * k')
    obtain ⟨m', L', R', hm', h2, hev⟩ :=
      drain_BL_mod3_zero_35_restores_evenPrefixRight35 (bumpHead (bumpHead L)) c k' hc
    exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev⟩

/-- Multi-step mod-3 drain + bottom turnaround for `cfg_F L [3 * k + 1, 3]`:
 drains `3 * k` from `Mode F`, merges `1 :: [3]` into `[5]`, and reflects off `[5]`
 to restore `EvenPrefixRight35` (`⊢⁺`). -/
private theorem drain_F_mod3_one_three_restores_evenPrefixRight35 (L : List ℕ) (k : ℕ) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((cfg_F L [3 * k + 1, 3]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  cases k with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add]
    have h1 := rule_F_one_cons L [] 3
    obtain ⟨m', L', R', hm', h2, hev⟩ :=
      turnaround_F_35_restores_evenPrefixRight35 (bumpHead L) 5 (Or.inr rfl)
    exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev⟩
  | succ k' =>
    have hk : 3 * (k' + 1) + 1 = (3 * k' + 1) + 3 := by omega
    rw [hk]
    have h1 := rule_F_add_three_step L [3] (3 * k' + 1)
    obtain ⟨m', L', R', hm', h2, hev⟩ :=
      drain_BL_mod3_one_three_restores_evenPrefixRight35 (bumpHead (bumpHead L)) k'
    exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev⟩

/-- Every `cfg_BL L [d, 3]` with `d % 3 ≠ 2` drains `d` and reflects off the bottom shield
 to restore `EvenPrefixRight35` (`⊢⁺`). -/
private theorem drain_BL_ne_two_three_restores_evenPrefixRight35 (L : List ℕ) (d : ℕ) (hd : d % 3 ≠
  2) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((cfg_BL L [d, 3]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have hmod : d = 3 * (d / 3) ∨ d = 3 * (d / 3) + 1 := by omega
  rcases hmod with h0 | h1
  · rw [h0]
    exact drain_BL_mod3_zero_35_restores_evenPrefixRight35 L 3 (d / 3) (Or.inl rfl)
  · rw [h1]
    exact drain_BL_mod3_one_three_restores_evenPrefixRight35 L (d / 3)

/-- Every `cfg_F L [d, 3]` with `d % 3 ≠ 2` drains `d` and reflects off the bottom shield
 to restore `EvenPrefixRight35` (`⊢⁺`). -/
private theorem drain_F_ne_two_three_restores_evenPrefixRight35 (L : List ℕ) (d : ℕ) (hd : d % 3 ≠
  2) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((cfg_F L [d, 3]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have hmod : d = 3 * (d / 3) ∨ d = 3 * (d / 3) + 1 := by omega
  rcases hmod with h0 | h1
  · rw [h0]
    exact drain_F_mod3_zero_35_restores_evenPrefixRight35 L 3 (d / 3) (Or.inl rfl)
  · rw [h1]
    exact drain_F_mod3_one_three_restores_evenPrefixRight35 L (d / 3)

/-- When `d = 3 * k + 2` sits above a non-empty even prefix `e :: P'` and bottom shield `c ∈ {3,
  5}`,
 `cfg_BL L ((3 * k + 2) :: e :: (P' ++ [c]))` drains `3 * k + 2` into `Mode B`, consumes the
 pushed `0` and `1` on the left stack via `rule_B_zero` and `rule_B_one_nil`/`rule_B_one_cons`,
 and lands directly in `Mode F` or `Mode CL` while preserving `EvenPrefixRight35` (`⊢⁺`). -/
private theorem drain_BL_mod3_two_cons_to_CL_F_evenPrefixRight35 (L P' : List ℕ) (e k c : ℕ)
    (hev : ∀ x ∈ e :: P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F) ∧
      ((cfg_BL L ((3 * k + 2) :: e :: (P' ++ [c]))) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have he0 : EvenPrefixRight35 (e :: (P' ++ [c])) :=
    evenTailRight35_pop_preserves_evenPrefixRight35 hev hc
  have he4 : EvenPrefixRight35 ((e + 4) :: (P' ++ [c])) := by
    simpa [bumpHead, Nat.add_assoc] using
      evenPrefixRight35_bumpHead_two (evenPrefixRight35_bumpHead_two he0)
  have h1 := rule_BL_add_three_all L (e :: (P' ++ [c])) 2 k
  have h2 := rule_BL_two_cons (List.replicate k 1 ++ L) (P' ++ [c]) e
  have h3 : (cfg_B (0 :: 1 :: (List.replicate k 1 ++ L)) (e :: (P' ++ [c]))) [target_tm]⊢⁺
      (cfg_B (1 :: (List.replicate k 1 ++ L)) ((e + 2) :: (P' ++ [c]))) := by
    simpa [bumpHead, Nat.add_assoc] using
      rule_B_zero (1 :: (List.replicate k 1 ++ L)) (e :: (P' ++ [c]))
  have h123 := stepPlus_trans (stepStar_stepPlus_stepPlus h1 h2) h3
  rcases hrep : List.replicate k 1 ++ L with _ | ⟨b, L''⟩
  · rw [hrep] at h123
    have h4 : (cfg_B [1] ((e + 2) :: (P' ++ [c]))) [target_tm]⊢⁺
        (cfg_F [] (0 :: (e + 4) :: (P' ++ [c]))) := by
      simpa [bumpHead, Nat.add_assoc] using rule_B_one_nil ((e + 2) :: (P' ++ [c]))
    exact ⟨.F, [], 0 :: (e + 4) :: (P' ++ [c]), Or.inr rfl,
      stepPlus_trans h123 h4, evenPrefixRight35_cons_zero he4⟩
  · rw [hrep] at h123
    have h4 : (cfg_B (1 :: b :: L'') ((e + 2) :: (P' ++ [c]))) [target_tm]⊢⁺
        (cfg_CL (b :: L'') ((e + 4) :: (P' ++ [c]))) := by
      simpa [bumpHead, Nat.add_assoc] using rule_B_one_cons L'' ((e + 2) :: (P' ++ [c])) b
    exact ⟨.CL, b :: L'', (e + 4) :: (P' ++ [c]), Or.inl rfl,
      stepPlus_trans h123 h4, he4⟩

/-- Full multi-step mod-3 drain for `Mode BL` on `d :: e :: (P' ++ [c])` bypassing `Mode B` and
  `Mode AR`:
 For every `d : ℕ` and every non-empty even prefix `e :: P'` above `c ∈ {3, 5}`,
 `cfg_BL L (d :: e :: (P' ++ [c]))` steps in `⊢⁺` directly to a configuration in
 `{.CL, .F, .BL}` satisfying `EvenPrefixRight35`. -/
private theorem drain_BL_cons_bypasses_B_to_evenPrefixRight35 (L P' : List ℕ) (d e c : ℕ)
    (hev : ∀ x ∈ e :: P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .BL) ∧
      ((cfg_BL L (d :: e :: (P' ++ [c]))) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hstar := rule_BL_add_three_all L (e :: (P' ++ [c])) 0 (d / 3)
    have hd : 3 * (d / 3) + 0 = d := by omega
    rw [hd] at hstar
    exact ⟨.BL, 0 :: (List.replicate (d / 3) 1 ++ L), e :: (P' ++ [c]), Or.inr (Or.inr rfl),
      stepStar_stepPlus_stepPlus hstar
        (rule_BL_zero (List.replicate (d / 3) 1 ++ L) (e :: (P' ++ [c]))),
      evenTailRight35_pop_preserves_evenPrefixRight35 hev hc⟩
  · have hstar := rule_BL_add_three_all L (e :: (P' ++ [c])) 1 (d / 3)
    have hd : 3 * (d / 3) + 1 = d := by omega
    rw [hd] at hstar
    exact ⟨.F, 0 :: (List.replicate (d / 3) 1 ++ L), (e + 2) :: (P' ++ [c]), Or.inr (Or.inl rfl),
      stepStar_stepPlus_stepPlus hstar
        (rule_BL_one_cons (List.replicate (d / 3) 1 ++ L) (P' ++ [c]) e),
      evenTailRight35_one_cons_preserves_evenPrefixRight35 hev hc⟩
  · have hd : d = 3 * (d / 3) + 2 := by omega
    rw [hd]
    obtain ⟨m', L', R', hm', hstep, hev'⟩ :=
      drain_BL_mod3_two_cons_to_CL_F_evenPrefixRight35 L P' e (d / 3) c hev hc
    rcases hm' with rfl | rfl
    · exact ⟨.CL, L', R', Or.inl rfl, hstep, hev'⟩
    · exact ⟨.F, L', R', Or.inr (Or.inl rfl), hstep, hev'⟩

/-- When `d = 2` sits in `Mode F` above a non-empty even prefix `e :: P'` and bottom shield `c ∈
  {3, 5}`,
 `cfg_F L (2 :: e :: (P' ++ [c]))` steps through `rule_F_two_cons` and `rule_B_zero` to
 `cfg_B (bumpHead (bumpHead L)) ((e + 2) :: (P' ++ [c]))`, which has a positive left head
 and therefore immediately steps to `{.CL, .F, .B}` while preserving `EvenPrefixRight35`
 and completely bypassing `rule_B_nil` (`⊢⁺`). -/
private theorem drain_F_two_cons_bypasses_AR_to_evenPrefixRight35 (L P' : List ℕ) (e c : ℕ)
    (hev : ∀ x ∈ e :: P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .B) ∧
      ((cfg_F L (2 :: e :: (P' ++ [c]))) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have he0 : EvenPrefixRight35 (e :: (P' ++ [c])) :=
    evenTailRight35_pop_preserves_evenPrefixRight35 hev hc
  have he4 : EvenPrefixRight35 ((e + 4) :: (P' ++ [c])) := by
    simpa [bumpHead, Nat.add_assoc] using
      evenPrefixRight35_bumpHead_two (evenPrefixRight35_bumpHead_two he0)
  have h1 := rule_F_two_cons L (P' ++ [c]) e
  have h2 : (cfg_B (0 :: bumpHead (bumpHead L)) (e :: (P' ++ [c]))) [target_tm]⊢⁺
      (cfg_B (bumpHead (bumpHead L)) ((e + 2) :: (P' ++ [c]))) := by
    simpa [bumpHead, Nat.add_assoc] using
      rule_B_zero (bumpHead (bumpHead L)) (e :: (P' ++ [c]))
  have h12 := stepPlus_trans h1 h2
  rcases L with _ | ⟨_ | a', L'⟩
  · have h3 : (cfg_B [1] ((e + 2) :: (P' ++ [c]))) [target_tm]⊢⁺
        (cfg_F [] (0 :: (e + 4) :: (P' ++ [c]))) := by
      simpa [bumpHead, Nat.add_assoc] using rule_B_one_nil ((e + 2) :: (P' ++ [c]))
    exact ⟨.F, [], 0 :: (e + 4) :: (P' ++ [c]), Or.inr (Or.inl rfl),
      stepPlus_trans h12 h3, evenPrefixRight35_cons_zero he4⟩
  · have h3 : (cfg_B (2 :: L') ((e + 2) :: (P' ++ [c]))) [target_tm]⊢⁺
        (cfg_B L' (0 :: (e + 4) :: (P' ++ [c]))) := by
      simpa [bumpHead, Nat.add_assoc] using rule_B_two L' ((e + 2) :: (P' ++ [c]))
    exact ⟨.B, L', 0 :: (e + 4) :: (P' ++ [c]), Or.inr (Or.inr rfl),
      stepPlus_trans h12 h3, evenPrefixRight35_cons_zero he4⟩
  · have h3 : (cfg_B ((a' + 3) :: L') ((e + 2) :: (P' ++ [c]))) [target_tm]⊢⁺
        (cfg_CL (a' :: L') ((e + 4) :: (P' ++ [c]))) := by
      simpa [bumpHead, Nat.add_assoc] using rule_B_add_three L' ((e + 2) :: (P' ++ [c])) a'
    exact ⟨.CL, a' :: L', (e + 4) :: (P' ++ [c]), Or.inl rfl, stepPlus_trans h12 h3, he4⟩

/-- Full multi-step mod-3 drain for `Mode F` on `d :: e :: (P' ++ [c])` bypassing `Mode AR`:
 For every `d : ℕ` and every non-empty even prefix `e :: P'` above `c ∈ {3, 5}`,
 `cfg_F L (d :: e :: (P' ++ [c]))` steps in `⊢⁺` directly to a configuration in
 `{.CL, .F, .BL, .B}` satisfying `EvenPrefixRight35`. -/
private theorem drain_F_cons_bypasses_AR_to_evenPrefixRight35 (L P' : List ℕ) (d e c : ℕ)
    (hev : ∀ x ∈ e :: P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .BL ∨ m' = .B) ∧
      ((cfg_F L (d :: e :: (P' ++ [c]))) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  rcases d with _ | _ | _ | d'
  · exact ⟨.BL, bumpHead L, e :: (P' ++ [c]), Or.inr (Or.inr (Or.inl rfl)),
      rule_F_zero L (e :: (P' ++ [c])), evenTailRight35_pop_preserves_evenPrefixRight35 hev hc⟩
  · exact ⟨.F, bumpHead L, (e + 2) :: (P' ++ [c]), Or.inr (Or.inl rfl),
      rule_F_one_cons L (P' ++ [c]) e, evenTailRight35_one_cons_preserves_evenPrefixRight35 hev hc⟩
  · obtain ⟨m', L', R', hm', hstep, hev'⟩ :=
      drain_F_two_cons_bypasses_AR_to_evenPrefixRight35 L P' e c hev hc
    rcases hm' with rfl | rfl | rfl
    · exact ⟨.CL, L', R', Or.inl rfl, hstep, hev'⟩
    · exact ⟨.F, L', R', Or.inr (Or.inl rfl), hstep, hev'⟩
    · exact ⟨.B, L', R', Or.inr (Or.inr (Or.inr rfl)), hstep, hev'⟩
  · have h1 := rule_F_add_three_step L (e :: (P' ++ [c])) d'
    obtain ⟨m', L', R', hm', h2, hev'⟩ :=
      drain_BL_cons_bypasses_B_to_evenPrefixRight35 (bumpHead (bumpHead L)) P' d' e c hev hc
    rcases hm' with rfl | rfl | rfl
    · exact ⟨.CL, L', R', Or.inl rfl, stepPlus_trans h1 h2, hev'⟩
    · exact ⟨.F, L', R', Or.inr (Or.inl rfl), stepPlus_trans h1 h2, hev'⟩
    · exact ⟨.BL, L', R', Or.inr (Or.inr (Or.inl rfl)), stepPlus_trans h1 h2, hev'⟩

/-- Left-boundary turnaround from `cfg_CL [] R` across `Mode B` to `cfg_F [] (2 :: R)`:
 For every `R` satisfying `EvenPrefixRight35 R` (including `R = [3]` and `R = [5]`),
 `cfg_CL [] R` prepends `0` in `rule_CL_nil` and then bumps that `0` twice via `rule_B_nil`,
 landing in `cfg_F [] (2 :: R)` while preserving `EvenPrefixRight35` (`⊢⁺`). -/
private theorem turnaround_CL_nil_to_F_evenPrefixRight35 {R : List ℕ} (hR : EvenPrefixRight35 R) :
    ((cfg_CL [] R) [target_tm]⊢⁺ (cfg_F [] (2 :: R))) ∧ EvenPrefixRight35 (2 :: R) := by
  have hstep : (cfg_CL [] R) [target_tm]⊢⁺ (cfg_F [] (2 :: R)) := by
    simpa [bumpHead] using stepPlus_trans (rule_CL_nil R) (rule_B_nil (0 :: R))
  have hev : EvenPrefixRight35 (2 :: R) := by
    simpa [bumpHead] using evenPrefixRight35_bumpHead_two (evenPrefixRight35_cons_zero hR)
  exact ⟨hstep, hev⟩

/-- Every `Mode CL` configuration `cfg_CL L R` satisfying `EvenPrefixRight35 R` steps in `⊢⁺`
 directly to a configuration in `{.CL, .F, .B}` satisfying `EvenPrefixRight35`
 (even when `L = []`). -/
private theorem step_CL_preserves_evenPrefixRight35 (L : List ℕ) {R : List ℕ}
    (hR : EvenPrefixRight35 R) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .B) ∧
      ((cfg_CL L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  rcases L with _ | ⟨_ | _ | a, L'⟩
  · obtain ⟨hstep, hev⟩ := turnaround_CL_nil_to_F_evenPrefixRight35 hR
    exact ⟨.F, [], 2 :: R, Or.inr (Or.inl rfl), hstep, hev⟩
  · rcases L' with _ | ⟨b, L''⟩
    · exact ⟨.F, [], 0 :: 0 :: R, Or.inr (Or.inl rfl), rule_CL_zero_nil R,
        evenPrefixRight35_cons_zero (evenPrefixRight35_cons_zero hR)⟩
    · exact ⟨.CL, b :: L'', 0 :: R, Or.inl rfl, rule_CL_zero_cons L'' R b,
        evenPrefixRight35_cons_zero hR⟩
  · exact ⟨.B, L', 0 :: 0 :: R, Or.inr (Or.inr rfl), rule_CL_one L' R,
      evenPrefixRight35_cons_zero (evenPrefixRight35_cons_zero hR)⟩
  · exact ⟨.CL, a :: L', 0 :: R, Or.inl rfl, rule_CL_add_two_all_step L' R a 0,
      evenPrefixRight35_cons_zero hR⟩

/-- Every `Mode B` configuration `cfg_B L (e :: (P' ++ [c]))` with a non-empty even prefix `e :: P'`
 above `c ∈ {3, 5}` steps in `⊢⁺` directly to a configuration in `{.CL, .F, .B}` satisfying
 `EvenPrefixRight35` without ever entering `Mode AR`. -/
private theorem step_B_cons_bypasses_AR_preserves_evenPrefixRight35 (L P' : List ℕ) (e c : ℕ)
    (hev : ∀ x ∈ e :: P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .B) ∧
      ((cfg_B L (e :: (P' ++ [c]))) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have he0 : EvenPrefixRight35 (e :: (P' ++ [c])) :=
    evenTailRight35_pop_preserves_evenPrefixRight35 hev hc
  have he2 : EvenPrefixRight35 (bumpHead (bumpHead (e :: (P' ++ [c])))) :=
    evenPrefixRight35_bumpHead_two he0
  rcases L with _ | ⟨_ | _ | _ | a, L'⟩
  · exact ⟨.F, [], bumpHead (bumpHead (e :: (P' ++ [c]))), Or.inr (Or.inl rfl),
      rule_B_nil (e :: (P' ++ [c])), he2⟩
  · exact ⟨.B, L', bumpHead (bumpHead (e :: (P' ++ [c]))), Or.inr (Or.inr rfl),
      rule_B_zero L' (e :: (P' ++ [c])), he2⟩
  · rcases L' with _ | ⟨b, L''⟩
    · exact ⟨.F, [], 0 :: bumpHead (bumpHead (e :: (P' ++ [c]))), Or.inr (Or.inl rfl),
        rule_B_one_nil (e :: (P' ++ [c])), evenPrefixRight35_cons_zero he2⟩
    · exact ⟨.CL, b :: L'', bumpHead (bumpHead (e :: (P' ++ [c]))), Or.inl rfl,
        rule_B_one_cons L'' (e :: (P' ++ [c])) b, he2⟩
  · exact ⟨.B, L', 0 :: bumpHead (bumpHead (e :: (P' ++ [c]))), Or.inr (Or.inr rfl),
      rule_B_two L' (e :: (P' ++ [c])), evenPrefixRight35_cons_zero he2⟩
  · exact ⟨.CL, a :: L', bumpHead (bumpHead (e :: (P' ++ [c]))), Or.inl rfl,
      rule_B_add_three L' (e :: (P' ++ [c])) a, he2⟩

/-- Whenever `Mode AR` is entered with an odd right head `2 * k + 1` above an even prefix `P'`
 and bottom shield `c ∈ {3, 5}`, `rule_AR_add_one` replaces `2 * k + 1` with `0 :: (2 * k)`
 and restores `EvenPrefixRight35` in `Mode F` (`⊢⁺`). -/
private theorem step_AR_odd_head_restores_evenPrefixRight35 (L P' : List ℕ) (k c : ℕ)
    (hev : ∀ x ∈ P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    ((cfg_AR L ((2 * k + 1) :: (P' ++ [c]))) [target_tm]⊢⁺
      (cfg_F L (0 :: (2 * k) :: (P' ++ [c])))) ∧
    EvenPrefixRight35 (0 :: (2 * k) :: (P' ++ [c])) := by
  have hk0 : EvenPrefixRight35 ((2 * k) :: (P' ++ [c])) := by
    refine evenTailRight35_pop_preserves_evenPrefixRight35 ?_ hc
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · exact hev x hx'
  exact ⟨rule_AR_add_one L (P' ++ [c]) (2 * k), evenPrefixRight35_cons_zero hk0⟩

/-- Unified 4-mode multi-step non-halting progression for `R = d :: e :: (P' ++ [c])`
 bypassing `Mode AR`:
 For every mode `m ∈ {.CL, .F, .B, .BL}`, every `L : List ℕ`, and every `R = d :: e :: (P' ++ [c])`
 with `∀ x ∈ d :: e :: P', x % 2 = 0` and `c ∈ {3, 5}`, `evalStackCfg1 m L R` steps in `⊢⁺`
 directly to a configuration in `{.CL, .F, .B, .BL}` satisfying `EvenPrefixRight35`
 without halting and without entering `Mode AR`. -/
private theorem step_four_modes_cons_two_bypasses_AR_to_evenPrefixRight35 (m : StackMode)
    (L P' : List ℕ) (d e c : ℕ)
    (hm : m = .CL ∨ m = .F ∨ m = .B ∨ m = .BL)
    (hev : ∀ x ∈ d :: e :: P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .B ∨ m' = .BL) ∧
      ((evalStackCfg1 m L (d :: e :: (P' ++ [c]))) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have hev_e : ∀ x ∈ e :: P', x % 2 = 0 := fun x hx => hev x (List.mem_cons_of_mem d hx)
  have hR : EvenPrefixRight35 (d :: e :: (P' ++ [c])) :=
    evenTailRight35_pop_preserves_evenPrefixRight35 hev hc
  rcases hm with rfl | rfl | rfl | rfl
  · obtain ⟨m', L', R', hm', hstep, hev'⟩ :=
      step_CL_preserves_evenPrefixRight35 L hR
    rcases hm' with rfl | rfl | rfl
    · exact ⟨.CL, L', R', Or.inl rfl, hstep, hev'⟩
    · exact ⟨.F, L', R', Or.inr (Or.inl rfl), hstep, hev'⟩
    · exact ⟨.B, L', R', Or.inr (Or.inr (Or.inl rfl)), hstep, hev'⟩
  · obtain ⟨m', L', R', hm', hstep, hev'⟩ :=
      drain_F_cons_bypasses_AR_to_evenPrefixRight35 L P' d e c hev_e hc
    rcases hm' with rfl | rfl | rfl | rfl
    · exact ⟨.CL, L', R', Or.inl rfl, hstep, hev'⟩
    · exact ⟨.F, L', R', Or.inr (Or.inl rfl), hstep, hev'⟩
    · exact ⟨.BL, L', R', Or.inr (Or.inr (Or.inr rfl)), hstep, hev'⟩
    · exact ⟨.B, L', R', Or.inr (Or.inr (Or.inl rfl)), hstep, hev'⟩
  · obtain ⟨m', L', R', hm', hstep, hev'⟩ :=
      step_B_cons_bypasses_AR_preserves_evenPrefixRight35 L (e :: P') d c hev hc
    rcases hm' with rfl | rfl | rfl
    · exact ⟨.CL, L', R', Or.inl rfl, hstep, hev'⟩
    · exact ⟨.F, L', R', Or.inr (Or.inl rfl), hstep, hev'⟩
    · exact ⟨.B, L', R', Or.inr (Or.inr (Or.inl rfl)), hstep, hev'⟩
  · obtain ⟨m', L', R', hm', hstep, hev'⟩ :=
      drain_BL_cons_bypasses_B_to_evenPrefixRight35 L P' d e c hev_e hc
    rcases hm' with rfl | rfl | rfl
    · exact ⟨.CL, L', R', Or.inl rfl, hstep, hev'⟩
    · exact ⟨.F, L', R', Or.inr (Or.inl rfl), hstep, hev'⟩
    · exact ⟨.BL, L', R', Or.inr (Or.inr (Or.inr rfl)), hstep, hev'⟩

/-- Every `Mode B` configuration `cfg_B L [3]` on the singleton bottom shield `[3]`
 with `∀ L_tail, L ≠ 0 :: L_tail` (i.e. `L = []` or `L = (a₀ + 1) :: L_tail`)
 reflects off `[3]` without halting and restores `EvenPrefixRight35` in `{.CL, .B, .F}` (`⊢⁺`). -/
private theorem mode_B_not_zero_head_three_restores_evenPrefixRight35 (L : List ℕ)
    (hL : ∀ L_tail, L ≠ 0 :: L_tail) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((cfg_B L [3]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  rcases L with _ | ⟨_ | a₀, L_tail⟩
  · have h1 : (cfg_B [] [3]) [target_tm]⊢⁺ (cfg_F [] [5]) := rule_B_nil [3]
    obtain ⟨m', L', R', hm', h2, hev⟩ :=
      turnaround_F_35_restores_evenPrefixRight35 [] 5 (Or.inr rfl)
    exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev⟩
  · exact False.elim (hL L_tail rfl)
  · exact mode_B_pos_three_restores_evenPrefixRight35 a₀ L_tail

/-- Unified 3-mode bottom-shield turnaround restoration at `R = [c]` (`c ∈ {3, 5}`):
 For every mode `m ∈ {.CL, .F, .BL}`, every `L : List ℕ`, and every `c ∈ {3, 5}`,
 `evalStackCfg1 m L [c]` reflects off `[c]` without halting and restores `EvenPrefixRight35`
 in `{.CL, .B, .F}` (`⊢⁺`). -/
private theorem turnaround_three_modes_bottom_35_restores_evenPrefixRight35 (m : StackMode)
    (L : List ℕ) (c : ℕ) (hm : m = .CL ∨ m = .F ∨ m = .BL) (hc : c = 3 ∨ c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((evalStackCfg1 m L [c]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  rcases hm with rfl | rfl | rfl
  · exact mode_CL_bottom_35_restores_evenPrefixRight35 L c hc
  · exact turnaround_F_35_restores_evenPrefixRight35 L c hc
  · exact turnaround_BL_35_restores_evenPrefixRight35 L c hc

/-- Unified 4-mode non-halting progression for `R = d :: (P' ++ [3])` bypassing `Mode AR`:
 For every mode `m ∈ {.CL, .F, .B, .BL}`, every `L : List ℕ`, and every non-empty even
 prefix `d :: P'` above `[3]` such that `(P' = [] → d % 3 ≠ 2)`,
 `evalStackCfg1 m L (d :: (P' ++ [3]))` steps in `⊢⁺` directly to a configuration in
 `{.CL, .F,
   .B, .BL}` satisfying `EvenPrefixRight35` without halting and without entering `Mode AR`. -/
private theorem step_four_modes_cons_ne_two_three_bypasses_AR_to_evenPrefixRight35 (m : StackMode)
    (L P' : List ℕ) (d : ℕ) (hm : m = .CL ∨ m = .F ∨ m = .B ∨ m = .BL)
    (hev : ∀ x ∈ d :: P', x % 2 = 0) (hd : P' = [] → d % 3 ≠ 2) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .B ∨ m' = .BL) ∧
      ((evalStackCfg1 m L (d :: (P' ++ [3]))) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  rcases P' with _ | ⟨e, P''⟩
  · simp only [List.nil_append]
    have hR : EvenPrefixRight35 [d,
      3] := evenTailRight35_pop_preserves_evenPrefixRight35 hev (Or.inl rfl)
    rcases hm with rfl | rfl | rfl | rfl
    · obtain ⟨m', L', R', hm', hstep, hev'⟩ := step_CL_preserves_evenPrefixRight35 L hR
      rcases hm' with rfl | rfl | rfl
      · exact ⟨.CL, L', R', Or.inl rfl, hstep, hev'⟩
      · exact ⟨.F, L', R', Or.inr (Or.inl rfl), hstep, hev'⟩
      · exact ⟨.B, L', R', Or.inr (Or.inr (Or.inl rfl)), hstep, hev'⟩
    · obtain ⟨m', L', R', hm', hstep, hev'⟩ :=
        drain_F_ne_two_three_restores_evenPrefixRight35 L d (hd rfl)
      rcases hm' with rfl | rfl | rfl
      · exact ⟨.CL, L', R', Or.inl rfl, hstep, hev'⟩
      · exact ⟨.B, L', R', Or.inr (Or.inr (Or.inl rfl)), hstep, hev'⟩
      · exact ⟨.F, L', R', Or.inr (Or.inl rfl), hstep, hev'⟩
    · obtain ⟨m', L', R', hm', hstep, hev'⟩ :=
        step_B_cons_bypasses_AR_preserves_evenPrefixRight35 L [] d 3 hev (Or.inl rfl)
      rcases hm' with rfl | rfl | rfl
      · exact ⟨.CL, L', R', Or.inl rfl, hstep, hev'⟩
      · exact ⟨.F, L', R', Or.inr (Or.inl rfl), hstep, hev'⟩
      · exact ⟨.B, L', R', Or.inr (Or.inr (Or.inl rfl)), hstep, hev'⟩
    · obtain ⟨m', L', R', hm', hstep, hev'⟩ :=
        drain_BL_ne_two_three_restores_evenPrefixRight35 L d (hd rfl)
      rcases hm' with rfl | rfl | rfl
      · exact ⟨.CL, L', R', Or.inl rfl, hstep, hev'⟩
      · exact ⟨.B, L', R', Or.inr (Or.inr (Or.inl rfl)), hstep, hev'⟩
      · exact ⟨.F, L', R', Or.inr (Or.inl rfl), hstep, hev'⟩
  · exact step_four_modes_cons_two_bypasses_AR_to_evenPrefixRight35 m L P'' d e 3 hm hev (Or.inl
      rfl)

/-- Whenever `Mode AR` is entered on the singleton right stack `[c + 1]` where `c ∈ {3, 5}`
 (i.e. `R = [4]` or `R = [6]`), `rule_AR_add_one` replaces `[c + 1]` with `[0, c]`
 and restores `EvenPrefixRight35` in `Mode F` (`⊢⁺`) for every `L : List ℕ`. -/
private theorem step_AR_three_or_five_succ_restores_evenPrefixRight35 (L : List ℕ) (c : ℕ)
    (hc : c = 3 ∨ c = 5) :
    ((cfg_AR L [c + 1]) [target_tm]⊢⁺ (cfg_F L [0, c])) ∧
    EvenPrefixRight35 [0, c] :=
  ⟨rule_AR_add_one L [] c,
    ⟨[0], c, List.cons_ne_nil _ _, fun x hx => by simp at hx; omega, hc, rfl⟩⟩

/-- Unified 4-mode non-halting progression for `R = d :: (P' ++ [c])` (`c ∈ {3, 5}`)
 bypassing `Mode AR`:
 For every mode `m ∈ {.CL, .F, .B, .BL}`, every `c ∈ {3, 5}`, every `L : List ℕ`, and every
 non-empty even prefix `d :: P'` above `[c]` such that `(P' = [] → d % 3 = 0)`,
 `evalStackCfg1 m L (d :: (P' ++ [c]))` steps in `⊢⁺` directly to a configuration in
 `{.CL, .F,
   .B, .BL}` satisfying `EvenPrefixRight35` without halting and without entering `Mode AR`. -/
private theorem step_four_modes_cons_mod3_zero_35_bypasses_AR_to_evenPrefixRight35 (m : StackMode)
    (L P' : List ℕ) (d c : ℕ) (hm : m = .CL ∨ m = .F ∨ m = .B ∨ m = .BL)
    (hev : ∀ x ∈ d :: P', x % 2 = 0) (hc : c = 3 ∨ c = 5) (hd : P' = [] → d % 3 = 0) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .B ∨ m' = .BL) ∧
      ((evalStackCfg1 m L (d :: (P' ++ [c]))) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  rcases P' with _ | ⟨e, P''⟩
  · simp only [List.nil_append]
    have hR : EvenPrefixRight35 [d, c] := evenTailRight35_pop_preserves_evenPrefixRight35 hev hc
    have hd3 : d = 3 * (d / 3) := by have := hd rfl; omega
    rcases hm with rfl | rfl | rfl | rfl
    · obtain ⟨m', L', R', hm', hstep, hev'⟩ := step_CL_preserves_evenPrefixRight35 L hR
      rcases hm' with rfl | rfl | rfl
      · exact ⟨.CL, L', R', Or.inl rfl, hstep, hev'⟩
      · exact ⟨.F, L', R', Or.inr (Or.inl rfl), hstep, hev'⟩
      · exact ⟨.B, L', R', Or.inr (Or.inr (Or.inl rfl)), hstep, hev'⟩
    · rw [hd3]
      obtain ⟨m', L', R', hm', hstep, hev'⟩ :=
        drain_F_mod3_zero_35_restores_evenPrefixRight35 L c (d / 3) hc
      rcases hm' with rfl | rfl | rfl
      · exact ⟨.CL, L', R', Or.inl rfl, hstep, hev'⟩
      · exact ⟨.B, L', R', Or.inr (Or.inr (Or.inl rfl)), hstep, hev'⟩
      · exact ⟨.F, L', R', Or.inr (Or.inl rfl), hstep, hev'⟩
    · obtain ⟨m', L', R', hm', hstep, hev'⟩ :=
        step_B_cons_bypasses_AR_preserves_evenPrefixRight35 L [] d c hev hc
      rcases hm' with rfl | rfl | rfl
      · exact ⟨.CL, L', R', Or.inl rfl, hstep, hev'⟩
      · exact ⟨.F, L', R', Or.inr (Or.inl rfl), hstep, hev'⟩
      · exact ⟨.B, L', R', Or.inr (Or.inr (Or.inl rfl)), hstep, hev'⟩
    · rw [hd3]
      obtain ⟨m', L', R', hm', hstep, hev'⟩ :=
        drain_BL_mod3_zero_35_restores_evenPrefixRight35 L c (d / 3) hc
      rcases hm' with rfl | rfl | rfl
      · exact ⟨.CL, L', R', Or.inl rfl, hstep, hev'⟩
      · exact ⟨.B, L', R', Or.inr (Or.inr (Or.inl rfl)), hstep, hev'⟩
      · exact ⟨.F, L', R', Or.inr (Or.inl rfl), hstep, hev'⟩
  · exact step_four_modes_cons_two_bypasses_AR_to_evenPrefixRight35 m L P'' d e c hm hev hc

/-- Unified `Mode AR` non-halting restoration of `EvenPrefixRight35`:
 Whenever `Mode AR` is entered with `R = [c + 1]` (`c ∈ {3, 5}`, i.e. `R = [4]` or `R = [6]`)
 or with an odd right head `R = (2 * k + 1) :: (P' ++ [c])` above an even prefix `P'` and
 bottom shield `c ∈ {3, 5}`, `cfg_AR L R` steps in `⊢⁺` directly to a `Mode F` configuration
 satisfying `EvenPrefixRight35` for every `L : List ℕ`. -/
private theorem step_AR_odd_or_shield_succ_restores_evenPrefixRight35 (L R : List ℕ)
    (hR : (∃ c, (c = 3 ∨ c = 5) ∧ R = [c + 1]) ∨
      (∃ k P' c, (∀ x ∈ P', x % 2 = 0) ∧ (c = 3 ∨ c = 5) ∧ R = (2 * k + 1) :: (P' ++ [c]))) :
    ∃ R', ((cfg_AR L R) [target_tm]⊢⁺ (cfg_F L R')) ∧ EvenPrefixRight35 R' := by
  rcases hR with ⟨c, hc, rfl⟩ | ⟨k, P', c, hev, hc, rfl⟩
  · exact ⟨[0, c], step_AR_three_or_five_succ_restores_evenPrefixRight35 L c hc⟩
  · exact ⟨0 :: (2 * k) :: (P' ++ [c]),
      step_AR_odd_head_restores_evenPrefixRight35 L P' k c hev hc⟩

/-- Master 4-mode non-halting progression for `R = d :: (P' ++ [c])` (`c ∈ {3, 5}`)
 bypassing `Mode AR`:
 For every mode `m ∈ {.CL, .F, .B, .BL}`, every `c ∈ {3, 5}`, every `L : List ℕ`, and every
 non-empty even prefix `d :: P'` above `[c]` such that
 `(P' = [] → (c = 3 ∧ d % 3 ≠ 2) ∨ (c = 5 ∧ d % 3 = 0))`,
 `evalStackCfg1 m L (d :: (P' ++ [c]))` steps in `⊢⁺` directly to a configuration in
 `{.CL, .F,
   .B, .BL}` satisfying `EvenPrefixRight35` without halting and without entering `Mode AR`. -/
private theorem step_four_modes_cons_35_bypasses_AR_to_evenPrefixRight35 (m : StackMode)
    (L P' : List ℕ) (d c : ℕ) (hm : m = .CL ∨ m = .F ∨ m = .B ∨ m = .BL)
    (hev : ∀ x ∈ d :: P', x % 2 = 0) (hc : c = 3 ∨ c = 5)
    (hd : P' = [] → (c = 3 ∧ d % 3 ≠ 2) ∨ (c = 5 ∧ d % 3 = 0)) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .B ∨ m' = .BL) ∧
      ((evalStackCfg1 m L (d :: (P' ++ [c]))) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  rcases P' with _ | ⟨e, P''⟩
  · rcases hd rfl with ⟨rfl, hd3⟩ | ⟨rfl, hd5⟩
    · exact step_four_modes_cons_ne_two_three_bypasses_AR_to_evenPrefixRight35 m L [] d hm hev
        (fun _ => hd3)
    · exact step_four_modes_cons_mod3_zero_35_bypasses_AR_to_evenPrefixRight35 m L [] d 5 hm hev
        (Or.inr rfl) (fun _ => hd5)
  · exact step_four_modes_cons_two_bypasses_AR_to_evenPrefixRight35 m L P'' d e c hm hev hc

/-- Whenever `Mode B` is entered at the left blank boundary `L = []` with an odd singleton
 right stack `R = [d]` (`d ∈ {1, 3}`), `cfg_B [] [d]` steps via `rule_B_nil [d]` to
 `cfg_F [] [d + 2]` (`d + 2 ∈ {3, 5}`) and reflects off the bottom shield `[d + 2]` via
 `turnaround_F_35_restores_evenPrefixRight35` to restore `EvenPrefixRight35` in
 `{.CL, .B, .F}` without halting (`⊢⁺`). -/
private theorem turnaround_B_odd_one_or_three_nil_restores_evenPrefixRight35 (d : ℕ)
    (hd : d = 1 ∨ d = 3) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((cfg_B [] [d]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have h1 : (cfg_B [] [d]) [target_tm]⊢⁺ (cfg_F [] [d + 2]) := rule_B_nil [d]
  have hd2 : d + 2 = 3 ∨ d + 2 = 5 := by omega
  obtain ⟨m', L', R', hm', h2, hev⟩ := turnaround_F_35_restores_evenPrefixRight35 [] (d + 2) hd2
  exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev⟩

/-- Unified 4-mode bottom-shield turnaround restoration at `R = [c]` (`c ∈ {3, 5}`):
 For every mode `m ∈ {.CL, .F, .B, .BL}`, every `L : List ℕ`, and every `c ∈ {3, 5}`
 such that `(m = .B → c = 3 ∧ ∀ L_tail, L ≠ 0 :: L_tail)`,
 `evalStackCfg1 m L [c]` reflects off `[c]` without halting and restores `EvenPrefixRight35`
 in `{.CL, .B, .F}` (`⊢⁺`). -/
private theorem turnaround_four_modes_bottom_35_not_zero_B_restores_evenPrefixRight35 (m :
  StackMode)
    (L : List ℕ) (c : ℕ) (hm : m = .CL ∨ m = .F ∨ m = .B ∨ m = .BL) (hc : c = 3 ∨ c = 5)
    (hB : m = .B → c = 3 ∧ ∀ L_tail, L ≠ 0 :: L_tail) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((evalStackCfg1 m L [c]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  rcases hm with rfl | rfl | rfl | rfl
  · exact turnaround_three_modes_bottom_35_restores_evenPrefixRight35 .CL L c (Or.inl rfl) hc
  · exact turnaround_three_modes_bottom_35_restores_evenPrefixRight35 .F L c (Or.inr (Or.inl rfl))
      hc
  · obtain ⟨rfl, hL⟩ := hB rfl
    exact mode_B_not_zero_head_three_restores_evenPrefixRight35 L hL
  · exact turnaround_three_modes_bottom_35_restores_evenPrefixRight35 .BL L c (Or.inr (Or.inr rfl))
      hc

/-- Unconditional 2-mode (`Mode CL` and `Mode B`) non-halting progression preserving
  `EvenPrefixRight35`:
 For every mode `m ∈ {.CL, .B}`, every `L : List ℕ`, and every `R : List ℕ` satisfying
 `EvenPrefixRight35 R` (with zero mod-3 restrictions on `R`), `evalStackCfg1 m L R` steps in `⊢⁺`
 directly to a configuration in `{.CL, .F,
   .B}` satisfying `EvenPrefixRight35` while bypassing `Mode AR`. -/
private theorem step_CL_or_B_bypasses_AR_preserves_evenPrefixRight35 (m : StackMode) (L : List ℕ)
    {R : List ℕ} (hm : m = .CL ∨ m = .B) (hR : EvenPrefixRight35 R) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .B) ∧
      ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  rcases hm with rfl | rfl
  · exact step_CL_preserves_evenPrefixRight35 L hR
  · rcases hR with ⟨_ | ⟨d, P'⟩, c, hne, hev, hc, rfl⟩
    · exact False.elim (hne rfl)
    · exact step_B_cons_bypasses_AR_preserves_evenPrefixRight35 L P' d c hev hc

/-- Master 4-mode any-depth `P ++ [c]` (`c ∈ {3, 5}`) non-halting progression to
  `EvenPrefixRight35`:
 Unifies the bottom-shield turnaround (`P = []`) and the non-empty even-prefix step (`P = d :: P'`)
 across all 4 modes `m ∈ {.CL, .F, .B, .BL}` into a single progression theorem. -/
private theorem step_four_modes_any_prefix_35_to_evenPrefixRight35 (m : StackMode) (L P : List ℕ)
  (c : ℕ)
    (hm : m = .CL ∨ m = .F ∨ m = .B ∨ m = .BL)
    (hev : ∀ x ∈ P, x % 2 = 0) (hc : c = 3 ∨ c = 5)
    (h0 : P = [] → m = .B → c = 3 ∧ ∀ L_tail, L ≠ 0 :: L_tail)
    (h1 : ∀ d, P = [d] → (c = 3 ∧ d % 3 ≠ 2) ∨ (c = 5 ∧ d % 3 = 0)) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .B ∨ m' = .BL) ∧
      ((evalStackCfg1 m L (P ++ [c])) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  rcases P with _ | ⟨d, P'⟩
  · simp only [List.nil_append]
    obtain ⟨m', L', R', hm', hstep, hev'⟩ :=
      turnaround_four_modes_bottom_35_not_zero_B_restores_evenPrefixRight35 m L c hm hc (h0 rfl)
    rcases hm' with rfl | rfl | rfl
    · exact ⟨.CL, L', R', Or.inl rfl, hstep, hev'⟩
    · exact ⟨.B, L', R', Or.inr (Or.inr (Or.inl rfl)), hstep, hev'⟩
    · exact ⟨.F, L', R', Or.inr (Or.inl rfl), hstep, hev'⟩
  · exact step_four_modes_cons_35_bypasses_AR_to_evenPrefixRight35 m L P' d c hm hev hc
      (fun hnil => h1 d (congrArg (List.cons d) hnil))

/-- Unconditional 4-mode non-halting progression for every `EvenPrefixRight35 R` with `3 ≤
  R.length`:
 For every mode `m ∈ {.CL, .F, .B, .BL}`, every `L : List ℕ`, and every `R : List ℕ`
 satisfying `EvenPrefixRight35 R` and `3 ≤ R.length` (with zero mod-3 restrictions on `R`),
 `evalStackCfg1 m L R` steps in `⊢⁺` directly to a configuration in `{.CL, .F, .B, .BL}`
 satisfying `EvenPrefixRight35` without halting and without entering `Mode AR`. -/
private theorem step_four_modes_evenPrefixRight35_len_ge_three_to_evenPrefixRight35 (m : StackMode)
    (L : List ℕ) {R : List ℕ} (hm : m = .CL ∨ m = .F ∨ m = .B ∨ m = .BL)
    (hR : EvenPrefixRight35 R) (hlen : 3 ≤ R.length) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .B ∨ m' = .BL) ∧
      ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  rcases hR with ⟨_ | ⟨d, _ | ⟨e, P''⟩⟩, c, hne, hev, hc, rfl⟩
  · exact False.elim (hne rfl)
  · simp at hlen
  · exact step_four_modes_cons_two_bypasses_AR_to_evenPrefixRight35 m L P'' d e c hm hev hc

/-- Master 4-mode non-halting progression directly on `EvenPrefixRight35 R`:
 For every mode `m ∈ {.CL, .F, .B, .BL}`, every `L : List ℕ`, and every `R : List ℕ`
 satisfying `EvenPrefixRight35 R` such that
 `((m = .F ∨ m = .BL) → ∀ d c, R = [d, c] → (c = 3 ∧ d % 3 ≠ 2) ∨ (c = 5 ∧ d % 3 = 0))`,
 `evalStackCfg1 m L R` steps in `⊢⁺` directly to a configuration in `{.CL, .F, .B, .BL}`
 satisfying `EvenPrefixRight35` without halting and without entering `Mode AR`. -/
private theorem step_four_modes_evenPrefixRight35_to_evenPrefixRight35 (m : StackMode)
    (L : List ℕ) {R : List ℕ} (hm : m = .CL ∨ m = .F ∨ m = .B ∨ m = .BL)
    (hR : EvenPrefixRight35 R)
    (hmod : (m = .F ∨ m = .BL) → ∀ d c, R = [d, c] → (c = 3 ∧ d % 3 ≠ 2) ∨ (c = 5 ∧ d % 3 = 0)) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .B ∨ m' = .BL) ∧
      ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  rcases hm with rfl | rfl | rfl | rfl
  · obtain ⟨m', L', R', hm', hstep, hev'⟩ :=
      step_CL_or_B_bypasses_AR_preserves_evenPrefixRight35 .CL L (Or.inl rfl) hR
    rcases hm' with rfl | rfl | rfl
    · exact ⟨.CL, L', R', Or.inl rfl, hstep, hev'⟩
    · exact ⟨.F, L', R', Or.inr (Or.inl rfl), hstep, hev'⟩
    · exact ⟨.B, L', R', Or.inr (Or.inr (Or.inl rfl)), hstep, hev'⟩
  · rcases hR with ⟨_ | ⟨d, P'⟩, c, hne, hev, hc, rfl⟩
    · exact False.elim (hne rfl)
    · exact step_four_modes_cons_35_bypasses_AR_to_evenPrefixRight35 .F L P' d c (Or.inr (Or.inl
        rfl))
        hev hc (fun hnil => hmod (Or.inl rfl) d c (by subst hnil; rfl))
  · obtain ⟨m', L', R', hm', hstep, hev'⟩ :=
      step_CL_or_B_bypasses_AR_preserves_evenPrefixRight35 .B L (Or.inr rfl) hR
    rcases hm' with rfl | rfl | rfl
    · exact ⟨.CL, L', R', Or.inl rfl, hstep, hev'⟩
    · exact ⟨.F, L', R', Or.inr (Or.inl rfl), hstep, hev'⟩
    · exact ⟨.B, L', R', Or.inr (Or.inr (Or.inl rfl)), hstep, hev'⟩
  · rcases hR with ⟨_ | ⟨d, P'⟩, c, hne, hev, hc, rfl⟩
    · exact False.elim (hne rfl)
    · exact step_four_modes_cons_35_bypasses_AR_to_evenPrefixRight35 .BL L P' d c
        (Or.inr (Or.inr (Or.inr rfl))) hev hc
        (fun hnil => hmod (Or.inr rfl) d c (by subst hnil; rfl))

/-- Universal 5-mode (`∀ m : StackMode`) non-halting progression for `3 ≤ R.length`:
 Covers every constructor of `StackMode` (`.AR, .B, .BL, .CL, .F`) and proves that for every
 `L : List ℕ`, `evalStackCfg1 m L R` steps in `⊢⁺` directly to a configuration in
 `{.CL, .F,
   .B, .BL}` satisfying `EvenPrefixRight35` without halting and without entering `Mode AR`. -/
private theorem step_all_five_modes_len_ge_three_to_evenPrefixRight35 (m : StackMode) (L R : List ℕ)
    (hAR : m = .AR → ∃ k P' c, (∀ x ∈ P', x % 2 = 0) ∧ (c = 3 ∨ c = 5) ∧
      R = (2 * k + 1) :: (P' ++ [c]))
    (h4 : m ≠ .AR → EvenPrefixRight35 R ∧ 3 ≤ R.length) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .B ∨ m' = .BL) ∧
      ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  cases m with
  | AR =>
    obtain ⟨k, P', c, hev, hc, rfl⟩ := hAR rfl
    obtain ⟨hstep, hev'⟩ := step_AR_odd_head_restores_evenPrefixRight35 L P' k c hev hc
    exact ⟨.F, L, 0 :: (2 * k) :: (P' ++ [c]), Or.inr (Or.inl rfl), hstep, hev'⟩
  | B =>
    obtain ⟨hR, hlen⟩ := h4 (by decide)
    exact step_four_modes_evenPrefixRight35_len_ge_three_to_evenPrefixRight35 .B L
      (Or.inr (Or.inr (Or.inl rfl))) hR hlen
  | BL =>
    obtain ⟨hR, hlen⟩ := h4 (by decide)
    exact step_four_modes_evenPrefixRight35_len_ge_three_to_evenPrefixRight35 .BL L
      (Or.inr (Or.inr (Or.inr rfl))) hR hlen
  | CL =>
    obtain ⟨hR, hlen⟩ := h4 (by decide)
    exact step_four_modes_evenPrefixRight35_len_ge_three_to_evenPrefixRight35 .CL L
      (Or.inl rfl) hR hlen
  | F =>
    obtain ⟨hR, hlen⟩ := h4 (by decide)
    exact step_four_modes_evenPrefixRight35_len_ge_three_to_evenPrefixRight35 .F L
      (Or.inr (Or.inl rfl)) hR hlen

/-- Universal 5-mode (`∀ m : StackMode`) non-halting progression to `EvenPrefixRight35`:
 Covers every constructor of `StackMode` (`.AR, .B, .BL, .CL, .F`) and proves that for every
 `L : List ℕ`, `evalStackCfg1 m L R` steps in `⊢⁺` directly to a configuration in
 `{.CL, .F,
   .B, .BL}` satisfying `EvenPrefixRight35` without halting and without entering `Mode AR`. -/
private theorem step_all_five_modes_to_evenPrefixRight35 (m : StackMode) (L R : List ℕ)
    (hAR : m = .AR → (∃ c, (c = 3 ∨ c = 5) ∧ R = [c + 1]) ∨
      (∃ k P' c, (∀ x ∈ P', x % 2 = 0) ∧ (c = 3 ∨ c = 5) ∧ R = (2 * k + 1) :: (P' ++ [c])))
    (h4 : m ≠ .AR → EvenPrefixRight35 R ∧
      ((m = .F ∨ m = .BL) → ∀ d c, R = [d, c] → (c = 3 ∧ d % 3 ≠ 2) ∨ (c = 5 ∧ d % 3 = 0))) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .B ∨ m' = .BL) ∧
      ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  cases m with
  | AR =>
    obtain ⟨R', hstep, hev'⟩ :=
      step_AR_odd_or_shield_succ_restores_evenPrefixRight35 L R (hAR rfl)
    exact ⟨.F, L, R', Or.inr (Or.inl rfl), hstep, hev'⟩
  | B =>
    obtain ⟨hR, hmod⟩ := h4 (by decide)
    exact step_four_modes_evenPrefixRight35_to_evenPrefixRight35 .B L
      (Or.inr (Or.inr (Or.inl rfl))) hR hmod
  | BL =>
    obtain ⟨hR, hmod⟩ := h4 (by decide)
    exact step_four_modes_evenPrefixRight35_to_evenPrefixRight35 .BL L
      (Or.inr (Or.inr (Or.inr rfl))) hR hmod
  | CL =>
    obtain ⟨hR, hmod⟩ := h4 (by decide)
    exact step_four_modes_evenPrefixRight35_to_evenPrefixRight35 .CL L (Or.inl rfl) hR hmod
  | F =>
    obtain ⟨hR, hmod⟩ := h4 (by decide)
    exact step_four_modes_evenPrefixRight35_to_evenPrefixRight35 .F L
      (Or.inr (Or.inl rfl)) hR hmod

/-- Every `R : List ℕ` satisfying `EvenPrefixRight35 R` has length at least `2` (`2 ≤ R.length`). -/
private theorem evenPrefixRight35_length_ge_two {R : List ℕ} (hR : EvenPrefixRight35 R) : 2 ≤
  R.length := by
  rcases hR with ⟨_ | ⟨d, P'⟩, c, hne, _, _, rfl⟩
  · exact False.elim (hne rfl)
  · simp

/-- Every `Mode CL` configuration `cfg_CL L R` satisfying `EvenPrefixRight35 R` steps in `⊢⁺`
 to a configuration `evalStackCfg1 m' L' R'` in `{.CL, .F, .B}` satisfying both
 `EvenPrefixRight35 R'` and `3 ≤ R'.length` (since `Mode CL` always prepends at least one
 even element `0` or `2` onto `R`). -/
private theorem step_CL_increases_length (L : List ℕ) {R : List ℕ} (hR : EvenPrefixRight35 R) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .B) ∧
      ((cfg_CL L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' ∧ 3 ≤ R'.length := by
  have hlen := evenPrefixRight35_length_ge_two hR
  rcases L with _ | ⟨_ | _ | a, L'⟩
  · obtain ⟨hstep, hev⟩ := turnaround_CL_nil_to_F_evenPrefixRight35 hR
    exact ⟨.F, [], 2 :: R, Or.inr (Or.inl rfl), hstep, hev, by simp; omega⟩
  · rcases L' with _ | ⟨b, L''⟩
    · exact ⟨.F, [], 0 :: 0 :: R, Or.inr (Or.inl rfl), rule_CL_zero_nil R,
        evenPrefixRight35_cons_zero (evenPrefixRight35_cons_zero hR), by simp; omega⟩
    · exact ⟨.CL, b :: L'', 0 :: R, Or.inl rfl, rule_CL_zero_cons L'' R b,
        evenPrefixRight35_cons_zero hR, by simp; omega⟩
  · exact ⟨.B, L', 0 :: 0 :: R, Or.inr (Or.inr rfl), rule_CL_one L' R,
      evenPrefixRight35_cons_zero (evenPrefixRight35_cons_zero hR), by simp; omega⟩
  · exact ⟨.CL, a :: L', 0 :: R, Or.inl rfl, rule_CL_add_two_all_step L' R a 0,
      evenPrefixRight35_cons_zero hR, by simp; omega⟩

/-- Two-cycle unconditional non-halting progression from `Mode CL`:
 For EVERY `L : List ℕ` and EVERY `R : List ℕ` satisfying `EvenPrefixRight35 R` (with zero
 mod-3 restrictions, even when `R = [d, c]` has length 2), `cfg_CL L R` steps in `⊢⁺` to an
 intermediate configuration of length `≥ 3` and then steps a second time in `⊢⁺` across
 `{.CL, .F, .B, .BL}` while preserving `EvenPrefixRight35`. -/
private theorem step_CL_two_cycles_bypasses_AR_preserves_evenPrefixRight35 (L : List ℕ) {R : List ℕ}
    (hR : EvenPrefixRight35 R) :
    ∃ m₁ L₁ R₁ m₂ L₂ R₂,
      (m₁ = .CL ∨ m₁ = .F ∨ m₁ = .B) ∧
      (m₂ = .CL ∨ m₂ = .F ∨ m₂ = .B ∨ m₂ = .BL) ∧
      ((cfg_CL L R) [target_tm]⊢⁺ (evalStackCfg1 m₁ L₁ R₁)) ∧
      ((evalStackCfg1 m₁ L₁ R₁) [target_tm]⊢⁺ (evalStackCfg1 m₂ L₂ R₂)) ∧
      EvenPrefixRight35 R₁ ∧ 3 ≤ R₁.length ∧ EvenPrefixRight35 R₂ := by
  obtain ⟨m₁, L₁, R₁, hm₁, hstep1, hev1, hlen1⟩ := step_CL_increases_length L hR
  have hm₁_4 : m₁ = .CL ∨ m₁ = .F ∨ m₁ = .B ∨ m₁ = .BL := by
    rcases hm₁ with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  obtain ⟨m₂, L₂, R₂, hm₂, hstep2, hev2⟩ :=
    step_four_modes_evenPrefixRight35_len_ge_three_to_evenPrefixRight35 m₁ L₁ hm₁_4 hev1 hlen1
  exact ⟨m₁, L₁, R₁, m₂, L₂, R₂, hm₁, hm₂, hstep1, hstep2, hev1, hlen1, hev2⟩

/-- Every `Mode B` configuration `cfg_B L R` satisfying `EvenPrefixRight35 R` steps in `⊢⁺`
 while bypassing `Mode AR` to a configuration `evalStackCfg1 m' L' R'` in `{.CL, .F, .B}`
 satisfying both `EvenPrefixRight35 R'` and `R.length ≤ R'.length` (since `Mode B` either bumps
 the head of `R` in place or prepends `0` onto `bumpHead (bumpHead R)`). -/
private theorem step_B_bypasses_AR_nondecreasing_length (L : List ℕ) {R : List ℕ}
    (hR : EvenPrefixRight35 R) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .B) ∧
      ((cfg_B L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' ∧ R.length ≤ R'.length := by
  rcases hR with ⟨_ | ⟨e, P'⟩, c, hne, hev, hc, rfl⟩
  · exact False.elim (hne rfl)
  · have he0 : EvenPrefixRight35 (e :: (P' ++ [c])) :=
      evenTailRight35_pop_preserves_evenPrefixRight35 hev hc
    have he2 : EvenPrefixRight35 ((e + 2) :: (P' ++ [c])) := by
      simpa [bumpHead] using evenPrefixRight35_bumpHead_two he0
    rcases L with _ | ⟨_ | _ | _ | a, L'⟩
    · exact ⟨.F, [], (e + 2) :: (P' ++ [c]), Or.inr (Or.inl rfl),
        rule_B_nil (e :: (P' ++ [c])), he2, by simp⟩
    · exact ⟨.B, L', (e + 2) :: (P' ++ [c]), Or.inr (Or.inr rfl),
        rule_B_zero L' (e :: (P' ++ [c])), he2, by simp⟩
    · rcases L' with _ | ⟨b, L''⟩
      · exact ⟨.F, [], 0 :: (e + 2) :: (P' ++ [c]), Or.inr (Or.inl rfl),
          rule_B_one_nil (e :: (P' ++ [c])), evenPrefixRight35_cons_zero he2, by simp⟩
      · exact ⟨.CL, b :: L'', (e + 2) :: (P' ++ [c]), Or.inl rfl,
          rule_B_one_cons L'' (e :: (P' ++ [c])) b, he2, by simp⟩
    · exact ⟨.B, L', 0 :: (e + 2) :: (P' ++ [c]), Or.inr (Or.inr rfl),
        rule_B_two L' (e :: (P' ++ [c])), evenPrefixRight35_cons_zero he2, by simp⟩
    · exact ⟨.CL, a :: L', (e + 2) :: (P' ++ [c]), Or.inl rfl,
        rule_B_add_three L' (e :: (P' ++ [c])) a, he2, by simp⟩

/-- Unified 2-mode (`Mode CL` and `Mode B`) length-nondecreasing progression:
 For every mode `m ∈ {.CL, .B}`, every `L : List ℕ`, and every `R : List ℕ` satisfying
 `EvenPrefixRight35 R` and `3 ≤ R.length`, `evalStackCfg1 m L R` steps in `⊢⁺` across two
 consecutive cycles in `{.CL, .F, .B, .BL}` without halting and without entering `Mode AR`. -/
private theorem step_CL_or_B_len_ge_three_two_cycles_bypasses_AR_preserves_evenPrefixRight35
    (m : StackMode) (L : List ℕ) {R : List ℕ} (hm : m = .CL ∨ m = .B)
    (hR : EvenPrefixRight35 R) (hlen : 3 ≤ R.length) :
    ∃ m₁ L₁ R₁ m₂ L₂ R₂,
      (m₁ = .CL ∨ m₁ = .F ∨ m₁ = .B) ∧
      (m₂ = .CL ∨ m₂ = .F ∨ m₂ = .B ∨ m₂ = .BL) ∧
      ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m₁ L₁ R₁)) ∧
      ((evalStackCfg1 m₁ L₁ R₁) [target_tm]⊢⁺ (evalStackCfg1 m₂ L₂ R₂)) ∧
      EvenPrefixRight35 R₁ ∧ 3 ≤ R₁.length ∧ EvenPrefixRight35 R₂ := by
  rcases hm with rfl | rfl
  · exact step_CL_two_cycles_bypasses_AR_preserves_evenPrefixRight35 L hR
  · obtain ⟨m₁, L₁, R₁, hm₁, hstep1, hev1, hle⟩ := step_B_bypasses_AR_nondecreasing_length L hR
    have hlen1 : 3 ≤ R₁.length := Nat.le_trans hlen hle
    have hm₁_4 : m₁ = .CL ∨ m₁ = .F ∨ m₁ = .B ∨ m₁ = .BL := by
      rcases hm₁ with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    obtain ⟨m₂, L₂, R₂, hm₂, hstep2, hev2⟩ :=
      step_four_modes_evenPrefixRight35_len_ge_three_to_evenPrefixRight35 m₁ L₁ hm₁_4 hev1 hlen1
    exact ⟨m₁, L₁, R₁, m₂, L₂, R₂, hm₁, hm₂, hstep1, hstep2, hev1, hlen1, hev2⟩

/-- Unconditional 2-mode (`Mode CL` and `Mode B`) length-nondecreasing progression:
 For every mode `m ∈ {.CL, .B}`, every `L : List ℕ`, and every `R : List ℕ` satisfying
 `EvenPrefixRight35 R` (with zero mod-3 or length restrictions), `evalStackCfg1 m L R`
 steps in `⊢⁺` while bypassing `Mode AR` to `{.CL, .F, .B}` satisfying `EvenPrefixRight35 R'`
 and `R.length ≤ R'.length`. -/
private theorem step_CL_or_B_bypasses_AR_nondecreasing_length (m : StackMode) (L : List ℕ)
    {R : List ℕ} (hm : m = .CL ∨ m = .B) (hR : EvenPrefixRight35 R) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .B) ∧
      ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' ∧ R.length ≤ R'.length := by
  rcases hm with rfl | rfl
  · rcases L with _ | ⟨_ | _ | a, L'⟩
    · obtain ⟨hstep0, hev0⟩ := turnaround_CL_nil_to_F_evenPrefixRight35 hR
      exact ⟨.F, [], 2 :: R, Or.inr (Or.inl rfl), hstep0, hev0, by simp⟩
    · rcases L' with _ | ⟨b, L''⟩
      · exact ⟨.F, [], 0 :: 0 :: R, Or.inr (Or.inl rfl), rule_CL_zero_nil R,
          evenPrefixRight35_cons_zero (evenPrefixRight35_cons_zero hR), by simp; omega⟩
      · exact ⟨.CL, b :: L'', 0 :: R, Or.inl rfl, rule_CL_zero_cons L'' R b,
          evenPrefixRight35_cons_zero hR, by simp⟩
    · exact ⟨.B, L', 0 :: 0 :: R, Or.inr (Or.inr rfl), rule_CL_one L' R,
        evenPrefixRight35_cons_zero (evenPrefixRight35_cons_zero hR), by simp; omega⟩
    · exact ⟨.CL, a :: L', 0 :: R, Or.inl rfl, rule_CL_add_two_all_step L' R a 0,
        evenPrefixRight35_cons_zero hR, by simp⟩
  · exact step_B_bypasses_AR_nondecreasing_length L hR

/-- Two-cycle unconditional non-halting progression from `Mode AR` on `(2 * k + 1) :: (P' ++ [c])`:
 Every `Mode AR` configuration with an odd right head above ANY even prefix `P'` (including
 `P' = []`) and bottom shield `c ∈ {3, 5}` steps in `⊢⁺` to `cfg_F L (0 :: (2 * k) :: (P' ++ [c]))`
 of length `≥ 3` and immediately steps a second time in `⊢⁺` across `{.CL, .F, .B, .BL}`
 while preserving `EvenPrefixRight35`. -/
private theorem step_AR_odd_head_two_cycles_to_evenPrefixRight35 (L P' : List ℕ) (k c : ℕ)
    (hev : ∀ x ∈ P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    ∃ m₂ L₂ R₂,
      (m₂ = .CL ∨ m₂ = .F ∨ m₂ = .B ∨ m₂ = .BL) ∧
      ((cfg_AR L ((2 * k + 1) :: (P' ++ [c]))) [target_tm]⊢⁺
        (cfg_F L (0 :: (2 * k) :: (P' ++ [c])))) ∧
      ((cfg_F L (0 :: (2 * k) :: (P' ++ [c]))) [target_tm]⊢⁺ (evalStackCfg1 m₂ L₂ R₂)) ∧
      EvenPrefixRight35 (0 :: (2 * k) :: (P' ++ [c])) ∧
      3 ≤ (0 :: (2 * k) :: (P' ++ [c])).length ∧
      EvenPrefixRight35 R₂ := by
  obtain ⟨hstep1, hev1⟩ := step_AR_odd_head_restores_evenPrefixRight35 L P' k c hev hc
  have hlen1 : 3 ≤ (0 :: (2 * k) :: (P' ++ [c])).length := by simp
  obtain ⟨m₂, L₂, R₂, hm₂, hstep2, hev2⟩ :=
    step_four_modes_evenPrefixRight35_len_ge_three_to_evenPrefixRight35 .F L
      (Or.inr (Or.inl rfl)) hev1 hlen1
  exact ⟨m₂, L₂, R₂, hm₂, hstep1, hstep2, hev1, hlen1, hev2⟩

/-- Unified 3-mode (`Mode AR`, `Mode CL`, and `Mode B`) two-cycle non-halting progression:
 Covers `m ∈ {.AR, .CL, .B}` and proves that `evalStackCfg1 m L R` steps across two
 consecutive cycles (`⊢⁺`) into `{.CL, .F, .B, .BL}` satisfying `EvenPrefixRight35`. -/
private theorem step_AR_CL_B_two_cycles_to_evenPrefixRight35 (m : StackMode) (L R : List ℕ)
    (hm : m = .AR ∨ m = .CL ∨ m = .B)
    (hAR : m = .AR → ∃ k P' c, (∀ x ∈ P', x % 2 = 0) ∧ (c = 3 ∨ c = 5) ∧
      R = (2 * k + 1) :: (P' ++ [c]))
    (hCLB : (m = .CL ∨ m = .B) → EvenPrefixRight35 R ∧ 3 ≤ R.length) :
    ∃ m₁ L₁ R₁ m₂ L₂ R₂,
      (m₁ = .CL ∨ m₁ = .F ∨ m₁ = .B) ∧
      (m₂ = .CL ∨ m₂ = .F ∨ m₂ = .B ∨ m₂ = .BL) ∧
      ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m₁ L₁ R₁)) ∧
      ((evalStackCfg1 m₁ L₁ R₁) [target_tm]⊢⁺ (evalStackCfg1 m₂ L₂ R₂)) ∧
      EvenPrefixRight35 R₁ ∧ 3 ≤ R₁.length ∧ EvenPrefixRight35 R₂ := by
  rcases hm with rfl | hm'
  · obtain ⟨k, P', c, hev, hc, rfl⟩ := hAR rfl
    obtain ⟨m₂, L₂, R₂, hm₂, hstep1, hstep2, hev1, hlen1, hev2⟩ :=
      step_AR_odd_head_two_cycles_to_evenPrefixRight35 L P' k c hev hc
    exact ⟨.F, L, 0 :: (2 * k) :: (P' ++ [c]), m₂, L₂, R₂, Or.inr (Or.inl rfl), hm₂,
      hstep1, hstep2, hev1, hlen1, hev2⟩
  · obtain ⟨hR, hlen⟩ := hCLB hm'
    exact step_CL_or_B_len_ge_three_two_cycles_bypasses_AR_preserves_evenPrefixRight35 m L
      hm' hR hlen

/-- Unconditional length-increasing step from `Mode AR` on `(2 * k + 1) :: (P' ++ [c])`:
 Every `Mode AR` configuration with an odd right head above an even prefix `P'` (including
 `P' = []`) and bottom shield `c ∈ {3, 5}` steps in `⊢⁺` to `cfg_F L (0 :: (2 * k) :: (P' ++ [c]))`
 satisfying `EvenPrefixRight35` and strictly increasing `R.length` by `1`. -/
private theorem step_AR_odd_head_increases_length (L P' : List ℕ) (k c : ℕ)
    (hev : ∀ x ∈ P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    ((cfg_AR L ((2 * k + 1) :: (P' ++ [c]))) [target_tm]⊢⁺
      (cfg_F L (0 :: (2 * k) :: (P' ++ [c])))) ∧
    EvenPrefixRight35 (0 :: (2 * k) :: (P' ++ [c])) ∧
    ((2 * k + 1) :: (P' ++ [c])).length + 1 ≤ (0 :: (2 * k) :: (P' ++ [c])).length := by
  obtain ⟨hstep, hev'⟩ := step_AR_odd_head_restores_evenPrefixRight35 L P' k c hev hc
  exact ⟨hstep, hev', by simp⟩

/-- Unconditional 3-mode (`Mode AR`, `Mode CL`, and `Mode B`) length-nondecreasing progression:
 With ZERO length or mod-3 preconditions, every `m ∈ {.AR, .CL, .B}` steps in `⊢⁺` while
 bypassing `Mode AR` into `{.CL,
   .F, .B}` satisfying `EvenPrefixRight35 R'` and `R.length ≤ R'.length`. -/
private theorem step_AR_CL_B_bypasses_AR_nondecreasing_length (m : StackMode) (L R : List ℕ)
    (hm : m = .AR ∨ m = .CL ∨ m = .B)
    (hAR : m = .AR → ∃ k P' c, (∀ x ∈ P', x % 2 = 0) ∧ (c = 3 ∨ c = 5) ∧
      R = (2 * k + 1) :: (P' ++ [c]))
    (hCLB : (m = .CL ∨ m = .B) → EvenPrefixRight35 R) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .B) ∧
      ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' ∧ R.length ≤ R'.length := by
  rcases hm with rfl | hm'
  · obtain ⟨k, P', c, hev, hc, rfl⟩ := hAR rfl
    obtain ⟨hstep, hev', hle⟩ := step_AR_odd_head_increases_length L P' k c hev hc
    exact ⟨.F, L, 0 :: (2 * k) :: (P' ++ [c]), Or.inr (Or.inl rfl), hstep, hev', by omega⟩
  · exact step_CL_or_B_bypasses_AR_nondecreasing_length m L hm' (hCLB hm')

-- ============================================================================
-- Section 7C: Multi-Step Left-Stack `Mode CL` / `Mode B` Drain Contractions,
-- Zero-Prefix `Mode F` / `Mode BL` Sweeps, Blank-Tape `EvenPrefixRight35` Entry,
-- and `IsNotHalt` Invariant Reduction
-- ============================================================================

/-- Prepending `List.replicate k 0` onto `R` preserves `EvenPrefixRight35`. -/
private theorem evenPrefixRight35_replicate_zero_append (k : ℕ) {R : List ℕ}
    (hR : EvenPrefixRight35 R) :
    EvenPrefixRight35 (List.replicate k 0 ++ R) := by
  induction k with
  | zero => simpa using hR
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    exact evenPrefixRight35_cons_zero ih

/-- Closed-form identity for `k`-fold double head bumps `(bumpHead ∘ bumpHead)^[k]` on `d :: R`. -/
@[simp] private theorem bumpHead_two_iter_cons (k d : ℕ) (R : List ℕ) :
    (bumpHead ∘ bumpHead)^[k] (d :: R) = (d + 2 * k) :: R := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    change (bumpHead ∘ bumpHead)^[k] ((d + 2) :: R) = (d + 2 * (k + 1)) :: R
    rw [ih (d + 2)]
    congr 1
    omega

/-- Iterating `bumpHead ∘ bumpHead` `k` times preserves `EvenPrefixRight35`. -/
private theorem evenPrefixRight35_bumpHead_two_iter (k : ℕ) {R : List ℕ}
    (hR : EvenPrefixRight35 R) :
    EvenPrefixRight35 ((bumpHead ∘ bumpHead)^[k] R) := by
  induction k generalizing R with
  | zero => simpa using hR
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (evenPrefixRight35_bumpHead_two hR)

/-- Adding `2 * k` to the head of `d :: R` preserves `EvenPrefixRight35`. -/
private theorem evenPrefixRight35_add_two_mul_head (k d : ℕ) {R : List ℕ}
    (hR : EvenPrefixRight35 (d :: R)) :
    EvenPrefixRight35 ((d + 2 * k) :: R) := by
  simpa [bumpHead_two_iter_cons] using evenPrefixRight35_bumpHead_two_iter k hR

/-- Prepending `2 :: 0` onto `R` (`pushTwoZero R := 2 :: 0 :: R`) preserves `EvenPrefixRight35`. -/
private def pushTwoZero (R : List ℕ) : List ℕ := 2 :: 0 :: R

@[simp] private theorem pushTwoZero_apply (R : List ℕ) : pushTwoZero R = 2 :: 0 :: R := rfl

private theorem evenPrefixRight35_pushTwoZero {R : List ℕ} (hR : EvenPrefixRight35 R) :
    EvenPrefixRight35 (pushTwoZero R) := by
  have h0 : EvenPrefixRight35 (0 :: R) := evenPrefixRight35_cons_zero hR
  simpa [pushTwoZero, bumpHead] using
    evenPrefixRight35_bumpHead_two (evenPrefixRight35_cons_zero h0)

/-- Iterating `pushTwoZero` `m` times preserves `EvenPrefixRight35`. -/
private theorem evenPrefixRight35_pushTwoZero_iter (m : ℕ) {R : List ℕ}
    (hR : EvenPrefixRight35 R) :
    EvenPrefixRight35 (pushTwoZero^[m] R) := by
  induction m generalizing R with
  | zero => simpa using hR
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (evenPrefixRight35_pushTwoZero hR)

/-- Multi-step drain of an even left-stack head `2 * k` above `b :: L'` in `Mode CL`:
 `cfg_CL ((2 * k) :: b :: L') R ⊢⁺ cfg_CL (b :: L') (List.replicate (k + 1) 0 ++ R)`. -/
private theorem cl_even_cons_to_CL (L' R : List ℕ) (k b : ℕ) :
    (cfg_CL ((2 * k) :: b :: L') R) [target_tm]⊢⁺
    (cfg_CL (b :: L') (List.replicate (k + 1) 0 ++ R)) := by
  have h1 : (cfg_CL ((2 * k) :: b :: L') R) [target_tm]⊢*
      (cfg_CL (0 :: b :: L') (List.replicate k 0 ++ R)) := by
    simpa [Nat.zero_add] using rule_CL_sub_two_all (b :: L') R 0 k
  have h2 := rule_CL_zero_cons L' (List.replicate k 0 ++ R) b
  rw [List.replicate_succ, List.cons_append]
  exact stepStar_stepPlus_stepPlus h1 h2

/-- Multi-step drain of a singleton even left stack `[2 * k]` in `Mode CL`:
 `cfg_CL [2 * k] R ⊢⁺ cfg_F [] (List.replicate (k + 2) 0 ++ R)`. -/
private theorem cl_even_nil_to_F (R : List ℕ) (k : ℕ) :
    (cfg_CL [2 * k] R) [target_tm]⊢⁺
    (cfg_F [] (List.replicate (k + 2) 0 ++ R)) := by
  have h1 : (cfg_CL [2 * k] R) [target_tm]⊢*
      (cfg_CL [0] (List.replicate k 0 ++ R)) := by
    simpa [Nat.zero_add] using rule_CL_sub_two_all [] R 0 k
  have h2 := rule_CL_zero_nil (List.replicate k 0 ++ R)
  rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append]
  exact stepStar_stepPlus_stepPlus h1 h2

/-- Multi-step drain of an odd left-stack head `2 * k + 1` above `L'` in `Mode CL`:
 `cfg_CL ((2 * k + 1) :: L') R ⊢⁺ cfg_B L' (List.replicate (k + 2) 0 ++ R)`. -/
private theorem cl_odd_to_B (L' R : List ℕ) (k : ℕ) :
    (cfg_CL ((2 * k + 1) :: L') R) [target_tm]⊢⁺
    (cfg_B L' (List.replicate (k + 2) 0 ++ R)) := by
  have hk : 1 + 2 * k = 2 * k + 1 := by omega
  have h1 : (cfg_CL ((2 * k + 1) :: L') R) [target_tm]⊢*
      (cfg_CL (1 :: L') (List.replicate k 0 ++ R)) := by
    rw [← hk]
    exact rule_CL_sub_two_all L' R 1 k
  have h2 := rule_CL_one L' (List.replicate k 0 ++ R)
  rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append]
  exact stepStar_stepPlus_stepPlus h1 h2

/-- Map a list of half-digits `ks : List ℕ` to even left-stack elements `ks.map (2 * ·)`. -/
private def toEvenCL (ks : List ℕ) : List ℕ := ks.map (2 * ·)

@[simp] private theorem toEvenCL_nil : toEvenCL [] = [] := rfl
@[simp] private theorem toEvenCL_cons (k : ℕ) (ks : List ℕ) :
    toEvenCL (k :: ks) = (2 * k) :: toEvenCL ks := rfl

/-- Total count of zeros pushed onto `R` when `Mode CL` drains `toEvenCL ks` above a non-empty
  tail. -/
private def sumZerosCL : List ℕ → ℕ
  | [] => 0
  | k :: ks => sumZerosCL ks + (k + 1)

@[simp] private theorem sumZerosCL_nil : sumZerosCL [] = 0 := rfl
@[simp] private theorem sumZerosCL_cons (k : ℕ) (ks : List ℕ) :
    sumZerosCL (k :: ks) = sumZerosCL ks + (k + 1) := rfl

/-- Inductive multi-segment drain of an arbitrary even left-stack prefix `toEvenCL ks` above `b ::
  L'`
 in `Mode CL`:
 `cfg_CL (toEvenCL ks ++ b :: L') R ⊢* cfg_CL (b :: L') (List.replicate (sumZerosCL ks) 0 ++ R)`. -/
private theorem cl_toEvenCL_append_cons_to_CL (ks : List ℕ) (b : ℕ) (L' R : List ℕ) :
    (cfg_CL (toEvenCL ks ++ b :: L') R) [target_tm]⊢*
    (cfg_CL (b :: L') (List.replicate (sumZerosCL ks) 0 ++ R)) := by
  induction ks generalizing R with
  | nil =>
    simp only [toEvenCL_nil, List.nil_append, sumZerosCL_nil, List.replicate_zero]
    exact ⟨0, rfl⟩
  | cons k ks ih =>
    simp only [toEvenCL_cons, List.cons_append, sumZerosCL_cons]
    obtain ⟨b₁, L₁, htail⟩ : ∃ b₁ L₁, toEvenCL ks ++ b :: L' = b₁ :: L₁ := by
      cases ks <;> exact ⟨_, _, rfl⟩
    have h1 := cl_even_cons_to_CL L₁ R k b₁
    rw [← htail] at h1
    have h2 := ih (List.replicate (k + 1) 0 ++ R)
    rw [List.replicate_add, List.append_assoc]
    exact stepStar_trans (stepPlus_stepStar h1) h2

/-- Multi-segment `Mode CL` drain of an even prefix `toEvenCL ks` followed by an odd element
 `2 * k_odd + 1` above `L'`:
 `cfg_CL (toEvenCL ks ++ (2 * k_odd + 1) :: L') R ⊢⁺ cfg_B L' (List.replicate (k_odd + 2 +
   sumZerosCL ks) 0 ++ R)`. -/
private theorem cl_toEvenCL_append_odd_to_B (ks : List ℕ) (k_odd : ℕ) (L' R : List ℕ) :
    (cfg_CL (toEvenCL ks ++ (2 * k_odd + 1) :: L') R) [target_tm]⊢⁺
    (cfg_B L' (List.replicate (k_odd + 2 + sumZerosCL ks) 0 ++ R)) := by
  have h1 := cl_toEvenCL_append_cons_to_CL ks (2 * k_odd + 1) L' R
  have h2 := cl_odd_to_B L' (List.replicate (sumZerosCL ks) 0 ++ R) k_odd
  rw [List.replicate_add, List.append_assoc]
  exact stepStar_stepPlus_stepPlus h1 h2

/-- Multi-segment `Mode CL` drain of an even prefix `toEvenCL ks` followed by a bottom even
  singleton
 `[2 * k_last]`:
 `cfg_CL (toEvenCL ks ++ [2 * k_last]) R ⊢⁺ cfg_F [] (List.replicate (k_last + 2 + sumZerosCL ks) 0
   ++ R)`. -/
private theorem cl_toEvenCL_append_even_singleton_to_F (ks : List ℕ) (k_last : ℕ) (R : List ℕ) :
    (cfg_CL (toEvenCL ks ++ [2 * k_last]) R) [target_tm]⊢⁺
    (cfg_F [] (List.replicate (k_last + 2 + sumZerosCL ks) 0 ++ R)) := by
  have h1 := cl_toEvenCL_append_cons_to_CL ks (2 * k_last) [] R
  have h2 := cl_even_nil_to_F (List.replicate (sumZerosCL ks) 0 ++ R) k_last
  rw [List.replicate_add, List.append_assoc]
  exact stepStar_stepPlus_stepPlus h1 h2

/-- 2-step `1 :: 1` pair contraction in `Mode CL` above a non-empty tail `b :: L'`:
 `cfg_CL (1 :: 1 :: b :: L') R ⊢⁺ cfg_CL (b :: L') (2 :: 0 :: R)`. -/
private theorem cl_one_one_cons_to_CL (L' R : List ℕ) (b : ℕ) :
    (cfg_CL (1 :: 1 :: b :: L') R) [target_tm]⊢⁺
    (cfg_CL (b :: L') (pushTwoZero R)) :=
  stepPlus_trans (rule_CL_one (1 :: b :: L') R) (rule_B_one_cons L' (0 :: 0 :: R) b)

/-- 2-step `1 :: 1` pair contraction at the bottom of `Mode CL`:
 `cfg_CL [1, 1] R ⊢⁺ cfg_F [] (0 :: 2 :: 0 :: R)`. -/
private theorem cl_one_one_nil_to_F (R : List ℕ) :
    (cfg_CL [1, 1] R) [target_tm]⊢⁺
    (cfg_F [] (0 :: pushTwoZero R)) :=
  stepPlus_trans (rule_CL_one [1] R) (rule_B_one_nil (0 :: 0 :: R))

/-- Iterated `2 * m` one-run drain in `Mode CL` above `b :: L'`:
 `cfg_CL (List.replicate (2 * m) 1 ++ b :: L') R ⊢* cfg_CL (b :: L') (pushTwoZero^[m] R)`. -/
private theorem cl_even_ones_cons_to_CL (m b : ℕ) (L' R : List ℕ) :
    (cfg_CL (List.replicate (2 * m) 1 ++ b :: L') R) [target_tm]⊢*
    (cfg_CL (b :: L') (pushTwoZero^[m] R)) := by
  induction m generalizing R with
  | zero =>
    simp only [Nat.mul_zero, List.replicate_zero, List.nil_append, Function.iterate_zero, id_eq]
    exact ⟨0, rfl⟩
  | succ m ih =>
    have hm : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [hm, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append,
      Function.iterate_succ_apply]
    obtain ⟨b₁, L₁, htail⟩ : ∃ b₁ L₁, List.replicate (2 * m) 1 ++ b :: L' = b₁ :: L₁ := by
      cases m <;> exact ⟨_, _, rfl⟩
    have h1 := cl_one_one_cons_to_CL L₁ R b₁
    rw [← htail] at h1
    exact stepStar_trans (stepPlus_stepStar h1) (ih (pushTwoZero R))

/-- Odd one-run `(2 * m + 1)` drain in `Mode CL` above `L'`:
 `cfg_CL (List.replicate (2 * m + 1) 1 ++ L') R ⊢⁺ cfg_B L' (0 :: 0 :: pushTwoZero^[m] R)`. -/
private theorem cl_odd_ones_to_B (m : ℕ) (L' R : List ℕ) :
    (cfg_CL (List.replicate (2 * m + 1) 1 ++ L') R) [target_tm]⊢⁺
    (cfg_B L' (0 :: 0 :: pushTwoZero^[m] R)) := by
  have hrep : List.replicate (2 * m + 1) 1 ++ L' =
      List.replicate (2 * m) 1 ++ 1 :: L' := by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [hrep]
  exact stepStar_stepPlus_stepPlus
    (cl_even_ones_cons_to_CL m 1 L' R)
    (rule_CL_one L' (pushTwoZero^[m] R))

/-- Multi-step `Mode B` drain of an entire zero left stack `List.replicate k 0` onto `d :: R'`:
 `cfg_B (List.replicate k 0) (d :: R') ⊢⁺ cfg_F [] ((d + 2 * k + 2) :: R')`. -/
private theorem b_zeros_nil_to_F (k d : ℕ) (R' : List ℕ) :
    (cfg_B (List.replicate k 0) (d :: R')) [target_tm]⊢⁺
    (cfg_F [] ((d + 2 * k + 2) :: R')) := by
  have h1 : (cfg_B (List.replicate k 0 ++ []) (d :: R')) [target_tm]⊢*
      (cfg_B [] ((d + 2 * k) :: R')) := by
    simpa [bumpHead_two_iter_cons] using rule_B_zeros_all [] (d :: R') k
  rw [List.append_nil] at h1
  have h2 : (cfg_B [] ((d + 2 * k) :: R')) [target_tm]⊢⁺
      (cfg_F [] ((d + 2 * k + 2) :: R')) := by
    simpa [bumpHead, Nat.add_assoc] using rule_B_nil ((d + 2 * k) :: R')
  exact stepStar_stepPlus_stepPlus h1 h2

/-- Multi-step `Mode B` drain of `List.replicate k 0 ++ [1]` onto `d :: R'`:
 `cfg_B (List.replicate k 0 ++ [1]) (d :: R') ⊢⁺ cfg_F [] (0 :: (d + 2 * k + 2) :: R')`. -/
private theorem b_zeros_one_nil_to_F (k d : ℕ) (R' : List ℕ) :
    (cfg_B (List.replicate k 0 ++ [1]) (d :: R')) [target_tm]⊢⁺
    (cfg_F [] (0 :: (d + 2 * k + 2) :: R')) := by
  have h1 : (cfg_B (List.replicate k 0 ++ [1]) (d :: R')) [target_tm]⊢*
      (cfg_B [1] ((d + 2 * k) :: R')) := by
    simpa [bumpHead_two_iter_cons] using rule_B_zeros_all [1] (d :: R') k
  have h2 : (cfg_B [1] ((d + 2 * k) :: R')) [target_tm]⊢⁺
      (cfg_F [] (0 :: (d + 2 * k + 2) :: R')) := by
    simpa [bumpHead, Nat.add_assoc] using rule_B_one_nil ((d + 2 * k) :: R')
  exact stepStar_stepPlus_stepPlus h1 h2

/-- Multi-step `Mode B` drain of `List.replicate k 0 ++ 1 :: b :: L'` onto `d :: R'`:
 `cfg_B (List.replicate k 0 ++ 1 :: b :: L') (d :: R') ⊢⁺ cfg_CL (b :: L') ((d + 2 * k + 2) ::
   R')`. -/
private theorem b_zeros_one_cons_to_CL (k b d : ℕ) (L' R' : List ℕ) :
    (cfg_B (List.replicate k 0 ++ 1 :: b :: L') (d :: R')) [target_tm]⊢⁺
    (cfg_CL (b :: L') ((d + 2 * k + 2) :: R')) := by
  have h1 : (cfg_B (List.replicate k 0 ++ 1 :: b :: L') (d :: R')) [target_tm]⊢*
      (cfg_B (1 :: b :: L') ((d + 2 * k) :: R')) := by
    simpa [bumpHead_two_iter_cons] using rule_B_zeros_all (1 :: b :: L') (d :: R') k
  have h2 : (cfg_B (1 :: b :: L') ((d + 2 * k) :: R')) [target_tm]⊢⁺
      (cfg_CL (b :: L') ((d + 2 * k + 2) :: R')) := by
    simpa [bumpHead, Nat.add_assoc] using rule_B_one_cons L' ((d + 2 * k) :: R') b
  exact stepStar_stepPlus_stepPlus h1 h2

/-- Multi-step `Mode B` drain of `List.replicate k 0 ++ 2 :: L'` onto `d :: R'`:
 `cfg_B (List.replicate k 0 ++ 2 :: L') (d :: R') ⊢⁺ cfg_B L' (0 :: (d + 2 * k + 2) :: R')`. -/
private theorem b_zeros_two_to_B (k d : ℕ) (L' R' : List ℕ) :
    (cfg_B (List.replicate k 0 ++ 2 :: L') (d :: R')) [target_tm]⊢⁺
    (cfg_B L' (0 :: (d + 2 * k + 2) :: R')) := by
  have h1 : (cfg_B (List.replicate k 0 ++ 2 :: L') (d :: R')) [target_tm]⊢*
      (cfg_B (2 :: L') ((d + 2 * k) :: R')) := by
    simpa [bumpHead_two_iter_cons] using rule_B_zeros_all (2 :: L') (d :: R') k
  have h2 : (cfg_B (2 :: L') ((d + 2 * k) :: R')) [target_tm]⊢⁺
      (cfg_B L' (0 :: (d + 2 * k + 2) :: R')) := by
    simpa [bumpHead, Nat.add_assoc] using rule_B_two L' ((d + 2 * k) :: R')
  exact stepStar_stepPlus_stepPlus h1 h2

/-- Multi-step `Mode B` drain of `List.replicate k 0 ++ (a + 3) :: L'` onto `d :: R'`:
 `cfg_B (List.replicate k 0 ++ (a + 3) :: L') (d :: R') ⊢⁺ cfg_CL (a :: L') ((d + 2 * k + 2) ::
   R')`. -/
private theorem b_zeros_add_three_to_CL (k a d : ℕ) (L' R' : List ℕ) :
    (cfg_B (List.replicate k 0 ++ (a + 3) :: L') (d :: R')) [target_tm]⊢⁺
    (cfg_CL (a :: L') ((d + 2 * k + 2) :: R')) := by
  have h1 : (cfg_B (List.replicate k 0 ++ (a + 3) :: L') (d :: R')) [target_tm]⊢*
      (cfg_B ((a + 3) :: L') ((d + 2 * k) :: R')) := by
    simpa [bumpHead_two_iter_cons] using rule_B_zeros_all ((a + 3) :: L') (d :: R') k
  have h2 : (cfg_B ((a + 3) :: L') ((d + 2 * k) :: R')) [target_tm]⊢⁺
      (cfg_CL (a :: L') ((d + 2 * k + 2) :: R')) := by
    simpa [bumpHead, Nat.add_assoc] using rule_B_add_three L' ((d + 2 * k) :: R') a
  exact stepStar_stepPlus_stepPlus h1 h2

/-- Unified multi-step `Mode B` zero-prefix drain preserving `EvenPrefixRight35`:
 For every `k : ℕ`, every `L' : List ℕ`, and every `R : List ℕ` satisfying `EvenPrefixRight35 R`,
 `cfg_B (List.replicate k 0 ++ L') R` drains all `k` leading zeros and steps on `L'` in `⊢⁺`
 directly to `{.CL, .F, .B}` satisfying `EvenPrefixRight35`. -/
private theorem b_zeros_append_to_evenPrefixRight35 (k : ℕ) (L' : List ℕ) {R : List ℕ}
    (hR : EvenPrefixRight35 R) :
    ∃ m' L'' R', (m' = .CL ∨ m' = .F ∨ m' = .B) ∧
      ((cfg_B (List.replicate k 0 ++ L') R) [target_tm]⊢⁺ (evalStackCfg1 m' L'' R')) ∧
      EvenPrefixRight35 R' := by
  have h1 := rule_B_zeros_all L' R k
  have hRk : EvenPrefixRight35 ((bumpHead ∘ bumpHead)^[k] R) :=
    evenPrefixRight35_bumpHead_two_iter k hR
  obtain ⟨m', L'', R', hm', h2, hev'⟩ :=
    step_CL_or_B_bypasses_AR_preserves_evenPrefixRight35 .B L' (Or.inr rfl) hRk
  exact ⟨m', L'', R', hm', stepStar_stepPlus_stepPlus h1 h2, hev'⟩

/-- Multi-step `Mode F` zero-prefix sweep (`k + 1` leading zeros):
 `cfg_F L (List.replicate (k + 1) 0 ++ R) ⊢⁺ cfg_BL (List.replicate k 0 ++ bumpHead L) R`. -/
private theorem rule_F_zeros_succ (L R : List ℕ) (k : ℕ) :
    (cfg_F L (List.replicate (k + 1) 0 ++ R)) [target_tm]⊢⁺
    (cfg_BL (List.replicate k 0 ++ bumpHead L) R) := by
  rw [List.replicate_succ, List.cons_append]
  exact stepPlus_stepStar_stepPlus
    (rule_F_zero L (List.replicate k 0 ++ R))
    (rule_BL_zeros_all (bumpHead L) R k)

/-- Multi-segment `Mode BL` zero-prefix sweep + mod-3 drain on `List.replicate k 0 ++ d :: e :: (P'
  ++ [c])`:
 sweeps all `k` zeros onto `L` and drains `d` mod 3 in `⊢⁺` directly to `{.CL, .F, .BL}`
 satisfying `EvenPrefixRight35`, bypassing `Mode B` and `Mode AR`. -/
private theorem drain_BL_zeros_cons_bypasses_B_to_evenPrefixRight35 (L P' : List ℕ) (k d e c : ℕ)
    (hev : ∀ x ∈ e :: P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .BL) ∧
      ((cfg_BL L (List.replicate k 0 ++ d :: e :: (P' ++ [c]))) [target_tm]⊢⁺
        (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have h1 := rule_BL_zeros_all L (d :: e :: (P' ++ [c])) k
  obtain ⟨m', L', R', hm', h2, hev'⟩ :=
    drain_BL_cons_bypasses_B_to_evenPrefixRight35 (List.replicate k 0 ++ L) P' d e c hev hc
  exact ⟨m', L', R', hm', stepStar_stepPlus_stepPlus h1 h2, hev'⟩

/-- Multi-segment `Mode F` zero-prefix sweep + mod-3 drain on
 `List.replicate (k + 1) 0 ++ d :: e :: (P' ++ [c])`:
 sweeps all `k + 1` zeros into `Mode BL` and drains `d` mod 3 in `⊢⁺` directly to
 `{.CL, .F, .BL}` satisfying `EvenPrefixRight35`, bypassing `Mode B` and `Mode AR`. -/
private theorem drain_F_zeros_cons_bypasses_B_to_evenPrefixRight35 (L P' : List ℕ) (k d e c : ℕ)
    (hev : ∀ x ∈ e :: P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .BL) ∧
      ((cfg_F L (List.replicate (k + 1) 0 ++ d :: e :: (P' ++ [c]))) [target_tm]⊢⁺
        (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have h1 := rule_F_zeros_succ L (d :: e :: (P' ++ [c])) k
  obtain ⟨m', L', R', hm', h2, hev'⟩ :=
    drain_BL_cons_bypasses_B_to_evenPrefixRight35 (List.replicate k 0 ++ bumpHead L) P' d e c hev hc
  exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev'⟩

/-- Multi-segment `Mode BL` zero-prefix sweep to bottom-shield turnaround on
 `List.replicate k 0 ++ [c]` (`c ∈ {3, 5}`):
 sweeps all `k` zeros onto `L` and reflects off `[c]` to restore `EvenPrefixRight35` in
 `{.CL, .B, .F}` (`⊢⁺`). -/
private theorem turnaround_BL_zeros_35_restores_evenPrefixRight35 (L : List ℕ) (k c : ℕ)
    (hc : c = 3 ∨ c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((cfg_BL L (List.replicate k 0 ++ [c])) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have h1 := rule_BL_zeros_all L [c] k
  obtain ⟨m', L', R', hm', h2, hev'⟩ :=
    turnaround_BL_35_restores_evenPrefixRight35 (List.replicate k 0 ++ L) c hc
  exact ⟨m', L', R', hm', stepStar_stepPlus_stepPlus h1 h2, hev'⟩

/-- Multi-segment `Mode F` zero-prefix sweep to bottom-shield turnaround on
 `List.replicate (k + 1) 0 ++ [c]` (`c ∈ {3, 5}`):
 sweeps all `k + 1` zeros into `Mode BL` and reflects off `[c]` to restore `EvenPrefixRight35`
 in `{.CL, .B, .F}` (`⊢⁺`). -/
private theorem turnaround_F_zeros_35_restores_evenPrefixRight35 (L : List ℕ) (k c : ℕ)
    (hc : c = 3 ∨ c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((cfg_F L (List.replicate (k + 1) 0 ++ [c])) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have h1 := rule_F_zeros_succ L [c] k
  obtain ⟨m', L', R', hm', h2, hev'⟩ :=
    turnaround_BL_35_restores_evenPrefixRight35 (List.replicate k 0 ++ bumpHead L) c hc
  exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev'⟩

/-- Complete full-stack `Mode CL` even-list drain + `Mode F` zero-sweep + bottom-shield turnaround:
 From `cfg_CL (toEvenCL ks ++ [2 * k_last]) [c]` (`c ∈ {3, 5}`), the machine drains the entire
 left stack into `List.replicate (k_last + 2 + sumZerosCL ks) 0 ++ [c]` in `Mode F`, sweeps all
 pushed zeros onto `L` in `Mode BL`, and reflects off `[c]` to restore `EvenPrefixRight35`
 in `{.CL, .B, .F}` (`⊢⁺`). -/
private theorem full_CL_even_drain_and_F_sweep_35_to_evenPrefixRight35 (ks : List ℕ) (k_last c : ℕ)
    (hc : c = 3 ∨ c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧
      ((cfg_CL (toEvenCL ks ++ [2 * k_last]) [c]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have h1 := cl_toEvenCL_append_even_singleton_to_F ks k_last [c]
  have hrep : k_last + 2 + sumZerosCL ks = (k_last + 1 + sumZerosCL ks) + 1 := by omega
  rw [hrep] at h1
  obtain ⟨m', L', R', hm', h2, hev'⟩ :=
    turnaround_F_zeros_35_restores_evenPrefixRight35 [] (k_last + 1 + sumZerosCL ks) c hc
  exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev'⟩

/-- Complete full-stack `Mode CL` even-list drain + `Mode F` zero-sweep + `Mode BL` mod-3 drain:
 From `cfg_CL (toEvenCL ks ++ [2 * k_last]) (d :: e :: (P' ++ [c]))`, the machine drains the
 entire left stack in `Mode CL`, sweeps all pushed zeros in `Mode F` / `Mode BL`, and drains
 `d` mod 3 directly to `{.CL, .F, .BL}` satisfying `EvenPrefixRight35` (`⊢⁺`). -/
private theorem full_CL_even_drain_and_F_sweep_cons_to_evenPrefixRight35
    (ks P' : List ℕ) (k_last d e c : ℕ)
    (hev : ∀ x ∈ e :: P', x % 2 = 0) (hc : c = 3 ∨ c = 5) :
    ∃ m' L' R', (m' = .CL ∨ m' = .F ∨ m' = .BL) ∧
      ((cfg_CL (toEvenCL ks ++ [2 * k_last]) (d :: e :: (P' ++ [c]))) [target_tm]⊢⁺
        (evalStackCfg1 m' L' R')) ∧
      EvenPrefixRight35 R' := by
  have h1 := cl_toEvenCL_append_even_singleton_to_F ks k_last (d :: e :: (P' ++ [c]))
  have hrep : k_last + 2 + sumZerosCL ks = (k_last + 1 + sumZerosCL ks) + 1 := by omega
  rw [hrep] at h1
  obtain ⟨m', L', R', hm', h2, hev'⟩ :=
    drain_F_zeros_cons_bypasses_B_to_evenPrefixRight35 [] P' (k_last + 1 + sumZerosCL ks)
      d e c hev hc
  exact ⟨m', L', R', hm', stepPlus_trans h1 h2, hev'⟩

/-- Blank-tape reachability of the `EvenPrefixRight35` shield in `Mode F`:
 `init [] ⊢⁺ cfg_F [] [0, 5]` and `EvenPrefixRight35 [0, 5]`. -/
private theorem init_reaches_F_zero_five_evenPrefixRight35 :
    ((init []) [target_tm]⊢⁺ (cfg_F [] [0, 5])) ∧ EvenPrefixRight35 [0, 5] := by
  have h1 : (init []) [target_tm]⊢⁺ (cfg_B [0] []) := init_to_cfg_B
  have h2 : (cfg_B [0] []) [target_tm]⊢⁺ (cfg_B [] [1]) := rule_B_zero [] []
  have h3 : (cfg_B [] [1]) [target_tm]⊢⁺ (cfg_F [] [3]) := rule_B_nil [1]
  have h4 : (cfg_F [] [3]) [target_tm]⊢⁺ (cfg_B [1] [3]) := turnaround_F_three_to_B_three []
  have h5 : (cfg_B [1] [3]) [target_tm]⊢⁺ (cfg_F [] [0, 5]) := rule_B_one_nil [3]
  have h05 : EvenPrefixRight35 [0, 5] :=
    ⟨[0], 5, List.cons_ne_nil _ _, fun x hx => by simp at hx; omega, Or.inr rfl, rfl⟩
  exact ⟨stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3 (stepPlus_trans h4 h5))), h05⟩

/-- End-to-end `IsNotHalt target_tm` reduction for any multi-mode sub-invariant `Inv` refining
 `EvenPrefixRight35` that contains `(.F, [], [0, 5])` and is step-closed in `⊢⁺`. -/
private theorem is_not_halt_of_evenPrefixRight35_invariant
    (Inv : StackMode → List ℕ → List ℕ → Prop)
    (h_init : Inv .F [] [0, 5])
    (h_step : ∀ m L R, Inv m L R → EvenPrefixRight35 R →
      ∃ m' L' R', ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
        Inv m' L' R' ∧ EvenPrefixRight35 R') :
    IsNotHalt target_tm := by
  obtain ⟨hreach, hev0⟩ := init_reaches_F_zero_five_evenPrefixRight35
  refine IsNotHalt.of_reachesPlus_invariant
    (P := fun cfg => ∃ m L R, cfg = evalStackCfg1 m L R ∧ Inv m L R ∧ EvenPrefixRight35 R)
    (stepPlus_stepStar hreach)
    ⟨.F, [], [0, 5], rfl, h_init, hev0⟩ ?_
  rintro cfg ⟨m, L, R, rfl, hinv, hev⟩
  obtain ⟨m', L', R', hplus, hinv', hev'⟩ := h_step m L R hinv hev
  exact ⟨evalStackCfg1 m' L' R', hplus, m', L', R', rfl, hinv', hev'⟩

/-- End-to-end `IsNotHalt target_tm` reduction for any left-boundary `Mode F` return invariant
 `InvF : List ℕ → Prop` refining `EvenPrefixRight35` on `cfg_F [] R`. -/
private theorem is_not_halt_of_F_evenPrefixRight35_invariant
    (InvF : List ℕ → Prop)
    (h_init : InvF [0, 5])
    (h_step : ∀ R, InvF R → EvenPrefixRight35 R →
      ∃ R', ((cfg_F [] R) [target_tm]⊢⁺ (cfg_F [] R')) ∧
        InvF R' ∧ EvenPrefixRight35 R') :
    IsNotHalt target_tm := by
  apply is_not_halt_of_evenPrefixRight35_invariant (fun m L R => m = .F ∧ L = [] ∧ InvF R)
  · exact ⟨rfl, rfl, h_init⟩
  · rintro m L R ⟨rfl, rfl, hinv⟩ hev
    obtain ⟨R', hplus, hinv', hev'⟩ := h_step R hinv hev
    exact ⟨.F, [], R', hplus, ⟨rfl, rfl, hinv'⟩, hev'⟩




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

end BusyBeaver.M_1RB0RD_1LC0RA_1LF1LD_0RE0LC_HHH1LB_1RB1RC
