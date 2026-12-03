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
# Busy Beaver Holdout `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC`.

In the **2nd-Order Stride-k Digit-Stack** family, the machine enters a 4-mode (`BR`, `D`, `AR`, `B`)
single-zero-separated `1`-run digit-stack system (`encLeft1`, `encRight1`) in 1 raw step, closed
under modular sweep transitions.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_HHH0RC

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 2, Stmt.write 0 Dir.right)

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

/-- Mode `BR` configuration: state `B` stepping onto the head of `encRight1 R` with `encLeft1 L` on
  the left. -/
private def cfg_BR (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft1 L) {{B}}> (encRight1 R)

/-- Mode `D` separator configuration: state `D` scanning the `0` separator between `L` and `R`. -/
private def cfg_D (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, encLeft1 L, encRight1 R⟩⟩

/-- Mode `AR` configuration: state `A` stepping onto the head of `encRight1 R` with `encLeft1 L` on
  the left. -/
private def cfg_AR (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft1 L) {{A}}> (encRight1 R)

/-- Mode `B` separator configuration: state `B` scanning the `0` separator between `L` and `R`. -/
private def cfg_B (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft1 L, encRight1 R⟩⟩

/-- Complete 2nd-order stack configuration space `(mode, L, R)`. -/
private inductive StackMode
  | BR
  | D
  | AR
  | B
  deriving DecidableEq

private def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .BR, L, R => cfg_BR L R
  | .D, L, R => cfg_D L R
  | .AR, L, R => cfg_AR L R
  | .B, L, R => cfg_B L R

private def IsInStackSystem1 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R

-- ============================================================================
-- Section 7: Blank-Tape Entry and 30 Local Separator Rules
-- ============================================================================

private theorem encLeft_zero (L : List ℕ) :
    encLeft1 (0 :: L) = (1 : Fin 2) >> ((0 : Fin 2) >> encLeft1 L) := rfl

private theorem encLeft_succ (a : ℕ) (L : List ℕ) :
    encLeft1 ((a + 1) :: L) = (1 : Fin 2) >> encLeft1 (a :: L) := rfl

private theorem encRight_zero (R : List ℕ) :
    encRight1 (0 :: R) = (1 : Fin 2) >> ((0 : Fin 2) >> encRight1 R) := rfl

private theorem encRight_succ (d : ℕ) (R : List ℕ) :
    encRight1 ((d + 1) :: R) = (1 : Fin 2) >> encRight1 (d :: R) := rfl

private theorem encRight_expose (d : ℕ) (R : List ℕ) :
    encRight1 (d :: R) = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> ((encRight1 R).cons 0)) := by
  rw [encRight_cons d R, Nat.add_comm d 1, ← listblank_right_pow_add ((encRight1 R).cons 0) 1 d]
  rfl

private theorem encLeft_expose (a : ℕ) (L : List ℕ) :
    encLeft1 (a :: L) = (1 : Fin 2) >> (((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ a)) := by
  rw [encLeft_cons a L, ← listblank_append_pow_add ((encLeft1 L).cons 0) a 1]
  rfl

/-- Blank tape reaches `cfg_BR [0] []` in 1 step (`A0 -> 1RB`). -/
private theorem init_reaches_stack : (init []) [target_tm]⊢⁺ (cfg_BR [0] []) := by
  rw [init_nil]
  unfold cfg_BR
  rw [encLeft_zero, encLeft_nil, encRight_nil]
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
  execute 28

-- ----------------------------------------------------------------------------
-- Mode `D` rules (3 rules)
-- ----------------------------------------------------------------------------

/-- Rule D1: `cfg_D [] R ⊢² cfg_BR [0] (bumpHead R)`. -/
private theorem rule_D_nil (R : List ℕ) :
    (cfg_D [] R) [target_tm]⊢⁺ (cfg_BR [0] (bumpHead R)) := by
  unfold cfg_D cfg_BR
  rw [encLeft_zero, encLeft_nil, ← encRight_cons_one R]
  execute 2

/-- Rule D2: `cfg_D (0 :: L) R ⊢⁴ cfg_D L (0 :: R)`. -/
private theorem rule_D_zero (L R : List ℕ) :
    (cfg_D (0 :: L) R) [target_tm]⊢⁺ (cfg_D L (0 :: R)) := by
  unfold cfg_D
  rw [encLeft_zero, encRight_zero]
  execute 4

/-- Rule D3: `cfg_D ((a + 1) :: L) R ⊢¹ cfg_AR (a :: L) (bumpHead (bumpHead R))`. -/
private theorem rule_D_succ (a : ℕ) (L R : List ℕ) :
    (cfg_D ((a + 1) :: L) R) [target_tm]⊢⁺ (cfg_AR (a :: L) (bumpHead (bumpHead R))) := by
  unfold cfg_D cfg_AR
  rw [encLeft_succ, ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
  execute 1

-- ----------------------------------------------------------------------------
-- Mode `B` rules (5 rules)
-- ----------------------------------------------------------------------------

/-- Rule B1: `cfg_B [] [] ⊢⁴ cfg_B [0] [0]`. -/
private theorem rule_B_nil :
    (cfg_B [] []) [target_tm]⊢⁺ (cfg_B [0] [0]) := by
  unfold cfg_B
  rw [encLeft_zero, encLeft_nil, encRight_zero, encRight_nil]
  execute 4

/-- Rule B2: `cfg_B (0 :: L) [] ⊢¹³ cfg_BR (bumpHead L) [1, 0]`. -/
private theorem rule_B_zero_nil (L : List ℕ) :
    (cfg_B (0 :: L) []) [target_tm]⊢⁺ (cfg_BR (bumpHead L) [1, 0]) := by
  unfold cfg_B cfg_BR
  rw [encLeft_zero, encRight_nil, encRight_succ 0 [0], encRight_zero [0], encRight_zero [],
    encRight_nil]
  execute 13

/-- Rule B3: `cfg_B ((a + 1) :: L) [] ⊢³ cfg_AR (a :: L) [0, 0]`. -/
private theorem rule_B_succ_nil (a : ℕ) (L : List ℕ) :
    (cfg_B ((a + 1) :: L) []) [target_tm]⊢⁺ (cfg_AR (a :: L) [0, 0]) := by
  unfold cfg_B cfg_AR
  rw [encLeft_succ, encRight_nil, encRight_zero [0], encRight_zero [], encRight_nil]
  execute 3

/-- Rule B4: `cfg_B L (0 :: R) ⊢² cfg_B (bumpHead (bumpHead L)) R`. -/
private theorem rule_B_zero (L R : List ℕ) :
    (cfg_B L (0 :: R)) [target_tm]⊢⁺ (cfg_B (bumpHead (bumpHead L)) R) := by
  unfold cfg_B
  rw [encRight_zero]
  execute 2

/-- Rule B5: `cfg_B L ((d + 1) :: R) ⊢² cfg_BR (bumpHead (bumpHead L)) (d :: R)`. -/
private theorem rule_B_succ (d : ℕ) (L R : List ℕ) :
    (cfg_B L ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead L)) (d :: R)) := by
  unfold cfg_B cfg_BR
  rw [encRight_succ]
  execute 2

-- ----------------------------------------------------------------------------
-- Mode `BR` rules (12 rules)
-- ----------------------------------------------------------------------------

/-- Rule BR1: `cfg_BR [] [] ⊢⁴ cfg_B [0] [0]`. -/
private theorem rule_BR_nil :
    (cfg_BR [] []) [target_tm]⊢⁺ (cfg_B [0] [0]) :=
  rule_B_nil

/-- Rule BR2: `cfg_BR (0 :: L) [] ⊢¹³ cfg_BR (bumpHead L) [1, 0]`. -/
private theorem rule_BR_zero_nil (L : List ℕ) :
    (cfg_BR (0 :: L) []) [target_tm]⊢⁺ (cfg_BR (bumpHead L) [1, 0]) :=
  rule_B_zero_nil L

/-- Rule BR3: `cfg_BR ((a + 1) :: L) [] ⊢³ cfg_AR (a :: L) [0, 0]`. -/
private theorem rule_BR_succ_nil (a : ℕ) (L : List ℕ) :
    (cfg_BR ((a + 1) :: L) []) [target_tm]⊢⁺ (cfg_AR (a :: L) [0, 0]) :=
  rule_B_succ_nil a L

/-- Rule BR4 (HALT): `cfg_BR L [0]` halts in 3 steps on `F0 = ---`. -/
private theorem rule_BR_zero_halt (L : List ℕ) :
    ∃ cfg', ((cfg_BR L [0]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨some F, ⟨0, (1 : Fin 2) >> ((0 : Fin 2) >> encLeft1 L), default⟩⟩, ?_, rfl⟩
  unfold cfg_BR
  rw [encRight_zero, encRight_nil]
  execute 2

/-- Rule BR5: `cfg_BR L (0 :: 0 :: R) ⊢⁴ cfg_D (0 :: L) (bumpHead R)`. -/
private theorem rule_BR_zero_zero (L R : List ℕ) :
    (cfg_BR L (0 :: 0 :: R)) [target_tm]⊢⁺ (cfg_D (0 :: L) (bumpHead R)) := by
  unfold cfg_BR cfg_D
  rw [encRight_zero (0 :: R), encRight_zero R, encLeft_zero L]
  execute 4

/-- Rule BR6: `cfg_BR L (0 :: 1 :: R) ⊢⁴ cfg_B (0 :: 0 :: L) R`. -/
private theorem rule_BR_zero_one (L R : List ℕ) :
    (cfg_BR L (0 :: 1 :: R)) [target_tm]⊢⁺ (cfg_B (0 :: 0 :: L) R) := by
  unfold cfg_BR cfg_B
  rw [encRight_zero (1 :: R), encRight_succ 0 R, encRight_zero R, encLeft_zero (0 :: L),
    encLeft_zero L]
  execute 4

/-- Rule BR7: `cfg_BR L (0 :: (d + 2) :: R) ⊢⁴ cfg_BR (0 :: 0 :: L) (d :: R)`. -/
private theorem rule_BR_zero_add_two (d : ℕ) (L R : List ℕ) :
    (cfg_BR L (0 :: (d + 2) :: R)) [target_tm]⊢⁺ (cfg_BR (0 :: 0 :: L) (d :: R)) := by
  unfold cfg_BR
  rw [encRight_zero ((d + 2) :: R), encRight_succ (d + 1) R, encRight_succ d R,
    encLeft_zero (0 :: L), encLeft_zero L]
  execute 4

/-- Rule BR8: `cfg_BR [] ((d + 1) :: R) ⊢¹⁵ cfg_AR [1] (0 :: d :: R)`. -/
private theorem rule_BR_nil_succ (d : ℕ) (R : List ℕ) :
    (cfg_BR [] ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_AR [1] (0 :: d :: R)) := by
  unfold cfg_BR cfg_AR
  rw [encLeft_nil, encRight_succ d R, encLeft_succ 0 [], encLeft_zero [], encLeft_nil,
    encRight_zero (d :: R), encRight_expose d R]
  execute 15

/-- Rule BR9: `cfg_BR (0 :: L) (1 :: R) ⊢¹⁰ cfg_AR (bumpHead (bumpHead L)) (0 :: bumpHead R)`. -/
private theorem rule_BR_zero_one_top (L R : List ℕ) :
    (cfg_BR (0 :: L) (1 :: R)) [target_tm]⊢⁺
    (cfg_AR (bumpHead (bumpHead L)) (0 :: bumpHead R)) := by
  unfold cfg_BR cfg_AR
  rw [encLeft_zero L, encRight_succ 0 R, encRight_zero R, encRight_zero (bumpHead R)]
  execute 10

/-- Rule BR10: `cfg_BR (0 :: L) ((d + 2) :: R) ⊢⁵ cfg_B (bumpHead L) (0 :: d :: R)`. -/
private theorem rule_BR_zero_add_two_top (d : ℕ) (L R : List ℕ) :
    (cfg_BR (0 :: L) ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_B (bumpHead L) (0 :: d :: R)) := by
  unfold cfg_BR cfg_B
  rw [encLeft_zero L, encRight_succ (d + 1) R, encRight_succ d R, encRight_zero (d :: R)]
  execute 5

/-- Rule BR11: `cfg_BR (1 :: L) ((d + 1) :: R) ⊢¹⁴ cfg_BR (bumpHead L) (1 :: d :: R)`. -/
private theorem rule_BR_one_succ (d : ℕ) (L R : List ℕ) :
    (cfg_BR (1 :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead L) (1 :: d :: R)) := by
  unfold cfg_BR
  rw [encLeft_succ 0 L, encLeft_zero L, encRight_succ d R, encRight_succ 0 (d :: R),
    encRight_zero (d :: R), encRight_expose d R]
  execute 14

/-- Rule BR12: `cfg_BR ((a + 2) :: L) ((d + 1) :: R) ⊢⁸ cfg_D (0 :: a :: L) (d :: R)`. -/
private theorem rule_BR_add_two_succ (a d : ℕ) (L R : List ℕ) :
    (cfg_BR ((a + 2) :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_D (0 :: a :: L) (d :: R)) := by
  unfold cfg_BR cfg_D
  rw [encLeft_succ (a + 1) L, encLeft_succ a L, encRight_succ d R, encLeft_zero (a :: L),
    encLeft_expose a L, encRight_expose d R]
  execute 8

-- ----------------------------------------------------------------------------
-- Mode `AR` rules (10 rules)
-- ----------------------------------------------------------------------------

/-- Rule AR1: `cfg_AR L [] ⊢¹ cfg_BR (bumpHead L) []`. -/
private theorem rule_AR_nil (L : List ℕ) :
    (cfg_AR L []) [target_tm]⊢⁺ (cfg_BR (bumpHead L) []) := by
  unfold cfg_AR cfg_BR
  rw [encRight_nil]
  execute 1

/-- Rule AR2 (HALT): `cfg_AR L [0]` halts in 3 steps on `F0 = ---`. -/
private theorem rule_AR_zero_halt (L : List ℕ) :
    ∃ cfg', ((cfg_AR L [0]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨some F, ⟨0, (1 : Fin 2) >> ((0 : Fin 2) >> encLeft1 L), default⟩⟩, ?_, rfl⟩
  unfold cfg_AR
  rw [encRight_zero, encRight_nil]
  execute 2

/-- Rule AR3: `cfg_AR L (0 :: 0 :: R) ⊢⁴ cfg_D (0 :: L) (bumpHead R)`. -/
private theorem rule_AR_zero_zero (L R : List ℕ) :
    (cfg_AR L (0 :: 0 :: R)) [target_tm]⊢⁺ (cfg_D (0 :: L) (bumpHead R)) := by
  unfold cfg_AR cfg_D
  rw [encRight_zero (0 :: R), encRight_zero R, encLeft_zero L]
  execute 4

/-- Rule AR4: `cfg_AR L (0 :: 1 :: R) ⊢⁴ cfg_B (0 :: 0 :: L) R`. -/
private theorem rule_AR_zero_one (L R : List ℕ) :
    (cfg_AR L (0 :: 1 :: R)) [target_tm]⊢⁺ (cfg_B (0 :: 0 :: L) R) := by
  unfold cfg_AR cfg_B
  rw [encRight_zero (1 :: R), encRight_succ 0 R, encRight_zero R, encLeft_zero (0 :: L),
    encLeft_zero L]
  execute 4

/-- Rule AR5: `cfg_AR L (0 :: (d + 2) :: R) ⊢⁴ cfg_BR (0 :: 0 :: L) (d :: R)`. -/
private theorem rule_AR_zero_add_two (d : ℕ) (L R : List ℕ) :
    (cfg_AR L (0 :: (d + 2) :: R)) [target_tm]⊢⁺ (cfg_BR (0 :: 0 :: L) (d :: R)) := by
  unfold cfg_AR cfg_BR
  rw [encRight_zero ((d + 2) :: R), encRight_succ (d + 1) R, encRight_succ d R,
    encLeft_zero (0 :: L), encLeft_zero L]
  execute 4

/-- Rule AR6: `cfg_AR [] ((d + 1) :: R) ⊢¹⁵ cfg_AR [1] (0 :: d :: R)`. -/
private theorem rule_AR_nil_succ (d : ℕ) (R : List ℕ) :
    (cfg_AR [] ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_AR [1] (0 :: d :: R)) := by
  unfold cfg_AR
  rw [encLeft_nil, encRight_succ d R, encLeft_succ 0 [], encLeft_zero [], encLeft_nil,
    encRight_zero (d :: R), encRight_expose d R]
  execute 15

/-- Rule AR7: `cfg_AR (0 :: L) (1 :: R) ⊢¹⁰ cfg_AR (bumpHead (bumpHead L)) (0 :: bumpHead R)`. -/
private theorem rule_AR_zero_one_top (L R : List ℕ) :
    (cfg_AR (0 :: L) (1 :: R)) [target_tm]⊢⁺
    (cfg_AR (bumpHead (bumpHead L)) (0 :: bumpHead R)) := by
  unfold cfg_AR
  rw [encLeft_zero L, encRight_succ 0 R, encRight_zero R, encRight_zero (bumpHead R)]
  execute 10

/-- Rule AR8: `cfg_AR (0 :: L) ((d + 2) :: R) ⊢⁵ cfg_B (bumpHead L) (0 :: d :: R)`. -/
private theorem rule_AR_zero_add_two_top (d : ℕ) (L R : List ℕ) :
    (cfg_AR (0 :: L) ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_B (bumpHead L) (0 :: d :: R)) := by
  unfold cfg_AR cfg_B
  rw [encLeft_zero L, encRight_succ (d + 1) R, encRight_succ d R, encRight_zero (d :: R)]
  execute 5

/-- Rule AR9: `cfg_AR (1 :: L) ((d + 1) :: R) ⊢¹⁴ cfg_BR (bumpHead L) (1 :: d :: R)`. -/
private theorem rule_AR_one_succ (d : ℕ) (L R : List ℕ) :
    (cfg_AR (1 :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead L) (1 :: d :: R)) := by
  unfold cfg_AR cfg_BR
  rw [encLeft_succ 0 L, encLeft_zero L, encRight_succ d R, encRight_succ 0 (d :: R),
    encRight_zero (d :: R), encRight_expose d R]
  execute 14

/-- Rule AR10: `cfg_AR ((a + 2) :: L) ((d + 1) :: R) ⊢⁸ cfg_D (0 :: a :: L) (d :: R)`. -/
private theorem rule_AR_add_two_succ (a d : ℕ) (L R : List ℕ) :
    (cfg_AR ((a + 2) :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_D (0 :: a :: L) (d :: R)) := by
  unfold cfg_AR cfg_D
  rw [encLeft_succ (a + 1) L, encLeft_succ a L, encRight_succ d R, encLeft_zero (a :: L),
    encLeft_expose a L, encRight_expose d R]
  execute 8

-- ============================================================================
-- Section 8: Inductive Zero-Chain Contractions & Complete Closure
-- ============================================================================

private theorem replicate_zero_append_cons (k : ℕ) (R : List ℕ) :
    List.replicate k 0 ++ (0 :: R) = 0 :: (List.replicate k 0 ++ R) := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [List.replicate_succ, List.cons_append]
    rw [ih]

/-- Leading-zero decomposition of a digit list: `L = 0^k ++ L'` with `L'` not starting
 with `0`. -/
private theorem split_leading_zeros (L : List ℕ) :
    ∃ k L', L = List.replicate k 0 ++ L' ∧ ∀ a L'', L' = a :: L'' → a ≠ 0 := by
  induction L with
  | nil => exact ⟨0, [], rfl, fun a L'' h => by cases h⟩
  | cons a L ih =>
    obtain ⟨k, L', hL, hhd⟩ := ih
    cases a with
    | zero => exact ⟨k + 1, L', by rw [List.replicate_succ, List.cons_append, hL], hhd⟩
    | succ a =>
      exact ⟨0, (a + 1) :: L, rfl, fun b L'' h => by cases h; exact Nat.succ_ne_zero a⟩

/-- Multi-block `0`-chain shift contraction in `cfg_D` (strict `⊢⁺`, induction on `k`):
 `cfg_D (0^{k+1} ++ L) R ⊢⁺ cfg_D L (0^{k+1} ++ R)`. -/
private theorem rule_D_zeros_plus (L R : List ℕ) (k : ℕ) :
    (cfg_D (List.replicate (k + 1) 0 ++ L) R) [target_tm]⊢⁺
    (cfg_D L (List.replicate (k + 1) 0 ++ R)) := by
  induction k generalizing R with
  | zero =>
    simpa only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
      using! rule_D_zero L R
  | succ k ih =>
    have h2 := ih (0 :: R)
    rw [replicate_zero_append_cons] at h2
    simp only [List.replicate_succ, List.cons_append]
    exact stepPlus_trans (rule_D_zero (List.replicate (k + 1) 0 ++ L) R) h2

/-- Multi-block `0`-chain absorption contraction in `cfg_B` (strict `⊢⁺`, induction on `k`):
 `cfg_B L (0^{k+1} ++ R) ⊢⁺ cfg_B ((bumpHead ∘ bumpHead)^[k+1] L) R`. -/
private theorem rule_B_zeros_plus (L R : List ℕ) (k : ℕ) :
    (cfg_B L (List.replicate (k + 1) 0 ++ R)) [target_tm]⊢⁺
    (cfg_B ((bumpHead ∘ bumpHead)^[k + 1] L) R) := by
  induction k generalizing L with
  | zero =>
    simpa only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
      Function.iterate_one, Function.comp_apply] using! rule_B_zero L R
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    rw [Function.iterate_succ_apply]
    exact stepPlus_trans (rule_B_zero L (List.replicate (k + 1) 0 ++ R))
      (ih (bumpHead (bumpHead L)))

/-- Complete 2nd-order stack cryptid closure theorem (`stack_system_closed`). -/
private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | BR =>
    rcases R with _ | ⟨d, R'⟩
    · rcases L with _ | ⟨a, L'⟩
      · exact ⟨_, rule_BR_nil, Or.inl ⟨.B, _, _, rfl⟩⟩
      · rcases a with _ | a'
        · exact ⟨_, rule_BR_zero_nil L', Or.inl ⟨.BR, _, _, rfl⟩⟩
        · exact ⟨_, rule_BR_succ_nil a' L', Or.inl ⟨.AR, _, _, rfl⟩⟩
    · rcases d with _ | d'
      · rcases R' with _ | ⟨d1, R''⟩
        · obtain ⟨cfg', hstep, hhalt⟩ := rule_BR_zero_halt L
          exact ⟨cfg', hstep, Or.inr hhalt⟩
        · rcases d1 with _ | _ | d1'
          · exact ⟨_, rule_BR_zero_zero L R'', Or.inl ⟨.D, _, _, rfl⟩⟩
          · exact ⟨_, rule_BR_zero_one L R'', Or.inl ⟨.B, _, _, rfl⟩⟩
          · exact ⟨_, rule_BR_zero_add_two d1' L R'', Or.inl ⟨.BR, _, _, rfl⟩⟩
      · rcases L with _ | ⟨a, L'⟩
        · exact ⟨_, rule_BR_nil_succ d' R', Or.inl ⟨.AR, _, _, rfl⟩⟩
        · rcases a with _ | _ | a'
          · rcases d' with _ | d''
            · exact ⟨_, rule_BR_zero_one_top L' R', Or.inl ⟨.AR, _, _, rfl⟩⟩
            · exact ⟨_, rule_BR_zero_add_two_top d'' L' R', Or.inl ⟨.B, _, _, rfl⟩⟩
          · exact ⟨_, rule_BR_one_succ d' L' R', Or.inl ⟨.BR, _, _, rfl⟩⟩
          · exact ⟨_, rule_BR_add_two_succ a' d' L' R', Or.inl ⟨.D, _, _, rfl⟩⟩
  | D =>
    obtain ⟨k, L'', hL, hhd⟩ := split_leading_zeros L
    subst hL
    rcases k with _ | k'
    · rcases L'' with _ | ⟨a, L3⟩
      · exact ⟨_, rule_D_nil R, Or.inl ⟨.BR, _, _, rfl⟩⟩
      · rcases a with _ | a'
        · exact absurd rfl (hhd 0 L3 rfl)
        · exact ⟨_, rule_D_succ a' L3 R, Or.inl ⟨.AR, _, _, rfl⟩⟩
    · exact ⟨_, rule_D_zeros_plus L'' R k', Or.inl ⟨.D, _, _, rfl⟩⟩
  | AR =>
    rcases R with _ | ⟨d, R'⟩
    · exact ⟨_, rule_AR_nil L, Or.inl ⟨.BR, _, _, rfl⟩⟩
    · rcases d with _ | d'
      · rcases R' with _ | ⟨d1, R''⟩
        · obtain ⟨cfg', hstep, hhalt⟩ := rule_AR_zero_halt L
          exact ⟨cfg', hstep, Or.inr hhalt⟩
        · rcases d1 with _ | _ | d1'
          · exact ⟨_, rule_AR_zero_zero L R'', Or.inl ⟨.D, _, _, rfl⟩⟩
          · exact ⟨_, rule_AR_zero_one L R'', Or.inl ⟨.B, _, _, rfl⟩⟩
          · exact ⟨_, rule_AR_zero_add_two d1' L R'', Or.inl ⟨.BR, _, _, rfl⟩⟩
      · rcases L with _ | ⟨a, L'⟩
        · exact ⟨_, rule_AR_nil_succ d' R', Or.inl ⟨.AR, _, _, rfl⟩⟩
        · rcases a with _ | _ | a'
          · rcases d' with _ | d''
            · exact ⟨_, rule_AR_zero_one_top L' R', Or.inl ⟨.AR, _, _, rfl⟩⟩
            · exact ⟨_, rule_AR_zero_add_two_top d'' L' R', Or.inl ⟨.B, _, _, rfl⟩⟩
          · exact ⟨_, rule_AR_one_succ d' L' R', Or.inl ⟨.BR, _, _, rfl⟩⟩
          · exact ⟨_, rule_AR_add_two_succ a' d' L' R', Or.inl ⟨.D, _, _, rfl⟩⟩
  | B =>
    obtain ⟨k, R'', hR, hhd⟩ := split_leading_zeros R
    subst hR
    rcases k with _ | k'
    · rcases R'' with _ | ⟨d, R3⟩
      · rcases L with _ | ⟨a, L'⟩
        · exact ⟨_, rule_B_nil, Or.inl ⟨.B, _, _, rfl⟩⟩
        · rcases a with _ | a'
          · exact ⟨_, rule_B_zero_nil L', Or.inl ⟨.BR, _, _, rfl⟩⟩
          · exact ⟨_, rule_B_succ_nil a' L', Or.inl ⟨.AR, _, _, rfl⟩⟩
      · rcases d with _ | d'
        · exact absurd rfl (hhd 0 R3 rfl)
        · exact ⟨_, rule_B_succ d' L R3, Or.inl ⟨.BR, _, _, rfl⟩⟩
    · exact ⟨_, rule_B_zeros_plus L R'' k', Or.inl ⟨.B, _, _, rfl⟩⟩

-- ============================================================================
-- Section 8B: Stride-3 Peel Walk, Chain Contractions & Closed Invariant
-- ============================================================================

/-- Single stride-3 peel cycle in `cfg_D`:
 `cfg_D ((a + 3) :: L) (d :: R) ⊢⁺ cfg_D (a :: L) (0 :: (d + 1) :: R)`. -/
private theorem rule_D_peel_three_step (L R : List ℕ) (a d : ℕ) :
    (cfg_D ((a + 3) :: L) (d :: R)) [target_tm]⊢⁺
    (cfg_D (a :: L) (0 :: (d + 1) :: R)) := by
  have h_split : a + 3 = (a + 2) + 1 := by omega
  rw [h_split]
  exact stepPlus_trans (rule_D_succ (a + 2) L (d :: R))
    (stepPlus_trans (rule_AR_add_two_succ a (d + 1) L R) (rule_D_zero (a :: L) ((d + 1) :: R)))

/-- Full inductive stride-3 peel walk in `cfg_D` (strict `⊢⁺`):
 `cfg_D ((a + 3 * (k + 1)) :: L) (0 :: R) ⊢⁺ cfg_D (a :: L) (0 :: 1^{k+1} ++ R)`. -/
private theorem rule_D_peel_three_all (L R : List ℕ) (a k : ℕ) :
    (cfg_D ((a + 3 * (k + 1)) :: L) (0 :: R)) [target_tm]⊢⁺
    (cfg_D (a :: L) (0 :: (List.replicate (k + 1) 1 ++ R))) := by
  induction k generalizing R with
  | zero =>
    have h_split : a + 3 * (0 + 1) = a + 3 := by omega
    rw [h_split]
    exact rule_D_peel_three_step L R a 0
  | succ k ih =>
    have h_split : a + 3 * (k + 1 + 1) = (a + 3 * (k + 1)) + 3 := by omega
    rw [h_split]
    refine stepPlus_trans (rule_D_peel_three_step L R (a + 3 * (k + 1)) 0) ?_
    have h2 := ih (1 :: R)
    have h_rep : List.replicate (k + 1 + 1) 1 ++ R = List.replicate (k + 1) 1 ++ (1 :: R) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]
    exact h2

/-- Multi-block `0`-chain shift under a `1` head in `cfg_BR` (strict `⊢⁺`):
 `cfg_BR (1 :: 0^{k+1} ++ L) (1 :: R) ⊢⁺ cfg_BR (1 :: L) (1 :: 0^{k+1} ++ R)`. -/
private theorem rule_BR_one_zeros_all (L R : List ℕ) (k : ℕ) :
    (cfg_BR (1 :: (List.replicate (k + 1) 0 ++ L)) (1 :: R)) [target_tm]⊢⁺
    (cfg_BR (1 :: L) (1 :: (List.replicate (k + 1) 0 ++ R))) := by
  induction k generalizing R with
  | zero =>
    exact rule_BR_one_succ 0 (0 :: L) R
  | succ k ih =>
    have h_lhs : List.replicate (k + 1 + 1) 0 ++ L = 0 :: (List.replicate (k + 1) 0 ++ L) := by
      rw [List.replicate_succ, List.cons_append]
    have h_rhs : List.replicate (k + 1 + 1) 0 ++ R = List.replicate (k + 1) 0 ++ (0 :: R) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_lhs, h_rhs]
    exact stepPlus_trans (rule_BR_one_succ 0 (0 :: (List.replicate (k + 1) 0 ++ L)) R) (ih (0 :: R))

/-- Right-boundary turnaround from `cfg_B ((a + 1) :: L) []` into `cfg_D`:
 `cfg_B ((a + 1) :: L) [] ⊢⁺ cfg_D (0 :: a :: L) [0]`. -/
private theorem turnaround_B_succ_nil (L : List ℕ) (a : ℕ) :
    (cfg_B ((a + 1) :: L) []) [target_tm]⊢⁺ (cfg_D (0 :: a :: L) [0]) := by
  exact stepPlus_trans (rule_B_succ_nil a L) (rule_AR_zero_zero (a :: L) [])

private theorem bumpHead_ne_nil (L : List ℕ) : bumpHead L ≠ [] := by
  cases L <;> simp only [bumpHead, ne_eq, reduceCtorEq, not_false_eq_true]

/-- Step-closed non-empty stack invariant for this machine (` / `) from
 macro-step 1 (`cfg_BR [0] [1, 0]`):
 - In mode `D`, `R ≠ []`.
 - In mode `B`, `L ≠ []`.
 - In modes `BR` and `AR`, `L ≠ [] ∧ R ≠ []`. -/
private def ValidStack6 : StackMode → List ℕ → List ℕ → Prop
  | .D, _, R => R ≠ []
  | .B, L, _ => L ≠ []
  | .BR, L, R => L ≠ [] ∧ R ≠ []
  | .AR, L, R => L ≠ [] ∧ R ≠ []

private theorem init_reaches_validStack6 :
    ((init []) [target_tm]⊢⁺ (cfg_BR [0] [1, 0])) ∧ ValidStack6 .BR [0] [1, 0] :=
  ⟨stepPlus_trans init_reaches_stack (rule_BR_zero_nil []),
    ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩⟩

/-- Under `ValidStack6`, 7 of the 30 boundary rules (`rule_B_nil`, `rule_BR_nil`,
 `rule_BR_zero_nil`, `rule_BR_succ_nil`, `rule_BR_nil_succ`, `rule_AR_nil`,
 and `rule_AR_nil_succ`) are unreachable. -/
private theorem no_dead_branches_in_valid6 (L R : List ℕ) :
    ¬ ValidStack6 .B [] R ∧
    ¬ ValidStack6 .BR [] R ∧
    ¬ ValidStack6 .BR L [] ∧
    ¬ ValidStack6 .AR [] R ∧
    ¬ ValidStack6 .AR L [] ∧
    ¬ ValidStack6 .D L [] :=
  ⟨fun h => h rfl, fun h => h.1 rfl, fun h => h.2 rfl,
   fun h => h.1 rfl, fun h => h.2 rfl, fun h => h rfl⟩

private theorem validStack6_step_D (L R : List ℕ) :
    ∃ m' L' R', ((cfg_D L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack6 m' L' R' := by
  rcases L with _ | ⟨_ | a, L'⟩
  · exact ⟨.BR, [0], bumpHead R, rule_D_nil R,
      ⟨List.cons_ne_nil _ _, bumpHead_ne_nil R⟩⟩
  · exact ⟨.D, L', 0 :: R, rule_D_zero L' R, List.cons_ne_nil _ _⟩
  · exact ⟨.AR, a :: L', bumpHead (bumpHead R), rule_D_succ a L' R,
      ⟨List.cons_ne_nil _ _, bumpHead_ne_nil (bumpHead R)⟩⟩

private theorem validStack6_step_B (L R : List ℕ) (hv : L ≠ []) :
    ∃ m' L' R', ((cfg_B L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack6 m' L' R' := by
  rcases L with _ | ⟨_ | a, L'⟩
  · exfalso; exact hv rfl
  · rcases R with _ | ⟨_ | d, R'⟩
    · exact ⟨.BR, bumpHead L', [1, 0], rule_B_zero_nil L',
        ⟨bumpHead_ne_nil L', List.cons_ne_nil _ _⟩⟩
    · exact ⟨.B, bumpHead (bumpHead (0 :: L')), R', rule_B_zero (0 :: L') R',
        bumpHead_ne_nil (bumpHead (0 :: L'))⟩
    · exact ⟨.BR, bumpHead (bumpHead (0 :: L')), d :: R', rule_B_succ d (0 :: L') R',
        ⟨bumpHead_ne_nil (bumpHead (0 :: L')), List.cons_ne_nil _ _⟩⟩
  · rcases R with _ | ⟨_ | d, R'⟩
    · exact ⟨.AR, a :: L', [0, 0], rule_B_succ_nil a L',
        ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩⟩
    · exact ⟨.B, bumpHead (bumpHead ((a + 1) :: L')), R', rule_B_zero ((a + 1) :: L') R',
        bumpHead_ne_nil (bumpHead ((a + 1) :: L'))⟩
    · exact ⟨.BR, bumpHead (bumpHead ((a + 1) :: L')), d :: R',
        rule_B_succ d ((a + 1) :: L') R',
        ⟨bumpHead_ne_nil (bumpHead ((a + 1) :: L')), List.cons_ne_nil _ _⟩⟩

private theorem validStack6_step_BR (L R : List ℕ) (hL : L ≠ []) (hR : R ≠ []) :
    R = [0] ∨
    ∃ m' L' R', ((cfg_BR L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack6 m' L' R' := by
  rcases L with _ | ⟨a, L'⟩
  · exfalso; exact hL rfl
  · rcases R with _ | ⟨_ | d, R'⟩
    · exfalso; exact hR rfl
    · rcases R' with _ | ⟨_ | _ | d1, R''⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨.D, 0 :: a :: L', bumpHead R'', rule_BR_zero_zero (a :: L') R'',
          bumpHead_ne_nil R''⟩
      · exact Or.inr ⟨.B, 0 :: 0 :: a :: L', R'', rule_BR_zero_one (a :: L') R'',
          List.cons_ne_nil _ _⟩
      · exact Or.inr ⟨.BR, 0 :: 0 :: a :: L', d1 :: R'',
          rule_BR_zero_add_two d1 (a :: L') R'',
          ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩⟩
    · rcases a with _ | _ | a
      · rcases d with _ | d'
        · exact Or.inr ⟨.AR, bumpHead (bumpHead L'), 0 :: bumpHead R',
            rule_BR_zero_one_top L' R',
            ⟨bumpHead_ne_nil (bumpHead L'), List.cons_ne_nil _ _⟩⟩
        · exact Or.inr ⟨.B, bumpHead L', 0 :: d' :: R',
            rule_BR_zero_add_two_top d' L' R', bumpHead_ne_nil L'⟩
      · exact Or.inr ⟨.BR, bumpHead L', 1 :: d :: R',
          rule_BR_one_succ d L' R',
          ⟨bumpHead_ne_nil L', List.cons_ne_nil _ _⟩⟩
      · exact Or.inr ⟨.D, 0 :: a :: L', d :: R',
          rule_BR_add_two_succ a d L' R', List.cons_ne_nil _ _⟩

private theorem validStack6_step_AR (L R : List ℕ) (hL : L ≠ []) (hR : R ≠ []) :
    R = [0] ∨
    ∃ m' L' R', ((cfg_AR L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack6 m' L' R' := by
  rcases L with _ | ⟨a, L'⟩
  · exfalso; exact hL rfl
  · rcases R with _ | ⟨_ | d, R'⟩
    · exfalso; exact hR rfl
    · rcases R' with _ | ⟨_ | _ | d1, R''⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨.D, 0 :: a :: L', bumpHead R'', rule_AR_zero_zero (a :: L') R'',
          bumpHead_ne_nil R''⟩
      · exact Or.inr ⟨.B, 0 :: 0 :: a :: L', R'', rule_AR_zero_one (a :: L') R'',
          List.cons_ne_nil _ _⟩
      · exact Or.inr ⟨.BR, 0 :: 0 :: a :: L', d1 :: R'',
          rule_AR_zero_add_two d1 (a :: L') R'',
          ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩⟩
    · rcases a with _ | _ | a
      · rcases d with _ | d'
        · exact Or.inr ⟨.AR, bumpHead (bumpHead L'), 0 :: bumpHead R',
            rule_AR_zero_one_top L' R',
            ⟨bumpHead_ne_nil (bumpHead L'), List.cons_ne_nil _ _⟩⟩
        · exact Or.inr ⟨.B, bumpHead L', 0 :: d' :: R',
            rule_AR_zero_add_two_top d' L' R', bumpHead_ne_nil L'⟩
      · exact Or.inr ⟨.BR, bumpHead L', 1 :: d :: R',
          rule_AR_one_succ d L' R',
          ⟨bumpHead_ne_nil L', List.cons_ne_nil _ _⟩⟩
      · exact Or.inr ⟨.D, 0 :: a :: L', d :: R',
          rule_AR_add_two_succ a d L' R', List.cons_ne_nil _ _⟩

/-- `ValidStack6` is closed under the 1-step transition relation of this machine: every
 valid configuration either halts at `R = [0]` in `BR`/`AR` or transitions in
 `≥ 1` steps to another configuration satisfying `ValidStack6`. -/
private theorem validStack6_step_closed (m : StackMode) (L R : List ℕ) (hv : ValidStack6 m L R) :
    ((m = .BR ∨ m = .AR) ∧ R = [0]) ∨
    ∃ m' L' R', ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack6 m' L' R' := by
  cases m with
  | BR =>
    rcases validStack6_step_BR L R hv.1 hv.2 with rfl | hstep
    · exact Or.inl ⟨Or.inl rfl, rfl⟩
    · exact Or.inr hstep
  | D =>
    exact Or.inr (validStack6_step_D L R)
  | AR =>
    rcases validStack6_step_AR L R hv.1 hv.2 with rfl | hstep
    · exact Or.inl ⟨Or.inr rfl, rfl⟩
    · exact Or.inr hstep
  | B =>
    exact Or.inr (validStack6_step_B L R hv)

-- ============================================================================
-- Section 8C: Complete Mod-3 Peel Exhaustion, `1`-Pair Sweep & Turnarounds
-- ============================================================================

/-- Pair-stack (`List (ℕ × ℕ)`) lift of `ValidStack6`. -/
private def ValidStack6Pair (m : StackMode) (L R : List (ℕ × ℕ)) : Prop :=
  ValidStack6 m (L.map Prod.fst) (R.map Prod.fst)

/-- Mod-3 residue `0` head exhaustion in `cfg_D`:
 `cfg_D ((3 * (k + 1)) :: L) (0 :: R) ⊢⁺ cfg_D L (0 :: 0 :: (1^{k+1} ++ R))`
 with `ValidStack6` preserved. -/
private theorem d_peel_three_mod0 (L R : List ℕ) (k : ℕ) :
    ((cfg_D ((3 * (k + 1)) :: L) (0 :: R)) [target_tm]⊢⁺
      (cfg_D L (0 :: 0 :: (List.replicate (k + 1) 1 ++ R)))) ∧
    ValidStack6 .D L (0 :: 0 :: (List.replicate (k + 1) 1 ++ R)) := by
  refine ⟨?_, List.cons_ne_nil _ _⟩
  have h1 := rule_D_peel_three_all L R 0 k
  rw [Nat.zero_add] at h1
  exact stepPlus_trans h1 (rule_D_zero L (0 :: (List.replicate (k + 1) 1 ++ R)))

/-- Mod-3 residue `1` head exhaustion in `cfg_D`:
 `cfg_D ((1 + 3 * (k + 1)) :: L) (0 :: R) ⊢⁺ cfg_B (bumpHead L) (0 :: 0 :: (1^{k+1} ++ R))`
 with `ValidStack6` preserved. -/
private theorem d_peel_three_mod1 (L R : List ℕ) (k : ℕ) :
    ((cfg_D ((1 + 3 * (k + 1)) :: L) (0 :: R)) [target_tm]⊢⁺
      (cfg_B (bumpHead L) (0 :: 0 :: (List.replicate (k + 1) 1 ++ R)))) ∧
    ValidStack6 .B (bumpHead L) (0 :: 0 :: (List.replicate (k + 1) 1 ++ R)) := by
  refine ⟨?_, bumpHead_ne_nil L⟩
  exact stepPlus_trans (rule_D_peel_three_all L R 1 k)
    (stepPlus_trans (rule_D_succ 0 L (0 :: (List.replicate (k + 1) 1 ++ R)))
      (rule_AR_zero_add_two_top 0 L (List.replicate (k + 1) 1 ++ R)))

/-- Mod-3 residue `2` head exhaustion in `cfg_D`:
 `cfg_D ((2 + 3 * (k + 1)) :: L) (0 :: R) ⊢⁺ cfg_BR (bumpHead L) (1 :: 1 :: (1^{k+1} ++ R))`
 with `ValidStack6` preserved. -/
private theorem d_peel_three_mod2 (L R : List ℕ) (k : ℕ) :
    ((cfg_D ((2 + 3 * (k + 1)) :: L) (0 :: R)) [target_tm]⊢⁺
      (cfg_BR (bumpHead L) (1 :: 1 :: (List.replicate (k + 1) 1 ++ R)))) ∧
    ValidStack6 .BR (bumpHead L) (1 :: 1 :: (List.replicate (k + 1) 1 ++ R)) := by
  refine ⟨?_, ⟨bumpHead_ne_nil L, List.cons_ne_nil _ _⟩⟩
  exact stepPlus_trans (rule_D_peel_three_all L R 2 k)
    (stepPlus_trans (rule_D_succ 1 L (0 :: (List.replicate (k + 1) 1 ++ R)))
      (rule_AR_one_succ 1 L (List.replicate (k + 1) 1 ++ R)))

/-- Single `1`-pair contraction in Mode `B` (`1 :: 1 :: R` on right stack):
 `cfg_B L (1 :: 1 :: R) ⊢⁺ cfg_B (0 :: 0 :: bumpHead (bumpHead L)) R`. -/
private theorem rule_B_one_pair_step (L R : List ℕ) :
    (cfg_B L (1 :: 1 :: R)) [target_tm]⊢⁺
    (cfg_B (0 :: 0 :: bumpHead (bumpHead L)) R) :=
  stepPlus_trans (rule_B_succ 0 L (1 :: R)) (rule_BR_zero_one (bumpHead (bumpHead L)) R)

/-- Strict `⊢⁺` multi-block `1`-pair sweep in Mode `B`:
 `cfg_B L (1^{2*(k+1)} ++ R) ⊢⁺ cfg_B ((fun s => 0 :: 0 :: bumpHead (bumpHead s))^[k+1] L) R`. -/
private theorem rule_B_one_pairs_plus (L R : List ℕ) (k : ℕ) :
    ((cfg_B L (List.replicate (2 * (k + 1)) 1 ++ R)) [target_tm]⊢⁺
      (cfg_B ((fun s => 0 :: 0 :: bumpHead (bumpHead s))^[k + 1] L) R)) ∧
    ValidStack6 .B ((fun s => 0 :: 0 :: bumpHead (bumpHead s))^[k + 1] L) R := by
  refine ⟨?_, ?_⟩
  · induction k generalizing L with
    | zero =>
      exact rule_B_one_pair_step L R
    | succ k ih =>
      have h_eq : 2 * (k + 1 + 1) = 2 * (k + 1) + 1 + 1 := by omega
      rw [h_eq, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append,
        Function.iterate_succ_apply]
      exact stepPlus_trans
        (rule_B_one_pair_step L (List.replicate (2 * (k + 1)) 1 ++ R))
        (ih (0 :: 0 :: bumpHead (bumpHead L)))
  · rw [Function.iterate_succ_apply']
    exact List.cons_ne_nil _ _

/-- Left-boundary turnaround from `cfg_D [] (0 :: 0 :: R)` into `cfg_B [0, 0, 1] R`. -/
private theorem turnaround_D_nil_zero_zero (R : List ℕ) :
    ((cfg_D [] (0 :: 0 :: R)) [target_tm]⊢⁺ (cfg_B [0, 0, 1] R)) ∧
    ValidStack6 .B [0, 0, 1] R := by
  refine ⟨?_, List.cons_ne_nil _ _⟩
  exact stepPlus_trans (rule_D_nil (0 :: 0 :: R))
    (stepPlus_trans (rule_BR_zero_one_top [] (0 :: R)) (rule_AR_zero_one [1] R))

/-- Left-boundary turnaround from `cfg_D [] ((d + 1) :: R)` into `cfg_B [2] (d :: R)`. -/
private theorem turnaround_D_nil_succ (R : List ℕ) (d : ℕ) :
    ((cfg_D [] ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_B [2] (d :: R))) ∧
    ValidStack6 .B [2] (d :: R) := by
  refine ⟨?_, List.cons_ne_nil _ _⟩
  exact stepPlus_trans (rule_D_nil ((d + 1) :: R))
    (stepPlus_trans (rule_BR_zero_add_two_top d [] R) (rule_B_zero [0] (d :: R)))

/-- Full left-to-right sweep cycle for `cfg_D [6 * (m + 1)] (0 :: R)`:
 peels `6 * (m + 1)` in stride-3 steps to `1^{2*(m+1)}`, turns around at the left boundary,
 and sweeps all `2 * (m + 1)` ones in Mode `B` to `cfg_B L_out R` with `ValidStack6`. -/
private theorem full_sweep_D_six_mul_to_B (R : List ℕ) (m : ℕ) :
    ((cfg_D [6 * (m + 1)] (0 :: R)) [target_tm]⊢⁺
      (cfg_B ((fun s => 0 :: 0 :: bumpHead (bumpHead s))^[m + 1] [0, 0, 1]) R)) ∧
    ValidStack6 .B ((fun s => 0 :: 0 :: bumpHead (bumpHead s))^[m + 1] [0, 0, 1]) R := by
  have h_six : 6 * (m + 1) = 3 * (2 * m + 1 + 1) := by omega
  have h_two : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
  refine ⟨?_, (rule_B_one_pairs_plus [0, 0, 1] R m).2⟩
  rw [h_six]
  refine stepPlus_trans (d_peel_three_mod0 [] R (2 * m + 1)).1 ?_
  rw [h_two]
  exact stepPlus_trans (turnaround_D_nil_zero_zero (List.replicate (2 * (m + 1)) 1 ++ R)).1
    (rule_B_one_pairs_plus [0, 0, 1] R m).1

/-- Explicit halting `ValidStack6` family in Mode `BR` at `R = [0]`. -/
private theorem validStack6_halt_BR_zero (a : ℕ) (L' : List ℕ) :
    ValidStack6 .BR (a :: L') [0] ∧
    ∃ cfg_halt, ((cfg_BR (a :: L') [0]) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone :=
  ⟨⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩, rule_BR_zero_halt (a :: L')⟩

/-- Explicit halting `ValidStack6` family in Mode `AR` at `R = [0]`. -/
private theorem validStack6_halt_AR_zero (a : ℕ) (L' : List ℕ) :
    ValidStack6 .AR (a :: L') [0] ∧
    ∃ cfg_halt, ((cfg_AR (a :: L') [0]) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone :=
  ⟨⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩, rule_AR_zero_halt (a :: L')⟩

/-- Multi-step halting preimage in `ValidStack6`: `cfg_B (a :: L') [1]` steps to
 `cfg_BR (bumpHead (bumpHead (a :: L'))) [0]` and halts. -/
private theorem validStack6_halt_B_one (a : ℕ) (L' : List ℕ) :
    ValidStack6 .B (a :: L') [1] ∧
    ∃ cfg_halt, ((cfg_B (a :: L') [1]) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  have h1 := rule_B_succ 0 (a :: L') []
  obtain ⟨cfg_halt, h2, hnone⟩ := rule_BR_zero_halt (bumpHead (bumpHead (a :: L')))
  exact ⟨List.cons_ne_nil _ _, cfg_halt, stepPlus_trans h1 h2, hnone⟩

/-- Multi-step halting preimage in `ValidStack6`: `cfg_B (a :: L') [0, 1]` steps via
 `cfg_B (bumpHead (bumpHead (a :: L'))) [1]` to `cfg_BR _ [0]` and halts. -/
private theorem validStack6_halt_B_zero_one (a : ℕ) (L' : List ℕ) :
    ValidStack6 .B (a :: L') [0, 1] ∧
    ∃ cfg_halt, ((cfg_B (a :: L') [0, 1]) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  have h1 := rule_B_zero (a :: L') [1]
  have h2 := rule_B_succ 0 (bumpHead (bumpHead (a :: L'))) []
  obtain ⟨cfg_halt, h3, hnone⟩ :=
    rule_BR_zero_halt (bumpHead (bumpHead (bumpHead (bumpHead (a :: L')))))
  exact ⟨List.cons_ne_nil _ _, cfg_halt, stepPlus_trans h1 (stepPlus_trans h2 h3), hnone⟩

/-- Multi-step halting preimage in `ValidStack6`: `cfg_BR (a :: L') [0, 2]` steps to
 `cfg_BR (0 :: 0 :: a :: L') [0]` and halts. -/
private theorem validStack6_halt_BR_zero_two (a : ℕ) (L' : List ℕ) :
    ValidStack6 .BR (a :: L') [0, 2] ∧
    ∃ cfg_halt, ((cfg_BR (a :: L') [0, 2]) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  have h1 := rule_BR_zero_add_two 0 (a :: L') []
  obtain ⟨cfg_halt, h2, hnone⟩ := rule_BR_zero_halt (0 :: 0 :: a :: L')
  exact ⟨⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩, cfg_halt, stepPlus_trans h1 h2, hnone⟩

/-- Multi-step halting preimage in `ValidStack6`: `cfg_AR (a :: L') [0, 2]` steps to
 `cfg_BR (0 :: 0 :: a :: L') [0]` and halts. -/
private theorem validStack6_halt_AR_zero_two (a : ℕ) (L' : List ℕ) :
    ValidStack6 .AR (a :: L') [0, 2] ∧
    ∃ cfg_halt, ((cfg_AR (a :: L') [0, 2]) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  have h1 := rule_AR_zero_add_two 0 (a :: L') []
  obtain ⟨cfg_halt, h2, hnone⟩ := rule_BR_zero_halt (0 :: 0 :: a :: L')
  exact ⟨⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩, cfg_halt, stepPlus_trans h1 h2, hnone⟩

/-- Configuration-level step-closed stack invariant for this machine. -/
private def ValidStack6Cfg (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, ValidStack6 m L R ∧ cfg = evalStackCfg1 m L R

private theorem validStack6Cfg_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack6Cfg cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack6Cfg cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, hv, rfl⟩
  rcases validStack6_step_closed m L R hv with ⟨hm, rfl⟩ | ⟨m', L', R', hstep, hv'⟩
  · rcases hm with rfl | rfl
    · obtain ⟨cfg_halt, hhalt, hnone⟩ := rule_BR_zero_halt L
      exact ⟨cfg_halt, hhalt, Or.inr hnone⟩
    · obtain ⟨cfg_halt, hhalt, hnone⟩ := rule_AR_zero_halt L
      exact ⟨cfg_halt, hhalt, Or.inr hnone⟩
  · exact ⟨evalStackCfg1 m' L' R', hstep, Or.inl ⟨m', L', R', hv', rfl⟩⟩

-- ============================================================================
-- Section 9: Structural Non-Surjectivity & Mode Validity Lemmas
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
  refine ⟨[.BR, .D, .AR, .B], by decide, ?_⟩
  intro m; cases m <;> simp

private theorem audit_modes_valid : IsValidStackModes encLeft1 encRight1 evalStackCfg1 := by
  intro m; cases m with
  | BR => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | D => exact ⟨D, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | AR => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | B => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

-- ============================================================================
-- Section 10: Anti-Cheat & Non-Vacuity Witnesses
-- ============================================================================

private theorem audit_stack_nonempty : ∃ cfg, IsInStackSystem1 cfg :=
  ⟨cfg_BR [0] [], .BR, [0], [], rfl⟩

private theorem audit_init_neq_cfg0 : (init ([] : List (Fin 2))) ≠ cfg_BR [0] [] := by
  intro h
  have hq : (init ([] : List (Fin 2))).q = (cfg_BR [0] []).q :=
    congrArg Cfg.q h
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
  Or.inr ⟨.B, .B, 0, id, fun L => bumpHead (bumpHead L), fun s => by cases s <;> simp [bumpHead],
    fun z L R => rule_B_zero L (z :: R)⟩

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

end BusyBeaver.M_1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_HHH0RC
