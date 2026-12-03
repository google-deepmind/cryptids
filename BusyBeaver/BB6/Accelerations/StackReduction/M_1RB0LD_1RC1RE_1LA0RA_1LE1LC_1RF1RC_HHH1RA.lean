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
# Busy Beaver Holdout `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA`.

Bounded-digit RLE unary-binary counter closed under mod-4 `BR` peels
(`rule_BR_add_four_zero`/`one`/`two`/`three`), `rule_B_ones_add_two`, and `rule_C_ones`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_HHH1RA

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 5, 0 => none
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

private def cfg_B (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft1 L, encRight1 R⟩⟩

private def cfg_BR (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft1 L) {{B}}> (encRight1 R)

private def cfg_C (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft1 L, encRight1 R⟩⟩

private def cfg_E (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, encLeft1 L, encRight1 R⟩⟩

private inductive StackMode
  | A
  | B
  | BR
  | C
  | E
  deriving DecidableEq

private def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .A, L, R => cfg_A L R
  | .B, L, R => cfg_B L R
  | .BR, L, R => cfg_BR L R
  | .C, L, R => cfg_C L R
  | .E, L, R => cfg_E L R

private def IsInStackSystem1 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R

-- ============================================================================
-- Section 6B: Complete Local Separator Rules across 5 Modes (`A, B, BR, C, E`)
-- ============================================================================

-- Mode A Rules (2 Rules)

private theorem rule_A_nil (L : List ℕ) :
    (cfg_A L []) [target_tm]⊢⁺ (cfg_B (bumpHead L) []) := by
  unfold cfg_A cfg_B
  rw [encRight_nil]
  execute 1

private theorem rule_A_cons (L R : List ℕ) (d : ℕ) :
    (cfg_A L (d :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead L) (d :: R)) := by
  unfold cfg_A cfg_BR
  rw [encRight_cons d R, Nat.add_comm d 1]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

-- Mode B Rules (4 Rules)

private theorem rule_B_nil (L : List ℕ) :
    (cfg_B L []) [target_tm]⊢⁺ (cfg_C (bumpHead L) []) := by
  unfold cfg_B cfg_C
  rw [encRight_nil]
  execute 1

private theorem rule_B_zero (L R : List ℕ) :
    (cfg_B L (0 :: R)) [target_tm]⊢⁺ (cfg_BR (0 :: bumpHead L) R) := by
  unfold cfg_B cfg_BR
  rw [encLeft_cons 0 (bumpHead L), encRight_cons 0 R]
  cases R with
  | nil =>
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 3
  | cons e R' =>
    rw [encRight_cons e R', Nat.add_comm e 1]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 3

private theorem rule_B_one (L R : List ℕ) :
    (cfg_B L (1 :: R)) [target_tm]⊢⁺ (cfg_B (0 :: bumpHead L) R) := by
  unfold cfg_B
  rw [encLeft_cons 0 (bumpHead L), encRight_cons 1 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 7

private theorem rule_B_add_two (L R : List ℕ) (d : ℕ) :
    (cfg_B L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_BR (0 :: bumpHead L) (d :: R)) := by
  unfold cfg_B cfg_BR
  rw [encLeft_cons 0 (bumpHead L), encRight_cons (d + 2) R]
  have hd : d + 2 + 1 = 3 + d := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 3 d]
  have hd2 : d + 1 = 1 + d := by omega
  rw [encRight_cons d R, hd2, ← listblank_right_pow_add ((encRight1 R).cons 0) 1 d]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 7

-- Mode BR Rules (6 Rules)

private theorem rule_BR_nil (L : List ℕ) :
    (cfg_BR L []) [target_tm]⊢⁺ (cfg_C (bumpHead L) []) := by
  unfold cfg_BR cfg_C
  rw [encRight_nil]
  execute 1

private theorem rule_BR_zero (L R : List ℕ) :
    (cfg_BR L (0 :: R)) [target_tm]⊢⁺ (cfg_E (bumpHead L) R) := by
  unfold cfg_BR cfg_E
  rw [encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

private theorem rule_BR_one (L R : List ℕ) :
    (cfg_BR L (1 :: R)) [target_tm]⊢⁺ (cfg_C (bumpHead (bumpHead L)) R) := by
  unfold cfg_BR cfg_C
  rw [encRight_cons 1 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_BR_two (L R : List ℕ) :
    (cfg_BR L (2 :: R)) [target_tm]⊢⁺ (cfg_BR (0 :: bumpHead (bumpHead L)) R) := by
  unfold cfg_BR
  rw [encLeft_cons 0 (bumpHead (bumpHead L)), encRight_cons 2 R]
  cases R with
  | nil =>
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 4
  | cons e R' =>
    rw [encRight_cons e R', Nat.add_comm e 1]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 4

private theorem rule_BR_three (L R : List ℕ) :
    (cfg_BR L (3 :: R)) [target_tm]⊢⁺ (cfg_B (0 :: bumpHead (bumpHead L)) R) := by
  unfold cfg_BR cfg_B
  rw [encLeft_cons 0 (bumpHead (bumpHead L)), encRight_cons 3 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 8

private theorem rule_BR_add_four (L R : List ℕ) (d : ℕ) :
    (cfg_BR L ((d + 4) :: R)) [target_tm]⊢⁺ (cfg_BR (0 :: bumpHead (bumpHead L)) (d :: R)) := by
  unfold cfg_BR
  rw [encLeft_cons 0 (bumpHead (bumpHead L)), encRight_cons (d + 4) R]
  have hd : d + 4 + 1 = 5 + d := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 5 d]
  have hd2 : d + 1 = 1 + d := by omega
  rw [encRight_cons d R, hd2, ← listblank_right_pow_add ((encRight1 R).cons 0) 1 d]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 8

-- Mode C Rules (5 Rules)

private theorem rule_C_nil (R : List ℕ) :
    (cfg_C [] R) [target_tm]⊢⁺ (cfg_A [] (bumpHead R)) := by
  unfold cfg_C cfg_A
  rw [encLeft_nil]
  execute 1

private theorem rule_C_zero_nil (R : List ℕ) :
    (cfg_C [0] R) [target_tm]⊢⁺ (cfg_BR [2] (bumpHead R)) := by
  unfold cfg_C cfg_BR
  rw [encLeft_cons 0 [], encLeft_nil, encLeft_cons 2 [], encLeft_nil, ← encRight_cons_one R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 6

private theorem rule_C_zero_cons (L R : List ℕ) (c : ℕ) :
    (cfg_C (0 :: c :: L) R) [target_tm]⊢⁺ (cfg_BR (0 :: c :: L) (bumpHead R)) := by
  unfold cfg_C cfg_BR
  rw [encLeft_cons 0 (c :: L), encLeft_cons c L, ← encRight_cons_one R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 6

private theorem rule_C_one (L R : List ℕ) :
    (cfg_C (1 :: L) R) [target_tm]⊢⁺ (cfg_C L (0 :: bumpHead R)) := by
  unfold cfg_C
  rw [encLeft_cons 1 L, encRight_cons 0 (bumpHead R)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

private theorem rule_C_two (L R : List ℕ) :
    (cfg_C (2 :: L) R) [target_tm]⊢⁺ (cfg_B (bumpHead (bumpHead (bumpHead L))) (bumpHead R)) := by
  unfold cfg_C cfg_B
  rw [encLeft_cons 2 L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 9

private theorem rule_C_add_three (L R : List ℕ) (a : ℕ) :
    (cfg_C ((a + 3) :: L) R) [target_tm]⊢⁺ (cfg_B (0 :: a :: L) (bumpHead R)) := by
  unfold cfg_C cfg_B
  rw [encLeft_cons (a + 3) L, encLeft_cons 0 (a :: L), encLeft_cons a L]
  have ha : a + 3 + 1 = (a + 1) + 3 := by omega
  rw [ha, ← listblank_append_pow_add ((encLeft1 L).cons 0) (a + 1) 3]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 9

-- Mode E Rules (6 Rules)

private def cfg_Halt_E (L : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨0, encLeft1 (bumpHead L), default⟩⟩

private theorem rule_E_nil (L : List ℕ) :
    ((cfg_E L []) [target_tm]⊢⁺ (cfg_Halt_E L)) ∧
    (step target_tm (cfg_Halt_E L)).isNone := by
  refine ⟨?_, rfl⟩
  unfold cfg_E cfg_Halt_E
  rw [encRight_nil]
  execute 1

private theorem rule_E_zero (L R : List ℕ) :
    (cfg_E L (0 :: R)) [target_tm]⊢⁺ (cfg_A (bumpHead (bumpHead L)) R) := by
  unfold cfg_E cfg_A
  rw [encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_E_nil_one (R : List ℕ) :
    (cfg_E [] (1 :: R)) [target_tm]⊢⁺ (cfg_C [3] R) := by
  unfold cfg_E cfg_C
  rw [encLeft_nil, encLeft_cons 3 [], encLeft_nil, encRight_cons 1 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 11

private theorem rule_E_cons_one (L R : List ℕ) (a : ℕ) :
    (cfg_E (a :: L) (1 :: R)) [target_tm]⊢⁺ (cfg_C (1 :: a :: L) R) := by
  unfold cfg_E cfg_C
  rw [encLeft_cons 1 (a :: L), encLeft_cons a L, encRight_cons 1 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 11

private theorem rule_E_nil_add_two (R : List ℕ) (d : ℕ) :
    (cfg_E [] ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_B [2] (d :: R)) := by
  unfold cfg_E cfg_B
  rw [encLeft_nil, encLeft_cons 2 [], encLeft_nil, encRight_cons (d + 2) R]
  have hd : d + 2 + 1 = 2 + (d + 1) := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 2 (d + 1), ← encRight_cons d R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 10

private theorem rule_E_cons_add_two (L R : List ℕ) (a d : ℕ) :
    (cfg_E (a :: L) ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_B (0 :: a :: L) (d :: R)) := by
  unfold cfg_E cfg_B
  rw [encLeft_cons 0 (a :: L), encLeft_cons a L, encRight_cons (d + 2) R]
  have hd : d + 2 + 1 = 2 + (d + 1) := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 2 (d + 1), ← encRight_cons d R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 10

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
  have h0 : (init ([] : List (Fin 2))) [target_tm]⊢⁺ cfg_B [0] [] := init_to_cfg_B
  have h1 : (cfg_B [0] []) [target_tm]⊢⁺ cfg_C [1] [] := rule_B_nil [0]
  have h2 : (cfg_C [1] []) [target_tm]⊢⁺ cfg_C [] [0, 0] := rule_C_one [] []
  have h3 : (cfg_C [] [0, 0]) [target_tm]⊢⁺ cfg_A [] [1, 0] := rule_C_nil [0, 0]
  have h4 : (cfg_A [] [1, 0]) [target_tm]⊢⁺ cfg_BR [0] [1, 0] := rule_A_cons [] [0] 1
  refine
    ⟨.BR, [0], [1, 0],
      stepPlus_trans h0 (stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3 h4))), by decide,
        ⟨1, by decide, by decide⟩⟩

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
  Or.inl ⟨.C, .C, 1, id, fun R => 0 :: bumpHead R,
    fun s => by cases s <;> simp [bumpHead],
    fun z L R => rule_C_one (z :: L) R⟩

/-- Multi-step `BR` stride-4 peel contraction (`rule_BR_add_four` applied `k` times):
 `cfg_BR L ((4k + d) :: R) ⊢* cfg_BR ((fun L => 0 :: bumpHead (bumpHead L))^[k] L) (d :: R)`. -/
private theorem rule_BR_add_four_all (L R : List ℕ) (d k : ℕ) :
    (cfg_BR L ((4 * k + d) :: R)) [target_tm]⊢*
    (cfg_BR ((fun L => 0 :: bumpHead (bumpHead L))^[k] L) (d :: R)) := by
  induction k generalizing L with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Function.iterate_zero, id_eq]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_eq : 4 * (k + 1) + d = 4 * k + d + 4 := by omega
    rw [h_eq, Function.iterate_succ_apply]
    exact stepStar_trans (stepPlus_stepStar (rule_BR_add_four L R (4 * k + d)))
      (ih (0 :: bumpHead (bumpHead L)))

/-- Combined stride-4 peel contraction in `cfg_BR`:
 `cfg_BR L ((d + 4 * k + 4) :: R) ⊢⁺ cfg_BR ((fun L =>
   0 :: bumpHead (bumpHead L))^[k] (0 :: bumpHead (bumpHead L))) (d :: R)`. -/
private theorem rule_BR_add_four_all_step (L R : List ℕ) (d k : ℕ) :
    (cfg_BR L ((d + 4 * k + 4) :: R)) [target_tm]⊢⁺
    (cfg_BR ((fun L => 0 :: bumpHead (bumpHead L))^[k] (0 :: bumpHead (bumpHead L))) (d :: R)) := by
  have h_step : (cfg_BR L ((d + 4 * k + 4) :: R)) [target_tm]⊢⁺
      (cfg_BR (0 :: bumpHead (bumpHead L)) ((d + 4 * k) :: R)) :=
    rule_BR_add_four L R (d + 4 * k)
  refine stepPlus_stepStar_stepPlus h_step ?_
  have h2 := rule_BR_add_four_all (0 :: bumpHead (bumpHead L)) R d k
  have h_add : 4 * k + d = d + 4 * k := by omega
  rw [h_add] at h2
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
      exact
        ⟨cfg_BR (bumpHead L) (d :: R'), rule_A_cons L R' d, Or.inl ⟨.BR, bumpHead L, d :: R', rfl⟩⟩
  | B =>
    rcases R with _ | ⟨_ | _ | d, R'⟩
    · exact ⟨cfg_C (bumpHead L) [], rule_B_nil L, Or.inl ⟨.C, bumpHead L, [], rfl⟩⟩
    · exact ⟨cfg_BR (0 :: bumpHead L) R', rule_B_zero L R', Or.inl ⟨.BR, 0 :: bumpHead L, R', rfl⟩⟩
    · exact ⟨cfg_B (0 :: bumpHead L) R', rule_B_one L R', Or.inl ⟨.B, 0 :: bumpHead L, R', rfl⟩⟩
    · exact
        ⟨cfg_BR (0 :: bumpHead L) (d :: R'), rule_B_add_two L R' d, Or.inl
          ⟨.BR, 0 :: bumpHead L, d :: R', rfl⟩⟩
  | BR =>
    rcases R with _ | ⟨_ | _ | _ | _ | d, R'⟩
    · exact ⟨cfg_C (bumpHead L) [], rule_BR_nil L, Or.inl ⟨.C, bumpHead L, [], rfl⟩⟩
    · exact ⟨cfg_E (bumpHead L) R', rule_BR_zero L R', Or.inl ⟨.E, bumpHead L, R', rfl⟩⟩
    · exact
        ⟨cfg_C (bumpHead (bumpHead L)) R', rule_BR_one L R', Or.inl
          ⟨.C, bumpHead (bumpHead L), R', rfl⟩⟩
    · exact
        ⟨cfg_BR (0 :: bumpHead (bumpHead L)) R', rule_BR_two L R', Or.inl
          ⟨.BR, 0 :: bumpHead (bumpHead L), R', rfl⟩⟩
    · exact
        ⟨cfg_B (0 :: bumpHead (bumpHead L)) R', rule_BR_three L R', Or.inl
          ⟨.B, 0 :: bumpHead (bumpHead L), R', rfl⟩⟩
    · exact
        ⟨cfg_BR (0 :: bumpHead (bumpHead L)) (d :: R'), rule_BR_add_four_all_step L R' d 0, Or.inl
          ⟨.BR, 0 :: bumpHead (bumpHead L), d :: R', rfl⟩⟩
  | C =>
    rcases L with _ | ⟨_ | _ | _ | a, L'⟩
    · exact ⟨cfg_A [] (bumpHead R), rule_C_nil R, Or.inl ⟨.A, [], bumpHead R, rfl⟩⟩
    · cases L' with
      | nil =>
        exact ⟨cfg_BR [2] (bumpHead R), rule_C_zero_nil R, Or.inl ⟨.BR, [2], bumpHead R, rfl⟩⟩
      | cons c L'' =>
        exact
          ⟨cfg_BR (0 :: c :: L'') (bumpHead R), rule_C_zero_cons L'' R c, Or.inl
            ⟨.BR, 0 :: c :: L'', bumpHead R, rfl⟩⟩
    · exact ⟨cfg_C L' (0 :: bumpHead R), rule_C_one L' R, Or.inl ⟨.C, L', 0 :: bumpHead R, rfl⟩⟩
    · exact
        ⟨cfg_B (bumpHead (bumpHead (bumpHead L'))) (bumpHead R), rule_C_two L' R, Or.inl
          ⟨.B, bumpHead (bumpHead (bumpHead L')), bumpHead R, rfl⟩⟩
    · exact
        ⟨cfg_B (0 :: a :: L') (bumpHead R), rule_C_add_three L' R a, Or.inl
          ⟨.B, 0 :: a :: L', bumpHead R, rfl⟩⟩
  | E =>
    rcases R with _ | ⟨_ | _ | d, R'⟩
    · obtain ⟨hstep, hnone⟩ := rule_E_nil L
      exact ⟨cfg_Halt_E L, hstep, Or.inr hnone⟩
    · exact
        ⟨cfg_A (bumpHead (bumpHead L)) R', rule_E_zero L R', Or.inl
          ⟨.A, bumpHead (bumpHead L), R', rfl⟩⟩
    · cases L with
      | nil =>
        exact ⟨cfg_C [3] R', rule_E_nil_one R', Or.inl ⟨.C, [3], R', rfl⟩⟩
      | cons a L' =>
        exact ⟨cfg_C (1 :: a :: L') R', rule_E_cons_one L' R' a, Or.inl ⟨.C, 1 :: a :: L', R', rfl⟩⟩
    · cases L with
      | nil =>
        exact ⟨cfg_B [2] (d :: R'), rule_E_nil_add_two R' d, Or.inl ⟨.B, [2], d :: R', rfl⟩⟩
      | cons a L' =>
        exact
          ⟨cfg_B (0 :: a :: L') (d :: R'), rule_E_cons_add_two L' R' a d, Or.inl
            ⟨.B, 0 :: a :: L', d :: R', rfl⟩⟩

-- ============================================================================
-- Section 7: Multi-Step Contractions & Top-Level Audit Theorems
-- ============================================================================

private def stepC1Right : ℕ → List ℕ → List ℕ
  | 0, R => R
  | k + 1, R => stepC1Right k (0 :: bumpHead R)

/-- Multi-block `1`-chain contraction in `cfg_C`:
 `cfg_C (1^k ++ L) R ⊢* cfg_C L (stepC1Right k R)`. -/
private theorem rule_C_ones_all (L R : List ℕ) (k : ℕ) :
    (cfg_C (List.replicate k 1 ++ L) R) [target_tm]⊢*
    (cfg_C L (stepC1Right k R)) := by
  induction k generalizing R with
  | zero =>
    simp only [List.replicate, List.nil_append, stepC1Right]
    exact ⟨0, rfl⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, stepC1Right]
    exact stepStar_trans (stepPlus_stepStar (rule_C_one (List.replicate k 1 ++ L) R)) (ih (0 ::
      bumpHead R))

/-- Multi-block `1`-chain contraction in `cfg_B` (`rule_B_one` applied `k` times):
 `cfg_B L (1^k ++ R) ⊢* cfg_B ((fun L => 0 :: bumpHead L)^[k] L) R`. -/
private theorem rule_B_ones_all (L R : List ℕ) (k : ℕ) :
    (cfg_B L (List.replicate k 1 ++ R)) [target_tm]⊢*
    (cfg_B ((fun L => 0 :: bumpHead L)^[k] L) R) := by
  induction k generalizing L with
  | zero =>
    simp only [List.replicate, List.nil_append, Function.iterate_zero, id_eq]
    exact ⟨0, rfl⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, Function.iterate_succ_apply]
    exact stepStar_trans (stepPlus_stepStar (rule_B_one L (List.replicate k 1 ++ R)))
      (ih (0 :: bumpHead L))

-- ============================================================================
-- Section 7B: Sweep-Then-Exit Contractions & Structural Stack Invariant
-- ============================================================================

/-- Sweep-then-exit across `1^k` in `cfg_C` when `L` is exhausted (`rule_C_ones_nil`):
 `cfg_C (1^k) R ⊢⁺ cfg_A [] (bumpHead (stepC1Right k R))`. -/
private theorem rule_C_ones_nil (R : List ℕ) (k : ℕ) :
    (cfg_C (List.replicate k 1) R) [target_tm]⊢⁺
    (cfg_A [] (bumpHead (stepC1Right k R))) := by
  have h1 := rule_C_ones_all [] R k
  rw [List.append_nil] at h1
  exact stepStar_stepPlus_stepPlus h1 (rule_C_nil (stepC1Right k R))

/-- Sweep-then-exit across `1^k` in `cfg_C` at `2 :: L` (`rule_C_ones_two`):
 `cfg_C (1^k ++ 2 :: L) R ⊢⁺ cfg_B (bumpHead^[3] L) (bumpHead (stepC1Right k R))`. -/
private theorem rule_C_ones_two (L R : List ℕ) (k : ℕ) :
    (cfg_C (List.replicate k 1 ++ 2 :: L) R) [target_tm]⊢⁺
    (cfg_B (bumpHead (bumpHead (bumpHead L))) (bumpHead (stepC1Right k R))) :=
  stepStar_stepPlus_stepPlus (rule_C_ones_all (2 :: L) R k)
    (rule_C_two L (stepC1Right k R))

/-- Sweep-then-exit across `1^k` in `cfg_C` at `(a + 3) :: L` (`rule_C_ones_add_three`):
 `cfg_C (1^k ++ (a + 3) :: L) R ⊢⁺ cfg_B (0 :: a :: L) (bumpHead (stepC1Right k R))`. -/
private theorem rule_C_ones_add_three (L R : List ℕ) (a k : ℕ) :
    (cfg_C (List.replicate k 1 ++ (a + 3) :: L) R) [target_tm]⊢⁺
    (cfg_B (0 :: a :: L) (bumpHead (stepC1Right k R))) :=
  stepStar_stepPlus_stepPlus (rule_C_ones_all ((a + 3) :: L) R k)
    (rule_C_add_three L (stepC1Right k R) a)

/-- Sweep-then-exit across `1^k` in `cfg_B` when `R` is exhausted (`rule_B_ones_nil`):
 `cfg_B L (1^k) ⊢⁺ cfg_C (bumpHead ((fun L => 0 :: bumpHead L)^[k] L)) []`. -/
private theorem rule_B_ones_nil (L : List ℕ) (k : ℕ) :
    (cfg_B L (List.replicate k 1)) [target_tm]⊢⁺
    (cfg_C (bumpHead ((fun L => 0 :: bumpHead L)^[k] L)) []) := by
  have h1 := rule_B_ones_all L [] k
  rw [List.append_nil] at h1
  exact stepStar_stepPlus_stepPlus h1 (rule_B_nil ((fun L => 0 :: bumpHead L)^[k] L))

/-- Sweep-then-exit across `1^k` in `cfg_B` at `0 :: R` (`rule_B_ones_zero`):
 `cfg_B L (1^k ++ 0 :: R) ⊢⁺ cfg_BR (0 :: bumpHead ((fun L => 0 :: bumpHead L)^[k] L)) R`. -/
private theorem rule_B_ones_zero (L R : List ℕ) (k : ℕ) :
    (cfg_B L (List.replicate k 1 ++ 0 :: R)) [target_tm]⊢⁺
    (cfg_BR (0 :: bumpHead ((fun L => 0 :: bumpHead L)^[k] L)) R) :=
  stepStar_stepPlus_stepPlus (rule_B_ones_all L (0 :: R) k)
    (rule_B_zero ((fun L => 0 :: bumpHead L)^[k] L) R)

/-- Stride-4 peel in `cfg_BR` down to residue `0` (`rule_BR_add_four_zero`):
 `cfg_BR L ((4k) :: R) ⊢⁺ cfg_E (bumpHead ((fun L => 0 :: bumpHead (bumpHead L))^[k] L)) R`. -/
private theorem rule_BR_add_four_zero (L R : List ℕ) (k : ℕ) :
    (cfg_BR L ((4 * k) :: R)) [target_tm]⊢⁺
    (cfg_E (bumpHead ((fun L => 0 :: bumpHead (bumpHead L))^[k] L)) R) := by
  have h1 := rule_BR_add_four_all L R 0 k
  rw [Nat.add_zero] at h1
  exact stepStar_stepPlus_stepPlus h1
    (rule_BR_zero ((fun L => 0 :: bumpHead (bumpHead L))^[k] L) R)

/-- Stride-4 peel in `cfg_BR` down to residue `1` (`rule_BR_add_four_one`):
 `cfg_BR L ((4k + 1) :: R) ⊢⁺ cfg_C (bumpHead^[2] ((fun L =>
   0 :: bumpHead (bumpHead L))^[k] L)) R`. -/
private theorem rule_BR_add_four_one (L R : List ℕ) (k : ℕ) :
    (cfg_BR L ((4 * k + 1) :: R)) [target_tm]⊢⁺
    (cfg_C (bumpHead (bumpHead ((fun L => 0 :: bumpHead (bumpHead L))^[k] L))) R) :=
  stepStar_stepPlus_stepPlus (rule_BR_add_four_all L R 1 k)
    (rule_BR_one ((fun L => 0 :: bumpHead (bumpHead L))^[k] L) R)

private theorem bumpHead_ne_nil (s : List ℕ) : bumpHead s ≠ [] := by
  cases s <;> simp [bumpHead]

/-- Structural stack invariant for :
 - In `.B` and `.BR`, `L ≠ []` unconditionally.
 - In `.A` and `.C`, `L ≠ [] ∨ R ≠ []` unconditionally.
 - In `.E`, `L ≠ [] ∧ R ≠ []` (every entry to `.E` is via `rule_BR_zero`, which pushes
 `bumpHead L ≠ []` onto `L`, unconditionally eliminating the dead boundary rules
 `rule_E_nil_one` and `rule_E_nil_add_two`; and `R ≠ []` eliminates the sole halting
 branch `rule_E_nil`). -/
@[simp] private def ValidStack212 : StackMode → List ℕ → List ℕ → Prop
  | .A, L, R => L ≠ [] ∨ R ≠ []
  | .B, L, _ => L ≠ []
  | .BR, L, _ => L ≠ []
  | .C, L, R => L ≠ [] ∨ R ≠ []
  | .E, L, R => L ≠ [] ∧ R ≠ []

/-- Pair-stack (`List (ℕ × ℕ)`) lift of `ValidStack212`. -/
private def ValidStack212Pair (m : StackMode) (L R : List (ℕ × ℕ)) : Prop :=
  ValidStack212 m (L.map Prod.fst) (R.map Prod.fst)

private theorem validStack212_init : ValidStack212 .B [0] [] := by simp

/-- `ValidStack212` rules out the sole halting configuration `cfg_E L []` (`rule_E_nil`). -/
private theorem validStack212_no_E_halt (L : List ℕ) (h : ValidStack212 .E L []) : False :=
  h.2 rfl

/-- `ValidStack212` unconditionally rules out `L = []` in Mode `E` (`rule_E_nil_one` and
 `rule_E_nil_add_two`). -/
private theorem validStack212_no_E_left_nil (R : List ℕ) (h : ValidStack212 .E [] R) : False :=
  h.1 rfl

/-- `ValidStack212` is preserved across all transitions of whenever
 `rule_BR_zero` is not taken on a singleton `[0]` (`m = .BR → R ≠ [0]`). -/
private theorem validStack212_closed (m : StackMode) (L R : List ℕ)
    (hv : ValidStack212 m L R) (h_not_br_zero_only : m = .BR → R ≠ [0]) :
    ∃ m' L' R', ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack212 m' L' R' := by
  cases m with
  | A =>
    cases R with
    | nil =>
      exact ⟨.B, bumpHead L, [], rule_A_nil L, bumpHead_ne_nil L⟩
    | cons d R' =>
      exact ⟨.BR, bumpHead L, d :: R', rule_A_cons L R' d, bumpHead_ne_nil L⟩
  | B =>
    rcases R with _ | ⟨_ | _ | d, R'⟩
    · exact ⟨.C, bumpHead L, [], rule_B_nil L, Or.inl (bumpHead_ne_nil L)⟩
    · exact ⟨.BR, 0 :: bumpHead L, R', rule_B_zero L R', by simp⟩
    · exact ⟨.B, 0 :: bumpHead L, R', rule_B_one L R', by simp⟩
    · exact ⟨.BR, 0 :: bumpHead L, d :: R', rule_B_add_two L R' d, by simp⟩
  | BR =>
    rcases R with _ | ⟨_ | _ | _ | _ | d, R'⟩
    · exact ⟨.C, bumpHead L, [], rule_BR_nil L, Or.inl (bumpHead_ne_nil L)⟩
    · cases R' with
      | nil => exact False.elim (h_not_br_zero_only rfl rfl)
      | cons e R'' =>
        exact ⟨.E, bumpHead L, e :: R'', rule_BR_zero L (e :: R''),
          ⟨bumpHead_ne_nil L, by simp⟩⟩
    · exact ⟨.C, bumpHead (bumpHead L), R', rule_BR_one L R',
        Or.inl (bumpHead_ne_nil (bumpHead L))⟩
    · exact ⟨.BR, 0 :: bumpHead (bumpHead L), R', rule_BR_two L R', by simp⟩
    · exact ⟨.B, 0 :: bumpHead (bumpHead L), R', rule_BR_three L R', by simp⟩
    · exact ⟨.BR, 0 :: bumpHead (bumpHead L), d :: R', rule_BR_add_four L R' d, by simp⟩
  | C =>
    rcases L with _ | ⟨_ | _ | _ | a, L'⟩
    · exact ⟨.A, [], bumpHead R, rule_C_nil R, Or.inr (bumpHead_ne_nil R)⟩
    · cases L' with
      | nil =>
        exact ⟨.BR, [2], bumpHead R, rule_C_zero_nil R, by simp⟩
      | cons c L'' =>
        exact ⟨.BR, 0 :: c :: L'', bumpHead R, rule_C_zero_cons L'' R c, by simp⟩
    · exact ⟨.C, L', 0 :: bumpHead R, rule_C_one L' R, Or.inr (by simp)⟩
    · exact ⟨.B, bumpHead (bumpHead (bumpHead L')), bumpHead R, rule_C_two L' R,
        bumpHead_ne_nil (bumpHead (bumpHead L'))⟩
    · exact ⟨.B, 0 :: a :: L', bumpHead R, rule_C_add_three L' R a, by simp⟩
  | E =>
    rcases R with _ | ⟨_ | _ | d, R'⟩
    · exact False.elim (hv.2 rfl)
    · exact ⟨.A, bumpHead (bumpHead L), R', rule_E_zero L R',
        Or.inl (bumpHead_ne_nil (bumpHead L))⟩
    · cases L with
      | nil => exact False.elim (hv.1 rfl)
      | cons a L' =>
        exact ⟨.C, 1 :: a :: L', R', rule_E_cons_one L' R' a, Or.inl (by simp)⟩
    · cases L with
      | nil => exact False.elim (hv.1 rfl)
      | cons a L' =>
        exact ⟨.B, 0 :: a :: L', d :: R', rule_E_cons_add_two L' R' a d, by simp⟩

-- ============================================================================
-- Section 7C: Complete Mod-4 BR Peels & Mode-E/C/B Contractions
-- ============================================================================

/-- Stride-4 peel in `cfg_BR` down to residue `2` (`rule_BR_add_four_two`):
 `cfg_BR L ((4k + 2) :: R) ⊢⁺ cfg_BR (0 :: bumpHead (bumpHead ((fun L =>
   0 :: bumpHead (bumpHead L))^[k] L))) R`. -/
private theorem rule_BR_add_four_two (L R : List ℕ) (k : ℕ) :
    (cfg_BR L ((4 * k + 2) :: R)) [target_tm]⊢⁺
    (cfg_BR (0 :: bumpHead (bumpHead ((fun L => 0 :: bumpHead (bumpHead L))^[k] L))) R) :=
  stepStar_stepPlus_stepPlus (rule_BR_add_four_all L R 2 k)
    (rule_BR_two ((fun L => 0 :: bumpHead (bumpHead L))^[k] L) R)

/-- Stride-4 peel in `cfg_BR` down to residue `3` (`rule_BR_add_four_three`):
 `cfg_BR L ((4k + 3) :: R) ⊢⁺ cfg_B (0 :: bumpHead (bumpHead ((fun L =>
   0 :: bumpHead (bumpHead L))^[k] L))) R`. -/
private theorem rule_BR_add_four_three (L R : List ℕ) (k : ℕ) :
    (cfg_BR L ((4 * k + 3) :: R)) [target_tm]⊢⁺
    (cfg_B (0 :: bumpHead (bumpHead ((fun L => 0 :: bumpHead (bumpHead L))^[k] L))) R) :=
  stepStar_stepPlus_stepPlus (rule_BR_add_four_all L R 3 k)
    (rule_BR_three ((fun L => 0 :: bumpHead (bumpHead L))^[k] L) R)

/-- Sweep-then-exit across `1^k` in `cfg_B` at `(d + 2) :: R` (`rule_B_ones_add_two`):
 `cfg_B L (1^k ++ (d + 2) :: R) ⊢⁺ cfg_BR (0 :: bumpHead ((fun L =>
   0 :: bumpHead L)^[k] L)) (d :: R)`. -/
private theorem rule_B_ones_add_two (L R : List ℕ) (d k : ℕ) :
    (cfg_B L (List.replicate k 1 ++ (d + 2) :: R)) [target_tm]⊢⁺
    (cfg_BR (0 :: bumpHead ((fun L => 0 :: bumpHead L)^[k] L)) (d :: R)) :=
  stepStar_stepPlus_stepPlus (rule_B_ones_all L ((d + 2) :: R) k)
    (rule_B_add_two ((fun L => 0 :: bumpHead L)^[k] L) R d)

/-- Sweep-then-exit across `1^k` in `cfg_C` at a trailing `[0]` (`rule_C_ones_zero_nil`):
 `cfg_C (1^k ++ [0]) R ⊢⁺ cfg_BR [2] (bumpHead (stepC1Right k R))`. -/
private theorem rule_C_ones_zero_nil (R : List ℕ) (k : ℕ) :
    (cfg_C (List.replicate k 1 ++ [0]) R) [target_tm]⊢⁺
    (cfg_BR [2] (bumpHead (stepC1Right k R))) :=
  stepStar_stepPlus_stepPlus (rule_C_ones_all [0] R k)
    (rule_C_zero_nil (stepC1Right k R))

/-- Sweep-then-exit across `1^k` in `cfg_C` at `0 :: c :: L` (`rule_C_ones_zero_cons`):
 `cfg_C (1^k ++ 0 :: c :: L) R ⊢⁺ cfg_BR (0 :: c :: L) (bumpHead (stepC1Right k R))`. -/
private theorem rule_C_ones_zero_cons (L R : List ℕ) (c k : ℕ) :
    (cfg_C (List.replicate k 1 ++ 0 :: c :: L) R) [target_tm]⊢⁺
    (cfg_BR (0 :: c :: L) (bumpHead (stepC1Right k R))) :=
  stepStar_stepPlus_stepPlus (rule_C_ones_all (0 :: c :: L) R k)
    (rule_C_zero_cons L (stepC1Right k R) c)

/-- Non-emptiness of `stepC1Right k R` whenever `k > 0` or `R ≠ []`. -/
private theorem stepC1Right_ne_nil (k : ℕ) (R : List ℕ) (h : k > 0 ∨ R ≠ []) :
    stepC1Right k R ≠ [] := by
  induction k generalizing R with
  | zero =>
    rcases h with h0 | hR
    · omega
    · exact hR
  | succ k ih =>
    exact ih (0 :: bumpHead R) (Or.inr (by simp))

/-- 2-step `E -> C -> C` contraction when `R = 1 :: R'` and `L = a :: L'`:
 absorbs `1` from `R` and immediately peels the pushed `1` on `L`:
 `cfg_E (a :: L) (1 :: R) ⊢⁺ cfg_C (a :: L) (0 :: bumpHead R)`. -/
private theorem e_cons_one_to_C (L R : List ℕ) (a : ℕ) :
    (cfg_E (a :: L) (1 :: R)) [target_tm]⊢⁺
    (cfg_C (a :: L) (0 :: bumpHead R)) :=
  stepPlus_trans (rule_E_cons_one L R a) (rule_C_one (a :: L) R)

/-- Multi-block `E -> C` `1`-chain sweep when `L = 1^(k + 1) ++ L'` and `R = 1 :: R'`:
 `cfg_E (1^(k + 1) ++ L) (1 :: R) ⊢⁺ cfg_C L (stepC1Right (k + 2) R)`. -/
private theorem e_ones_cons_one_to_C (L R : List ℕ) (k : ℕ) :
    (cfg_E (List.replicate (k + 1) 1 ++ L) (1 :: R)) [target_tm]⊢⁺
    (cfg_C L (stepC1Right (k + 2) R)) := by
  rw [List.replicate_succ, List.cons_append]
  refine stepPlus_stepStar_stepPlus
    (rule_E_cons_one (List.replicate k 1 ++ L) R 1) ?_
  have h := rule_C_ones_all L R (k + 2)
  rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append] at h
  exact h

/-- 2-step `E -> A -> BR` contraction when `R = 0 :: d :: R'`:
 `cfg_E L (0 :: d :: R) ⊢⁺ cfg_BR (bumpHead (bumpHead (bumpHead L))) (d :: R)`. -/
private theorem e_zero_to_BR_cons (L R : List ℕ) (d : ℕ) :
    (cfg_E L (0 :: d :: R)) [target_tm]⊢⁺
    (cfg_BR (bumpHead (bumpHead (bumpHead L))) (d :: R)) :=
  stepPlus_trans (rule_E_zero L (d :: R)) (rule_A_cons (bumpHead (bumpHead L)) R d)

/-- Concrete halting turnaround counterexample for `ValidStack212`:
 `cfg_E [0] [1, 0]` satisfies `ValidStack212` (with `1`-chain + `0`-tail stacks),
 yet reaches `cfg_BR [0, 1, 1] [0]` via `rule_B_add_two` and halts in 8 macro-steps. -/
private theorem counterexample_E_0_10_halts :
    ValidStack212 .E [0] [1, 0] ∧
    ((cfg_E [0] [1, 0]) [target_tm]⊢⁺ (cfg_Halt_E [1, 1, 1])) ∧
    (step target_tm (cfg_Halt_E [1, 1, 1])).isNone := by
  refine ⟨⟨by simp, by simp⟩, ?_, (rule_E_nil [1, 1, 1]).2⟩
  refine stepPlus_trans (rule_E_cons_one [] [0] 0) ?_
  refine stepPlus_trans (rule_C_one [0] [0]) ?_
  refine stepPlus_trans (rule_C_zero_nil [0, 1]) ?_
  refine stepPlus_trans (rule_BR_one [2] [1]) ?_
  refine stepPlus_trans (rule_C_add_three [] [1] 1) ?_
  refine stepPlus_trans (rule_B_add_two [0, 1] [] 0) ?_
  exact stepPlus_trans (rule_BR_zero [0, 1, 1] []) (rule_E_nil [1, 1, 1]).1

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
  refine ⟨[.A, .B, .BR, .C, .E], by decide, ?_⟩
  intro m; cases m <;> simp

private theorem audit_modes_valid : IsValidStackModes encLeft1 encRight1 evalStackCfg1 := by
  intro m; cases m with
  | A => exact ⟨A, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | B => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | BR => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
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

end BusyBeaver.M_1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_HHH1RA
