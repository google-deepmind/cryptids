/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB`.

Mirrored E1 sibling of `1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC` with 1-step closed
mode invariant `Inv419` and mod-4 right-stack drain contractions (`br0_mod4_step`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LBHHH_0LB1RB

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 1 => none
  | 5, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 1, Stmt.write 1 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack

-- Transported from the E1 sibling `1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC` :
-- state map sibling→anchor {'A': 'E', 'B': 'C', 'C': 'D', 'D': 'A', 'E': 'B', 'F': 'F'}, mirror =
-- true.
-- Same closed pair-stack family; only the blank-tape entry helper is new (1 steps).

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

private theorem listblank_append_left_assoc (l₁ l₂ : List Γ) (s : ListBlank Γ) :
    (l₁ ++ l₂) +> s = l₁ +> (l₂ +> s) := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, ListBlank.append, ih]

-- ============================================================================

-- ============================================================================

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a,
    b) :: L =>
      (encRight L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d,
    b) :: R =>
      (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 3)) +> encLeft R)

@[simp] private theorem encRight_nil : encRight [] = default := rfl

@[simp] private theorem encRight_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a,
      b) :: L) = (encRight L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl

@[simp] private theorem encLeft_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 3)) +> encLeft R) := rfl

private theorem encRight_zero (b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((0, b) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encRight L := by
  simp [encRight_cons, Nat.mod_one]

private theorem encRight_d0_s0 (L : List (ℕ × ℕ)) :
    encRight ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encRight L := rfl

private theorem encRight_d1_s0 (L : List (ℕ × ℕ)) :
    encRight ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight L := rfl

private theorem encRight_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a + 1, b) :: L) = (1 : Fin 2) >> encRight ((a, b) :: L) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_left_assoc]
  rfl

private theorem encLeft_mod3 (a b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((a, b) :: R) = encLeft ((a, b % 3) :: R) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encLeft_d0_s0 (R : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft R := rfl

private theorem encLeft_d0_s1 (R : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft R := rfl

private theorem encLeft_d0_s2 (R : List (ℕ × ℕ)) :
    encLeft ((0,
      2) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft R := rfl

private theorem encLeft_succ (a b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: R) = (1 : Fin 2) >> encLeft ((a, b) :: R) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_left_assoc]
  rfl


@[simp] private theorem encRight_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight L = encRight (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead, encRight]
  · exact (encRight_succ a b L').symm

@[simp] private theorem encLeft_cons_one (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft R = encLeft (bumpHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [bumpHead, encLeft]
  · exact (encLeft_succ d b R').symm

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encRight_nil, encLeft_nil, encRight_cons_one, encLeft_cons_one,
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

private def cfg_BR0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) {{B}}> (encRight L)

private def cfg_E00 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, encLeft R, encRight L⟩⟩

private def cfg_B10 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft R, [0] +> encRight L⟩⟩

private inductive StackMode
  | BR0
  | E00
  | B10
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .BR0, L, R => cfg_BR0 R L
  | .E00, L, R => cfg_E00 R L
  | .B10, L, R => cfg_B10 R L

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================

-- Mode Closure Lemmas

-- ============================================================================

private def push02 (R : List (ℕ × ℕ)) : List (ℕ × ℕ) := (0, 2) :: R

private theorem br0_peel_step (L3 R : List (ℕ × ℕ)) (a24 b2 : ℕ) :
    ((cfg_BR0 (((((a24 + 1) + 1) + 1) + 1 + 1, b2) :: L3) R) [target_tm]⊢⁺
     cfg_BR0 ((a24 + 1, b2) :: L3) (push02 R)) := by
  unfold cfg_BR0 push02
  rw [encRight_succ ((((a24 + 1) + 1) + 1) + 1) b2 L3, encRight_succ (((a24 + 1) + 1) + 1) b2 L3,
    encRight_succ ((a24 + 1) + 1) b2 L3, encRight_succ (a24 + 1) b2 L3, encRight_succ a24 b2 L3,
      encLeft_d0_s2 R]
  execute 4

private theorem br0_peel_all (L3 R : List (ℕ × ℕ)) (a24 b2 k : ℕ) :
    ((cfg_BR0 ((a24 + 1 + 4 * k, b2) :: L3) R) [target_tm]⊢* cfg_BR0 ((a24 + 1,
      b2) :: L3) (push02^[k] R)) := by
  induction k generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have hstep : ((cfg_BR0 ((a24 + 1 + 4 * (k + 1), b2) :: L3) R) [target_tm]⊢⁺
                  cfg_BR0 ((a24 + 1 + 4 * k, b2) :: L3) (push02 R)) := by
      have h1 : a24 + 1 + 4 * (k + 1) = ((((a24 + 4 * k) + 1) + 1) + 1) + 1 + 1 := by omega
      have h2 : a24 + 1 + 4 * k = (a24 + 4 * k) + 1 := by omega
      rw [h1, h2]
      exact br0_peel_step L3 R (a24 + 4 * k) b2
    have hrest := ih (push02 R)
    have hcomb := stepPlus_stepStar (stepPlus_stepStar_stepPlus hstep hrest)
    rw [Function.iterate_succ]
    exact hcomb

private theorem br0_peel_all_step (L3 R : List (ℕ × ℕ)) (a24 b2 k : ℕ) :
    ((cfg_BR0 ((a24 + 1 + 4 * (k + 1), b2) :: L3) R) [target_tm]⊢⁺ cfg_BR0 ((a24 + 1,
      b2) :: L3) (push02^[k] (push02 R))) := by
  have hstep : ((cfg_BR0 ((a24 + 1 + 4 * (k + 1), b2) :: L3) R) [target_tm]⊢⁺
                cfg_BR0 ((a24 + 1 + 4 * k, b2) :: L3) (push02 R)) := by
    have h1 : a24 + 1 + 4 * (k + 1) = ((((a24 + 4 * k + 1) + 1) + 1) + 1) + 1 := by omega
    have h2 : a24 + 1 + 4 * k = a24 + 4 * k + 1 := by omega
    rw [h1, h2]
    exact br0_peel_step L3 R (a24 + 4 * k) b2
  have hrest := br0_peel_all L3 (push02 R) a24 b2 k
  exact stepPlus_stepStar_stepPlus hstep hrest

private theorem mode_BR0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a5, b6⟩, R7⟩
    · refine ⟨cfg_BR0 [(1, 0)] [(0, 0)], ?_, Or.inl ⟨.BR0, [(0, 0)], [(1, 0)], rfl⟩⟩
      unfold cfg_BR0
      rw [encRight_d1_s0 [], encLeft_d0_s0 []]
      execute 3
    · rcases a5 with _ | a8
      · rcases mod3_cases b6 with hb9_0 | hb9_1 | hb9_2
        · rcases R7 with _ | ⟨⟨a10, b11⟩, R12⟩
          · refine ⟨cfg_E00 [(0, 0), (0, 0)] [], ?_, Or.inl ⟨.E00, [], [(0, 0), (0, 0)], rfl⟩⟩
            unfold cfg_BR0 cfg_E00
            rw [encLeft_mod3 0 b6 [], hb9_0, encLeft_d0_s0 [], encRight_d0_s0 [(0, 0)],
              encRight_d0_s0 []]
            execute 3
          · rcases a10 with _ | a13
            · rcases mod3_cases b11 with hb14_0 | hb14_1 | hb14_2
              · refine
                  ⟨⟨some E,
                    ⟨1, (0 : Fin 2) >> encLeft R12,
                      (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default⟩⟩, ?_, Or.inr rfl⟩
                unfold cfg_BR0
                rw [encLeft_mod3 0 b6 (((0), b11) :: R12), hb9_0, encLeft_d0_s0 (((0), b11) :: R12),
                  encLeft_mod3 0 b11 R12, hb14_0, encLeft_d0_s0 R12]
                execute 3
              · refine
                  ⟨⟨some E,
                    ⟨1, (0 : Fin 2) >> (0 : Fin 2) >> encLeft R12,
                      (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default⟩⟩, ?_, Or.inr rfl⟩
                unfold cfg_BR0
                rw [encLeft_mod3 0 b6 (((0), b11) :: R12), hb9_0, encLeft_d0_s0 (((0), b11) :: R12),
                  encLeft_mod3 0 b11 R12, hb14_1, encLeft_d0_s1 R12]
                execute 3
              · refine
                  ⟨⟨some E,
                    ⟨1, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft R12,
                      (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default⟩⟩, ?_, Or.inr rfl⟩
                unfold cfg_BR0
                rw [encLeft_mod3 0 b6 (((0), b11) :: R12), hb9_0, encLeft_d0_s0 (((0), b11) :: R12),
                  encLeft_mod3 0 b11 R12, hb14_2, encLeft_d0_s2 R12]
                execute 3
            · refine
                ⟨⟨some E,
                  ⟨1, encLeft ((a13, b11) :: R12),
                    (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default⟩⟩, ?_, Or.inr rfl⟩
              unfold cfg_BR0
              rw [encLeft_mod3 0 b6 (((a13 + 1), b11) :: R12),
                hb9_0, encLeft_d0_s0 (((a13 + 1), b11) :: R12), encLeft_succ a13 b11 R12]
              execute 3
        · refine ⟨cfg_E00 [(0, 0), (0, 0)] R7, ?_, Or.inl ⟨.E00, R7, [(0, 0), (0, 0)], rfl⟩⟩
          unfold cfg_BR0 cfg_E00
          rw [encLeft_mod3 0 b6 R7, hb9_1, encLeft_d0_s1 R7, encRight_d0_s0 [(0, 0)],
            encRight_d0_s0 []]
          execute 3
        · refine ⟨cfg_B10 [(0, 0), (0, 0)] R7, ?_, Or.inl ⟨.B10, R7, [(0, 0), (0, 0)], rfl⟩⟩
          unfold cfg_BR0 cfg_B10
          rw [encLeft_mod3 0 b6 R7, hb9_2, encLeft_d0_s2 R7, encRight_d0_s0 [(0, 0)],
            encRight_d0_s0 []]
          execute 4
      · rcases a8 with _ | a15
        · rcases mod3_cases b6 with hb16_0 | hb16_1 | hb16_2
          · refine ⟨cfg_BR0 [(0, 0)] ((0, 1) :: R7), ?_, Or.inl ⟨.BR0, (0, 1) :: R7, [(0, 0)], rfl⟩⟩
            unfold cfg_BR0
            rw [encLeft_succ 0 b6 R7, encLeft_mod3 0 b6 R7, hb16_0, encLeft_d0_s0 R7,
              encRight_d0_s0 [], encLeft_d0_s1 R7]
            execute 4
          · refine ⟨cfg_BR0 [(0, 0)] ((0, 2) :: R7), ?_, Or.inl ⟨.BR0, (0, 2) :: R7, [(0, 0)], rfl⟩⟩
            unfold cfg_BR0
            rw [encLeft_succ 0 b6 R7, encLeft_mod3 0 b6 R7, hb16_1, encLeft_d0_s1 R7,
              encRight_d0_s0 [], encLeft_d0_s2 R7]
            execute 4
          · refine
              ⟨cfg_BR0 [(1, 0), (1, 0)] ((0, 0) :: R7), ?_, Or.inl
                ⟨.BR0, (0, 0) :: R7, [(1, 0), (1, 0)], rfl⟩⟩
            unfold cfg_BR0
            rw [encLeft_succ 0 b6 R7, encLeft_mod3 0 b6 R7, hb16_2, encLeft_d0_s2 R7,
              encRight_d1_s0 [(1, 0)], encRight_d1_s0 [], encLeft_d0_s0 R7]
            execute 13
        · refine
            ⟨cfg_BR0 [(0, 0)] ((0, 0) :: (a15, b6) :: R7), ?_, Or.inl
              ⟨.BR0, (0, 0) :: (a15, b6) :: R7, [(0, 0)], rfl⟩⟩
          unfold cfg_BR0
          rw [encLeft_succ (a15 + 1) b6 R7, encLeft_succ a15 b6 R7, encRight_d0_s0 [],
            encLeft_d0_s0 ((a15, b6) :: R7)]
          execute 4
  · rcases a1 with _ | a4
    · refine ⟨cfg_E00 (bumpHead L3) R, ?_, Or.inl ⟨.E00, R, bumpHead L3, rfl⟩⟩
      unfold cfg_BR0 cfg_E00
      rw [encRight_zero b2 L3, ← encRight_cons_one L3]
      execute 2
    · rcases a4 with _ | a17
      · rcases L3 with _ | ⟨⟨a18, b19⟩, L20⟩
        · refine ⟨cfg_B10 [] ((0, 1) :: R), ?_, Or.inl ⟨.B10, (0, 1) :: R, [], rfl⟩⟩
          unfold cfg_BR0 cfg_B10
          rw [encRight_succ 0 b2 [], encRight_zero b2 [], encLeft_d0_s1 R]
          execute 3
        · rcases a18 with _ | a21
          · refine
              ⟨cfg_BR0 ((0, 0) :: L20) ((0, 1) :: R), ?_, Or.inl
                ⟨.BR0, (0, 1) :: R, (0, 0) :: L20, rfl⟩⟩
            unfold cfg_BR0
            rw [encRight_succ 0 b2 (((0), b19) :: L20), encRight_zero b2 (((0), b19) :: L20),
              encRight_zero b19 L20, encRight_d0_s0 L20, encLeft_d0_s1 R]
            execute 3
          · refine
              ⟨cfg_BR0 ((a21 + 1, b19) :: L20) ((0, 1) :: R), ?_, Or.inl
                ⟨.BR0, (0, 1) :: R, (a21 + 1, b19) :: L20, rfl⟩⟩
            unfold cfg_BR0
            rw [encRight_succ 0 b2 (((a21 + 1), b19) :: L20),
              encRight_zero b2 (((a21 + 1), b19) :: L20), encRight_succ a21 b19 L20,
                encLeft_d0_s1 R]
            execute 3
      · rcases a17 with _ | a22
        · refine
            ⟨cfg_BR0 ((1, 0) :: L3) (bumpHead R), ?_, Or.inl ⟨.BR0, bumpHead R, (1, 0) :: L3, rfl⟩⟩
          unfold cfg_BR0
          rw [encRight_succ ((0) + 1) b2 L3, encRight_succ 0 b2 L3, encRight_zero b2 L3,
            encRight_d1_s0 L3, ← encLeft_cons_one R]
          execute 7
        · rcases a22 with _ | a23
          · refine
              ⟨cfg_B10 ((0, 0) :: (bumpHead L3)) R, ?_, Or.inl
                ⟨.B10, R, (0, 0) :: (bumpHead L3), rfl⟩⟩
            unfold cfg_BR0 cfg_B10
            rw [encRight_succ (((0) + 1) + 1) b2 L3, encRight_succ ((0) + 1) b2 L3,
              encRight_succ 0 b2 L3, encRight_zero b2 L3, encRight_d0_s0 (bumpHead L3),
                ← encRight_cons_one L3]
            execute 8
          · rcases a23 with _ | a24
            · refine
                ⟨cfg_BR0 ((0, 0) :: L3) ((0, 2) :: R), ?_, Or.inl
                  ⟨.BR0, (0, 2) :: R, (0, 0) :: L3, rfl⟩⟩
              unfold cfg_BR0
              rw [encRight_succ ((((0) + 1) + 1) + 1) b2 L3, encRight_succ (((0) + 1) + 1) b2 L3,
                encRight_succ ((0) + 1) b2 L3, encRight_succ 0 b2 L3, encRight_zero b2 L3,
                  encRight_d0_s0 L3, encLeft_d0_s2 R]
              execute 4
            · refine
                ⟨cfg_BR0 ((a24 + 1, b2) :: L3) ((0, 2) :: R), br0_peel_all_step L3 R a24 b2 0,
                  Or.inl ⟨.BR0, (0, 2) :: R, (a24 + 1, b2) :: L3, rfl⟩⟩

private theorem mode_E00_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_E00 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_B10 L [], ?_, Or.inl ⟨.B10, [], L, rfl⟩⟩
    unfold cfg_E00 cfg_B10
    execute 1
  · rcases a1 with _ | a4
    · rcases mod3_cases b2 with hb5_0 | hb5_1 | hb5_2
      · refine ⟨cfg_B10 (bumpHead L) R3, ?_, Or.inl ⟨.B10, R3, bumpHead L, rfl⟩⟩
        unfold cfg_E00 cfg_B10
        rw [encLeft_mod3 0 b2 R3, hb5_0, encLeft_d0_s0 R3, ← encRight_cons_one L]
        execute 4
      · rcases R3 with _ | ⟨⟨a6, b7⟩, R8⟩
        · refine
            ⟨cfg_BR0 ((1, 0) :: (bumpHead L)) [(0, 0)], ?_, Or.inl
              ⟨.BR0, [(0, 0)], (1, 0) :: (bumpHead L), rfl⟩⟩
          unfold cfg_E00 cfg_BR0
          rw [encLeft_mod3 0 b2 [], hb5_1, encLeft_d0_s1 [], encRight_d1_s0 (bumpHead L),
            ← encRight_cons_one L, encLeft_d0_s0 []]
          execute 7
        · rcases a6 with _ | a9
          · rcases mod3_cases b7 with hb10_0 | hb10_1 | hb10_2
            · refine
                ⟨cfg_BR0 ((0, 0) :: (bumpHead L)) ((0, 1) :: R8), ?_, Or.inl
                  ⟨.BR0, (0, 1) :: R8, (0, 0) :: (bumpHead L), rfl⟩⟩
              unfold cfg_E00 cfg_BR0
              rw [encLeft_mod3 0 b2 (((0), b7) :: R8), hb5_1, encLeft_d0_s1 (((0), b7) :: R8),
                encLeft_mod3 0 b7 R8, hb10_0, encLeft_d0_s0 R8, encRight_d0_s0 (bumpHead L),
                  ← encRight_cons_one L, encLeft_d0_s1 R8]
              execute 8
            · refine
                ⟨cfg_BR0 ((0, 0) :: (bumpHead L)) ((0, 2) :: R8), ?_, Or.inl
                  ⟨.BR0, (0, 2) :: R8, (0, 0) :: (bumpHead L), rfl⟩⟩
              unfold cfg_E00 cfg_BR0
              rw [encLeft_mod3 0 b2 (((0), b7) :: R8), hb5_1, encLeft_d0_s1 (((0), b7) :: R8),
                encLeft_mod3 0 b7 R8, hb10_1, encLeft_d0_s1 R8, encRight_d0_s0 (bumpHead L),
                  ← encRight_cons_one L, encLeft_d0_s2 R8]
              execute 8
            · refine
                ⟨cfg_BR0 ((1, 0) :: (bumpHead (bumpHead (bumpHead L)))) ((0, 0) :: R8), ?_, Or.inl
                  ⟨.BR0, (0, 0) :: R8, (1, 0) :: (bumpHead (bumpHead (bumpHead L))), rfl⟩⟩
              unfold cfg_E00 cfg_BR0
              rw [encLeft_mod3 0 b2 (((0), b7) :: R8), hb5_1, encLeft_d0_s1 (((0), b7) :: R8),
                encLeft_mod3 0 b7 R8, hb10_2, encLeft_d0_s2 R8,
                  encRight_d1_s0 (bumpHead (bumpHead (bumpHead L))),
                    ← encRight_cons_one (bumpHead (bumpHead L)), ← encRight_cons_one (bumpHead L),
                      ← encRight_cons_one L, encLeft_d0_s0 R8]
              execute 17
          · refine
              ⟨cfg_BR0 ((0, 0) :: (bumpHead L)) ((0, 0) :: (a9, b7) :: R8), ?_, Or.inl
                ⟨.BR0, (0, 0) :: (a9, b7) :: R8, (0, 0) :: (bumpHead L), rfl⟩⟩
            unfold cfg_E00 cfg_BR0
            rw [encLeft_mod3 0 b2 (((a9 + 1), b7) :: R8), hb5_1,
              encLeft_d0_s1 (((a9 + 1), b7) :: R8), encLeft_succ a9 b7 R8,
                encRight_d0_s0 (bumpHead L), ← encRight_cons_one L, encLeft_d0_s0 ((a9, b7) :: R8)]
            execute 8
      · refine
          ⟨cfg_BR0 ((1, 0) :: (bumpHead L)) (bumpHead R3), ?_, Or.inl
            ⟨.BR0, bumpHead R3, (1, 0) :: (bumpHead L), rfl⟩⟩
        unfold cfg_E00 cfg_BR0
        rw [encLeft_mod3 0 b2 R3, hb5_2, encLeft_d0_s2 R3, encRight_d1_s0 (bumpHead L),
          ← encRight_cons_one L, ← encLeft_cons_one R3]
        execute 7
    · refine
        ⟨cfg_BR0 ((0, 0) :: L) ((a4, b2) :: R3), ?_, Or.inl
          ⟨.BR0, (a4, b2) :: R3, (0, 0) :: L, rfl⟩⟩
      unfold cfg_E00 cfg_BR0
      rw [encLeft_succ a4 b2 R3, encRight_d0_s0 L]
      execute 1

private theorem mode_B10_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_B10 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_BR0 ((1, 0) :: L) [(0, 0)], ?_, Or.inl ⟨.BR0, [(0, 0)], (1, 0) :: L, rfl⟩⟩
    unfold cfg_B10 cfg_BR0
    rw [encRight_d1_s0 L, encLeft_d0_s0 []]
    execute 3
  · rcases a1 with _ | a4
    · rcases mod3_cases b2 with hb5_0 | hb5_1 | hb5_2
      · rcases R3 with _ | ⟨⟨a6, b7⟩, R8⟩
        · refine
            ⟨cfg_E00 ((0, 0) :: (0, 0) :: L) [], ?_, Or.inl ⟨.E00, [], (0, 0) :: (0, 0) :: L, rfl⟩⟩
          unfold cfg_B10 cfg_E00
          rw [encLeft_mod3 0 b2 [], hb5_0, encLeft_d0_s0 [], encRight_d0_s0 ((0, 0) :: L),
            encRight_d0_s0 L]
          execute 3
        · rcases a6 with _ | a9
          · rcases mod3_cases b7 with hb10_0 | hb10_1 | hb10_2
            · refine
                ⟨⟨some E,
                  ⟨1, (0 : Fin 2) >> encLeft R8,
                    (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight L⟩⟩,
                      ?_, Or.inr rfl⟩
              unfold cfg_B10
              rw [encLeft_mod3 0 b2 (((0), b7) :: R8), hb5_0, encLeft_d0_s0 (((0), b7) :: R8),
                encLeft_mod3 0 b7 R8, hb10_0, encLeft_d0_s0 R8]
              execute 3
            · refine
                ⟨⟨some E,
                  ⟨1, (0 : Fin 2) >> (0 : Fin 2) >> encLeft R8,
                    (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight L⟩⟩,
                      ?_, Or.inr rfl⟩
              unfold cfg_B10
              rw [encLeft_mod3 0 b2 (((0), b7) :: R8), hb5_0, encLeft_d0_s0 (((0), b7) :: R8),
                encLeft_mod3 0 b7 R8, hb10_1, encLeft_d0_s1 R8]
              execute 3
            · refine
                ⟨⟨some E,
                  ⟨1, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft R8,
                    (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight L⟩⟩,
                      ?_, Or.inr rfl⟩
              unfold cfg_B10
              rw [encLeft_mod3 0 b2 (((0), b7) :: R8), hb5_0, encLeft_d0_s0 (((0), b7) :: R8),
                encLeft_mod3 0 b7 R8, hb10_2, encLeft_d0_s2 R8]
              execute 3
          · refine
              ⟨⟨some E,
                ⟨1, encLeft ((a9, b7) :: R8),
                  (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight L⟩⟩,
                    ?_, Or.inr rfl⟩
            unfold cfg_B10
            rw [encLeft_mod3 0 b2 (((a9 + 1), b7) :: R8), hb5_0,
              encLeft_d0_s0 (((a9 + 1), b7) :: R8), encLeft_succ a9 b7 R8]
            execute 3
      · refine
          ⟨cfg_E00 ((0, 0) :: (0, 0) :: L) R3, ?_, Or.inl ⟨.E00, R3, (0, 0) :: (0, 0) :: L, rfl⟩⟩
        unfold cfg_B10 cfg_E00
        rw [encLeft_mod3 0 b2 R3, hb5_1, encLeft_d0_s1 R3, encRight_d0_s0 ((0, 0) :: L),
          encRight_d0_s0 L]
        execute 3
      · refine
          ⟨cfg_B10 ((0, 0) :: (0, 0) :: L) R3, ?_, Or.inl ⟨.B10, R3, (0, 0) :: (0, 0) :: L, rfl⟩⟩
        unfold cfg_B10
        rw [encLeft_mod3 0 b2 R3, hb5_2, encLeft_d0_s2 R3, encRight_d0_s0 ((0, 0) :: L),
          encRight_d0_s0 L]
        execute 4
    · rcases a4 with _ | a11
      · rcases mod3_cases b2 with hb12_0 | hb12_1 | hb12_2
        · refine
            ⟨cfg_BR0 ((0, 0) :: L) ((0, 1) :: R3), ?_, Or.inl
              ⟨.BR0, (0, 1) :: R3, (0, 0) :: L, rfl⟩⟩
          unfold cfg_B10 cfg_BR0
          rw [encLeft_succ 0 b2 R3, encLeft_mod3 0 b2 R3, hb12_0, encLeft_d0_s0 R3,
            encRight_d0_s0 L, encLeft_d0_s1 R3]
          execute 4
        · refine
            ⟨cfg_BR0 ((0, 0) :: L) ((0, 2) :: R3), ?_, Or.inl
              ⟨.BR0, (0, 2) :: R3, (0, 0) :: L, rfl⟩⟩
          unfold cfg_B10 cfg_BR0
          rw [encLeft_succ 0 b2 R3, encLeft_mod3 0 b2 R3, hb12_1, encLeft_d0_s1 R3,
            encRight_d0_s0 L, encLeft_d0_s2 R3]
          execute 4
        · refine
            ⟨cfg_BR0 ((1, 0) :: (bumpHead (bumpHead L))) ((0, 0) :: R3), ?_, Or.inl
              ⟨.BR0, (0, 0) :: R3, (1, 0) :: (bumpHead (bumpHead L)), rfl⟩⟩
          unfold cfg_B10 cfg_BR0
          rw [encLeft_succ 0 b2 R3, encLeft_mod3 0 b2 R3, hb12_2, encLeft_d0_s2 R3,
            encRight_d1_s0 (bumpHead (bumpHead L)), ← encRight_cons_one (bumpHead L),
              ← encRight_cons_one L, encLeft_d0_s0 R3]
          execute 13
      · refine
          ⟨cfg_BR0 ((0, 0) :: L) ((0, 0) :: (a11, b2) :: R3), ?_, Or.inl
            ⟨.BR0, (0, 0) :: (a11, b2) :: R3, (0, 0) :: L, rfl⟩⟩
        unfold cfg_B10 cfg_BR0
        rw [encLeft_succ (a11 + 1) b2 R3, encLeft_succ a11 b2 R3, encRight_d0_s0 L,
          encLeft_d0_s0 ((a11, b2) :: R3)]
        execute 4

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, R, L, rfl⟩
  cases m with
  | BR0 => exact mode_BR0_closed L R
  | E00 => exact mode_E00_closed L R
  | B10 => exact mode_B10_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.BR0, [(0, 0)], [(1, 0), (0, 0), (0, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_BR0
  rw [encRight_d1_s0 [(0, 0), (0, 0)], encRight_d0_s0 [(0, 0)], encRight_d0_s0 [],
      encRight_nil, encLeft_d0_s0 [], encLeft_nil]
  execute 8

private theorem audit_encRight_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encRight ((a, b) :: L)).head = 1 := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm a 1]; simp

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encRight L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_zero] at h
    have h1 := congrArg (fun s => s.tail.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
    rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
    · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
      simp at h2
    · rw [audit_encRight_head a' b' L''] at h1; contradiction
  · rw [encRight_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encRight_head] at h1
    contradiction

private theorem audit_encLeft_head (a b : ℕ) (R : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: R)).head = 1 := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm a 1]; simp

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encLeft R ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
      default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | a, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod3] at h
    rcases mod3_cases b with hb0 | hb1 | hb2
    · rw [hb0, encLeft_d0_s0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' R''] at h1; contradiction
    · rw [hb1, encLeft_d0_s1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' R''] at h1; contradiction
    · rw [hb2, encLeft_d0_s2] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' R''] at h1; contradiction
  · rw [encLeft_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encLeft_head] at h1
    contradiction

private theorem valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | BR0 => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | E00 => exact ⟨E, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | B10 => exact ⟨B, .id [], .id [0], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

-- ============================================================================
-- Section 7B: 1-Step Dead-Branch Shield & Multi-Step Sweep Contractions
-- ============================================================================

@[simp] private theorem bumpHead_ne_nil (S : List (ℕ × ℕ)) : bumpHead S ≠ [] := by
  cases S <;> simp [bumpHead]

/--
1-step closed reachable invariant on `(m, L, R)` (where `evalStackCfg m R L = cfg_m L R`)
eliminating all 4 halting branches of `mode_BR0_closed` as well as all empty-`L`
halting branches of `mode_B10_closed`. -/
private def Inv419 : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Prop
  | .BR0, L, R => L ≠ [] ∨ (L = [] ∧ R = [(0, 0)])
  | .E00, L, _ => L ≠ []
  | .B10, L, R => L ≠ [] ∨ ∃ R', R = (0, 1) :: R'

private theorem init_reaches_inv419 :
    ∃ L R, ((init []) [target_tm]⊢⁺ cfg_BR0 L R) ∧ Inv419 .BR0 L R := by
  refine ⟨[], [(0, 0)], ?_, Or.inr ⟨rfl, rfl⟩⟩
  have hL : encLeft [(0, 0)] = (1 : Fin 2) >> (0 : Fin 2) >> default := rfl
  have hR : encRight [] = default := rfl
  rw [init_nil]
  unfold cfg_BR0
  rw [hL, hR]
  execute 1

/-- Every reachable `BR0` configuration transitions without halting and preserves `Inv419`. -/
private theorem mode_BR0_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hL : Inv419 .BR0 L R) :
    ∃ m' L' R', ((cfg_BR0 L R) [target_tm]⊢⁺ evalStackCfg m' R' L') ∧ Inv419 m' L' R' := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases hL with hne | ⟨_, rfl⟩
    · exact False.elim (hne rfl)
    · refine ⟨.E00, [(0, 0), (0, 0)], [], ?_, by simp [Inv419]⟩
      dsimp only [evalStackCfg]; unfold cfg_BR0 cfg_E00
      rw [encLeft_d0_s0 [], encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
      execute 3
  · rcases a1 with _ | a4
    · refine ⟨.E00, bumpHead L3, R, ?_, bumpHead_ne_nil L3⟩
      dsimp only [evalStackCfg]; unfold cfg_BR0 cfg_E00
      rw [encRight_zero b2 L3, ← encRight_cons_one L3]
      execute 2
    · rcases a4 with _ | a17
      · rcases L3 with _ | ⟨⟨a18, b19⟩, L20⟩
        · refine ⟨.B10, [], (0, 1) :: R, ?_, Or.inr ⟨R, rfl⟩⟩
          dsimp only [evalStackCfg]; unfold cfg_BR0 cfg_B10
          rw [encRight_succ 0 b2 [], encRight_zero b2 [], encLeft_d0_s1 R]
          execute 3
        · rcases a18 with _ | a21
          · refine ⟨.BR0, (0, 0) :: L20, (0, 1) :: R, ?_, Or.inl (by simp)⟩
            dsimp only [evalStackCfg]; unfold cfg_BR0
            rw [encRight_succ 0 b2 (((0), b19) :: L20), encRight_zero b2 (((0), b19) :: L20),
              encRight_zero b19 L20, encRight_d0_s0 L20, encLeft_d0_s1 R]
            execute 3
          · refine ⟨.BR0, (a21 + 1, b19) :: L20, (0, 1) :: R, ?_, Or.inl (by simp)⟩
            dsimp only [evalStackCfg]; unfold cfg_BR0
            rw [encRight_succ 0 b2 (((a21 + 1), b19) :: L20),
              encRight_zero b2 (((a21 + 1), b19) :: L20), encRight_succ a21 b19 L20,
                encLeft_d0_s1 R]
            execute 3
      · rcases a17 with _ | a22
        · refine ⟨.BR0, (1, 0) :: L3, bumpHead R, ?_, Or.inl (by simp)⟩
          dsimp only [evalStackCfg]; unfold cfg_BR0
          rw [encRight_succ ((0) + 1) b2 L3, encRight_succ 0 b2 L3, encRight_zero b2 L3,
            encRight_d1_s0 L3, ← encLeft_cons_one R]
          execute 7
        · rcases a22 with _ | a23
          · refine ⟨.B10, (0, 0) :: (bumpHead L3), R, ?_, Or.inl (by simp)⟩
            dsimp only [evalStackCfg]; unfold cfg_BR0 cfg_B10
            rw [encRight_succ (((0) + 1) + 1) b2 L3, encRight_succ ((0) + 1) b2 L3,
              encRight_succ 0 b2 L3, encRight_zero b2 L3, encRight_d0_s0 (bumpHead L3),
                ← encRight_cons_one L3]
            execute 8
          · rcases a23 with _ | a24
            · refine ⟨.BR0, (0, 0) :: L3, (0, 2) :: R, ?_, Or.inl (by simp)⟩
              dsimp only [evalStackCfg]; unfold cfg_BR0
              rw [encRight_succ ((((0) + 1) + 1) + 1) b2 L3, encRight_succ (((0) + 1) + 1) b2 L3,
                encRight_succ ((0) + 1) b2 L3, encRight_succ 0 b2 L3, encRight_zero b2 L3,
                  encRight_d0_s0 L3, encLeft_d0_s2 R]
              execute 4
            · refine ⟨.BR0, (a24 + 1, b2) :: L3, (0, 2) :: R, ?_, Or.inl (by simp)⟩
              dsimp only [evalStackCfg]; unfold cfg_BR0
              rw [encRight_succ ((((a24 + 1) + 1) + 1) + 1) b2 L3,
                encRight_succ (((a24 + 1) + 1) + 1) b2 L3, encRight_succ ((a24 + 1) + 1) b2 L3,
                  encRight_succ (a24 + 1) b2 L3, encRight_succ a24 b2 L3, encLeft_d0_s2 R]
              execute 4

/-- Every reachable `E00` configuration (`L ≠ []`) transitions without halting and preserves
  `Inv419`. -/
private theorem mode_E00_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hL : Inv419 .E00 L R) :
    ∃ m' L' R', ((cfg_E00 L R) [target_tm]⊢⁺ evalStackCfg m' R' L') ∧ Inv419 m' L' R' := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨.B10, L, [], ?_, Or.inl hL⟩
    dsimp only [evalStackCfg]; unfold cfg_E00 cfg_B10
    execute 1
  · rcases a1 with _ | a4
    · rcases mod3_cases b2 with hb5_0 | hb5_1 | hb5_2
      · refine ⟨.B10, bumpHead L, R3, ?_, Or.inl (bumpHead_ne_nil L)⟩
        dsimp only [evalStackCfg]; unfold cfg_E00 cfg_B10
        rw [encLeft_mod3 0 b2 R3, hb5_0, encLeft_d0_s0 R3, ← encRight_cons_one L]
        execute 4
      · rcases R3 with _ | ⟨⟨a6, b7⟩, R8⟩
        · refine ⟨.BR0, (1, 0) :: (bumpHead L), [(0, 0)], ?_, Or.inl (by simp)⟩
          dsimp only [evalStackCfg]; unfold cfg_E00 cfg_BR0
          rw [encLeft_mod3 0 b2 [], hb5_1, encLeft_d0_s1 [], encRight_d1_s0 (bumpHead L),
            ← encRight_cons_one L, encLeft_d0_s0 []]
          execute 7
        · rcases a6 with _ | a9
          · rcases mod3_cases b7 with hb10_0 | hb10_1 | hb10_2
            · refine ⟨.BR0, (0, 0) :: (bumpHead L), (0, 1) :: R8, ?_, Or.inl (by simp)⟩
              dsimp only [evalStackCfg]; unfold cfg_E00 cfg_BR0
              rw [encLeft_mod3 0 b2 (((0), b7) :: R8), hb5_1, encLeft_d0_s1 (((0), b7) :: R8),
                encLeft_mod3 0 b7 R8, hb10_0, encLeft_d0_s0 R8, encRight_d0_s0 (bumpHead L),
                  ← encRight_cons_one L, encLeft_d0_s1 R8]
              execute 8
            · refine ⟨.BR0, (0, 0) :: (bumpHead L), (0, 2) :: R8, ?_, Or.inl (by simp)⟩
              dsimp only [evalStackCfg]; unfold cfg_E00 cfg_BR0
              rw [encLeft_mod3 0 b2 (((0), b7) :: R8), hb5_1, encLeft_d0_s1 (((0), b7) :: R8),
                encLeft_mod3 0 b7 R8, hb10_1, encLeft_d0_s1 R8, encRight_d0_s0 (bumpHead L),
                  ← encRight_cons_one L, encLeft_d0_s2 R8]
              execute 8
            · refine
                ⟨.BR0, (1, 0) :: (bumpHead (bumpHead (bumpHead L))), (0, 0) :: R8, ?_, Or.inl (by
                  simp)⟩
              dsimp only [evalStackCfg]; unfold cfg_E00 cfg_BR0
              rw [encLeft_mod3 0 b2 (((0), b7) :: R8), hb5_1, encLeft_d0_s1 (((0), b7) :: R8),
                encLeft_mod3 0 b7 R8, hb10_2, encLeft_d0_s2 R8,
                  encRight_d1_s0 (bumpHead (bumpHead (bumpHead L))),
                    ← encRight_cons_one (bumpHead (bumpHead L)), ← encRight_cons_one (bumpHead L),
                      ← encRight_cons_one L, encLeft_d0_s0 R8]
              execute 17
          · refine ⟨.BR0, (0, 0) :: (bumpHead L), (0, 0) :: (a9, b7) :: R8, ?_, Or.inl (by simp)⟩
            dsimp only [evalStackCfg]; unfold cfg_E00 cfg_BR0
            rw [encLeft_mod3 0 b2 (((a9 + 1), b7) :: R8), hb5_1,
              encLeft_d0_s1 (((a9 + 1), b7) :: R8), encLeft_succ a9 b7 R8,
                encRight_d0_s0 (bumpHead L), ← encRight_cons_one L, encLeft_d0_s0 ((a9, b7) :: R8)]
            execute 8
      · refine ⟨.BR0, (1, 0) :: (bumpHead L), bumpHead R3, ?_, Or.inl (by simp)⟩
        dsimp only [evalStackCfg]; unfold cfg_E00 cfg_BR0
        rw [encLeft_mod3 0 b2 R3, hb5_2, encLeft_d0_s2 R3, encRight_d1_s0 (bumpHead L),
          ← encRight_cons_one L, ← encLeft_cons_one R3]
        execute 7
    · refine ⟨.BR0, (0, 0) :: L, (a4, b2) :: R3, ?_, Or.inl (by simp)⟩
      dsimp only [evalStackCfg]; unfold cfg_E00 cfg_BR0
      rw [encLeft_succ a4 b2 R3, encRight_d0_s0 L]
      execute 1

/-- When `B10` is entered with `L = []`, `Inv419` guarantees `R = (0, 1) :: R'`, which never
  halts. -/
private theorem mode_B10_nil_nonhalting_of_inv (R : List (ℕ × ℕ)) (h : Inv419 .B10 [] R) :
    ∃ R', ((cfg_B10 [] R) [target_tm]⊢⁺ cfg_E00 [(0, 0), (0, 0)] R') ∧
          Inv419 .E00 [(0, 0), (0, 0)] R' := by
  rcases h with hne | ⟨R', rfl⟩
  · exact False.elim (hne rfl)
  · refine ⟨R', ?_, by simp [Inv419]⟩
    unfold cfg_B10 cfg_E00
    rw [encLeft_d0_s1 R', encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
    execute 3

/-- 4-step mod-4 right-stack drain step in `BR0` pushing `(0, 2)` onto `R`. -/
private theorem br0_mod4_step (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_BR0 ((a + 5, b) :: L) R) [target_tm]⊢⁺ cfg_BR0 ((a + 1, b) :: L) ((0, 2) :: R) := by
  unfold cfg_BR0
  rw [encRight_succ ((((a + 1) + 1) + 1) + 1) b L, encRight_succ (((a + 1) + 1) + 1) b L,
      encRight_succ ((a + 1) + 1) b L, encRight_succ (a + 1) b L, encRight_succ a b L,
      encLeft_d0_s2 R]
  execute 4

/-- 2-round (8-step) composed mod-4 right-stack drain in `BR0` pushing two `(0, 2)` blocks onto
  `R`. -/
private theorem br0_mod4_two_steps (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_BR0 ((a + 9, b) :: L) R) [target_tm]⊢⁺
      cfg_BR0 ((a + 1, b) :: L) ((0, 2) :: (0, 2) :: R) := by
  have h1 : (a + 9 : ℕ) = (a + 4) + 5 := by omega
  rw [h1]
  exact stepPlus_stepStar_stepPlus (br0_mod4_step (a + 4) b L R)
    (stepPlus_stepStar (br0_mod4_step a b L ((0, 2) :: R)))

/-- 4-step left-stack `(0, 2)` consumption step in `B10` pushing two `(0, 0)` blocks onto `L`. -/
private theorem b10_s2_step (L R : List (ℕ × ℕ)) :
    (cfg_B10 L ((0, 2) :: R)) [target_tm]⊢⁺ cfg_B10 ((0, 0) :: (0, 0) :: L) R := by
  unfold cfg_B10
  rw [encLeft_d0_s2 R, encRight_d0_s0 ((0, 0) :: L), encRight_d0_s0 L]
  execute 4

/-- 2-round (8-step) left-stack `(0, 2)` consumption in `B10`. -/
private theorem b10_s2_two_steps (L R : List (ℕ × ℕ)) :
    (cfg_B10 L ((0, 2) :: (0, 2) :: R)) [target_tm]⊢⁺
      cfg_B10 ((0, 0) :: (0, 0) :: (0, 0) :: (0, 0) :: L) R :=
  stepPlus_stepStar_stepPlus (b10_s2_step L ((0, 2) :: R))
    (stepPlus_stepStar (b10_s2_step ((0, 0) :: (0, 0) :: L) R))

/-- Exact non-halting boundary predicate on `R` for mode `B10`. -/
private def SafeB10_419 (R : List (ℕ × ℕ)) : Prop :=
  ∀ b2 p R8, R = (0, b2) :: p :: R8 → b2 % 3 ≠ 0

/-- Every `B10` configuration satisfying `SafeB10_419 R` transitions without halting and preserves
  `Inv419`. -/
private theorem mode_B10_safe_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hSafe : SafeB10_419 R) :
    ∃ m' L' R', ((cfg_B10 L R) [target_tm]⊢⁺ evalStackCfg m' R' L') ∧ Inv419 m' L' R' := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨.BR0, (1, 0) :: L, [(0, 0)], ?_, Or.inl (by simp)⟩
    dsimp only [evalStackCfg]; unfold cfg_B10 cfg_BR0
    rw [encRight_d1_s0 L, encLeft_d0_s0 []]
    execute 3
  · rcases a1 with _ | a4
    · rcases mod3_cases b2 with hb5_0 | hb5_1 | hb5_2
      · rcases R3 with _ | ⟨p, R8⟩
        · refine ⟨.E00, (0, 0) :: (0, 0) :: L, [], ?_, by simp [Inv419]⟩
          dsimp only [evalStackCfg]; unfold cfg_B10 cfg_E00
          rw [encLeft_mod3 0 b2 [], hb5_0, encLeft_d0_s0 [], encRight_d0_s0 ((0, 0) :: L),
            encRight_d0_s0 L]
          execute 3
        · exact False.elim (hSafe b2 p R8 rfl hb5_0)
      · refine ⟨.E00, (0, 0) :: (0, 0) :: L, R3, ?_, by simp [Inv419]⟩
        dsimp only [evalStackCfg]; unfold cfg_B10 cfg_E00
        rw [encLeft_mod3 0 b2 R3, hb5_1, encLeft_d0_s1 R3, encRight_d0_s0 ((0, 0) :: L),
          encRight_d0_s0 L]
        execute 3
      · refine ⟨.B10, (0, 0) :: (0, 0) :: L, R3, ?_, Or.inl (by simp)⟩
        dsimp only [evalStackCfg]; unfold cfg_B10
        rw [encLeft_mod3 0 b2 R3, hb5_2, encLeft_d0_s2 R3, encRight_d0_s0 ((0, 0) :: L),
          encRight_d0_s0 L]
        execute 4
    · rcases a4 with _ | a11
      · rcases mod3_cases b2 with hb12_0 | hb12_1 | hb12_2
        · refine ⟨.BR0, (0, 0) :: L, (0, 1) :: R3, ?_, Or.inl (by simp)⟩
          dsimp only [evalStackCfg]; unfold cfg_B10 cfg_BR0
          rw [encLeft_succ 0 b2 R3, encLeft_mod3 0 b2 R3, hb12_0, encLeft_d0_s0 R3,
            encRight_d0_s0 L, encLeft_d0_s1 R3]
          execute 4
        · refine ⟨.BR0, (0, 0) :: L, (0, 2) :: R3, ?_, Or.inl (by simp)⟩
          dsimp only [evalStackCfg]; unfold cfg_B10 cfg_BR0
          rw [encLeft_succ 0 b2 R3, encLeft_mod3 0 b2 R3, hb12_1, encLeft_d0_s1 R3,
            encRight_d0_s0 L, encLeft_d0_s2 R3]
          execute 4
        · refine ⟨.BR0, (1, 0) :: (bumpHead (bumpHead L)), (0, 0) :: R3, ?_, Or.inl (by simp)⟩
          dsimp only [evalStackCfg]; unfold cfg_B10 cfg_BR0
          rw [encLeft_succ 0 b2 R3, encLeft_mod3 0 b2 R3, hb12_2, encLeft_d0_s2 R3,
            encRight_d1_s0 (bumpHead (bumpHead L)), ← encRight_cons_one (bumpHead L),
              ← encRight_cons_one L, encLeft_d0_s0 R3]
          execute 13
      · refine ⟨.BR0, (0, 0) :: L, (0, 0) :: (a11, b2) :: R3, ?_, Or.inl (by simp)⟩
        dsimp only [evalStackCfg]; unfold cfg_B10 cfg_BR0
        rw [encLeft_succ (a11 + 1) b2 R3, encLeft_succ a11 b2 R3, encRight_d0_s0 L,
          encLeft_d0_s0 ((a11, b2) :: R3)]
        execute 4

/-- Exact halting characterization for `B10`: whenever `R = (0, b2) :: p :: R8` with `b2 % 3 = 0`,
  `cfg_B10 L R` halts in 3 steps. -/
private theorem mode_B10_zero_s0_cons_halts (L : List (ℕ × ℕ)) (b2 : ℕ) (hb2 : b2 % 3 = 0)
    (p : ℕ × ℕ) (R8 : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_B10 L ((0, b2) :: p :: R8)) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  rcases p with ⟨a6, b7⟩
  rcases a6 with _ | a9
  · rcases mod3_cases b7 with hb10_0 | hb10_1 | hb10_2
    · refine
        ⟨⟨some E,
          ⟨1, (0 : Fin 2) >> encLeft R8,
            (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight L⟩⟩, ?_, rfl⟩
      unfold cfg_B10
      rw [encLeft_mod3 0 b2 (((0), b7) :: R8), hb2, encLeft_d0_s0 (((0), b7) :: R8),
        encLeft_mod3 0 b7 R8, hb10_0, encLeft_d0_s0 R8]
      execute 3
    · refine
        ⟨⟨some E,
          ⟨1, (0 : Fin 2) >> (0 : Fin 2) >> encLeft R8,
            (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight L⟩⟩, ?_, rfl⟩
      unfold cfg_B10
      rw [encLeft_mod3 0 b2 (((0), b7) :: R8), hb2, encLeft_d0_s0 (((0), b7) :: R8),
        encLeft_mod3 0 b7 R8, hb10_1, encLeft_d0_s1 R8]
      execute 3
    · refine
        ⟨⟨some E,
          ⟨1, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft R8,
            (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight L⟩⟩, ?_, rfl⟩
      unfold cfg_B10
      rw [encLeft_mod3 0 b2 (((0), b7) :: R8), hb2, encLeft_d0_s0 (((0), b7) :: R8),
        encLeft_mod3 0 b7 R8, hb10_2, encLeft_d0_s2 R8]
      execute 3
  · refine
      ⟨⟨some E,
        ⟨1, encLeft ((a9, b7) :: R8),
          (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight L⟩⟩, ?_, rfl⟩
    unfold cfg_B10
    rw [encLeft_mod3 0 b2 (((a9 + 1), b7) :: R8), hb2, encLeft_d0_s0 (((a9 + 1), b7) :: R8),
      encLeft_succ a9 b7 R8]
    execute 3

/-- Halting counterexample inside `Inv419` in mode `B10`. -/
private theorem counterexample_inv419_B10_halts :
    Inv419 .B10 [(0, 0)] [(0, 0), (0, 0)] ∧
    ∃ cfg', ((cfg_B10 [(0, 0)] [(0, 0), (0, 0)]) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone :=
  ⟨Or.inl (by simp), mode_B10_zero_s0_cons_halts [(0, 0)] 0 rfl (0, 0) []⟩

/-- Halting preimage inside `Inv419` starting in 100% halt-free mode `E00` (halts in 7 steps). -/
private theorem counterexample_inv419_E00_halts :
    Inv419 .E00 [(0, 0)] [(0, 0), (0, 0), (0, 0)] ∧
    ∃ cfg', ((cfg_E00 [(0, 0)] [(0, 0), (0, 0), (0, 0)]) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  refine ⟨by simp [Inv419], ?_⟩
  have h1 : (cfg_E00 [(0, 0)] [(0, 0), (0, 0), (0, 0)]) [target_tm]⊢⁺
      cfg_B10 [(1, 0)] [(0, 0), (0, 0)] := by
    unfold cfg_E00 cfg_B10
    rw [encLeft_d0_s0 [(0, 0), (0, 0)], encRight_succ 0 0 []]
    execute 4
  obtain ⟨cfg', h2, hhalt⟩ := mode_B10_zero_s0_cons_halts [(1, 0)] 0 rfl (0, 0) []
  exact ⟨cfg', stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar h2), hhalt⟩

/-- Halting preimage inside `Inv419` starting in 100% halt-free mode `BR0` (halts in 11 steps). -/
private theorem counterexample_inv419_BR0_three_halts :
    Inv419 .BR0 [(3, 0)] [(0, 0), (0, 0)] ∧
    ∃ cfg', ((cfg_BR0 [(3, 0)] [(0, 0), (0, 0)]) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  refine ⟨Or.inl (by simp), ?_⟩
  have h1 : (cfg_BR0 [(3, 0)] [(0, 0), (0, 0)]) [target_tm]⊢⁺
      cfg_B10 [(0, 0), (0, 0)] [(0, 0), (0, 0)] := by
    unfold cfg_BR0 cfg_B10
    rw [encRight_succ 2 0 [], encRight_succ 1 0 [], encRight_succ 0 0 [], encRight_zero 0 [],
        encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
    execute 8
  obtain ⟨cfg', h2, hhalt⟩ := mode_B10_zero_s0_cons_halts [(0, 0), (0, 0)] 0 rfl (0, 0) []
  exact ⟨cfg', stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar h2), hhalt⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

private theorem stack_transfer :
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
          := by
  refine Or.inl ⟨.B10, .B10, (0, 2), id, fun R => (0, 0) :: (0, 0) :: R, fun s => by
    simp; omega, ?_⟩
  intro z L R
  dsimp only [evalStackCfg]
  exact b10_s2_step R (z :: L)

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode,
    1,
    0,
    encLeft,
    encRight,
    evalStackCfg,
    IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩,
    rfl,
    rfl,
    audit_encLeft_head,
    audit_encRight_head,
    audit_encLeft_not_surjective,
    audit_encRight_not_surjective,
    ⟨1, 1, 1, 3, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.BR0, .E00, .B10], by decide, by intro m; cases m <;> decide⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer,
    stack_system_closed⟩

end BusyBeaver.M_1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LBHHH_0LB1RB
