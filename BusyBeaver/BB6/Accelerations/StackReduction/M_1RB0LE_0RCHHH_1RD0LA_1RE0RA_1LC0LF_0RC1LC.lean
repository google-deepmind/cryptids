/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC`.

Bounded-digit pair-stack counter with 1-step closed mode invariant `Inv189` and mod-4
left-stack drain contractions (`cl0_mod4_step`, `cl0_mod4_two_steps`). Mirror twin of
`1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_1LC0LF_0RC1LC

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => none
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 2, Stmt.write 1 Dir.left)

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

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 3)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 3)) +> encRight R) := rfl

private theorem encLeft_zero (b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((0, b) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := by
  simp [encLeft_cons, Nat.mod_one]

private theorem encLeft_d0_s0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d1_s0 (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_mod3 (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a, b) :: R) = encRight ((a, b % 3) :: R) := by
  simp only [encRight_cons, Nat.mod_mod]

private theorem encRight_d0_s0 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d0_s1 (R : List (ℕ × ℕ)) :
    encRight ((0, 1) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d0_s2 (R : List (ℕ × ℕ)) :
    encRight ((0,
      2) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_succ (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a + 1, b) :: R) = (1 : Fin 2) >> encRight ((a, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl


@[simp] private theorem encLeft_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead, encLeft]
  · exact (encLeft_succ a b L').symm

@[simp] private theorem encRight_cons_one (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bumpHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [bumpHead, encRight]
  · exact (encRight_succ d b R').symm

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

private def cfg_CL0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{C}} (encRight R)

private def cfg_B00 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_C10 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, [0] +> encLeft L, encRight R⟩⟩

private inductive StackMode
  | CL0
  | B00
  | C10
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .CL0, L, R => cfg_CL0 L R
  | .B00, L, R => cfg_B00 L R
  | .C10, L, R => cfg_C10 L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- Mode Closure Lemmas
-- ============================================================================

private def push02 (R : List (ℕ × ℕ)) : List (ℕ × ℕ) := (0, 2) :: R

private theorem cl0_peel_step (L3 R : List (ℕ × ℕ)) (a24 b2 : ℕ) :
    ((cfg_CL0 (((((a24 + 1) + 1) + 1) + 1 + 1, b2) :: L3) R) [target_tm]⊢⁺
     cfg_CL0 ((a24 + 1, b2) :: L3) (push02 R)) := by
  unfold cfg_CL0 push02
  rw [encLeft_succ ((((a24 + 1) + 1) + 1) + 1) b2 L3, encLeft_succ (((a24 + 1) + 1) + 1) b2 L3,
    encLeft_succ ((a24 + 1) + 1) b2 L3, encLeft_succ (a24 + 1) b2 L3, encLeft_succ a24 b2 L3,
      encRight_d0_s2 R]
  execute 4

private theorem cl0_peel_all (L3 R : List (ℕ × ℕ)) (a24 b2 k : ℕ) :
    ((cfg_CL0 ((a24 + 1 + 4 * k, b2) :: L3) R) [target_tm]⊢* cfg_CL0 ((a24 + 1,
      b2) :: L3) (push02^[k] R)) := by
  induction k generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have hstep : ((cfg_CL0 ((a24 + 1 + 4 * (k + 1), b2) :: L3) R) [target_tm]⊢⁺
                  cfg_CL0 ((a24 + 1 + 4 * k, b2) :: L3) (push02 R)) := by
      have h1 : a24 + 1 + 4 * (k + 1) = ((((a24 + 4 * k) + 1) + 1) + 1) + 1 + 1 := by omega
      have h2 : a24 + 1 + 4 * k = (a24 + 4 * k) + 1 := by omega
      rw [h1, h2]
      exact cl0_peel_step L3 R (a24 + 4 * k) b2
    have hrest := ih (push02 R)
    have hcomb := stepPlus_stepStar (stepPlus_stepStar_stepPlus hstep hrest)
    rw [Function.iterate_succ]
    exact hcomb

private theorem cl0_peel_all_step (L3 R : List (ℕ × ℕ)) (a24 b2 k : ℕ) :
    ((cfg_CL0 ((a24 + 1 + 4 * (k + 1), b2) :: L3) R) [target_tm]⊢⁺ cfg_CL0 ((a24 + 1,
      b2) :: L3) (push02^[k] (push02 R))) := by
  have hstep : ((cfg_CL0 ((a24 + 1 + 4 * (k + 1), b2) :: L3) R) [target_tm]⊢⁺
                cfg_CL0 ((a24 + 1 + 4 * k, b2) :: L3) (push02 R)) := by
    have h1 : a24 + 1 + 4 * (k + 1) = ((((a24 + 4 * k + 1) + 1) + 1) + 1) + 1 := by omega
    have h2 : a24 + 1 + 4 * k = a24 + 4 * k + 1 := by omega
    rw [h1, h2]
    exact cl0_peel_step L3 R (a24 + 4 * k) b2
  have hrest := cl0_peel_all L3 (push02 R) a24 b2 k
  exact stepPlus_stepStar_stepPlus hstep hrest

private theorem mode_CL0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CL0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a5, b6⟩, R7⟩
    · refine ⟨cfg_CL0 [(1, 0)] [(0, 0)], ?_, Or.inl ⟨.CL0, [(1, 0)], [(0, 0)], rfl⟩⟩
      unfold cfg_CL0
      rw [encLeft_d1_s0 [], encRight_d0_s0 []]
      execute 3
    · rcases a5 with _ | a8
      · rcases mod3_cases b6 with hb9_0 | hb9_1 | hb9_2
        · rcases R7 with _ | ⟨⟨a10, b11⟩, R12⟩
          · refine ⟨cfg_B00 [(0, 0), (0, 0)] [], ?_, Or.inl ⟨.B00, [(0, 0), (0, 0)], [], rfl⟩⟩
            unfold cfg_CL0 cfg_B00
            rw [encRight_mod3 0 b6 [], hb9_0, encRight_d0_s0 [], encLeft_d0_s0 [(0, 0)],
              encLeft_d0_s0 []]
            execute 3
          · rcases a10 with _ | a13
            · rcases mod3_cases b11 with hb14_0 | hb14_1 | hb14_2
              · refine
                  ⟨⟨some B,
                    ⟨1, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default,
                      (0 : Fin 2) >> encRight R12⟩⟩, ?_, Or.inr rfl⟩
                unfold cfg_CL0
                rw [encRight_mod3 0 b6 (((0), b11) :: R12), hb9_0,
                  encRight_d0_s0 (((0), b11) :: R12), encRight_mod3 0 b11 R12, hb14_0,
                    encRight_d0_s0 R12]
                execute 3
              · refine
                  ⟨⟨some B,
                    ⟨1, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default,
                      (0 : Fin 2) >> (0 : Fin 2) >> encRight R12⟩⟩, ?_, Or.inr rfl⟩
                unfold cfg_CL0
                rw [encRight_mod3 0 b6 (((0), b11) :: R12), hb9_0,
                  encRight_d0_s0 (((0), b11) :: R12), encRight_mod3 0 b11 R12, hb14_1,
                    encRight_d0_s1 R12]
                execute 3
              · refine
                  ⟨⟨some B,
                    ⟨1, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default,
                      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R12⟩⟩, ?_, Or.inr rfl⟩
                unfold cfg_CL0
                rw [encRight_mod3 0 b6 (((0), b11) :: R12), hb9_0,
                  encRight_d0_s0 (((0), b11) :: R12), encRight_mod3 0 b11 R12, hb14_2,
                    encRight_d0_s2 R12]
                execute 3
            · refine
                ⟨⟨some B,
                  ⟨1, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default,
                    encRight ((a13, b11) :: R12)⟩⟩, ?_, Or.inr rfl⟩
              unfold cfg_CL0
              rw [encRight_mod3 0 b6 (((a13 + 1), b11) :: R12),
                hb9_0, encRight_d0_s0 (((a13 + 1), b11) :: R12), encRight_succ a13 b11 R12]
              execute 3
        · refine ⟨cfg_B00 [(0, 0), (0, 0)] R7, ?_, Or.inl ⟨.B00, [(0, 0), (0, 0)], R7, rfl⟩⟩
          unfold cfg_CL0 cfg_B00
          rw [encRight_mod3 0 b6 R7, hb9_1, encRight_d0_s1 R7, encLeft_d0_s0 [(0, 0)],
            encLeft_d0_s0 []]
          execute 3
        · refine ⟨cfg_C10 [(0, 0), (0, 0)] R7, ?_, Or.inl ⟨.C10, [(0, 0), (0, 0)], R7, rfl⟩⟩
          unfold cfg_CL0 cfg_C10
          rw [encRight_mod3 0 b6 R7, hb9_2, encRight_d0_s2 R7, encLeft_d0_s0 [(0, 0)],
            encLeft_d0_s0 []]
          execute 4
      · rcases a8 with _ | a15
        · rcases mod3_cases b6 with hb16_0 | hb16_1 | hb16_2
          · refine ⟨cfg_CL0 [(0, 0)] ((0, 1) :: R7), ?_, Or.inl ⟨.CL0, [(0, 0)], (0, 1) :: R7, rfl⟩⟩
            unfold cfg_CL0
            rw [encRight_succ 0 b6 R7, encRight_mod3 0 b6 R7, hb16_0, encRight_d0_s0 R7,
              encLeft_d0_s0 [], encRight_d0_s1 R7]
            execute 4
          · refine ⟨cfg_CL0 [(0, 0)] ((0, 2) :: R7), ?_, Or.inl ⟨.CL0, [(0, 0)], (0, 2) :: R7, rfl⟩⟩
            unfold cfg_CL0
            rw [encRight_succ 0 b6 R7, encRight_mod3 0 b6 R7, hb16_1, encRight_d0_s1 R7,
              encLeft_d0_s0 [], encRight_d0_s2 R7]
            execute 4
          · refine
              ⟨cfg_CL0 [(1, 0), (1, 0)] ((0, 0) :: R7), ?_, Or.inl
                ⟨.CL0, [(1, 0), (1, 0)], (0, 0) :: R7, rfl⟩⟩
            unfold cfg_CL0
            rw [encRight_succ 0 b6 R7, encRight_mod3 0 b6 R7, hb16_2, encRight_d0_s2 R7,
              encLeft_d1_s0 [(1, 0)], encLeft_d1_s0 [], encRight_d0_s0 R7]
            execute 13
        · refine
            ⟨cfg_CL0 [(0, 0)] ((0, 0) :: (a15, b6) :: R7), ?_, Or.inl
              ⟨.CL0, [(0, 0)], (0, 0) :: (a15, b6) :: R7, rfl⟩⟩
          unfold cfg_CL0
          rw [encRight_succ (a15 + 1) b6 R7, encRight_succ a15 b6 R7, encLeft_d0_s0 [],
            encRight_d0_s0 ((a15, b6) :: R7)]
          execute 4
  · rcases a1 with _ | a4
    · refine ⟨cfg_B00 (bumpHead L3) R, ?_, Or.inl ⟨.B00, bumpHead L3, R, rfl⟩⟩
      unfold cfg_CL0 cfg_B00
      rw [encLeft_zero b2 L3, ← encLeft_cons_one L3]
      execute 2
    · rcases a4 with _ | a17
      · rcases L3 with _ | ⟨⟨a18, b19⟩, L20⟩
        · refine ⟨cfg_C10 [] ((0, 1) :: R), ?_, Or.inl ⟨.C10, [], (0, 1) :: R, rfl⟩⟩
          unfold cfg_CL0 cfg_C10
          rw [encLeft_succ 0 b2 [], encLeft_zero b2 [], encRight_d0_s1 R]
          execute 3
        · rcases a18 with _ | a21
          · refine
              ⟨cfg_CL0 ((0, 0) :: L20) ((0, 1) :: R), ?_, Or.inl
                ⟨.CL0, (0, 0) :: L20, (0, 1) :: R, rfl⟩⟩
            unfold cfg_CL0
            rw [encLeft_succ 0 b2 (((0), b19) :: L20), encLeft_zero b2 (((0), b19) :: L20),
              encLeft_zero b19 L20, encLeft_d0_s0 L20, encRight_d0_s1 R]
            execute 3
          · refine
              ⟨cfg_CL0 ((a21 + 1, b19) :: L20) ((0, 1) :: R), ?_, Or.inl
                ⟨.CL0, (a21 + 1, b19) :: L20, (0, 1) :: R, rfl⟩⟩
            unfold cfg_CL0
            rw [encLeft_succ 0 b2 (((a21 + 1), b19) :: L20),
              encLeft_zero b2 (((a21 + 1), b19) :: L20), encLeft_succ a21 b19 L20, encRight_d0_s1 R]
            execute 3
      · rcases a17 with _ | a22
        · refine
            ⟨cfg_CL0 ((1, 0) :: L3) (bumpHead R), ?_, Or.inl ⟨.CL0, (1, 0) :: L3, bumpHead R, rfl⟩⟩
          unfold cfg_CL0
          rw [encLeft_succ ((0) + 1) b2 L3, encLeft_succ 0 b2 L3, encLeft_zero b2 L3,
            encLeft_d1_s0 L3, ← encRight_cons_one R]
          execute 7
        · rcases a22 with _ | a23
          · refine
              ⟨cfg_C10 ((0, 0) :: (bumpHead L3)) R, ?_, Or.inl
                ⟨.C10, (0, 0) :: (bumpHead L3), R, rfl⟩⟩
            unfold cfg_CL0 cfg_C10
            rw [encLeft_succ (((0) + 1) + 1) b2 L3, encLeft_succ ((0) + 1) b2 L3,
              encLeft_succ 0 b2 L3, encLeft_zero b2 L3, encLeft_d0_s0 (bumpHead L3),
                ← encLeft_cons_one L3]
            execute 8
          · rcases a23 with _ | a24
            · refine
                ⟨cfg_CL0 ((0, 0) :: L3) ((0, 2) :: R), ?_, Or.inl
                  ⟨.CL0, (0, 0) :: L3, (0, 2) :: R, rfl⟩⟩
              unfold cfg_CL0
              rw [encLeft_succ ((((0) + 1) + 1) + 1) b2 L3, encLeft_succ (((0) + 1) + 1) b2 L3,
                encLeft_succ ((0) + 1) b2 L3, encLeft_succ 0 b2 L3, encLeft_zero b2 L3,
                  encLeft_d0_s0 L3, encRight_d0_s2 R]
              execute 4
            · refine
                ⟨cfg_CL0 ((a24 + 1, b2) :: L3) ((0, 2) :: R), cl0_peel_all_step L3 R a24 b2 0,
                  Or.inl ⟨.CL0, (a24 + 1, b2) :: L3, (0, 2) :: R, rfl⟩⟩

private theorem mode_B00_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_B00 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_C10 L [], ?_, Or.inl ⟨.C10, L, [], rfl⟩⟩
    unfold cfg_B00 cfg_C10
    execute 1
  · rcases a1 with _ | a4
    · rcases mod3_cases b2 with hb5_0 | hb5_1 | hb5_2
      · refine ⟨cfg_C10 (bumpHead L) R3, ?_, Or.inl ⟨.C10, bumpHead L, R3, rfl⟩⟩
        unfold cfg_B00 cfg_C10
        rw [encRight_mod3 0 b2 R3, hb5_0, encRight_d0_s0 R3, ← encLeft_cons_one L]
        execute 4
      · rcases R3 with _ | ⟨⟨a6, b7⟩, R8⟩
        · refine
            ⟨cfg_CL0 ((1, 0) :: (bumpHead L)) [(0, 0)], ?_, Or.inl
              ⟨.CL0, (1, 0) :: (bumpHead L), [(0, 0)], rfl⟩⟩
          unfold cfg_B00 cfg_CL0
          rw [encRight_mod3 0 b2 [], hb5_1, encRight_d0_s1 [], encLeft_d1_s0 (bumpHead L),
            ← encLeft_cons_one L, encRight_d0_s0 []]
          execute 7
        · rcases a6 with _ | a9
          · rcases mod3_cases b7 with hb10_0 | hb10_1 | hb10_2
            · refine
                ⟨cfg_CL0 ((0, 0) :: (bumpHead L)) ((0, 1) :: R8), ?_, Or.inl
                  ⟨.CL0, (0, 0) :: (bumpHead L), (0, 1) :: R8, rfl⟩⟩
              unfold cfg_B00 cfg_CL0
              rw [encRight_mod3 0 b2 (((0), b7) :: R8), hb5_1, encRight_d0_s1 (((0), b7) :: R8),
                encRight_mod3 0 b7 R8, hb10_0, encRight_d0_s0 R8, encLeft_d0_s0 (bumpHead L),
                  ← encLeft_cons_one L, encRight_d0_s1 R8]
              execute 8
            · refine
                ⟨cfg_CL0 ((0, 0) :: (bumpHead L)) ((0, 2) :: R8), ?_, Or.inl
                  ⟨.CL0, (0, 0) :: (bumpHead L), (0, 2) :: R8, rfl⟩⟩
              unfold cfg_B00 cfg_CL0
              rw [encRight_mod3 0 b2 (((0), b7) :: R8), hb5_1, encRight_d0_s1 (((0), b7) :: R8),
                encRight_mod3 0 b7 R8, hb10_1, encRight_d0_s1 R8, encLeft_d0_s0 (bumpHead L),
                  ← encLeft_cons_one L, encRight_d0_s2 R8]
              execute 8
            · refine
                ⟨cfg_CL0 ((1, 0) :: (bumpHead (bumpHead (bumpHead L)))) ((0, 0) :: R8), ?_, Or.inl
                  ⟨.CL0, (1, 0) :: (bumpHead (bumpHead (bumpHead L))), (0, 0) :: R8, rfl⟩⟩
              unfold cfg_B00 cfg_CL0
              rw [encRight_mod3 0 b2 (((0), b7) :: R8), hb5_1, encRight_d0_s1 (((0), b7) :: R8),
                encRight_mod3 0 b7 R8, hb10_2, encRight_d0_s2 R8,
                  encLeft_d1_s0 (bumpHead (bumpHead (bumpHead L))),
                    ← encLeft_cons_one (bumpHead (bumpHead L)), ← encLeft_cons_one (bumpHead L),
                      ← encLeft_cons_one L, encRight_d0_s0 R8]
              execute 17
          · refine
              ⟨cfg_CL0 ((0, 0) :: (bumpHead L)) ((0, 0) :: (a9, b7) :: R8), ?_, Or.inl
                ⟨.CL0, (0, 0) :: (bumpHead L), (0, 0) :: (a9, b7) :: R8, rfl⟩⟩
            unfold cfg_B00 cfg_CL0
            rw [encRight_mod3 0 b2 (((a9 + 1), b7) :: R8), hb5_1,
              encRight_d0_s1 (((a9 + 1), b7) :: R8), encRight_succ a9 b7 R8,
                encLeft_d0_s0 (bumpHead L), ← encLeft_cons_one L, encRight_d0_s0 ((a9, b7) :: R8)]
            execute 8
      · refine
          ⟨cfg_CL0 ((1, 0) :: (bumpHead L)) (bumpHead R3), ?_, Or.inl
            ⟨.CL0, (1, 0) :: (bumpHead L), bumpHead R3, rfl⟩⟩
        unfold cfg_B00 cfg_CL0
        rw [encRight_mod3 0 b2 R3, hb5_2, encRight_d0_s2 R3, encLeft_d1_s0 (bumpHead L),
          ← encLeft_cons_one L, ← encRight_cons_one R3]
        execute 7
    · refine
        ⟨cfg_CL0 ((0, 0) :: L) ((a4, b2) :: R3), ?_, Or.inl
          ⟨.CL0, (0, 0) :: L, (a4, b2) :: R3, rfl⟩⟩
      unfold cfg_B00 cfg_CL0
      rw [encRight_succ a4 b2 R3, encLeft_d0_s0 L]
      execute 1

private theorem mode_C10_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C10 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_CL0 ((1, 0) :: L) [(0, 0)], ?_, Or.inl ⟨.CL0, (1, 0) :: L, [(0, 0)], rfl⟩⟩
    unfold cfg_C10 cfg_CL0
    rw [encLeft_d1_s0 L, encRight_d0_s0 []]
    execute 3
  · rcases a1 with _ | a4
    · rcases mod3_cases b2 with hb5_0 | hb5_1 | hb5_2
      · rcases R3 with _ | ⟨⟨a6, b7⟩, R8⟩
        · refine
            ⟨cfg_B00 ((0, 0) :: (0, 0) :: L) [], ?_, Or.inl ⟨.B00, (0, 0) :: (0, 0) :: L, [], rfl⟩⟩
          unfold cfg_C10 cfg_B00
          rw [encRight_mod3 0 b2 [], hb5_0, encRight_d0_s0 [], encLeft_d0_s0 ((0, 0) :: L),
            encLeft_d0_s0 L]
          execute 3
        · rcases a6 with _ | a9
          · rcases mod3_cases b7 with hb10_0 | hb10_1 | hb10_2
            · refine
                ⟨⟨some B,
                  ⟨1, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L,
                    (0 : Fin 2) >> encRight R8⟩⟩, ?_, Or.inr rfl⟩
              unfold cfg_C10
              rw [encRight_mod3 0 b2 (((0), b7) :: R8), hb5_0, encRight_d0_s0 (((0), b7) :: R8),
                encRight_mod3 0 b7 R8, hb10_0, encRight_d0_s0 R8]
              execute 3
            · refine
                ⟨⟨some B,
                  ⟨1, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L,
                    (0 : Fin 2) >> (0 : Fin 2) >> encRight R8⟩⟩, ?_, Or.inr rfl⟩
              unfold cfg_C10
              rw [encRight_mod3 0 b2 (((0), b7) :: R8), hb5_0, encRight_d0_s0 (((0), b7) :: R8),
                encRight_mod3 0 b7 R8, hb10_1, encRight_d0_s1 R8]
              execute 3
            · refine
                ⟨⟨some B,
                  ⟨1, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L,
                    (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R8⟩⟩, ?_, Or.inr rfl⟩
              unfold cfg_C10
              rw [encRight_mod3 0 b2 (((0), b7) :: R8), hb5_0, encRight_d0_s0 (((0), b7) :: R8),
                encRight_mod3 0 b7 R8, hb10_2, encRight_d0_s2 R8]
              execute 3
          · refine
              ⟨⟨some B,
                ⟨1, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L,
                  encRight ((a9, b7) :: R8)⟩⟩, ?_, Or.inr rfl⟩
            unfold cfg_C10
            rw [encRight_mod3 0 b2 (((a9 + 1), b7) :: R8), hb5_0,
              encRight_d0_s0 (((a9 + 1), b7) :: R8), encRight_succ a9 b7 R8]
            execute 3
      · refine
          ⟨cfg_B00 ((0, 0) :: (0, 0) :: L) R3, ?_, Or.inl ⟨.B00, (0, 0) :: (0, 0) :: L, R3, rfl⟩⟩
        unfold cfg_C10 cfg_B00
        rw [encRight_mod3 0 b2 R3, hb5_1, encRight_d0_s1 R3, encLeft_d0_s0 ((0, 0) :: L),
          encLeft_d0_s0 L]
        execute 3
      · refine
          ⟨cfg_C10 ((0, 0) :: (0, 0) :: L) R3, ?_, Or.inl ⟨.C10, (0, 0) :: (0, 0) :: L, R3, rfl⟩⟩
        unfold cfg_C10
        rw [encRight_mod3 0 b2 R3, hb5_2, encRight_d0_s2 R3, encLeft_d0_s0 ((0, 0) :: L),
          encLeft_d0_s0 L]
        execute 4
    · rcases a4 with _ | a11
      · rcases mod3_cases b2 with hb12_0 | hb12_1 | hb12_2
        · refine
            ⟨cfg_CL0 ((0, 0) :: L) ((0, 1) :: R3), ?_, Or.inl
              ⟨.CL0, (0, 0) :: L, (0, 1) :: R3, rfl⟩⟩
          unfold cfg_C10 cfg_CL0
          rw [encRight_succ 0 b2 R3, encRight_mod3 0 b2 R3, hb12_0, encRight_d0_s0 R3,
            encLeft_d0_s0 L, encRight_d0_s1 R3]
          execute 4
        · refine
            ⟨cfg_CL0 ((0, 0) :: L) ((0, 2) :: R3), ?_, Or.inl
              ⟨.CL0, (0, 0) :: L, (0, 2) :: R3, rfl⟩⟩
          unfold cfg_C10 cfg_CL0
          rw [encRight_succ 0 b2 R3, encRight_mod3 0 b2 R3, hb12_1, encRight_d0_s1 R3,
            encLeft_d0_s0 L, encRight_d0_s2 R3]
          execute 4
        · refine
            ⟨cfg_CL0 ((1, 0) :: (bumpHead (bumpHead L))) ((0, 0) :: R3), ?_, Or.inl
              ⟨.CL0, (1, 0) :: (bumpHead (bumpHead L)), (0, 0) :: R3, rfl⟩⟩
          unfold cfg_C10 cfg_CL0
          rw [encRight_succ 0 b2 R3, encRight_mod3 0 b2 R3, hb12_2, encRight_d0_s2 R3,
            encLeft_d1_s0 (bumpHead (bumpHead L)), ← encLeft_cons_one (bumpHead L),
              ← encLeft_cons_one L, encRight_d0_s0 R3]
          execute 13
      · refine
          ⟨cfg_CL0 ((0, 0) :: L) ((0, 0) :: (a11, b2) :: R3), ?_, Or.inl
            ⟨.CL0, (0, 0) :: L, (0, 0) :: (a11, b2) :: R3, rfl⟩⟩
        unfold cfg_C10 cfg_CL0
        rw [encRight_succ (a11 + 1) b2 R3, encRight_succ a11 b2 R3, encLeft_d0_s0 L,
          encRight_d0_s0 ((a11, b2) :: R3)]
        execute 4

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | CL0 => exact mode_CL0_closed L R
  | B00 => exact mode_B00_closed L R
  | C10 => exact mode_C10_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.CL0, [(1, 0), (0, 0)], [(0, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_CL0
  rw [encLeft_d1_s0 [(0, 0)], encLeft_d0_s0 [], encLeft_nil, encRight_d0_s0 []]
  rw [encRight_nil]
  execute 5


private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 := by
  simp only [encLeft_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_zero] at h
    have h1 := congrArg (fun s => s.tail.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
    rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
    · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
      simp at h2
    · rw [audit_encLeft_head a' b' L''] at h1; contradiction
  · rw [encLeft_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encLeft_head] at h1
    contradiction

private theorem audit_encRight_head (a b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((a, b) :: R)).head = 1 := by
  simp only [encRight_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
      default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | a, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_mod3] at h
    rcases mod3_cases b with hb0 | hb1 | hb2
    · rw [hb0, encRight_d0_s0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head a' b' R''] at h1; contradiction
    · rw [hb1, encRight_d0_s1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head a' b' R''] at h1; contradiction
    · rw [hb2, encRight_d0_s2] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head a' b' R''] at h1; contradiction
  · rw [encRight_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encRight_head] at h1
    contradiction

private theorem valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | CL0 => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | B00 => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | C10 => exact ⟨C, .id [0], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

-- ============================================================================
-- Section 7B: 1-Step Dead-Branch Shield & Multi-Step Sweep Contractions
-- ============================================================================

@[simp] private theorem bumpHead_ne_nil (S : List (ℕ × ℕ)) : bumpHead S ≠ [] := by
  cases S <;> simp [bumpHead]

/--
1-step closed reachable invariant eliminating all 11 empty-`L` branches (including
all 4 halting branches) of `mode_CL0_closed` as well as all empty-`L` halting branches
of `mode_C10_closed`. -/
private def Inv189 : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Prop
  | .CL0, L, _ => L ≠ []
  | .B00, L, _ => L ≠ []
  | .C10, L, R => L ≠ [] ∨ ∃ R', R = (0, 1) :: R'

private theorem init_reaches_inv189 :
    ∃ m L R, ((init []) [target_tm]⊢⁺ evalStackCfg m L R) ∧ Inv189 m L R := by
  refine ⟨.B00, [(0, 0)], [], ?_, by simp [Inv189]⟩
  have hL : encLeft [(0, 0)] = (1 : Fin 2) >> (0 : Fin 2) >> default := rfl
  have hR : encRight [] = default := rfl
  rw [init_nil]
  dsimp only [evalStackCfg]; unfold cfg_B00
  rw [hL, hR]
  execute 1

/-- Every reachable `CL0` configuration (`L ≠ []`) transitions without halting and preserves
  `Inv189`. -/
private theorem mode_CL0_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hL : Inv189 .CL0 L R) :
    ∃ m' L' R', ((cfg_CL0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv189 m' L' R' := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · exact False.elim (hL rfl)
  · rcases a1 with _ | a4
    · refine ⟨.B00, bumpHead L3, R, ?_, bumpHead_ne_nil L3⟩
      dsimp only [evalStackCfg]; unfold cfg_CL0 cfg_B00
      rw [encLeft_zero b2 L3, ← encLeft_cons_one L3]
      execute 2
    · rcases a4 with _ | a17
      · rcases L3 with _ | ⟨⟨a18, b19⟩, L20⟩
        · refine ⟨.C10, [], (0, 1) :: R, ?_, Or.inr ⟨R, rfl⟩⟩
          dsimp only [evalStackCfg]; unfold cfg_CL0 cfg_C10
          rw [encLeft_succ 0 b2 [], encLeft_zero b2 [], encRight_d0_s1 R]
          execute 3
        · rcases a18 with _ | a21
          · refine ⟨.CL0, (0, 0) :: L20, (0, 1) :: R, ?_, by simp [Inv189]⟩
            dsimp only [evalStackCfg]; unfold cfg_CL0
            rw [encLeft_succ 0 b2 (((0), b19) :: L20), encLeft_zero b2 (((0), b19) :: L20),
              encLeft_zero b19 L20, encLeft_d0_s0 L20, encRight_d0_s1 R]
            execute 3
          · refine ⟨.CL0, (a21 + 1, b19) :: L20, (0, 1) :: R, ?_, by simp [Inv189]⟩
            dsimp only [evalStackCfg]; unfold cfg_CL0
            rw [encLeft_succ 0 b2 (((a21 + 1), b19) :: L20),
              encLeft_zero b2 (((a21 + 1), b19) :: L20), encLeft_succ a21 b19 L20, encRight_d0_s1 R]
            execute 3
      · rcases a17 with _ | a22
        · refine ⟨.CL0, (1, 0) :: L3, bumpHead R, ?_, by simp [Inv189]⟩
          dsimp only [evalStackCfg]; unfold cfg_CL0
          rw [encLeft_succ ((0) + 1) b2 L3, encLeft_succ 0 b2 L3, encLeft_zero b2 L3,
            encLeft_d1_s0 L3, ← encRight_cons_one R]
          execute 7
        · rcases a22 with _ | a23
          · refine ⟨.C10, (0, 0) :: (bumpHead L3), R, ?_, Or.inl (by simp)⟩
            dsimp only [evalStackCfg]; unfold cfg_CL0 cfg_C10
            rw [encLeft_succ (((0) + 1) + 1) b2 L3, encLeft_succ ((0) + 1) b2 L3,
              encLeft_succ 0 b2 L3, encLeft_zero b2 L3, encLeft_d0_s0 (bumpHead L3),
                ← encLeft_cons_one L3]
            execute 8
          · rcases a23 with _ | a24
            · refine ⟨.CL0, (0, 0) :: L3, (0, 2) :: R, ?_, by simp [Inv189]⟩
              dsimp only [evalStackCfg]; unfold cfg_CL0
              rw [encLeft_succ ((((0) + 1) + 1) + 1) b2 L3, encLeft_succ (((0) + 1) + 1) b2 L3,
                encLeft_succ ((0) + 1) b2 L3, encLeft_succ 0 b2 L3, encLeft_zero b2 L3,
                  encLeft_d0_s0 L3, encRight_d0_s2 R]
              execute 4
            · refine ⟨.CL0, (a24 + 1, b2) :: L3, (0, 2) :: R, ?_, by simp [Inv189]⟩
              dsimp only [evalStackCfg]; unfold cfg_CL0
              rw [encLeft_succ ((((a24 + 1) + 1) + 1) + 1) b2 L3,
                encLeft_succ (((a24 + 1) + 1) + 1) b2 L3, encLeft_succ ((a24 + 1) + 1) b2 L3,
                  encLeft_succ (a24 + 1) b2 L3, encLeft_succ a24 b2 L3, encRight_d0_s2 R]
              execute 4

/-- Every reachable `B00` configuration (`L ≠ []`) transitions without halting and preserves
  `Inv189`. -/
private theorem mode_B00_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hL : Inv189 .B00 L R) :
    ∃ m' L' R', ((cfg_B00 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv189 m' L' R' := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨.C10, L, [], ?_, Or.inl hL⟩
    dsimp only [evalStackCfg]; unfold cfg_B00 cfg_C10
    execute 1
  · rcases a1 with _ | a4
    · rcases mod3_cases b2 with hb5_0 | hb5_1 | hb5_2
      · refine ⟨.C10, bumpHead L, R3, ?_, Or.inl (bumpHead_ne_nil L)⟩
        dsimp only [evalStackCfg]; unfold cfg_B00 cfg_C10
        rw [encRight_mod3 0 b2 R3, hb5_0, encRight_d0_s0 R3, ← encLeft_cons_one L]
        execute 4
      · rcases R3 with _ | ⟨⟨a6, b7⟩, R8⟩
        · refine ⟨.CL0, (1, 0) :: (bumpHead L), [(0, 0)], ?_, by simp [Inv189]⟩
          dsimp only [evalStackCfg]; unfold cfg_B00 cfg_CL0
          rw [encRight_mod3 0 b2 [], hb5_1, encRight_d0_s1 [], encLeft_d1_s0 (bumpHead L),
            ← encLeft_cons_one L, encRight_d0_s0 []]
          execute 7
        · rcases a6 with _ | a9
          · rcases mod3_cases b7 with hb10_0 | hb10_1 | hb10_2
            · refine ⟨.CL0, (0, 0) :: (bumpHead L), (0, 1) :: R8, ?_, by simp [Inv189]⟩
              dsimp only [evalStackCfg]; unfold cfg_B00 cfg_CL0
              rw [encRight_mod3 0 b2 (((0), b7) :: R8), hb5_1, encRight_d0_s1 (((0), b7) :: R8),
                encRight_mod3 0 b7 R8, hb10_0, encRight_d0_s0 R8, encLeft_d0_s0 (bumpHead L),
                  ← encLeft_cons_one L, encRight_d0_s1 R8]
              execute 8
            · refine ⟨.CL0, (0, 0) :: (bumpHead L), (0, 2) :: R8, ?_, by simp [Inv189]⟩
              dsimp only [evalStackCfg]; unfold cfg_B00 cfg_CL0
              rw [encRight_mod3 0 b2 (((0), b7) :: R8), hb5_1, encRight_d0_s1 (((0), b7) :: R8),
                encRight_mod3 0 b7 R8, hb10_1, encRight_d0_s1 R8, encLeft_d0_s0 (bumpHead L),
                  ← encLeft_cons_one L, encRight_d0_s2 R8]
              execute 8
            · refine
                ⟨.CL0, (1, 0) :: (bumpHead (bumpHead (bumpHead L))), (0, 0) :: R8,
                  ?_, by simp [Inv189]⟩
              dsimp only [evalStackCfg]; unfold cfg_B00 cfg_CL0
              rw [encRight_mod3 0 b2 (((0), b7) :: R8), hb5_1, encRight_d0_s1 (((0), b7) :: R8),
                encRight_mod3 0 b7 R8, hb10_2, encRight_d0_s2 R8,
                  encLeft_d1_s0 (bumpHead (bumpHead (bumpHead L))),
                    ← encLeft_cons_one (bumpHead (bumpHead L)), ← encLeft_cons_one (bumpHead L),
                      ← encLeft_cons_one L, encRight_d0_s0 R8]
              execute 17
          · refine ⟨.CL0, (0, 0) :: (bumpHead L), (0, 0) :: (a9, b7) :: R8, ?_, by simp [Inv189]⟩
            dsimp only [evalStackCfg]; unfold cfg_B00 cfg_CL0
            rw [encRight_mod3 0 b2 (((a9 + 1), b7) :: R8), hb5_1,
              encRight_d0_s1 (((a9 + 1), b7) :: R8), encRight_succ a9 b7 R8,
                encLeft_d0_s0 (bumpHead L), ← encLeft_cons_one L, encRight_d0_s0 ((a9, b7) :: R8)]
            execute 8
      · refine ⟨.CL0, (1, 0) :: (bumpHead L), bumpHead R3, ?_, by simp [Inv189]⟩
        dsimp only [evalStackCfg]; unfold cfg_B00 cfg_CL0
        rw [encRight_mod3 0 b2 R3, hb5_2, encRight_d0_s2 R3, encLeft_d1_s0 (bumpHead L),
          ← encLeft_cons_one L, ← encRight_cons_one R3]
        execute 7
    · refine ⟨.CL0, (0, 0) :: L, (a4, b2) :: R3, ?_, by simp [Inv189]⟩
      dsimp only [evalStackCfg]; unfold cfg_B00 cfg_CL0
      rw [encRight_succ a4 b2 R3, encLeft_d0_s0 L]
      execute 1

/-- When `C10` is entered with `L = []`, `Inv189` guarantees `R = (0, 1) :: R'`, which never
  halts. -/
private theorem mode_C10_nil_nonhalting_of_inv (R : List (ℕ × ℕ)) (h : Inv189 .C10 [] R) :
    ∃ R', ((cfg_C10 [] R) [target_tm]⊢⁺ cfg_B00 [(0, 0), (0, 0)] R') ∧
          Inv189 .B00 [(0, 0), (0, 0)] R' := by
  rcases h with hne | ⟨R', rfl⟩
  · exact False.elim (hne rfl)
  · refine ⟨R', ?_, by simp [Inv189]⟩
    unfold cfg_C10 cfg_B00
    rw [encRight_d0_s1 R', encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 []]
    execute 3

/-- 4-step mod-4 left-stack drain step in `CL0` pushing `(0, 2)` onto `R`. -/
private theorem cl0_mod4_step (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_CL0 ((a + 5, b) :: L) R) [target_tm]⊢⁺ cfg_CL0 ((a + 1, b) :: L) ((0, 2) :: R) := by
  unfold cfg_CL0
  rw [encLeft_succ ((((a + 1) + 1) + 1) + 1) b L, encLeft_succ (((a + 1) + 1) + 1) b L,
      encLeft_succ ((a + 1) + 1) b L, encLeft_succ (a + 1) b L, encLeft_succ a b L,
      encRight_d0_s2 R]
  execute 4

/-- 2-round (8-step) composed mod-4 left-stack drain in `CL0` pushing two `(0, 2)` blocks onto
  `R`. -/
private theorem cl0_mod4_two_steps (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_CL0 ((a + 9, b) :: L) R) [target_tm]⊢⁺
      cfg_CL0 ((a + 1, b) :: L) ((0, 2) :: (0, 2) :: R) := by
  have h1 : (a + 9 : ℕ) = (a + 4) + 5 := by omega
  rw [h1]
  exact stepPlus_stepStar_stepPlus (cl0_mod4_step (a + 4) b L R)
    (stepPlus_stepStar (cl0_mod4_step a b L ((0, 2) :: R)))

/-- 4-step right-stack `(0, 2)` consumption step in `C10` pushing two `(0, 0)` blocks onto `L`. -/
private theorem c10_s2_step (L R : List (ℕ × ℕ)) :
    (cfg_C10 L ((0, 2) :: R)) [target_tm]⊢⁺ cfg_C10 ((0, 0) :: (0, 0) :: L) R := by
  unfold cfg_C10
  rw [encRight_d0_s2 R, encLeft_d0_s0 ((0, 0) :: L), encLeft_d0_s0 L]
  execute 4

/-- 2-round (8-step) right-stack `(0, 2)` consumption in `C10`. -/
private theorem c10_s2_two_steps (L R : List (ℕ × ℕ)) :
    (cfg_C10 L ((0, 2) :: (0, 2) :: R)) [target_tm]⊢⁺
      cfg_C10 ((0, 0) :: (0, 0) :: (0, 0) :: (0, 0) :: L) R :=
  stepPlus_stepStar_stepPlus (c10_s2_step L ((0, 2) :: R))
    (stepPlus_stepStar (c10_s2_step ((0, 0) :: (0, 0) :: L) R))

/-- Exact non-halting boundary predicate on `R` for mode `C10`. -/
private def SafeC10_189 (R : List (ℕ × ℕ)) : Prop :=
  ∀ b2 p R8, R = (0, b2) :: p :: R8 → b2 % 3 ≠ 0

/-- Every `C10` configuration satisfying `SafeC10_189 R` transitions without halting and preserves
  `Inv189`. -/
private theorem mode_C10_safe_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hSafe : SafeC10_189 R) :
    ∃ m' L' R', ((cfg_C10 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv189 m' L' R' := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨.CL0, (1, 0) :: L, [(0, 0)], ?_, by simp [Inv189]⟩
    dsimp only [evalStackCfg]; unfold cfg_C10 cfg_CL0
    rw [encLeft_d1_s0 L, encRight_d0_s0 []]
    execute 3
  · rcases a1 with _ | a4
    · rcases mod3_cases b2 with hb5_0 | hb5_1 | hb5_2
      · rcases R3 with _ | ⟨p, R8⟩
        · refine ⟨.B00, (0, 0) :: (0, 0) :: L, [], ?_, by simp [Inv189]⟩
          dsimp only [evalStackCfg]; unfold cfg_C10 cfg_B00
          rw [encRight_mod3 0 b2 [], hb5_0, encRight_d0_s0 [], encLeft_d0_s0 ((0, 0) :: L),
            encLeft_d0_s0 L]
          execute 3
        · exact False.elim (hSafe b2 p R8 rfl hb5_0)
      · refine ⟨.B00, (0, 0) :: (0, 0) :: L, R3, ?_, by simp [Inv189]⟩
        dsimp only [evalStackCfg]; unfold cfg_C10 cfg_B00
        rw [encRight_mod3 0 b2 R3, hb5_1, encRight_d0_s1 R3, encLeft_d0_s0 ((0, 0) :: L),
          encLeft_d0_s0 L]
        execute 3
      · refine ⟨.C10, (0, 0) :: (0, 0) :: L, R3, ?_, Or.inl (by simp)⟩
        dsimp only [evalStackCfg]; unfold cfg_C10
        rw [encRight_mod3 0 b2 R3, hb5_2, encRight_d0_s2 R3, encLeft_d0_s0 ((0, 0) :: L),
          encLeft_d0_s0 L]
        execute 4
    · rcases a4 with _ | a11
      · rcases mod3_cases b2 with hb12_0 | hb12_1 | hb12_2
        · refine ⟨.CL0, (0, 0) :: L, (0, 1) :: R3, ?_, by simp [Inv189]⟩
          dsimp only [evalStackCfg]; unfold cfg_C10 cfg_CL0
          rw [encRight_succ 0 b2 R3, encRight_mod3 0 b2 R3, hb12_0, encRight_d0_s0 R3,
            encLeft_d0_s0 L, encRight_d0_s1 R3]
          execute 4
        · refine ⟨.CL0, (0, 0) :: L, (0, 2) :: R3, ?_, by simp [Inv189]⟩
          dsimp only [evalStackCfg]; unfold cfg_C10 cfg_CL0
          rw [encRight_succ 0 b2 R3, encRight_mod3 0 b2 R3, hb12_1, encRight_d0_s1 R3,
            encLeft_d0_s0 L, encRight_d0_s2 R3]
          execute 4
        · refine ⟨.CL0, (1, 0) :: (bumpHead (bumpHead L)), (0, 0) :: R3, ?_, by simp [Inv189]⟩
          dsimp only [evalStackCfg]; unfold cfg_C10 cfg_CL0
          rw [encRight_succ 0 b2 R3, encRight_mod3 0 b2 R3, hb12_2, encRight_d0_s2 R3,
            encLeft_d1_s0 (bumpHead (bumpHead L)), ← encLeft_cons_one (bumpHead L),
              ← encLeft_cons_one L, encRight_d0_s0 R3]
          execute 13
      · refine ⟨.CL0, (0, 0) :: L, (0, 0) :: (a11, b2) :: R3, ?_, by simp [Inv189]⟩
        dsimp only [evalStackCfg]; unfold cfg_C10 cfg_CL0
        rw [encRight_succ (a11 + 1) b2 R3, encRight_succ a11 b2 R3, encLeft_d0_s0 L,
          encRight_d0_s0 ((a11, b2) :: R3)]
        execute 4

/-- Exact halting characterization for `C10`: whenever `R = (0, b2) :: p :: R8` with `b2 % 3 = 0`,
  `cfg_C10 L R` halts in 3 steps. -/
private theorem mode_C10_zero_s0_cons_halts (L : List (ℕ × ℕ)) (b2 : ℕ) (hb2 : b2 % 3 = 0)
    (p : ℕ × ℕ) (R8 : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C10 L ((0, b2) :: p :: R8)) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  rcases p with ⟨a6, b7⟩
  rcases a6 with _ | a9
  · rcases mod3_cases b7 with hb10_0 | hb10_1 | hb10_2
    · refine
        ⟨⟨some B,
          ⟨1, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L,
            (0 : Fin 2) >> encRight R8⟩⟩, ?_, rfl⟩
      unfold cfg_C10
      rw [encRight_mod3 0 b2 (((0), b7) :: R8), hb2, encRight_d0_s0 (((0), b7) :: R8),
        encRight_mod3 0 b7 R8, hb10_0, encRight_d0_s0 R8]
      execute 3
    · refine
        ⟨⟨some B,
          ⟨1, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L,
            (0 : Fin 2) >> (0 : Fin 2) >> encRight R8⟩⟩, ?_, rfl⟩
      unfold cfg_C10
      rw [encRight_mod3 0 b2 (((0), b7) :: R8), hb2, encRight_d0_s0 (((0), b7) :: R8),
        encRight_mod3 0 b7 R8, hb10_1, encRight_d0_s1 R8]
      execute 3
    · refine
        ⟨⟨some B,
          ⟨1, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L,
            (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R8⟩⟩, ?_, rfl⟩
      unfold cfg_C10
      rw [encRight_mod3 0 b2 (((0), b7) :: R8), hb2, encRight_d0_s0 (((0), b7) :: R8),
        encRight_mod3 0 b7 R8, hb10_2, encRight_d0_s2 R8]
      execute 3
  · refine
      ⟨⟨some B,
        ⟨1, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L,
          encRight ((a9, b7) :: R8)⟩⟩, ?_, rfl⟩
    unfold cfg_C10
    rw [encRight_mod3 0 b2 (((a9 + 1), b7) :: R8), hb2, encRight_d0_s0 (((a9 + 1), b7) :: R8),
      encRight_succ a9 b7 R8]
    execute 3

/-- Halting counterexample inside `Inv189` in mode `C10`. -/
private theorem counterexample_inv189_C10_halts :
    Inv189 .C10 [(0, 0)] [(0, 0), (0, 0)] ∧
    ∃ cfg', ((cfg_C10 [(0, 0)] [(0, 0), (0, 0)]) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone :=
  ⟨Or.inl (by simp), mode_C10_zero_s0_cons_halts [(0, 0)] 0 rfl (0, 0) []⟩

/-- Halting preimage inside `Inv189` starting in 100% halt-free mode `B00` (halts in 7 steps). -/
private theorem counterexample_inv189_B00_halts :
    Inv189 .B00 [(0, 0)] [(0, 0), (0, 0), (0, 0)] ∧
    ∃ cfg', ((cfg_B00 [(0, 0)] [(0, 0), (0, 0), (0, 0)]) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  refine ⟨by simp [Inv189], ?_⟩
  have h1 : (cfg_B00 [(0, 0)] [(0, 0), (0, 0), (0, 0)]) [target_tm]⊢⁺
      cfg_C10 [(1, 0)] [(0, 0), (0, 0)] := by
    unfold cfg_B00 cfg_C10
    rw [encRight_d0_s0 [(0, 0), (0, 0)], encLeft_succ 0 0 []]
    execute 4
  obtain ⟨cfg', h2, hhalt⟩ := mode_C10_zero_s0_cons_halts [(1, 0)] 0 rfl (0, 0) []
  exact ⟨cfg', stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar h2), hhalt⟩

/-- Halting preimage inside `Inv189` starting in 100% halt-free mode `CL0` (halts in 11 steps). -/
private theorem counterexample_inv189_CL0_three_halts :
    Inv189 .CL0 [(3, 0)] [(0, 0), (0, 0)] ∧
    ∃ cfg', ((cfg_CL0 [(3, 0)] [(0, 0), (0, 0)]) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  refine ⟨by simp [Inv189], ?_⟩
  have h1 : (cfg_CL0 [(3, 0)] [(0, 0), (0, 0)]) [target_tm]⊢⁺
      cfg_C10 [(0, 0), (0, 0)] [(0, 0), (0, 0)] := by
    unfold cfg_CL0 cfg_C10
    rw [encLeft_succ 2 0 [], encLeft_succ 1 0 [], encLeft_succ 0 0 [], encLeft_zero 0 [],
        encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 []]
    execute 8
  obtain ⟨cfg', h2, hhalt⟩ := mode_C10_zero_s0_cons_halts [(0, 0), (0, 0)] 0 rfl (0, 0) []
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
  refine Or.inr ⟨.C10, .C10, (0, 2), id, fun L => (0, 0) :: (0, 0) :: L, fun s => by
    simp; omega, ?_⟩
  intro z L R
  dsimp only [evalStackCfg]
  exact c10_s2_step L (z :: R)

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩,
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    ⟨1, 1, 1, 1, 1, 1, 1, 3, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.CL0, .B00, .C10], by decide, by intro m; cases m <;> decide⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer,
    stack_system_closed⟩

end BusyBeaver.M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_1LC0LF_0RC1LC
