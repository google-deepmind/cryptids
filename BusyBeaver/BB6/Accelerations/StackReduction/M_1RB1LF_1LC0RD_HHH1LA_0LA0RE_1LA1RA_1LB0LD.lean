/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD`

Formal `HasStackReduction` proof for `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD`,
a 6-mode symmetric `(2, 2)`-separator pair-stack (`dSym = 1, sSym = 0`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LF_1LC0RD_HHH1LA_0LA0RE_1LA1RA_1LB0LD

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => none
  | 2, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 3, Stmt.write 0 Dir.left)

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

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R) := rfl


private theorem encLeft_mod2 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 2) :: L) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encLeft_zero_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_zero_sep1 (L : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_one_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_one_sep1 (L : List (ℕ × ℕ)) :
    encLeft ((1,
      1) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_cons_simp (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (1 : Fin 2) >> ((encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([1] : List (Fin 2)) ^ a)) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm a 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_mod2 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = encRight ((d, b % 2) :: R) := by
  simp only [encRight_cons, Nat.mod_mod]

private theorem encRight_zero_sep0 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_zero_sep1 (R : List (ℕ × ℕ)) :
    encRight ((0, 1) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_one_sep0 (R : List (ℕ × ℕ)) :
    encRight ((1, 0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_one_sep1 (R : List (ℕ × ℕ)) :
    encRight ((1,
      1) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_two_sep0 (R : List (ℕ × ℕ)) :
    encRight ((2,
      0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_two_sep1 (R : List (ℕ × ℕ)) :
    encRight ((2,
      1) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
        encRight R := rfl

private theorem encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (1 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_cons_simp (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm d 1, list_pow_add, listblank_append_right_assoc]
  rfl

@[simp] private theorem encLeft_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead]
  · exact (encLeft_succ a b L').symm

@[simp] private theorem encRight_cons_one (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bumpHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [bumpHead]
  · exact (encRight_succ d b R').symm

@[simp] private theorem encLeft_bumpHead_head (L : List (ℕ × ℕ)) :
    (encLeft (bumpHead L)).head = 1 := by
  rw [← encLeft_cons_one]; exact Turing.ListBlank.head_cons _ _

@[simp] private theorem encLeft_bumpHead_tail (L : List (ℕ × ℕ)) :
    (encLeft (bumpHead L)).tail = encLeft L := by
  rw [← encLeft_cons_one]; exact Turing.ListBlank.tail_cons _ _

@[simp] private theorem encRight_bumpHead_head (R : List (ℕ × ℕ)) :
    (encRight (bumpHead R)).head = 1 := by
  rw [← encRight_cons_one]; exact Turing.ListBlank.head_cons _ _

@[simp] private theorem encRight_bumpHead_tail (R : List (ℕ × ℕ)) :
    (encRight (bumpHead R)).tail = encRight R := by
  rw [← encRight_cons_one]; exact Turing.ListBlank.tail_cons _ _

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil, encLeft_cons_one, encRight_cons_one,
    encLeft_bumpHead_head, encLeft_bumpHead_tail, encRight_bumpHead_head, encRight_bumpHead_tail,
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

private def cfg_A0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_B0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_B1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft L, [0] +> encRight R⟩⟩

private def cfg_D1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, encLeft L, [0] +> encRight R⟩⟩

private def cfg_FL (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{F}} (encRight R)

private def cfg_BR (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{B}}> (encRight R)

private inductive StackMode
  | A0
  | B0
  | B1
  | D1
  | FL
  | BR
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .A0, L, R => cfg_A0 L R
  | .B0, L, R => cfg_B0 L R
  | .B1, L, R => cfg_B1 L R
  | .D1, L, R => cfg_D1 L R
  | .FL, L, R => cfg_FL L R
  | .BR, L, R => cfg_BR L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- Mode Closure Lemmas
-- ============================================================================

private theorem mode_A0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_A0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine ⟨cfg_BR (bumpHead L) R, ?_, Or.inl ⟨.BR, bumpHead L, R, rfl⟩⟩
  unfold cfg_A0 cfg_BR
  execute 1

private def bump4 (R : List (ℕ × ℕ)) : List (ℕ × ℕ) := bumpHead (bumpHead (bumpHead (bumpHead R)))
private def pushOne (L : List (ℕ × ℕ)) : List (ℕ × ℕ) := (1, 1) :: L

private theorem b0_peel_step (L' R : List (ℕ × ℕ)) (b : ℕ) (hb : b % 2 = 1) :
    ((cfg_B0 ((1, b) :: L') R) [target_tm]⊢⁺ cfg_B0 L' (bump4 R)) := by
  unfold cfg_B0 bump4
  rw [encLeft_mod2 1 b L', hb, encLeft_one_sep1]
  execute 4

private theorem b0_peel_all (L' R : List (ℕ × ℕ)) (k : ℕ) :
    ((cfg_B0 (pushOne^[k] L') R) [target_tm]⊢* cfg_B0 L' (bump4^[k] R)) := by
  induction k generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have hstep : ((cfg_B0 (pushOne^[k + 1] L') R) [target_tm]⊢⁺
                  cfg_B0 (pushOne^[k] L') (bump4 R)) := by
      rw [Function.iterate_succ_apply']
      exact b0_peel_step (pushOne^[k] L') R 1 rfl
    have hrest := ih (bump4 R)
    have hcomb := stepPlus_stepStar (stepPlus_stepStar_stepPlus hstep hrest)
    rw [Function.iterate_succ]
    exact hcomb

private theorem b0_peel_all_step (L' R : List (ℕ × ℕ)) (b : ℕ) (hb : b % 2 = 1) (k : ℕ) :
    ((cfg_B0 ((1, b) :: pushOne^[k] L') R) [target_tm]⊢⁺ cfg_B0 L' (bump4^[k] (bump4 R))) := by
  have hstep : ((cfg_B0 ((1, b) :: pushOne^[k] L') R) [target_tm]⊢⁺
                cfg_B0 (pushOne^[k] L') (bump4 R)) := by
    exact b0_peel_step (pushOne^[k] L') R b hb
  have hrest := b0_peel_all L' (bump4 R) k
  exact stepPlus_stepStar_stepPlus hstep hrest

private theorem mode_B0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_B0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨⟨some C, ⟨0, default, encRight (bumpHead R)⟩⟩, ?_, Or.inr rfl⟩
    unfold cfg_B0
    execute 1
  · rcases a with _ | ⟨_ | a'⟩
    · have hm := encLeft_mod2 0 b L'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_A0 L' (bumpHead (bumpHead R)), ?_, Or.inl ⟨.A0, L', bumpHead (bumpHead R), rfl⟩⟩
        unfold cfg_B0 cfg_A0
        rw [hm, hb, encLeft_zero_sep0]
        execute 2
      · refine
          ⟨cfg_BR ((0, 0) :: L') (bumpHead (bumpHead R)), ?_, Or.inl
            ⟨.BR, (0, 0) :: L', bumpHead (bumpHead R), rfl⟩⟩
        unfold cfg_B0 cfg_BR
        rw [hm, hb, encLeft_zero_sep1, encLeft_zero_sep0]
        execute 3
    · have hm := encLeft_mod2 1 b L'
      rcases mod2_cases b with hb | hb
      · rcases L' with _ | ⟨⟨a2, b2⟩, L2⟩
        · refine
            ⟨cfg_B0 [] (bumpHead (bumpHead (bumpHead (bumpHead R)))), ?_, Or.inl
              ⟨.B0, [], bumpHead (bumpHead (bumpHead (bumpHead R))), rfl⟩⟩
          unfold cfg_B0
          rw [hm, hb, encLeft_one_sep0, encLeft_nil]
          execute 4
        · refine
            ⟨cfg_B1 ((a2, b2) :: L2) (bumpHead (bumpHead R)), ?_, Or.inl
              ⟨.B1, (a2, b2) :: L2, bumpHead (bumpHead R), rfl⟩⟩
          unfold cfg_B0 cfg_B1
          rw [hm, hb, encLeft_one_sep0, encLeft_cons_simp a2 b2 L2]
          execute 11
      · refine
          ⟨cfg_B0 L' (bumpHead (bumpHead (bumpHead (bumpHead R)))), b0_peel_all_step L' R b hb 0,
            Or.inl ⟨.B0, L', bumpHead (bumpHead (bumpHead (bumpHead R))), rfl⟩⟩
    · refine
        ⟨cfg_FL ((a', b) :: L') (bumpHead (bumpHead (bumpHead R))), ?_, Or.inl
          ⟨.FL, (a', b) :: L', bumpHead (bumpHead (bumpHead R)), rfl⟩⟩
      unfold cfg_B0 cfg_FL
      rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L']
      execute 3

private theorem mode_B1_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_B1 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨⟨some C, ⟨0, default, encRight ((0, 0) :: R)⟩⟩, ?_, Or.inr rfl⟩
    unfold cfg_B1
    rw [encRight_zero_sep0]
    execute 1
  · rcases a with _ | ⟨_ | a'⟩
    · have hm := encLeft_mod2 0 b L'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_A0 L' ((1, 0) :: R), ?_, Or.inl ⟨.A0, L', (1, 0) :: R, rfl⟩⟩
        unfold cfg_B1 cfg_A0
        rw [hm, hb, encLeft_zero_sep0, encRight_one_sep0]
        execute 2
      · refine
          ⟨cfg_BR ((0, 0) :: L') ((1, 0) :: R), ?_, Or.inl ⟨.BR, (0, 0) :: L', (1, 0) :: R, rfl⟩⟩
        unfold cfg_B1 cfg_BR
        rw [hm, hb, encLeft_zero_sep1, encLeft_zero_sep0, encRight_one_sep0]
        execute 3
    · have hm := encLeft_mod2 1 b L'
      rcases mod2_cases b with hb | hb
      · rcases L' with _ | ⟨⟨a2, b2⟩, L2⟩
        · refine ⟨cfg_B0 [] ((3, 0) :: R), ?_, Or.inl ⟨.B0, [], (3, 0) :: R, rfl⟩⟩
          unfold cfg_B1 cfg_B0
          rw [hm, hb, encLeft_one_sep0, encLeft_nil]
          execute 4
        · refine
            ⟨cfg_B1 ((a2, b2) :: L2) ((1, 0) :: R), ?_, Or.inl
              ⟨.B1, (a2, b2) :: L2, (1, 0) :: R, rfl⟩⟩
          unfold cfg_B1
          rw [hm, hb, encLeft_one_sep0, encLeft_cons_simp a2 b2 L2, encRight_one_sep0]
          execute 11
      · refine ⟨cfg_B0 L' ((3, 0) :: R), ?_, Or.inl ⟨.B0, L', (3, 0) :: R, rfl⟩⟩
        unfold cfg_B1 cfg_B0
        rw [hm, hb, encLeft_one_sep1]
        execute 4
    · refine
        ⟨cfg_FL ((a', b) :: L') ((2, 0) :: R), ?_, Or.inl ⟨.FL, (a', b) :: L', (2, 0) :: R, rfl⟩⟩
      unfold cfg_B1 cfg_FL
      rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encRight_two_sep0]
      execute 3

private theorem mode_D1_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_D1 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨cfg_B1 [(0, 0)] R, ?_, Or.inl ⟨.B1, [(0, 0)], R, rfl⟩⟩
    unfold cfg_D1 cfg_B1
    rw [encLeft_zero_sep0]
    execute 2
  · rcases a with _ | a'
    · have hm := encLeft_mod2 0 b L'
      rcases mod2_cases b with hb | hb
      · rcases L' with _ | ⟨⟨a2, b2⟩, L2⟩
        · refine ⟨cfg_B0 [] ((1, 1) :: R), ?_, Or.inl ⟨.B0, [], (1, 1) :: R, rfl⟩⟩
          unfold cfg_D1 cfg_B0
          rw [hm, hb, encLeft_zero_sep0, encLeft_nil, encRight_one_sep1]
          execute 3
        · rcases a2 with _ | a2'
          · have hm2 := encLeft_mod2 0 b2 L2
            rcases mod2_cases b2 with hb2 | hb2
            · refine
                ⟨⟨some C,
                  ⟨0, encLeft L2,
                    encRight (bumpHead (bumpHead (bumpHead (bumpHead (bumpHead R)))))⟩⟩, ?_,
                      Or.inr rfl⟩
              unfold cfg_D1
              rw [hm, hb, encLeft_zero_sep0, hm2, hb2, encLeft_zero_sep0]
              execute 12
            · refine
                ⟨⟨some C,
                  ⟨0, (0 : Fin 2) >> encLeft L2,
                    encRight (bumpHead (bumpHead (bumpHead (bumpHead (bumpHead R)))))⟩⟩, ?_,
                      Or.inr rfl⟩
              unfold cfg_D1
              rw [hm, hb, encLeft_zero_sep0, hm2, hb2, encLeft_zero_sep1]
              execute 12
          · refine
              ⟨cfg_BR ((a2', b2) :: L2) ((2, 1) :: R), ?_, Or.inl
                ⟨.BR, (a2', b2) :: L2, (2, 1) :: R, rfl⟩⟩
            unfold cfg_D1 cfg_BR
            rw [hm, hb, encLeft_zero_sep0, encLeft_succ a2' b2 L2, encRight_two_sep1]
            execute 3
      · refine ⟨cfg_B0 L' ((1, 1) :: R), ?_, Or.inl ⟨.B0, L', (1, 1) :: R, rfl⟩⟩
        unfold cfg_D1 cfg_B0
        rw [hm, hb, encLeft_zero_sep1, encRight_one_sep1]
        execute 3
    · refine
        ⟨cfg_FL ((a', b) :: L') ((0, 1) :: R), ?_, Or.inl ⟨.FL, (a', b) :: L', (0, 1) :: R, rfl⟩⟩
      unfold cfg_D1 cfg_FL
      rw [encLeft_succ a' b L', encRight_zero_sep1]
      execute 2

private theorem mode_FL_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_FL L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨cfg_B0 [] (bumpHead R), ?_, Or.inl ⟨.B0, [], bumpHead R, rfl⟩⟩
    unfold cfg_FL cfg_B0
    execute 1
  · rcases a with _ | a'
    · have hm := encLeft_mod2 0 b L'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_D1 L' R, ?_, Or.inl ⟨.D1, L', R, rfl⟩⟩
        unfold cfg_FL cfg_D1
        rw [hm, hb, encLeft_zero_sep0]
        execute 1
      · refine ⟨cfg_B1 (bumpHead L') R, ?_, Or.inl ⟨.B1, bumpHead L', R, rfl⟩⟩
        unfold cfg_FL cfg_B1
        rw [hm, hb, encLeft_zero_sep1]
        execute 3
    · refine ⟨cfg_BR ((a', b) :: L') (bumpHead R), ?_, Or.inl ⟨.BR, (a', b) :: L', bumpHead R, rfl⟩⟩
      unfold cfg_FL cfg_BR
      rw [encLeft_succ a' b L', encLeft_cons_simp a' b L']
      execute 4

private theorem mode_BR_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · exact mode_B0_closed L []
  · rcases d with _ | ⟨_ | ⟨_ | d'⟩⟩
    · have hm := encRight_mod2 0 b R'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_B0 (bumpHead L) R', ?_, Or.inl ⟨.B0, bumpHead L, R', rfl⟩⟩
        unfold cfg_BR cfg_B0
        rw [hm, hb, encRight_zero_sep0]
        execute 3
      · refine ⟨cfg_B1 (bumpHead L) R', ?_, Or.inl ⟨.B1, bumpHead L, R', rfl⟩⟩
        unfold cfg_BR cfg_B1
        rw [hm, hb, encRight_zero_sep1]
        execute 3
    · have hm := encRight_mod2 1 b R'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_BR ((0, 0) :: L) (bumpHead R'), ?_, Or.inl ⟨.BR, (0, 0) :: L, bumpHead R', rfl⟩⟩
        unfold cfg_BR
        rw [hm, hb, encRight_one_sep0, encLeft_zero_sep0]
        execute 4
      · refine
          ⟨cfg_BR ((0, 0) :: L) ((0, 0) :: R'), ?_, Or.inl ⟨.BR, (0, 0) :: L, (0, 0) :: R', rfl⟩⟩
        unfold cfg_BR
        rw [hm, hb, encRight_one_sep1, encLeft_zero_sep0, encRight_zero_sep0]
        execute 4
    · have hm := encRight_mod2 2 b R'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_A0 ((0, 1) :: L) R', ?_, Or.inl ⟨.A0, (0, 1) :: L, R', rfl⟩⟩
        unfold cfg_BR cfg_A0
        rw [hm, hb, encRight_two_sep0, encLeft_zero_sep1]
        execute 3
      · refine ⟨cfg_B0 ((1, 1) :: L) R', ?_, Or.inl ⟨.B0, (1, 1) :: L, R', rfl⟩⟩
        unfold cfg_BR cfg_B0
        rw [hm, hb, encRight_two_sep1, encLeft_one_sep1]
        execute 4
    · refine
        ⟨cfg_FL ((0, 1) :: L) ((d', b) :: R'), ?_, Or.inl ⟨.FL, (0, 1) :: L, (d', b) :: R', rfl⟩⟩
      unfold cfg_BR cfg_FL
      rw [encRight_succ (d' + 2) b R', encRight_succ (d' + 1) b R', encRight_succ d' b R',
        encRight_cons_simp d' b R', encLeft_zero_sep1]
      execute 4

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | A0 => exact mode_A0_closed L R
  | B0 => exact mode_B0_closed L R
  | B1 => exact mode_B1_closed L R
  | D1 => exact mode_D1_closed L R
  | FL => exact mode_FL_closed L R
  | BR => exact mode_BR_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ((init []) [target_tm]⊢⁺ evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.B0, [(1, 1), (0, 0), (0, 0)], [], ?_, by decide, ⟨(1, 1), by decide, by decide⟩⟩
  rw [init_nil]
  dsimp only [evalStackCfg, cfg_B0]
  rw [encLeft_one_sep1, encLeft_zero_sep0, encLeft_zero_sep0, encLeft_nil,
      zero_cons_default, encRight_nil]
  execute 33

-- ============================================================================
-- Audit Obligations for `IsStackCryptid`
-- ============================================================================

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 := by
  simp only [encLeft_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((d, b) :: R)).head = 1 := by
  simp only [encRight_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encLeft_zero_sep0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' L''] at h1; contradiction
    · rw [hb1, encLeft_zero_sep1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' L''] at h1; contradiction
  · rw [encLeft_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encLeft_head] at h1
    contradiction

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encRight_zero_sep0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head d' b' R''] at h1; contradiction
    · rw [hb1, encRight_zero_sep1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head d' b' R''] at h1; contradiction
  · rw [encRight_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encRight_head] at h1
    contradiction

private theorem valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | A0 => exact ⟨A, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | B0 => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | B1 => exact ⟨B, .id [], .id [0], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | D1 => exact ⟨D, .id [], .id [0], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | FL => exact ⟨F, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | BR => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩

-- ============================================================================
-- Section 7B: Halt-Free Mode Theorems (`A0, FL, B0/B1/BR-cons`) & Contractions
-- ============================================================================

/-- Mode `A0` is 100% halt-free on all `(L, R)`. -/
private theorem mode_A0_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ m' L' R', (cfg_A0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R' := by
  refine ⟨.BR, bumpHead L, R, ?_⟩
  dsimp only [evalStackCfg]; unfold cfg_A0 cfg_BR; execute 1

/-- Mode `FL` is 100% halt-free on all `(L, R)`. -/
private theorem mode_FL_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ m' L' R', (cfg_FL L R) [target_tm]⊢⁺ evalStackCfg m' L' R' := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨.B0, [], bumpHead R, ?_⟩
    dsimp only [evalStackCfg]; unfold cfg_FL cfg_B0; execute 1
  · rcases a with _ | a'
    · have hm := encLeft_mod2 0 b L'
      rcases mod2_cases b with hb | hb
      · refine ⟨.D1, L', R, ?_⟩
        dsimp only [evalStackCfg]; unfold cfg_FL cfg_D1
        rw [hm, hb, encLeft_zero_sep0]; execute 1
      · refine ⟨.B1, bumpHead L', R, ?_⟩
        dsimp only [evalStackCfg]; unfold cfg_FL cfg_B1
        rw [hm, hb, encLeft_zero_sep1]; execute 3
    · refine ⟨.BR, (a', b) :: L', bumpHead R, ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_FL cfg_BR
      rw [encLeft_succ a' b L', encLeft_cons_simp a' b L']; execute 4

/-- Mode `B0` is 100% halt-free on any non-empty left stack `(a, b) :: L'`. -/
private theorem mode_B0_cons_nonhalting (a b : ℕ) (L' R : List (ℕ × ℕ)) :
    ∃ m' L'' R', (cfg_B0 ((a, b) :: L') R) [target_tm]⊢⁺ evalStackCfg m' L'' R' := by
  rcases a with _ | ⟨_ | a'⟩
  · have hm := encLeft_mod2 0 b L'
    rcases mod2_cases b with hb | hb
    · refine ⟨.A0, L', bumpHead (bumpHead R), ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_B0 cfg_A0
      rw [hm, hb, encLeft_zero_sep0]; execute 2
    · refine ⟨.BR, (0, 0) :: L', bumpHead (bumpHead R), ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_B0 cfg_BR
      rw [hm, hb, encLeft_zero_sep1, encLeft_zero_sep0]; execute 3
  · have hm := encLeft_mod2 1 b L'
    rcases mod2_cases b with hb | hb
    · rcases L' with _ | ⟨⟨a2, b2⟩, L2⟩
      · refine ⟨.B0, [], bumpHead (bumpHead (bumpHead (bumpHead R))), ?_⟩
        dsimp only [evalStackCfg]; unfold cfg_B0
        rw [hm, hb, encLeft_one_sep0, encLeft_nil]; execute 4
      · refine ⟨.B1, (a2, b2) :: L2, bumpHead (bumpHead R), ?_⟩
        dsimp only [evalStackCfg]; unfold cfg_B0 cfg_B1
        rw [hm, hb, encLeft_one_sep0, encLeft_cons_simp a2 b2 L2]; execute 11
    · refine ⟨.B0, L', bumpHead (bumpHead (bumpHead (bumpHead R))), ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_B0
      rw [hm, hb, encLeft_one_sep1]; execute 4
  · refine ⟨.FL, (a', b) :: L', bumpHead (bumpHead (bumpHead R)), ?_⟩
    dsimp only [evalStackCfg]; unfold cfg_B0 cfg_FL
    rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L']; execute 3

/-- Mode `B1` is 100% halt-free on any non-empty left stack `(a, b) :: L'`. -/
private theorem mode_B1_cons_nonhalting (a b : ℕ) (L' R : List (ℕ × ℕ)) :
    ∃ m' L'' R', (cfg_B1 ((a, b) :: L') R) [target_tm]⊢⁺ evalStackCfg m' L'' R' := by
  rcases a with _ | ⟨_ | a'⟩
  · have hm := encLeft_mod2 0 b L'
    rcases mod2_cases b with hb | hb
    · refine ⟨.A0, L', (1, 0) :: R, ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_B1 cfg_A0
      rw [hm, hb, encLeft_zero_sep0, encRight_one_sep0]; execute 2
    · refine ⟨.BR, (0, 0) :: L', (1, 0) :: R, ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_B1 cfg_BR
      rw [hm, hb, encLeft_zero_sep1, encLeft_zero_sep0, encRight_one_sep0]; execute 3
  · have hm := encLeft_mod2 1 b L'
    rcases mod2_cases b with hb | hb
    · rcases L' with _ | ⟨⟨a2, b2⟩, L2⟩
      · refine ⟨.B0, [], (3, 0) :: R, ?_⟩
        dsimp only [evalStackCfg]; unfold cfg_B1 cfg_B0
        rw [hm, hb, encLeft_one_sep0, encLeft_nil]; execute 4
      · refine ⟨.B1, (a2, b2) :: L2, (1, 0) :: R, ?_⟩
        dsimp only [evalStackCfg]; unfold cfg_B1
        rw [hm, hb, encLeft_one_sep0, encLeft_cons_simp a2 b2 L2, encRight_one_sep0]; execute 11
    · refine ⟨.B0, L', (3, 0) :: R, ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_B1 cfg_B0
      rw [hm, hb, encLeft_one_sep1]; execute 4
  · refine ⟨.FL, (a', b) :: L', (2, 0) :: R, ?_⟩
    dsimp only [evalStackCfg]; unfold cfg_B1 cfg_FL
    rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encRight_two_sep0]; execute 3

/-- Mode `BR` is 100% halt-free on any non-empty right stack `(d, b) :: R'`. -/
private theorem mode_BR_cons_R_nonhalting (d b : ℕ) (L R' : List (ℕ × ℕ)) :
    ∃ m' L' R'', (cfg_BR L ((d, b) :: R')) [target_tm]⊢⁺ evalStackCfg m' L' R'' := by
  rcases d with _ | ⟨_ | ⟨_ | d'⟩⟩
  · have hm := encRight_mod2 0 b R'
    rcases mod2_cases b with hb | hb
    · refine ⟨.B0, bumpHead L, R', ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_BR cfg_B0
      rw [hm, hb, encRight_zero_sep0]; execute 3
    · refine ⟨.B1, bumpHead L, R', ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_BR cfg_B1
      rw [hm, hb, encRight_zero_sep1]; execute 3
  · have hm := encRight_mod2 1 b R'
    rcases mod2_cases b with hb | hb
    · refine ⟨.BR, (0, 0) :: L, bumpHead R', ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_BR
      rw [hm, hb, encRight_one_sep0, encLeft_zero_sep0]; execute 4
    · refine ⟨.BR, (0, 0) :: L, (0, 0) :: R', ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_BR
      rw [hm, hb, encRight_one_sep1, encLeft_zero_sep0, encRight_zero_sep0]; execute 4
  · have hm := encRight_mod2 2 b R'
    rcases mod2_cases b with hb | hb
    · refine ⟨.A0, (0, 1) :: L, R', ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_BR cfg_A0
      rw [hm, hb, encRight_two_sep0, encLeft_zero_sep1]; execute 3
    · refine ⟨.B0, (1, 1) :: L, R', ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_BR cfg_B0
      rw [hm, hb, encRight_two_sep1, encLeft_one_sep1]; execute 4
  · refine ⟨.FL, (0, 1) :: L, (d', b) :: R', ?_⟩
    dsimp only [evalStackCfg]; unfold cfg_BR cfg_FL
    rw [encRight_succ (d' + 2) b R', encRight_succ (d' + 1) b R', encRight_succ d' b R',
      encRight_cons_simp d' b R', encLeft_zero_sep1]
    execute 4

/-- 1-step `BR` unit right-pop contraction (`(1, 0) :: R' ↦ bumpHead R'`). -/
private theorem br_one_s0_step (L R' : List (ℕ × ℕ)) :
    (cfg_BR L ((1, 0) :: R')) [target_tm]⊢⁺ cfg_BR ((0, 0) :: L) (bumpHead R') := by
  unfold cfg_BR
  rw [encRight_one_sep0, encLeft_zero_sep0]
  execute 4

/-- 2-step `A0 -> BR` contraction on `(0, 0) :: R'`. -/
private theorem a0_br_zero_s0_two_steps (L R' : List (ℕ × ℕ)) :
    (cfg_A0 L ((0, 0) :: R')) [target_tm]⊢⁺ cfg_B0 (bumpHead (bumpHead L)) R' := by
  have h1 : (cfg_A0 L ((0, 0) :: R')) [target_tm]⊢⁺ cfg_BR (bumpHead L) ((0, 0) :: R') := by
    unfold cfg_A0 cfg_BR; execute 1
  have h2 : (cfg_BR (bumpHead L) ((0,
    0) :: R')) [target_tm]⊢⁺ cfg_B0 (bumpHead (bumpHead L)) R' := by
    unfold cfg_BR cfg_B0; rw [encRight_zero_sep0]; execute 3
  exact stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar h2)

private def normStack2 (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  S.map (fun p => (p.1, p.2 % 2))

private theorem encLeft_normStack2 (L : List (ℕ × ℕ)) :
    encLeft (normStack2 L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    change encLeft ((a, b % 2) :: normStack2 L') = encLeft ((a, b) :: L')
    rw [encLeft_cons, encLeft_cons, ih, Nat.mod_mod]

private theorem encRight_normStack2 (R : List (ℕ × ℕ)) :
    encRight (normStack2 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    change encRight ((d, b % 2) :: normStack2 R') = encRight ((d, b) :: R')
    rw [encRight_cons, encRight_cons, ih, Nat.mod_mod]

/-- Canonical bounded-separator stack invariant (`b ∈ {0, 1}`) for ``. -/
private def ValidStack784 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R,
    (∀ p ∈ L, p.2 < 2) ∧
    (∀ p ∈ R, p.2 < 2) ∧
    cfg = evalStackCfg m L R

private theorem validStack784_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack784 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, _, _, rfl⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_iff_validStack784 (cfg : Cfg (Fin 2) (Fin 6)) :
    IsInStackSystem cfg ↔ ValidStack784 cfg := by
  constructor
  · rintro ⟨m, L, R, rfl⟩
    refine ⟨m, normStack2 L, normStack2 R, ?_, ?_, ?_⟩
    · intro p hp
      rw [normStack2, List.mem_map] at hp
      rcases hp with ⟨q, _, rfl⟩
      exact Nat.mod_lt q.2 (by decide)
    · intro p hp
      rw [normStack2, List.mem_map] at hp
      rcases hp with ⟨q, _, rfl⟩
      exact Nat.mod_lt q.2 (by decide)
    · cases m <;> dsimp [evalStackCfg, cfg_A0, cfg_B0, cfg_B1, cfg_D1, cfg_FL, cfg_BR] <;>
        rw [encLeft_normStack2, encRight_normStack2]
  · exact validStack784_subset cfg

private theorem init_reaches_validStack784 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack784 cfg₀ := by
  rcases init_reaches_stack_system with ⟨m₀, L₀, R₀, h_reach, _, _⟩
  exact ⟨evalStackCfg m₀ L₀ R₀, h_reach, (isInStackSystem_iff_validStack784 _).mp ⟨m₀, L₀, R₀, rfl⟩⟩

private theorem validStack784_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack784 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack784 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases stack_system_closed cfg (validStack784_subset cfg h) with ⟨cfg', h_step, h_res⟩
  refine ⟨cfg', h_step, ?_⟩
  rcases h_res with h_in | h_halt
  · exact Or.inl ((isInStackSystem_iff_validStack784 cfg').mp h_in)
  · exact Or.inr h_halt

/-- Safe stack predicate for `BR`: at least one of `L` or `R` is non-empty. -/
private def SafeBR784 (L R : List (ℕ × ℕ)) : Prop :=
  L ≠ [] ∨ R ≠ []

/-- Note that `cfg_BR L []` and `cfg_B0 L []` are definitionally equal (`(encLeft L) {{B}}>
  default`). -/
private theorem cfg_BR_nil_eq_cfg_B0_nil (L : List (ℕ × ℕ)) : cfg_BR L [] = cfg_B0 L [] := rfl

/-- Under `SafeBR784 L R`, mode `BR` is halt-free and steps into `ValidStack784`. -/
private theorem mode_BR_safe_nonhalting (L R : List (ℕ × ℕ)) (hsafe : SafeBR784 L R) :
    ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧ ValidStack784 cfg' := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · rcases L with _ | ⟨⟨a, b⟩, L'⟩
    · rcases hsafe with hL | hR
      · exact False.elim (hL rfl)
      · exact False.elim (hR rfl)
    · rw [cfg_BR_nil_eq_cfg_B0_nil]
      obtain ⟨m', L'', R', hstep⟩ := mode_B0_cons_nonhalting a b L' []
      exact ⟨evalStackCfg m' L'' R', hstep,
        (isInStackSystem_iff_validStack784 _).mp ⟨m', L'', R', rfl⟩⟩
  · obtain ⟨m', L', R'', hstep⟩ := mode_BR_cons_R_nonhalting d b L R'
    exact ⟨evalStackCfg m' L' R'', hstep,
      (isInStackSystem_iff_validStack784 _).mp ⟨m', L', R'', rfl⟩⟩

/-- Safe left-stack predicate for `D1`: excludes `(0, b) :: (0, b2) :: L2` with `b % 2 = 0`. -/
private def SafeD1_784 (L : List (ℕ × ℕ)) : Prop :=
  L = [] ∨
  (∃ a b L', L = (a + 1, b) :: L') ∨
  (∃ b L', b % 2 = 1 ∧ L = (0, b) :: L') ∨
  (∃ b, L = [(0, b)]) ∨
  (∃ b a2 b2 L2, L = (0, b) :: (a2 + 1, b2) :: L2)

/-- Under `SafeD1_784 L`, mode `D1` is halt-free and steps into `ValidStack784`. -/
private theorem mode_D1_safe_nonhalting (L R : List (ℕ × ℕ)) (hsafe : SafeD1_784 L) :
    ∃ cfg', ((cfg_D1 L R) [target_tm]⊢⁺ cfg') ∧ ValidStack784 cfg' := by
  have hsys : ∃ cfg', ((cfg_D1 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
    rcases hsafe with rfl | ⟨a, b, L', rfl⟩ | ⟨b, L', hb1, rfl⟩ | ⟨b, rfl⟩ | ⟨b, a2, b2, L2, rfl⟩
    · refine ⟨cfg_B1 [(0, 0)] R, ?_, ⟨.B1, [(0, 0)], R, rfl⟩⟩
      unfold cfg_D1 cfg_B1; rw [encLeft_zero_sep0]; execute 2
    · refine ⟨cfg_FL ((a, b) :: L') ((0, 1) :: R), ?_, ⟨.FL, (a, b) :: L', (0, 1) :: R, rfl⟩⟩
      unfold cfg_D1 cfg_FL; rw [encLeft_succ a b L', encRight_zero_sep1]; execute 2
    · refine ⟨cfg_B0 L' ((1, 1) :: R), ?_, ⟨.B0, L', (1, 1) :: R, rfl⟩⟩
      unfold cfg_D1 cfg_B0; rw [encLeft_mod2 0 b L', hb1, encLeft_zero_sep1, encRight_one_sep1];
        execute 3
    · have hm := encLeft_mod2 0 b []
      rcases mod2_cases b with hb0 | hb1
      · refine ⟨cfg_B0 [] ((1, 1) :: R), ?_, ⟨.B0, [], (1, 1) :: R, rfl⟩⟩
        unfold cfg_D1 cfg_B0; rw [hm, hb0, encLeft_zero_sep0, encLeft_nil, encRight_one_sep1];
          execute 3
      · refine ⟨cfg_B0 [] ((1, 1) :: R), ?_, ⟨.B0, [], (1, 1) :: R, rfl⟩⟩
        unfold cfg_D1 cfg_B0; rw [hm, hb1, encLeft_zero_sep1, encRight_one_sep1]; execute 3
    · have hm := encLeft_mod2 0 b ((a2 + 1, b2) :: L2)
      rcases mod2_cases b with hb0 | hb1
      · refine ⟨cfg_BR ((a2, b2) :: L2) ((2, 1) :: R), ?_, ⟨.BR, (a2, b2) :: L2, (2, 1) :: R, rfl⟩⟩
        unfold cfg_D1 cfg_BR
        rw [hm, hb0, encLeft_zero_sep0, encLeft_succ a2 b2 L2, encRight_two_sep1]; execute 3
      · refine
          ⟨cfg_B0 ((a2 + 1, b2) :: L2) ((1, 1) :: R), ?_,
            ⟨.B0, (a2 + 1, b2) :: L2, (1, 1) :: R, rfl⟩⟩
        unfold cfg_D1 cfg_B0
        rw [hm, hb1, encLeft_zero_sep1, encRight_one_sep1]; execute 3
  rcases hsys with ⟨cfg', hstep, hin⟩
  exact ⟨cfg', hstep, (isInStackSystem_iff_validStack784 cfg').mp hin⟩

/-- Left-boundary turnaround from `cfg_FL [] R` into `cfg_B0 [] (bumpHead R)`. -/
private theorem turnaround_FL_nil (R : List (ℕ × ℕ)) :
    (cfg_FL [] R) [target_tm]⊢⁺ cfg_B0 [] (bumpHead R) := by
  unfold cfg_FL cfg_B0; execute 1

/-- Constructive halting from `cfg_B0 [] R` in 1 step. -/
private theorem mode_B0_nil_L_halts (R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_B0 [] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨some C, ⟨0, default, encRight (bumpHead R)⟩⟩, ?_, rfl⟩
  unfold cfg_B0; execute 1

/-- Constructive halting from `cfg_B1 [] R` in 1 step. -/
private theorem mode_B1_nil_L_halts (R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_B1 [] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨some C, ⟨0, default, encRight ((0, 0) :: R)⟩⟩, ?_, rfl⟩
  unfold cfg_B1; rw [encRight_zero_sep0]; execute 1

/-- Constructive halting from `cfg_D1 ((0, 0) :: (0, 0) :: L2) R` in 12 steps. -/
private theorem mode_D1_zero_s0_zero_halts (L2 R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_D1 ((0, 0) :: (0, 0) :: L2) R) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine
    ⟨⟨some C,
      ⟨0, encLeft L2, encRight (bumpHead (bumpHead (bumpHead (bumpHead (bumpHead R)))))⟩⟩, ?_, rfl⟩
  unfold cfg_D1
  rw [encLeft_zero_sep0 ((0, 0) :: L2), encLeft_zero_sep0 L2]
  execute 12

/-- Preimage counterexample: `cfg_FL [] R` satisfies `ValidStack784` (when `R = []`),
 starts in the 100% 1-step halt-free mode `FL`, turns around to `cfg_B0 [] [(0, 0)]`, and halts. -/
private theorem counterexample_validStack_FL_nil_halts :
    ValidStack784 (cfg_FL [] []) ∧
    ∃ cfg', ((cfg_FL [] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨(isInStackSystem_iff_validStack784 _).mp ⟨.FL, [], [], rfl⟩, ?_⟩
  obtain ⟨cfg', h2, hhalt⟩ := mode_B0_nil_L_halts (bumpHead [])
  exact ⟨cfg', stepPlus_stepStar_stepPlus (turnaround_FL_nil []) (stepPlus_stepStar h2), hhalt⟩

private theorem stack_transfer :
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        (evalStackCfg m (x :: z :: L) R) [target_tm]⊢⁺ (evalStackCfg m' (g z :: L) (f R))) ∨
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        (evalStackCfg m L (x :: z :: R)) [target_tm]⊢⁺ (evalStackCfg m' (f L) (g z :: R))) := by
  refine Or.inr ⟨.A0, .B0, (0, 0), id, (fun L => bumpHead (bumpHead L)), ?_, ?_⟩
  · intro s; cases s <;> simp [bumpHead]
  · intro z L R
    exact a0_br_zero_s0_two_steps L (z :: R)
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩,
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    ⟨1, 1, 1, 2, 1, 1, 1, 2, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.A0, .B0, .B1, .D1, .FL, .BR], by decide, by intro m; cases m <;> decide⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB1LF_1LC0RD_HHH1LA_0LA0RE_1LA1RA_1LB0LD
