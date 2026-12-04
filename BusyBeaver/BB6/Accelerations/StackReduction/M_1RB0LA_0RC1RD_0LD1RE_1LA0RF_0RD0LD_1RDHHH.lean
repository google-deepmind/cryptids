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
# Busy Beaver Holdout `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---`

Formal `HasStackReduction` proof for `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---`,
a 3-mode (`BR_n_n`, `AL_n_n`, `DL_n_0`) asymmetric `(2, 3)`-separator pair-stack
(`dSym = 1, sSym = 0`) obtained by mirrored `TableIso` conjugation (`conjCfg` with state
permutation `σ_DABCFE`) from `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RDHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 5, 1 => none

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
private def tm48 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 1 => none

private def A : Fin 6 := 0
private def B : Fin 6 := 1
private def C : Fin 6 := 2
private def D : Fin 6 := 3
private def E : Fin 6 := 4
private def F : Fin 6 := 5

open BusyBeaver.PairStack Counter

local macro "normalize" : tactic => `(tactic| (
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
      pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
        zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
          Nat.mul_one]))
local macro "normalize_at" h:ident : tactic => `(tactic| (
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
      pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
        zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
          Nat.mul_one] at $h:ident))
local macro "walk" t:term : tactic => `(tactic| (
  (first | refine stepStar_trans $t ?_ | refine stepStar_stepPlus_stepPlus $t ?_)
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
      pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
        zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
          Nat.mul_one]))
local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
      pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
        zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
          Nat.mul_one]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, Tape.write, listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head, default_tail,
      zero_cons_default, pow_zero_list, pow_succ_list, nil_append_list, cons_append_list,
        ones_append_cons_one, zeros_append_cons_zero, pow_append_pow, zeros_append_default,
          Nat.mul_zero, Nat.mul_add, Nat.mul_one]))

-- ============================================================================
-- 2nd-Order Digit-Stack Encodings (left: stride 1, offset 1, maxSep 3;
-- right: stride 1, offset 1, maxSep 2)
-- ============================================================================

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 3))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 3))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R) := rfl

private theorem encLeft_mod3 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 3) :: L) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons]
  rw [show 1 * (a + 1) + 1 = 1 + (1 * a + 1) by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_d0_s0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d0_s1 (L : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d0_s2 (L : List (ℕ × ℕ)) :
    encLeft ((0,
      2) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d1_s0 (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d1_s1 (L : List (ℕ × ℕ)) :
    encLeft ((1,
      1) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d1_s2 (L : List (ℕ × ℕ)) :
    encLeft ((1,
      2) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft
        L := rfl

private theorem encLeft_run_s0 (a : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      0) :: L) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encLeft L) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encLeft_succ, ih]; normalize

private theorem encLeft_run_s1 (a : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      1) :: L) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encLeft_succ, ih]; normalize

private theorem encLeft_run_s2 (a : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      2) :: L) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encLeft_succ, ih]; normalize

private theorem encRight_mod2 (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a, b) :: R) = encRight ((a, b % 2) :: R) := by
  simp only [encRight_cons, Nat.mod_mod]

private theorem encRight_succ (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a + 1, b) :: R) = (1 : Fin 2) >> encRight ((a, b) :: R) := by
  simp only [encRight_cons]
  rw [show 1 * (a + 1) + 1 = 1 + (1 * a + 1) by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_d0_s0 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d0_s1 (R : List (ℕ × ℕ)) :
    encRight ((0, 1) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d2_s0 (R : List (ℕ × ℕ)) :
    encRight ((2,
      0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_run_s0 (a : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a,
      0) :: R) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encRight R) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encRight_succ, ih]; normalize

private theorem encRight_run_s1 (a : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a,
      1) :: R) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> encRight R) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encRight_succ, ih]; normalize

@[simp] private theorem encLeft_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead, encLeft]
  · exact (encLeft_succ a b L').symm

@[simp] private theorem encRight_cons_one (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bumpHead R) := by
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · simp [bumpHead, encRight]
  · exact (encRight_succ a b R').symm

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [encLeft_nil, encRight_nil, encLeft_cons_one, encRight_cons_one, multiStep_zero,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
        pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
          zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
            Nat.mul_one]
  try rfl))
local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

private def cfg_BR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{B}}> (encRight R)

private def cfg_AL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{A}} (encRight R)

private def cfg_DL_n_0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{D}} ([0] +> encRight R)

private inductive StackMode
  | BR_n_n
  | AL_n_n
  | DL_n_0
deriving DecidableEq

private def evalStackCfg48 : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .BR_n_n, L, R => cfg_BR_n_n L R
  | .AL_n_n, L, R => cfg_AL_n_n L R
  | .DL_n_0, L, R => cfg_DL_n_0 L R

private def IsInStackSystem48 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg48 m L R

private def Closes48 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [tm48]⊢⁺ cfg') ∧
    (IsInStackSystem48 cfg' ∨ (step tm48 cfg').isNone)

private theorem in_BR_n_n (L R : List (ℕ × ℕ)) : IsInStackSystem48 (cfg_BR_n_n L R) :=
  ⟨.BR_n_n, L, R, rfl⟩
private theorem in_AL_n_n (L R : List (ℕ × ℕ)) : IsInStackSystem48 (cfg_AL_n_n L R) :=
  ⟨.AL_n_n, L, R, rfl⟩
private theorem in_DL_n_0 (L R : List (ℕ × ℕ)) : IsInStackSystem48 (cfg_DL_n_0 L R) :=
  ⟨.DL_n_0, L, R, rfl⟩

private theorem closes_of_plus_in {c1 c2 : Cfg (Fin 2) (Fin 6)} (h : c1 [tm48]⊢⁺ c2) (hin :
  IsInStackSystem48 c2) :
    Closes48 c1 := ⟨c2, h, Or.inl hin⟩

private theorem closes_of_plus_closes {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : c1 [tm48]⊢⁺ c2) (h2 :
  Closes48 c2) :
    Closes48 c1 := by
  rcases h2 with ⟨c3, h23, h3⟩
  exact ⟨c3, stepPlus_trans h1 h23, h3⟩

private theorem mode_AL_n_n_closed (L R : List (ℕ × ℕ)) :
    Closes48 (cfg_AL_n_n L R) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a8, b9⟩, R10⟩
    · refine ⟨cfg_BR_n_n [(0, 0)] [], ?_, Or.inl ⟨.BR_n_n, [(0, 0)], [], rfl⟩⟩
      unfold cfg_AL_n_n cfg_BR_n_n
      rw [encLeft_d0_s0 []]
      iterate 1 step
      finish
    · rcases mod2_cases b9 with hb11_0 | hb11_1
      · refine
          ⟨cfg_BR_n_n [(0, 0)] ((a8, 0) :: R10), ?_, Or.inl
            ⟨.BR_n_n, [(0, 0)], (a8, 0) :: R10, rfl⟩⟩
        unfold cfg_AL_n_n cfg_BR_n_n
        rw [encRight_mod2 a8 b9 R10, hb11_0, encRight_run_s0 a8 R10, encLeft_d0_s0 []]
        iterate 1 step
        finish
      · refine
          ⟨cfg_BR_n_n [(0, 0)] ((a8, 1) :: R10), ?_, Or.inl
            ⟨.BR_n_n, [(0, 0)], (a8, 1) :: R10, rfl⟩⟩
        unfold cfg_AL_n_n cfg_BR_n_n
        rw [encRight_mod2 a8 b9 R10, hb11_1, encRight_run_s1 a8 R10, encLeft_d0_s0 []]
        iterate 1 step
        finish
  · rcases mod3_cases b2 with hb4_0 | hb4_1 | hb4_2
    · rcases a1 with _ | a14
      · rcases L3 with _ | ⟨⟨a15, b16⟩, L17⟩
        · refine ⟨cfg_AL_n_n [] ((0, 0) :: R), ?_, Or.inl ⟨.AL_n_n, [], (0, 0) :: R, rfl⟩⟩
          unfold cfg_AL_n_n
          rw [encLeft_mod3 0 b2 [], hb4_0, encLeft_d0_s0 [], encRight_d0_s0 R]
          iterate 2 step
          finish
        · rcases mod3_cases b16 with hb18_0 | hb18_1 | hb18_2
          · refine
              ⟨cfg_AL_n_n ((a15, 0) :: L17) ((0, 0) :: R), ?_, Or.inl
                ⟨.AL_n_n, (a15, 0) :: L17, (0, 0) :: R, rfl⟩⟩
            unfold cfg_AL_n_n
            rw [encLeft_mod3 0 b2 ((a15, b16) :: L17), hb4_0, encLeft_d0_s0 ((a15, b16) :: L17),
              encLeft_mod3 a15 b16 L17, hb18_0, encLeft_run_s0 a15 L17, encRight_d0_s0 R]
            iterate 2 step
            finish
          · refine
              ⟨cfg_AL_n_n ((a15, 1) :: L17) ((0, 0) :: R), ?_, Or.inl
                ⟨.AL_n_n, (a15, 1) :: L17, (0, 0) :: R, rfl⟩⟩
            unfold cfg_AL_n_n
            rw [encLeft_mod3 0 b2 ((a15, b16) :: L17), hb4_0, encLeft_d0_s0 ((a15, b16) :: L17),
              encLeft_mod3 a15 b16 L17, hb18_1, encLeft_run_s1 a15 L17, encRight_d0_s0 R]
            iterate 2 step
            finish
          · refine
              ⟨cfg_AL_n_n ((a15, 2) :: L17) ((0, 0) :: R), ?_, Or.inl
                ⟨.AL_n_n, (a15, 2) :: L17, (0, 0) :: R, rfl⟩⟩
            unfold cfg_AL_n_n
            rw [encLeft_mod3 0 b2 ((a15, b16) :: L17), hb4_0, encLeft_d0_s0 ((a15, b16) :: L17),
              encLeft_mod3 a15 b16 L17, hb18_2, encLeft_run_s2 a15 L17, encRight_d0_s0 R]
            iterate 2 step
            finish
      · refine
          ⟨⟨some F,
            ⟨1, (([1] : List (Fin 2)) ^ a14) +> ((0 : Fin 2) >> encLeft L3),
              (0 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
        unfold cfg_AL_n_n
        rw [encLeft_mod3 (a14 + 1) b2 L3, hb4_0, encLeft_succ a14 0 L3, encLeft_run_s0 a14 L3]
        iterate 1 step
        finish
    · rcases a1 with _ | a22
      · refine
          ⟨cfg_BR_n_n (bumpHead L3) ((0, 0) :: R), ?_, Or.inl
            ⟨.BR_n_n, bumpHead L3, (0, 0) :: R, rfl⟩⟩
        unfold cfg_AL_n_n cfg_BR_n_n
        rw [encLeft_mod3 0 b2 L3, hb4_1, encLeft_d0_s1 L3, ← encLeft_cons_one L3, encRight_d0_s0 R]
        iterate 3 step
        finish
      · refine
          ⟨⟨some F,
            ⟨1, (([1] : List (Fin 2)) ^ a22) +> ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L3),
              (0 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
        unfold cfg_AL_n_n
        rw [encLeft_mod3 (a22 + 1) b2 L3, hb4_1, encLeft_succ a22 1 L3, encLeft_run_s1 a22 L3]
        iterate 1 step
        finish
    · rcases a1 with _ | a23
      · refine
          ⟨cfg_BR_n_n ((0, 0) :: L3) ((0, 0) :: R), ?_, Or.inl
            ⟨.BR_n_n, (0, 0) :: L3, (0, 0) :: R, rfl⟩⟩
        unfold cfg_AL_n_n cfg_BR_n_n
        rw [encLeft_mod3 0 b2 L3, hb4_2, encLeft_d0_s2 L3, encLeft_d0_s0 L3, encRight_d0_s0 R]
        iterate 3 step
        finish
      · refine
          ⟨⟨some F,
            ⟨1, (([1] : List (Fin 2)) ^ a23) +>
              ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L3),
                (0 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
        unfold cfg_AL_n_n
        rw [encLeft_mod3 (a23 + 1) b2 L3, hb4_2, encLeft_succ a23 2 L3, encLeft_run_s2 a23 L3]
        iterate 1 step
        finish

private theorem mode_DL_n_0_closed (L R : List (ℕ × ℕ)) :
    Closes48 (cfg_DL_n_0 L R) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_AL_n_n [] R, ?_, Or.inl ⟨.AL_n_n, [], R, rfl⟩⟩
    unfold cfg_DL_n_0 cfg_AL_n_n
    iterate 1 step
    finish
  · rcases mod3_cases b2 with hb4_0 | hb4_1 | hb4_2
    · rcases a1 with _ | a8
      · rcases L3 with _ | ⟨⟨a9, b10⟩, L11⟩
        · refine ⟨cfg_AL_n_n [] ((2, 0) :: R), ?_, Or.inl ⟨.AL_n_n, [], (2, 0) :: R, rfl⟩⟩
          unfold cfg_DL_n_0 cfg_AL_n_n
          rw [encLeft_mod3 0 b2 [], hb4_0, encLeft_d0_s0 [], encRight_d2_s0 R]
          iterate 5 step
          finish
        · rcases mod3_cases b10 with hb12_0 | hb12_1 | hb12_2
          · rcases a9 with _ | a16
            · rcases L11 with _ | ⟨⟨a17, b18⟩, L19⟩
              · refine
                  ⟨cfg_AL_n_n [] ((0, 1) :: (0, 0) :: R), ?_, Or.inl
                    ⟨.AL_n_n, [], (0, 1) :: (0, 0) :: R, rfl⟩⟩
                unfold cfg_DL_n_0 cfg_AL_n_n
                rw [encLeft_mod3 0 b2 (((0), b10) :: []), hb4_0, encLeft_d0_s0 (((0), b10) :: []),
                  encLeft_mod3 0 b10 [], hb12_0, encLeft_d0_s0 [], encRight_d0_s1 ((0, 0) :: R),
                    encRight_d0_s0 R]
                iterate 4 step
                finish
              · rcases mod3_cases b18 with hb20_0 | hb20_1 | hb20_2
                · refine
                    ⟨cfg_AL_n_n ((a17, 0) :: L19) ((0, 1) :: (0, 0) :: R), ?_, Or.inl
                      ⟨.AL_n_n, (a17, 0) :: L19, (0, 1) :: (0, 0) :: R, rfl⟩⟩
                  unfold cfg_DL_n_0 cfg_AL_n_n
                  rw [encLeft_mod3 0 b2 (((0), b10) :: ((a17, b18) :: L19)), hb4_0,
                    encLeft_d0_s0 (((0), b10) :: ((a17, b18) :: L19)),
                      encLeft_mod3 0 b10 ((a17, b18) :: L19),
                        hb12_0, encLeft_d0_s0 ((a17, b18) :: L19), encLeft_mod3 a17 b18 L19,
                          hb20_0, encLeft_run_s0 a17 L19, encRight_d0_s1 ((0, 0) :: R),
                            encRight_d0_s0 R]
                  iterate 4 step
                  finish
                · refine
                    ⟨cfg_AL_n_n ((a17, 1) :: L19) ((0, 1) :: (0, 0) :: R), ?_, Or.inl
                      ⟨.AL_n_n, (a17, 1) :: L19, (0, 1) :: (0, 0) :: R, rfl⟩⟩
                  unfold cfg_DL_n_0 cfg_AL_n_n
                  rw [encLeft_mod3 0 b2 (((0), b10) :: ((a17, b18) :: L19)), hb4_0,
                    encLeft_d0_s0 (((0), b10) :: ((a17, b18) :: L19)),
                      encLeft_mod3 0 b10 ((a17, b18) :: L19),
                        hb12_0, encLeft_d0_s0 ((a17, b18) :: L19), encLeft_mod3 a17 b18 L19,
                          hb20_1, encLeft_run_s1 a17 L19, encRight_d0_s1 ((0, 0) :: R),
                            encRight_d0_s0 R]
                  iterate 4 step
                  finish
                · refine
                    ⟨cfg_AL_n_n ((a17, 2) :: L19) ((0, 1) :: (0, 0) :: R), ?_, Or.inl
                      ⟨.AL_n_n, (a17, 2) :: L19, (0, 1) :: (0, 0) :: R, rfl⟩⟩
                  unfold cfg_DL_n_0 cfg_AL_n_n
                  rw [encLeft_mod3 0 b2 (((0), b10) :: ((a17, b18) :: L19)), hb4_0,
                    encLeft_d0_s0 (((0), b10) :: ((a17, b18) :: L19)),
                      encLeft_mod3 0 b10 ((a17, b18) :: L19),
                        hb12_0, encLeft_d0_s0 ((a17, b18) :: L19), encLeft_mod3 a17 b18 L19,
                          hb20_2, encLeft_run_s2 a17 L19, encRight_d0_s1 ((0, 0) :: R),
                            encRight_d0_s0 R]
                  iterate 4 step
                  finish
            · refine
                ⟨⟨some F,
                  ⟨1, (([1] : List (Fin 2)) ^ a16) +> ((0 : Fin 2) >> encLeft L11),
                    (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩,
                      ?_, Or.inr rfl⟩
              unfold cfg_DL_n_0
              rw [encLeft_mod3 0 b2 (((a16 + 1), b10) :: L11),
                hb4_0, encLeft_d0_s0 (((a16 + 1), b10) :: L11), encLeft_mod3 (a16 + 1) b10 L11,
                  hb12_0, encLeft_succ a16 0 L11, encLeft_run_s0 a16 L11]
              iterate 3 step
              finish
          · rcases a9 with _ | a24
            · refine
                ⟨cfg_BR_n_n (bumpHead L11) ((0, 1) :: (0, 0) :: R), ?_, Or.inl
                  ⟨.BR_n_n, bumpHead L11, (0, 1) :: (0, 0) :: R, rfl⟩⟩
              unfold cfg_DL_n_0 cfg_BR_n_n
              rw [encLeft_mod3 0 b2 (((0), b10) :: L11), hb4_0, encLeft_d0_s0 (((0), b10) :: L11),
                encLeft_mod3 0 b10 L11, hb12_1, encLeft_d0_s1 L11, ← encLeft_cons_one L11,
                  encRight_d0_s1 ((0, 0) :: R), encRight_d0_s0 R]
              iterate 5 step
              finish
            · refine
                ⟨⟨some F,
                  ⟨1, (([1] : List (Fin 2)) ^ a24) +> ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L11),
                    (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩,
                      ?_, Or.inr rfl⟩
              unfold cfg_DL_n_0
              rw [encLeft_mod3 0 b2 (((a24 + 1), b10) :: L11),
                hb4_0, encLeft_d0_s0 (((a24 + 1), b10) :: L11), encLeft_mod3 (a24 + 1) b10 L11,
                  hb12_1, encLeft_succ a24 1 L11, encLeft_run_s1 a24 L11]
              iterate 3 step
              finish
          · rcases a9 with _ | a25
            · refine
                ⟨cfg_BR_n_n ((0, 0) :: L11) ((0, 1) :: (0, 0) :: R), ?_, Or.inl
                  ⟨.BR_n_n, (0, 0) :: L11, (0, 1) :: (0, 0) :: R, rfl⟩⟩
              unfold cfg_DL_n_0 cfg_BR_n_n
              rw [encLeft_mod3 0 b2 (((0), b10) :: L11), hb4_0, encLeft_d0_s0 (((0), b10) :: L11),
                encLeft_mod3 0 b10 L11, hb12_2, encLeft_d0_s2 L11, encLeft_d0_s0 L11,
                  encRight_d0_s1 ((0, 0) :: R), encRight_d0_s0 R]
              iterate 5 step
              finish
            · refine
                ⟨⟨some F,
                  ⟨1, (([1] : List (Fin 2)) ^ a25) +>
                    ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L11),
                      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩,
                        ?_, Or.inr rfl⟩
              unfold cfg_DL_n_0
              rw [encLeft_mod3 0 b2 (((a25 + 1), b10) :: L11),
                hb4_0, encLeft_d0_s0 (((a25 + 1), b10) :: L11), encLeft_mod3 (a25 + 1) b10 L11,
                  hb12_2, encLeft_succ a25 2 L11, encLeft_run_s2 a25 L11]
              iterate 3 step
              finish
      · rcases a8 with _ | a26
        · refine
            ⟨cfg_BR_n_n (bumpHead L3) ((0, 1) :: R), ?_, Or.inl
              ⟨.BR_n_n, bumpHead L3, (0, 1) :: R, rfl⟩⟩
          unfold cfg_DL_n_0 cfg_BR_n_n
          rw [encLeft_mod3 ((0) + 1) b2 L3, hb4_0, encLeft_d1_s0 L3, ← encLeft_cons_one L3,
            encRight_d0_s1 R]
          iterate 5 step
          finish
        · refine
            ⟨cfg_AL_n_n ((a26, 0) :: L3) ((0, 1) :: R), ?_, Or.inl
              ⟨.AL_n_n, (a26, 0) :: L3, (0, 1) :: R, rfl⟩⟩
          unfold cfg_DL_n_0 cfg_AL_n_n
          rw [encLeft_mod3 ((a26 + 1) + 1) b2 L3, hb4_0, encLeft_succ (a26 + 1) 0 L3,
            encLeft_succ a26 0 L3, encLeft_run_s0 a26 L3, encRight_d0_s1 R]
          iterate 4 step
          finish
    · rcases a1 with _ | a27
      · rcases L3 with _ | ⟨⟨a28, b29⟩, L30⟩
        · refine ⟨cfg_AL_n_n [] ((2, 0) :: R), ?_, Or.inl ⟨.AL_n_n, [], (2, 0) :: R, rfl⟩⟩
          unfold cfg_DL_n_0 cfg_AL_n_n
          rw [encLeft_mod3 0 b2 [], hb4_1, encLeft_d0_s1 [], encRight_d2_s0 R]
          iterate 5 step
          finish
        · rcases mod3_cases b29 with hb31_0 | hb31_1 | hb31_2
          · refine
              ⟨cfg_AL_n_n ((a28, 0) :: L30) ((2, 0) :: R), ?_, Or.inl
                ⟨.AL_n_n, (a28, 0) :: L30, (2, 0) :: R, rfl⟩⟩
            unfold cfg_DL_n_0 cfg_AL_n_n
            rw [encLeft_mod3 0 b2 ((a28, b29) :: L30), hb4_1, encLeft_d0_s1 ((a28, b29) :: L30),
              encLeft_mod3 a28 b29 L30, hb31_0, encLeft_run_s0 a28 L30, encRight_d2_s0 R]
            iterate 5 step
            finish
          · refine
              ⟨cfg_AL_n_n ((a28, 1) :: L30) ((2, 0) :: R), ?_, Or.inl
                ⟨.AL_n_n, (a28, 1) :: L30, (2, 0) :: R, rfl⟩⟩
            unfold cfg_DL_n_0 cfg_AL_n_n
            rw [encLeft_mod3 0 b2 ((a28, b29) :: L30), hb4_1, encLeft_d0_s1 ((a28, b29) :: L30),
              encLeft_mod3 a28 b29 L30, hb31_1, encLeft_run_s1 a28 L30, encRight_d2_s0 R]
            iterate 5 step
            finish
          · refine
              ⟨cfg_AL_n_n ((a28, 2) :: L30) ((2, 0) :: R), ?_, Or.inl
                ⟨.AL_n_n, (a28, 2) :: L30, (2, 0) :: R, rfl⟩⟩
            unfold cfg_DL_n_0 cfg_AL_n_n
            rw [encLeft_mod3 0 b2 ((a28, b29) :: L30), hb4_1, encLeft_d0_s1 ((a28, b29) :: L30),
              encLeft_mod3 a28 b29 L30, hb31_2, encLeft_run_s2 a28 L30, encRight_d2_s0 R]
            iterate 5 step
            finish
      · rcases a27 with _ | a35
        · refine
            ⟨cfg_BR_n_n ((0, 0) :: L3) ((0, 1) :: R), ?_, Or.inl
              ⟨.BR_n_n, (0, 0) :: L3, (0, 1) :: R, rfl⟩⟩
          unfold cfg_DL_n_0 cfg_BR_n_n
          rw [encLeft_mod3 ((0) + 1) b2 L3, hb4_1, encLeft_d1_s1 L3, encLeft_d0_s0 L3,
            encRight_d0_s1 R]
          iterate 5 step
          finish
        · refine
            ⟨cfg_AL_n_n ((a35, 1) :: L3) ((0, 1) :: R), ?_, Or.inl
              ⟨.AL_n_n, (a35, 1) :: L3, (0, 1) :: R, rfl⟩⟩
          unfold cfg_DL_n_0 cfg_AL_n_n
          rw [encLeft_mod3 ((a35 + 1) + 1) b2 L3, hb4_1, encLeft_succ (a35 + 1) 1 L3,
            encLeft_succ a35 1 L3, encLeft_run_s1 a35 L3, encRight_d0_s1 R]
          iterate 4 step
          finish
    · rcases a1 with _ | a36
      · refine
          ⟨cfg_BR_n_n (bumpHead L3) ((2, 0) :: R), ?_, Or.inl
            ⟨.BR_n_n, bumpHead L3, (2, 0) :: R, rfl⟩⟩
        unfold cfg_DL_n_0 cfg_BR_n_n
        rw [encLeft_mod3 0 b2 L3, hb4_2, encLeft_d0_s2 L3, ← encLeft_cons_one L3, encRight_d2_s0 R]
        iterate 6 step
        finish
      · rcases a36 with _ | a37
        · refine
            ⟨cfg_BR_n_n ((0, 1) :: L3) ((0, 1) :: R), ?_, Or.inl
              ⟨.BR_n_n, (0, 1) :: L3, (0, 1) :: R, rfl⟩⟩
          unfold cfg_DL_n_0 cfg_BR_n_n
          rw [encLeft_mod3 ((0) + 1) b2 L3, hb4_2, encLeft_d1_s2 L3, encLeft_d0_s1 L3,
            encRight_d0_s1 R]
          iterate 5 step
          finish
        · refine
            ⟨cfg_AL_n_n ((a37, 2) :: L3) ((0, 1) :: R), ?_, Or.inl
              ⟨.AL_n_n, (a37, 2) :: L3, (0, 1) :: R, rfl⟩⟩
          unfold cfg_DL_n_0 cfg_AL_n_n
          rw [encLeft_mod3 ((a37 + 1) + 1) b2 L3, hb4_2, encLeft_succ (a37 + 1) 2 L3,
            encLeft_succ a37 2 L3, encLeft_run_s2 a37 L3, encRight_d0_s1 R]
          iterate 4 step
          finish

private def encU (L : List (ℕ × ℕ)) : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => encLeft L
  | (d, z) :: U =>
      (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        (([0] : List (Fin 2)) ^ (1 + z)) +> encU L U

private theorem encU_cons (L : List (ℕ × ℕ)) (d z : ℕ) (U : List (ℕ × ℕ)) :
    encU L ((d, z) :: U) =
      (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        (([0] : List (Fin 2)) ^ (1 + z)) +> encU L U := rfl

private theorem encU_succ_d (L : List (ℕ × ℕ)) (d z : ℕ) (U : List (ℕ × ℕ)) :
    encU L ((d + 1, z) :: U) = (1 : Fin 2) >> encU L ((d, z) :: U) := by
  simp only [encU_cons]
  rw [show 1 * (d + 1) + 1 = 1 + (1 * d + 1) by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encU_d0 (L : List (ℕ × ℕ)) (z : ℕ) (U : List (ℕ × ℕ)) :
    encU L ((0, z) :: U) = (1 : Fin 2) >> (([0] : List (Fin 2)) ^ (1 + z)) +> encU L U := rfl

private theorem encU_d0_z0 (L U : List (ℕ × ℕ)) :
    encU L ((0, 0) :: U) = (1 : Fin 2) >> (0 : Fin 2) >> encU L U := rfl

private theorem encU_d0_z1 (L U : List (ℕ × ℕ)) :
    encU L ((0, 1) :: U) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encU L U := rfl

private theorem encU_d0_z2 (L U : List (ℕ × ℕ)) :
    encU L ((0,
      2) :: U) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encU L U := rfl

private theorem encU_d0_add2 (L : List (ℕ × ℕ)) (z : ℕ) (U : List (ℕ × ℕ)) :
    encU L ((0,
      z + 2) :: U) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (([0] : List (Fin 2)) ^ (1 + z))
        +> encU L U := rfl

private theorem encU_d1_z0 (L U : List (ℕ × ℕ)) :
    encU L ((1, 0) :: U) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encU L U := rfl

private theorem encU_d1_succ (L : List (ℕ × ℕ)) (z : ℕ) (U : List (ℕ × ℕ)) :
    encU L ((1,
      z + 1) :: U) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (([0] : List (Fin 2)) ^ (1 + z))
        +> encU L U := rfl

private theorem encU_add2 (L : List (ℕ × ℕ)) (d z : ℕ) (U : List (ℕ × ℕ)) :
    encU L ((d + 2, z) :: U) = (1 : Fin 2) >> (1 : Fin 2) >> encU L ((d, z) :: U) := by
  rw [encU_succ_d, encU_succ_d]

private def ModeB (L U R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encU L U) {{B}}> (encRight R)

private def ModeA (L U R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encU L U) <{{A}} (encRight R)

private def ModeD (L U R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encU L U) <{{D}} ([0] +> encRight R)

private theorem ModeB_mod2 (L U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) :
    ModeB L U ((dr, br) :: R) = ModeB L U ((dr, br % 2) :: R) := by
  unfold ModeB; rw [encRight_mod2]

private theorem ModeA_mod2 (L U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) :
    ModeA L U ((dr, br) :: R) = ModeA L U ((dr, br % 2) :: R) := by
  unfold ModeA; rw [encRight_mod2]

private theorem close_ModeA_nil (L R : List (ℕ × ℕ)) : Closes48 (ModeA L [] R) :=
  mode_AL_n_n_closed L R

private theorem close_ModeD_nil (L R : List (ℕ × ℕ)) : Closes48 (ModeD L [] R) :=
  mode_DL_n_0_closed L R

private theorem in_ModeB_single_0 (L : List (ℕ × ℕ)) (d : ℕ) (R : List (ℕ × ℕ)) :
    IsInStackSystem48 (ModeB L [(d, 0)] R) :=
  in_BR_n_n ((d, 0) :: L) R

private theorem in_ModeB_single_1 (L : List (ℕ × ℕ)) (d : ℕ) (R : List (ℕ × ℕ)) :
    IsInStackSystem48 (ModeB L [(d, 1)] R) :=
  in_BR_n_n ((d, 1) :: L) R

private theorem in_ModeB_single_2 (L : List (ℕ × ℕ)) (d : ℕ) (R : List (ℕ × ℕ)) :
    IsInStackSystem48 (ModeB L [(d, 2)] R) :=
  in_BR_n_n ((d, 2) :: L) R

private theorem close_ModeA_single_0 (L : List (ℕ × ℕ)) (d : ℕ) (R : List (ℕ × ℕ)) :
    Closes48 (ModeA L [(d, 0)] R) :=
  mode_AL_n_n_closed ((d, 0) :: L) R

private theorem close_ModeA_single_1 (L : List (ℕ × ℕ)) (d : ℕ) (R : List (ℕ × ℕ)) :
    Closes48 (ModeA L [(d, 1)] R) :=
  mode_AL_n_n_closed ((d, 1) :: L) R

private theorem close_ModeA_single_2 (L : List (ℕ × ℕ)) (d : ℕ) (R : List (ℕ × ℕ)) :
    Closes48 (ModeA L [(d, 2)] R) :=
  mode_AL_n_n_closed ((d, 2) :: L) R

private theorem close_ModeD_single_0 (L : List (ℕ × ℕ)) (d : ℕ) (R : List (ℕ × ℕ)) :
    Closes48 (ModeD L [(d, 0)] R) :=
  mode_DL_n_0_closed ((d, 0) :: L) R

private theorem close_ModeD_single_1 (L : List (ℕ × ℕ)) (d : ℕ) (R : List (ℕ × ℕ)) :
    Closes48 (ModeD L [(d, 1)] R) :=
  mode_DL_n_0_closed ((d, 1) :: L) R

private theorem close_ModeD_single_2 (L : List (ℕ × ℕ)) (d : ℕ) (R : List (ℕ × ℕ)) :
    Closes48 (ModeD L [(d, 2)] R) :=
  mode_DL_n_0_closed ((d, 2) :: L) R

private theorem encRight_d1_s0 (R : List (ℕ × ℕ)) :
    encRight ((1, 0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem close_BR_empty (L : List (ℕ × ℕ)) :
    Closes48 (cfg_BR_n_n L []) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨cfg_DL_n_0 [] [(0, 0)], ?_, Or.inl (in_DL_n_0 [] [(0, 0)])⟩
    unfold cfg_BR_n_n cfg_DL_n_0
    rw [encRight_d0_s0 []]
    execute 2
  · rcases a with _ | a'
    · rcases mod3_cases b with hb0 | hb1 | hb2
      · refine ⟨cfg_BR_n_n (bumpHead L') [(1, 0)], ?_, Or.inl (in_BR_n_n (bumpHead L') [(1, 0)])⟩
        unfold cfg_BR_n_n
        rw [encLeft_mod3 0 b L', hb0, encLeft_d0_s0 L', ← encLeft_cons_one L', encRight_d1_s0 []]
        execute 3
      · refine ⟨cfg_BR_n_n ((0, 0) :: L') [(1, 0)], ?_, Or.inl (in_BR_n_n ((0, 0) :: L') [(1, 0)])⟩
        unfold cfg_BR_n_n
        rw [encLeft_mod3 0 b L', hb1, encLeft_d0_s1 L', encLeft_d0_s0 L', encRight_d1_s0 []]
        execute 3
      · refine ⟨cfg_BR_n_n ((0, 1) :: L') [(1, 0)], ?_, Or.inl (in_BR_n_n ((0, 1) :: L') [(1, 0)])⟩
        unfold cfg_BR_n_n
        rw [encLeft_mod3 0 b L', hb2, encLeft_d0_s2 L', encLeft_d0_s1 L', encRight_d1_s0 []]
        execute 3
    · refine ⟨cfg_AL_n_n ((a', b) :: L') [(1, 0)], ?_, Or.inl (in_AL_n_n ((a', b) :: L') [(1, 0)])⟩
      unfold cfg_BR_n_n cfg_AL_n_n
      rw [encLeft_succ a' b L', encRight_d1_s0 []]
      execute 2


-- Inner-loop step lemmas for ModeB, ModeA, and ModeD

private theorem step_A1 (L U R : List (ℕ × ℕ)) :
    (ModeA L ((0, 0) :: U) R) [tm48]⊢⁺
(ModeA L U ((0, 0) :: R)) := by
  unfold ModeA
  rw [encU_d0_z0 L U, encRight_d0_s0 R]
  execute 2

private theorem step_A2 (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U R : List (ℕ × ℕ)) :
    (ModeA L ((0, 1) :: (d2, z2) :: U) R) [tm48]⊢⁺
(ModeB L ((d2 + 1, z2) :: U) ((0, 0) :: R)) := by
  unfold ModeA ModeB
  rw [encU_d0_z1 L ((d2, z2) :: U), encU_succ_d L d2 z2 U, encRight_d0_s0 R]
  execute 3

private theorem step_A3 (L : List (ℕ × ℕ)) (z : ℕ) (U R : List (ℕ × ℕ)) :
    (ModeA L ((0, z + 2) :: U) R) [tm48]⊢⁺
(ModeB L ((0, z) :: U) ((0, 0) :: R)) := by
  unfold ModeA ModeB
  rw [encU_d0_add2 L z U, encU_d0 L z U, encRight_d0_s0 R]
  execute 3

private theorem step_B1 (L U R : List (ℕ × ℕ)) :
    (ModeB L U ((0, 1) :: R)) [tm48]⊢⁺
(ModeD L U ((0, 0) :: R)) := by
  unfold ModeB ModeD
  rw [encRight_d0_s1 R, encRight_d0_s0 R]
  execute 3

private theorem step_B2 (L U : List (ℕ × ℕ)) :
    (ModeB L U [(0, 0)]) [tm48]⊢⁺ (ModeD L U [(0, 0)]) := by
  unfold ModeB ModeD
  rw [encRight_d0_s0 []]
  execute 3

private theorem step_B3 (L U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) :
    (ModeB L U ((0, 0) :: (dr, br) :: R)) [tm48]⊢⁺
(ModeD L U ((dr + 1, br) :: R)) := by
  unfold ModeB ModeD
  rw [encRight_d0_s0 ((dr, br) :: R), encRight_succ dr br R, encRight_cons dr br R]
  execute 3

private theorem shift_B_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    (L {{B}}> ((([1] : List (Fin 2)) ^ k) +> R)) [tm48]⊢*
      (((([0] : List (Fin 2)) ^ k) +> L) {{B}}> R) := by
  induction k generalizing L with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]
    rw [← zeros_append_cons_zero]
    refine stepStar_trans ?_ (ih ((0 : Fin 2) >> L))
    refine ⟨1, ?_⟩
    simp only [multiStep_one, step, B, tm48, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      Tape.write, Turing.Tape.move]
    rfl

private theorem encRight_B4 (d : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1,
      1) :: R) = (([1] : List (Fin 2)) ^ (d + 1 + 1)) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> encRight R) := by
  rw [encRight_run_s1 (d + 1) R]
  simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]

private theorem encRight_B5 (d : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1,
      0) :: R) = (([1] : List (Fin 2)) ^ (d + 1 + 1)) +> ((0 : Fin 2) >> encRight R) := by
  rw [encRight_run_s0 (d + 1) R]
  simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]

private theorem step_B4 (L U : List (ℕ × ℕ)) (d : ℕ) (R : List (ℕ × ℕ)) :
    (ModeB L U ((d + 1, 1) :: R)) [tm48]⊢⁺
(ModeB L ((0, d) :: U) ((0, 0) :: R)) := by
  unfold ModeB
  rw [encRight_B4 d R, encRight_d0_s0 R, encU_d0 L d U, show 1 + d = d + 1 by omega]
  refine stepStar_stepPlus_stepPlus (shift_B_ones (d + 1 + 1) (encU L U) ((0 : Fin 2) >> (0 : Fin
    2) >> encRight R)) ?_
  execute 4

private theorem step_B5 (L U : List (ℕ × ℕ)) (d : ℕ) :
    (ModeB L U [(d + 1, 0)]) [tm48]⊢⁺ (ModeB L ((0, d) :: U) [(0, 0)]) := by
  unfold ModeB
  rw [encRight_B5 d [], encRight_d0_s0 [], encU_d0 L d U, show 1 + d = d + 1 by omega]
  refine stepStar_stepPlus_stepPlus (shift_B_ones (d + 1 + 1) (encU L U) ((0 : Fin 2) >> encRight
    [])) ?_
  execute 4

private theorem step_B6 (L U : List (ℕ × ℕ)) (d dr br : ℕ) (R : List (ℕ × ℕ)) :
    (ModeB L U ((d + 1, 0) :: (dr, br) :: R)) [tm48]⊢⁺
(ModeB L ((0, d) :: U) ((dr + 1, br) :: R)) := by
  unfold ModeB
  rw [encRight_B5 d ((dr, br) :: R), encRight_succ dr br R, encRight_cons dr br R, encU_d0 L d U,
    show 1 + d = d + 1 by omega]
  refine stepStar_stepPlus_stepPlus (shift_B_ones (d + 1 + 1) (encU L U) ((0 : Fin 2) >> (1 : Fin
    2) >> (([1] : List (Fin 2)) ^ (1 * dr)) +>
      ((([0] : List (Fin 2)) ^ (1 + br % 2)) +> encRight R))) ?_
  execute 4

private theorem step_D1 (L : List (ℕ × ℕ)) (d z : ℕ) (U R : List (ℕ × ℕ)) :
    (ModeD L ((d + 2, z) :: U) R) [tm48]⊢⁺
(ModeA L ((d, z) :: U) ((0, 1) :: R)) := by
  unfold ModeD ModeA
  rw [encU_add2 L d z U, encRight_d0_s1 R]
  execute 4

private theorem step_D2 (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U R : List (ℕ × ℕ)) :
    (ModeD L ((1, 0) :: (d2, z2) :: U) R) [tm48]⊢⁺
(ModeB L ((d2 + 1, z2) :: U) ((0, 1) :: R)) := by
  unfold ModeD ModeB
  rw [encU_d1_z0 L ((d2, z2) :: U), encU_succ_d L d2 z2 U, encRight_d0_s1 R]
  execute 5

private theorem step_D3 (L : List (ℕ × ℕ)) (z : ℕ) (U R : List (ℕ × ℕ)) :
    (ModeD L ((1, z + 1) :: U) R) [tm48]⊢⁺
(ModeB L ((0, z) :: U) ((0, 1) :: R)) := by
  unfold ModeD ModeB
  rw [encU_d1_succ L z U, encU_d0 L z U, encRight_d0_s1 R]
  execute 5

private theorem step_D5 (L U R : List (ℕ × ℕ)) :
    (ModeD L ((0, 1) :: U) R) [tm48]⊢⁺
(ModeA L U ((2, 0) :: R)) := by
  unfold ModeD ModeA
  rw [encU_d0_z1 L U, encRight_d2_s0 R]
  execute 5

private theorem step_D6 (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U R : List (ℕ × ℕ)) :
    (ModeD L ((0, 2) :: (d2, z2) :: U) R) [tm48]⊢⁺
(ModeB L ((d2 + 1, z2) :: U) ((2, 0) :: R)) := by
  unfold ModeD ModeB
  rw [encU_d0_z2 L ((d2, z2) :: U), encU_succ_d L d2 z2 U, encRight_d2_s0 R]
  execute 6

private theorem encU_d0_add3 (L : List (ℕ × ℕ)) (z : ℕ) (U : List (ℕ × ℕ)) :
    encU L ((0,
      z + 3) :: U) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (([0] : List (Fin
        2)) ^ (1 + z)) +> encU L U := rfl

private theorem step_D7 (L : List (ℕ × ℕ)) (z : ℕ) (U R : List (ℕ × ℕ)) :
    (ModeD L ((0, z + 3) :: U) R) [tm48]⊢⁺
(ModeB L ((0, z) :: U) ((2, 0) :: R)) := by
  unfold ModeD ModeB
  rw [encU_d0_add3 L z U, encU_d0 L z U, encRight_d2_s0 R]
  execute 6

private theorem close_D_0_0_dpos (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U R : List (ℕ × ℕ)) :
    Closes48 (ModeD L ((0, 0) :: (d2 + 1, z2) :: U) R) := by
  refine
    ⟨⟨some F,
      ⟨1, (([1] : List (Fin 2)) ^ (1 * d2)) +> (([0] : List (Fin 2)) ^ (1 + z2)) +> encU L U,
        (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
  unfold ModeD
  rw [encU_d0_z0 L ((d2 + 1, z2) :: U), encU_succ_d L d2 z2 U, encU_cons L d2 z2 U]
  execute 3

private theorem step_D_0_0_z0 (L U R : List (ℕ × ℕ)) :
    (ModeD L ((0, 0) :: (0, 0) :: U) R) [tm48]⊢⁺
(ModeA L U ((0, 1) :: (0, 0) :: R)) := by
  unfold ModeD ModeA
  rw [encU_d0_z0 L ((0, 0) :: U), encU_d0_z0 L U, encRight_d0_s1 ((0, 0) :: R), encRight_d0_s0 R]
  execute 4

private theorem step_D_0_0_z1 (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U R : List (ℕ × ℕ)) :
    (ModeD L ((0, 0) :: (0, 1) :: (d3, z3) :: U) R) [tm48]⊢⁺
(ModeB L ((d3 + 1, z3) :: U) ((0, 1) :: (0, 0) :: R)) := by
  unfold ModeD ModeB
  rw [encU_d0_z0 L ((0, 1) :: (d3, z3) :: U), encU_d0_z1 L ((d3, z3) :: U), encU_succ_d L d3 z3 U,
    encRight_d0_s1 ((0, 0) :: R), encRight_d0_s0 R]
  execute 5

private theorem step_D_0_0_zge2 (L : List (ℕ × ℕ)) (z2 : ℕ) (U R : List (ℕ × ℕ)) :
    (ModeD L ((0, 0) :: (0, z2 + 2) :: U) R) [tm48]⊢⁺
(ModeB L ((0, z2) :: U) ((0, 1) :: (0, 0) :: R)) := by
  unfold ModeD ModeB
  rw [encU_d0_z0 L ((0, z2 + 2) :: U), encU_d0_add2 L z2 U, encU_d0 L z2 U,
    encRight_d0_s1 ((0, 0) :: R), encRight_d0_s0 R]
  execute 5

-- Composite inner-loop step lemmas

private theorem step_B4B2 (L U : List (ℕ × ℕ)) (d : ℕ) :
    (ModeB L U [(d + 1, 1)]) [tm48]⊢⁺ (ModeD L ((0, d) :: U) [(0, 0)]) :=
  stepPlus_trans (step_B4 L U d []) (step_B2 L ((0, d) :: U))

private theorem step_B4B3 (L U : List (ℕ × ℕ)) (d dr br : ℕ) (R : List (ℕ × ℕ)) :
    (ModeB L U ((d + 1, 1) :: (dr, br) :: R)) [tm48]⊢⁺
(ModeD L ((0, d) :: U) ((dr + 1, br) :: R)) :=
  stepPlus_trans (step_B4 L U d ((dr, br) :: R)) (step_B3 L ((0, d) :: U) dr br R)

private theorem step_B5B2 (L U : List (ℕ × ℕ)) (d : ℕ) :
    (ModeB L U [(d + 1, 0)]) [tm48]⊢⁺ (ModeD L ((0, d) :: U) [(0, 0)]) :=
  stepPlus_trans (step_B5 L U d) (step_B2 L ((0, d) :: U))

private theorem step_A2B3 (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeA L ((0, 1) :: (d2, z2) :: U) ((dr, br) :: R)) [tm48]⊢⁺
(ModeD L ((d2 + 1, z2) :: U) ((dr + 1, br) :: R)) :=
  stepPlus_trans (step_A2 L d2 z2 U ((dr, br) :: R)) (step_B3 L ((d2 + 1, z2) :: U) dr br R)

private theorem step_A3B3 (L : List (ℕ × ℕ)) (z : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ ×
  ℕ)) :
    (ModeA L ((0, z + 2) :: U) ((dr, br) :: R)) [tm48]⊢⁺
(ModeD L ((0, z) :: U) ((dr + 1, br) :: R)) :=
  stepPlus_trans (step_A3 L z U ((dr, br) :: R)) (step_B3 L ((0, z) :: U) dr br R)

private theorem step_D2B1 (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U R : List (ℕ × ℕ)) :
    (ModeD L ((1, 0) :: (d2, z2) :: U) R) [tm48]⊢⁺
(ModeD L ((d2 + 1, z2) :: U) ((0, 0) :: R)) :=
  stepPlus_trans (step_D2 L d2 z2 U R) (step_B1 L ((d2 + 1, z2) :: U) R)

private theorem step_D3B1 (L : List (ℕ × ℕ)) (z : ℕ) (U R : List (ℕ × ℕ)) :
    (ModeD L ((1, z + 1) :: U) R) [tm48]⊢⁺
(ModeD L ((0, z) :: U) ((0, 0) :: R)) :=
  stepPlus_trans (step_D3 L z U R) (step_B1 L ((0, z) :: U) R)

private theorem step_D_0_0_z1_B1 (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U R : List (ℕ × ℕ)) :
    (ModeD L ((0, 0) :: (0, 1) :: (d3, z3) :: U) R) [tm48]⊢⁺
(ModeD L ((d3 + 1, z3) :: U) ((0, 0) :: (0, 0) :: R)) :=
  stepPlus_trans (step_D_0_0_z1 L d3 z3 U R) (step_B1 L ((d3 + 1, z3) :: U) ((0, 0) :: R))

private theorem step_D_0_0_zge2_B1 (L : List (ℕ × ℕ)) (z2 : ℕ) (U R : List (ℕ × ℕ)) :
    (ModeD L ((0, 0) :: (0, z2 + 2) :: U) R) [tm48]⊢⁺
(ModeD L ((0, z2) :: U) ((0, 0) :: (0, 0) :: R)) :=
  stepPlus_trans (step_D_0_0_zge2 L z2 U R) (step_B1 L ((0, z2) :: U) ((0, 0) :: R))

private theorem step_D6B6 (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeD L ((0, 2) :: (d2, z2) :: U) ((dr, br) :: R)) [tm48]⊢⁺
(ModeB L ((0, 1) :: (d2 + 1, z2) :: U) ((dr + 1, br) :: R)) :=
  stepPlus_trans (step_D6 L d2 z2 U ((dr, br) :: R)) (step_B6 L ((d2 + 1, z2) :: U) 1 dr br R)

private theorem step_D7B6 (L : List (ℕ × ℕ)) (z : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ ×
  ℕ)) :
    (ModeD L ((0, z + 3) :: U) ((dr, br) :: R)) [tm48]⊢⁺
(ModeB L ((0, 1) :: (0, z) :: U) ((dr + 1, br) :: R)) :=
  stepPlus_trans (step_D7 L z U ((dr, br) :: R)) (step_B6 L ((0, z) :: U) 1 dr br R)

-- Contracted macro step lemmas

private theorem step_B4B3_1_D5 (L U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) :
    (ModeB L U ((2, 1) :: (dr, br) :: R)) [tm48]⊢⁺
(ModeA L U ((2, 0) :: (dr + 1, br) :: R)) :=
  stepPlus_trans (step_B4B3 L U 1 dr br R) (step_D5 L U ((dr + 1, br) :: R))

private theorem step_B4B3_2_D6B6 (L : List (ℕ × ℕ)) (du zu : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R :
  List (ℕ × ℕ)) :
    (ModeB L ((du, zu) :: U) ((3, 1) :: (dr, br) :: R)) [tm48]⊢⁺
(ModeB L ((0, 1) :: (du + 1, zu) :: U) ((dr + 2, br) :: R)) :=
  stepPlus_trans (step_B4B3 L ((du, zu) :: U) 2 dr br R) (step_D6B6 L du zu U (dr + 1) br R)

private theorem step_A3B3_1_D5 (L U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) :
    (ModeA L ((0, 3) :: U) ((dr, br) :: R)) [tm48]⊢⁺
(ModeA L U ((2, 0) :: (dr + 1, br) :: R)) :=
  stepPlus_trans (step_A3B3 L 1 U dr br R) (step_D5 L U ((dr + 1, br) :: R))

private theorem step_A3B3_2_D6B6 (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R :
  List (ℕ × ℕ)) :
    (ModeA L ((0, 4) :: (d2, z2) :: U) ((dr, br) :: R)) [tm48]⊢⁺
(ModeB L ((0, 1) :: (d2 + 1, z2) :: U) ((dr + 2, br) :: R)) :=
  stepPlus_trans (step_A3B3 L 2 ((d2, z2) :: U) dr br R) (step_D6B6 L d2 z2 U (dr + 1) br R)

private theorem step_D5_M4 (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeD L ((0, 1) :: (0, 4) :: (d3, z3) :: U) ((dr, br) :: R)) [tm48]⊢⁺
(ModeB L ((0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) ((dr + 1, br) :: R)) :=
  stepPlus_trans (step_D5 L ((0, 4) :: (d3, z3) :: U) ((dr, br) :: R))
    (stepPlus_trans (step_A3B3_2_D6B6 L d3 z3 U 2 0 ((dr, br) :: R))
      (step_B6 L ((0, 1) :: (d3 + 1, z3) :: U) 3 dr br R))

private theorem step_B4B3_1_M5 (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R :
  List (ℕ × ℕ)) :
    (ModeB L ((0, 4) :: (d2, z2) :: U) ((2, 1) :: (dr, br) :: R)) [tm48]⊢⁺
(ModeB L ((0, 3) :: (0, 1) :: (d2 + 1, z2) :: U) ((dr + 2, br) :: R)) :=
  stepPlus_trans (step_B4B3 L ((0, 4) :: (d2,
    z2) :: U) 1 dr br R) (step_D5_M4 L d2 z2 U (dr + 1) br R)

private theorem step_A3B3_1_M5 (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R :
  List (ℕ × ℕ)) :
    (ModeA L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((dr, br) :: R)) [tm48]⊢⁺
(ModeB L ((0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) ((dr + 2, br) :: R)) :=
  stepPlus_trans (step_A3B3 L 1 ((0, 4) :: (d3,
    z3) :: U) dr br R) (step_D5_M4 L d3 z3 U (dr + 1) br R)

private theorem step_A3B3_1_M6 (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr2 br2 : ℕ) (R :
  List (ℕ × ℕ)) :
    (ModeA L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((2, 0) :: (dr2, br2) :: R)) [tm48]⊢⁺
(ModeB L ((0, 3) :: (0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) ((dr2 + 1, br2) :: R)) :=
  stepPlus_trans (step_A3B3_1_M5 L d3 z3 U 2 0 ((dr2, br2) :: R))
    (step_B6 L ((0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) 3 dr2 br2 R)

private theorem step_A2B3_D1 (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R :
  List (ℕ × ℕ)) :
    (ModeA L ((0, 1) :: (d2 + 1, z2) :: U) ((dr, br) :: R)) [tm48]⊢⁺
(ModeA L ((d2, z2) :: U) ((0, 1) :: (dr + 1, br) :: R)) :=
  stepPlus_trans (step_A2B3 L (d2 + 1) z2 U dr br R) (step_D1 L d2 z2 U ((dr + 1, br) :: R))

private theorem step_A3B3_2_M6 (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U : List (ℕ × ℕ)) (dr2 br2 : ℕ) (R :
  List (ℕ × ℕ)) :
    (ModeA L ((0, 4) :: (d2, z2) :: U) ((0, 1) :: (dr2, br2) :: R)) [tm48]⊢⁺
(ModeA L ((d2, z2) :: U) ((0, 1) :: (3, 0) :: (dr2 + 1, br2) :: R)) :=
  stepPlus_trans (step_A3B3_2_D6B6 L d2 z2 U 0 1 ((dr2, br2) :: R))
    (stepPlus_trans (step_B4B3_1_D5 L ((0, 1) :: (d2 + 1, z2) :: U) dr2 br2 R)
      (step_A2B3_D1 L d2 z2 U 2 0 ((dr2 + 1, br2) :: R)))

private theorem step_A3B3_1_M11 (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr2 br2 : ℕ) (R
  : List (ℕ × ℕ)) :
    (ModeA L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((0, 1) :: (dr2, br2) :: R)) [tm48]⊢⁺
(ModeA L ((d3, z3) :: U) ((0, 1) :: (3, 0) :: (3, 0) :: (dr2 + 1, br2) :: R)) :=
  stepPlus_trans (step_A3B3_1_M5 L d3 z3 U 0 1 ((dr2, br2) :: R))
    (stepPlus_trans (step_B4B3_1_D5 L ((0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) dr2 br2 R)
      (stepPlus_trans (step_A3B3_1_D5 L ((0, 1) :: (d3 + 1, z3) :: U) 2 0 ((dr2 + 1, br2) :: R))
        (step_A2B3_D1 L d3 z3 U 2 0 ((3, 0) :: (dr2 + 1, br2) :: R))))

private theorem step_A3B3_1_M14 (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr3 br3 : ℕ) (R
  : List (ℕ × ℕ)) :
    (ModeA L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((2, 0) :: (1, 1) :: (dr3, br3) :: R)) [tm48]⊢⁺
(ModeA L ((d3, z3) :: U) ((0, 1) :: (3, 0) :: (3, 0) :: (3, 0) :: (dr3 + 1, br3) :: R)) :=
  stepPlus_trans (step_A3B3_1_M6 L d3 z3 U 1 1 ((dr3, br3) :: R))
    (stepPlus_trans (step_B4B3_1_D5 L ((0, 3) :: (0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) dr3 br3 R)
      (stepPlus_trans (step_A3B3_1_D5 L ((0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) 2 0 ((dr3 + 1,
        br3) :: R))
        (stepPlus_trans (step_A3B3_1_D5 L ((0, 1) :: (d3 + 1, z3) :: U) 2 0 ((3, 0) :: (dr3 + 1,
          br3) :: R))
          (step_A2B3_D1 L d3 z3 U 2 0 ((3, 0) :: (3, 0) :: (dr3 + 1, br3) :: R)))))

private theorem step_A3B3_1_M7 (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr3 br3 : ℕ) (R :
  List (ℕ × ℕ)) :
    (ModeA L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((2, 0) :: (3, 0) :: (dr3, br3) :: R)) [tm48]⊢⁺
(ModeB L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) ((dr3 + 1, br3) :: R)) :=
  stepPlus_trans (step_A3B3_1_M6 L d3 z3 U 3 0 ((dr3, br3) :: R))
    (step_B6 L ((0, 3) :: (0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) 3 dr3 br3 R)

private theorem step_A3B3_1_M18 (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr4 br4 : ℕ) (R
  : List (ℕ × ℕ)) :
    (ModeA L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((2, 0) :: (3, 0) :: (1, 1) :: (dr4,
      br4) :: R)) [tm48]⊢⁺
(ModeA L ((d3, z3) :: U) ((0, 1) :: (3, 0) :: (3, 0) :: (3, 0) :: (3, 0) :: (dr4 + 1, br4) :: R)) :=
  stepPlus_trans (step_A3B3_1_M7 L d3 z3 U 1 1 ((dr4, br4) :: R))
    (stepPlus_trans (step_B4B3_1_D5 L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (d3 + 1,
      z3) :: U) dr4 br4 R)
      (stepPlus_trans (step_A3B3_1_D5 L ((0, 3) :: (0, 3) :: (0, 1) :: (d3 + 1,
        z3) :: U) 2 0 ((dr4 + 1, br4) :: R))
        (stepPlus_trans (step_A3B3_1_D5 L ((0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) 2 0 ((3,
          0) :: (dr4 + 1, br4) :: R))
          (stepPlus_trans (step_A3B3_1_D5 L ((0, 1) :: (d3 + 1, z3) :: U) 2 0 ((3, 0) :: (3,
            0) :: (dr4 + 1, br4) :: R))
            (step_A2B3_D1 L d3 z3 U 2 0 ((3, 0) :: (3, 0) :: (3, 0) :: (dr4 + 1, br4) :: R))))))

private theorem step_B4B3_1_03_M4 (L U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) :
    (ModeB L ((0, 3) :: U) ((2, 1) :: (dr, br) :: R)) [tm48]⊢⁺
(ModeA L U ((2, 0) :: (3, 0) :: (dr + 1, br) :: R)) :=
  stepPlus_trans (step_B4B3_1_D5 L ((0, 3) :: U) dr br R) (step_A3B3_1_D5 L U 2 0 ((dr + 1,
    br) :: R))

private theorem step_B4B3_1_03_M8 (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R
  : List (ℕ × ℕ)) :
    (ModeB L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((2, 1) :: (dr, br) :: R)) [tm48]⊢⁺
(ModeB L ((0, 3) :: (0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) ((dr + 2, br) :: R)) :=
  stepPlus_trans (step_B4B3_1_D5 L ((0, 3) :: (0, 4) :: (d3, z3) :: U) dr br R)
    (step_A3B3_1_M6 L d3 z3 U (dr + 1) br R)

private theorem step_B4B3_1_03_03_D5 (L U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) :
    (ModeB L ((0, 3) :: (0, 3) :: U) ((2, 1) :: (dr, br) :: R)) [tm48]⊢⁺
(ModeA L U ((2, 0) :: (3, 0) :: (3, 0) :: (dr + 1, br) :: R)) :=
  stepPlus_trans (step_B4B3_1_03_M4 L ((0, 3) :: U) dr br R)
    (step_A3B3_1_D5 L U 2 0 ((3, 0) :: (dr + 1, br) :: R))

private theorem step_B4B3_1_03_03_M11 (L : List (ℕ × ℕ)) (d4 z4 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ)
  (R : List (ℕ × ℕ)) :
    (ModeB L ((0, 3) :: (0, 3) :: (0, 4) :: (d4, z4) :: U) ((2, 1) :: (dr, br) :: R)) [tm48]⊢⁺
(ModeB L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (d4 + 1, z4) :: U) ((dr + 2, br) :: R)) :=
  stepPlus_trans (step_B4B3_1_03_M4 L ((0, 3) :: (0, 4) :: (d4, z4) :: U) dr br R)
    (step_A3B3_1_M7 L d4 z4 U (dr + 1) br R)

private theorem step_B4B3_1_03_03_M22 (L : List (ℕ × ℕ)) (d4 z4 : ℕ) (U : List (ℕ × ℕ)) (dr2 br2 :
  ℕ) (R : List (ℕ × ℕ)) :
    (ModeB L ((0, 3) :: (0, 3) :: (0, 4) :: (d4, z4) :: U) ((2, 1) :: (0, 1) :: (dr2,
      br2) :: R)) [tm48]⊢⁺
(ModeA L ((d4, z4) :: U) ((0, 1) :: (3, 0) :: (3, 0) :: (3, 0) :: (3, 0) :: (dr2 + 1, br2) :: R)) :=
  stepPlus_trans (step_B4B3_1_03_M4 L ((0, 3) :: (0, 4) :: (d4, z4) :: U) 0 1 ((dr2, br2) :: R))
    (step_A3B3_1_M18 L d4 z4 U dr2 br2 R)

private theorem step_B6_3_11_M4 (L U : List (ℕ × ℕ)) (dr2 br2 : ℕ) (R : List (ℕ × ℕ)) :
    (ModeB L U ((4, 0) :: (1, 1) :: (dr2, br2) :: R)) [tm48]⊢⁺
(ModeA L U ((2, 0) :: (3, 0) :: (dr2 + 1, br2) :: R)) :=
  stepPlus_trans (step_B6 L U 3 1 1 ((dr2, br2) :: R))
    (step_B4B3_1_03_M4 L U dr2 br2 R)

private theorem step_B6_3_11_M8 (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U : List (ℕ × ℕ)) (dr2 br2 : ℕ) (R
  : List (ℕ × ℕ)) :
    (ModeB L ((0, 4) :: (d2, z2) :: U) ((4, 0) :: (1, 1) :: (dr2, br2) :: R)) [tm48]⊢⁺
(ModeB L ((0, 3) :: (0, 3) :: (0, 1) :: (d2 + 1, z2) :: U) ((dr2 + 2, br2) :: R)) :=
  stepPlus_trans (step_B6 L ((0, 4) :: (d2, z2) :: U) 3 1 1 ((dr2, br2) :: R))
    (step_B4B3_1_03_M8 L d2 z2 U dr2 br2 R)

private theorem step_B6_3_11_03_D5 (L U : List (ℕ × ℕ)) (dr2 br2 : ℕ) (R : List (ℕ × ℕ)) :
    (ModeB L ((0, 3) :: U) ((4, 0) :: (1, 1) :: (dr2, br2) :: R)) [tm48]⊢⁺
(ModeA L U ((2, 0) :: (3, 0) :: (3, 0) :: (dr2 + 1, br2) :: R)) :=
  stepPlus_trans (step_B6 L ((0, 3) :: U) 3 1 1 ((dr2, br2) :: R))
    (step_B4B3_1_03_03_D5 L U dr2 br2 R)

private theorem step_B6_3_11_03_M11 (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr2 br2 : ℕ)
  (R : List (ℕ × ℕ)) :
    (ModeB L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((4, 0) :: (1, 1) :: (dr2, br2) :: R)) [tm48]⊢⁺
(ModeB L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) ((dr2 + 2, br2) :: R)) :=
  stepPlus_trans (step_B6 L ((0, 3) :: (0, 4) :: (d3, z3) :: U) 3 1 1 ((dr2, br2) :: R))
    (step_B4B3_1_03_03_M11 L d3 z3 U dr2 br2 R)

private theorem step_B6_3_11_03_M22 (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr3 br3 : ℕ)
  (R : List (ℕ × ℕ)) :
    (ModeB L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((4, 0) :: (1, 1) :: (0, 1) :: (dr3,
      br3) :: R)) [tm48]⊢⁺
(ModeA L ((d3, z3) :: U) ((0, 1) :: (3, 0) :: (3, 0) :: (3, 0) :: (3, 0) :: (dr3 + 1, br3) :: R)) :=
  stepPlus_trans (step_B6 L ((0, 3) :: (0, 4) :: (d3, z3) :: U) 3 1 1 ((0, 1) :: (dr3, br3) :: R))
    (step_B4B3_1_03_03_M22 L d3 z3 U dr3 br3 R)

private theorem step_B6_3_11_03_03_M6 (L U : List (ℕ × ℕ)) (dr2 br2 : ℕ) (R : List (ℕ × ℕ)) :
    (ModeB L ((0, 3) :: (0, 3) :: U) ((4, 0) :: (1, 1) :: (dr2, br2) :: R)) [tm48]⊢⁺
(ModeA L U ((2, 0) :: (3, 0) :: (3, 0) :: (3, 0) :: (dr2 + 1, br2) :: R)) :=
  stepPlus_trans (step_B6_3_11_03_D5 L ((0, 3) :: U) dr2 br2 R)
    (step_A3B3_1_D5 L U 2 0 ((3, 0) :: (3, 0) :: (dr2 + 1, br2) :: R))

private theorem step_B6_3_11_03_03_M12 (L : List (ℕ × ℕ)) (d4 z4 : ℕ) (U : List (ℕ × ℕ)) (dr2 br2 :
  ℕ) (R : List (ℕ × ℕ)) :
    (ModeB L ((0, 3) :: (0, 3) :: (0, 4) :: (d4, z4) :: U) ((4, 0) :: (1, 1) :: (dr2,
      br2) :: R)) [tm48]⊢⁺
(ModeB L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (d4 + 1, z4) :: U) ((4, 0) :: (dr2 + 1,
  br2) :: R)) :=
  stepPlus_trans (step_B6_3_11_03_D5 L ((0, 3) :: (0, 4) :: (d4, z4) :: U) dr2 br2 R)
    (step_A3B3_1_M7 L d4 z4 U 3 0 ((dr2 + 1, br2) :: R))

private theorem step_A3B3_1_M22 (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr5 br5 : ℕ) (R
  : List (ℕ × ℕ)) :
    (ModeA L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((2, 0) :: (3, 0) :: (3, 0) :: (1, 1) :: (dr5,
      br5) :: R)) [tm48]⊢⁺
(ModeA L ((d3, z3) :: U) ((0, 1) :: (3, 0) :: (3, 0) :: (3, 0) :: (3, 0) :: (3, 0) :: (dr5 + 1,
  br5) :: R)) :=
  stepPlus_trans (step_A3B3_1_M7 L d3 z3 U 3 0 ((1, 1) :: (dr5, br5) :: R))
    (stepPlus_trans (step_B6_3_11_03_03_M6 L ((0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) dr5 br5 R)
      (stepPlus_trans (step_A3B3_1_D5 L ((0, 1) :: (d3 + 1, z3) :: U) 2 0 ((3, 0) :: (3, 0) :: (3,
        0) :: (dr5 + 1, br5) :: R))
        (step_A2B3_D1 L d3 z3 U 2 0 ((3, 0) :: (3, 0) :: (3, 0) :: (3, 0) :: (dr5 + 1, br5) :: R))))

private theorem step_D3B1_1_D5 (L U R : List (ℕ × ℕ)) :
    (ModeD L ((1, 2) :: U) R) [tm48]⊢⁺
(ModeA L U ((2, 0) :: (0, 0) :: R)) :=
  stepPlus_trans (step_D3B1 L 1 U R) (step_D5 L U ((0, 0) :: R))

private theorem step_D3B1_1_M5 (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U R : List (ℕ × ℕ)) :
    (ModeD L ((1, 2) :: (0, 4) :: (d3, z3) :: U) R) [tm48]⊢⁺
(ModeB L ((0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) ((1, 0) :: R)) :=
  stepPlus_trans (step_D3B1 L 1 ((0, 4) :: (d3, z3) :: U) R) (step_D5_M4 L d3 z3 U 0 0 R)

private theorem step_D3B1_2_D6B6 (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U R : List (ℕ × ℕ)) :
    (ModeD L ((1, 3) :: (d2, z2) :: U) R) [tm48]⊢⁺
(ModeB L ((0, 1) :: (d2 + 1, z2) :: U) ((1, 0) :: R)) :=
  stepPlus_trans (step_D3B1 L 2 ((d2, z2) :: U) R) (step_D6B6 L d2 z2 U 0 0 R)

private theorem step_D3B1_zge4_D7B6 (L : List (ℕ × ℕ)) (k : ℕ) (U R : List (ℕ × ℕ)) :
    (ModeD L ((1, k + 4) :: U) R) [tm48]⊢⁺
(ModeB L ((0, 1) :: (0, k) :: U) ((1, 0) :: R)) :=
  stepPlus_trans (step_D3B1 L (k + 3) U R) (step_D7B6 L k U 0 0 R)

private theorem step_A3B3_zge5_D7B6 (L : List (ℕ × ℕ)) (k : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R :
  List (ℕ × ℕ)) :
    (ModeA L ((0, k + 5) :: U) ((dr, br) :: R)) [tm48]⊢⁺
(ModeB L ((0, 1) :: (0, k) :: U) ((dr + 2, br) :: R)) :=
  stepPlus_trans (step_A3B3 L (k + 3) U dr br R) (step_D7B6 L k U (dr + 1) br R)

private theorem step_B4B3_dge3_D7B6 (L U : List (ℕ × ℕ)) (k dr br : ℕ) (R : List (ℕ × ℕ)) :
    (ModeB L U ((k + 4, 1) :: (dr, br) :: R)) [tm48]⊢⁺
(ModeB L ((0, 1) :: (0, k) :: U) ((dr + 2, br) :: R)) :=
  stepPlus_trans (step_B4B3 L U (k + 3) dr br R) (step_D7B6 L k U (dr + 1) br R)

private theorem step_B4B2_1_D5 (L U : List (ℕ × ℕ)) :
    (ModeB L U [(2, 1)]) [tm48]⊢⁺ (ModeA L U [(2, 0), (0, 0)]) :=
  stepPlus_trans (step_B4B2 L U 1) (step_D5 L U [(0, 0)])

private theorem step_B4B2_2_D6B6 (L : List (ℕ × ℕ)) (du zu : ℕ) (U : List (ℕ × ℕ)) :
    (ModeB L ((du, zu) :: U) [(3, 1)]) [tm48]⊢⁺
      (ModeB L ((0, 1) :: (du + 1, zu) :: U) [(1, 0)]) :=
  stepPlus_trans (step_B4B2 L ((du, zu) :: U) 2) (step_D6B6 L du zu U 0 0 [])

private theorem step_B4B2_dge3_D7B6 (L U : List (ℕ × ℕ)) (k : ℕ) :
    (ModeB L U [(k + 4, 1)]) [tm48]⊢⁺
      (ModeB L ((0, 1) :: (0, k) :: U) [(1, 0)]) :=
  stepPlus_trans (step_B4B2 L U (k + 3)) (step_D7B6 L k U 0 0 [])

private theorem step_B5B2_1_D5 (L U : List (ℕ × ℕ)) :
    (ModeB L U [(2, 0)]) [tm48]⊢⁺ (ModeA L U [(2, 0), (0, 0)]) :=
  stepPlus_trans (step_B5B2 L U 1) (step_D5 L U [(0, 0)])

private theorem step_B5B2_2_D6B6 (L : List (ℕ × ℕ)) (du zu : ℕ) (U : List (ℕ × ℕ)) :
    (ModeB L ((du, zu) :: U) [(3, 0)]) [tm48]⊢⁺
      (ModeB L ((0, 1) :: (du + 1, zu) :: U) [(1, 0)]) :=
  stepPlus_trans (step_B5B2 L ((du, zu) :: U) 2) (step_D6B6 L du zu U 0 0 [])

private theorem step_B5B2_dge3_D7B6 (L U : List (ℕ × ℕ)) (k : ℕ) :
    (ModeB L U [(k + 4, 0)]) [tm48]⊢⁺
      (ModeB L ((0, 1) :: (0, k) :: U) [(1, 0)]) :=
  stepPlus_trans (step_B5B2 L U (k + 3)) (step_D7B6 L k U 0 0 [])

@[simp] private def ValidUTail : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | z_prev, (d, z) :: rest =>
    (if z_prev = 1 then d ≤ 1 else d = 0) ∧ ValidUTail z rest

@[simp] private def ValidUD : List (ℕ × ℕ) → Prop
  | [] => True
  | (d, z) :: rest => d = 1 ∧ ValidUTail z rest

@[simp] private def ValidRB : List (ℕ × ℕ) → Prop
  | [] => False
  | (d, _) :: _ => d ≥ 1

@[simp] private def ValidRA : List (ℕ × ℕ) → Prop
  | [] => False
  | (d, b) :: _ => (d = 0 ∧ b % 2 = 0) ∨ (d = 0 ∧ b % 2 = 1) ∨ (d = 2 ∧ b % 2 = 0)

private theorem validUTail_of_ne1 {z1 z2 : ℕ} {U : List (ℕ × ℕ)} (hz1 : z1 ≠ 1) (h : ValidUTail z1
  U) :
    ValidUTail z2 U := by
  cases U with
  | nil => trivial
  | cons p rest =>
    rcases p with ⟨d, z⟩
    simp only [ValidUTail, hz1, ↓reduceIte] at h
    rcases h with ⟨rfl, hrest⟩
    simp only [ValidUTail]
    refine ⟨?_, hrest⟩
    split_ifs; omega


@[simp] private def phi1_U : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, z) :: rest => (2 * z + 2) + phi1_U rest

@[simp] private def phi1_R : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (d, _) :: rest => (2 * d + 2) + phi1_R rest

@[simp] private def Phi1_B (U R : List (ℕ × ℕ)) : ℕ := phi1_U U + phi1_R R + 2
@[simp] private def Phi1_D (U R : List (ℕ × ℕ)) : ℕ := phi1_U U + phi1_R R + 2
@[simp] private def Phi1_A (U R : List (ℕ × ℕ)) : ℕ := phi1_U U + phi1_R R

@[simp] private def phi2_U : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (d, z) :: rest => (d + 3 * z + (if z ≥ 5 then 0 else 1)) + phi2_U rest

@[simp] private def phi2_R : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (d, b) :: rest => (3 * d + (b % 2) + 1) + phi2_R rest

@[simp] private def Phi2_B (U R : List (ℕ × ℕ)) : ℕ := phi2_U U + phi2_R R + 2
@[simp] private def Phi2_D (U R : List (ℕ × ℕ)) : ℕ := phi2_U U + phi2_R R
@[simp] private def Phi2_A (U R : List (ℕ × ℕ)) : ℕ := phi2_U U + phi2_R R

private theorem close_ModeD_0_0 (L : List (ℕ × ℕ)) (U R : List (ℕ × ℕ))
    (hU : ValidUTail 0 U)
    (ihA : ∀ U' R',
      Phi1_A U' R' < Phi1_D ((0,
        0) :: U) R → ValidUTail 0 U' → ValidRA R' → Closes48 (ModeA L U' R'))
    (ihB : ∀ U' R',
      Phi1_B U' R' < Phi1_D ((0,
        0) :: U) R → ValidUTail 0 U' → ValidRB R' → Closes48 (ModeB L U' R'))
    (ihD : ∀ U' R',
      Phi1_D U' R' < Phi1_D ((0, 0) :: U) R → ValidUD U' → R' ≠ [] → Closes48 (ModeD L U' R')) :
    Closes48 (ModeD L ((0, 0) :: U) R) := by
  induction U generalizing R with
  | nil => exact close_ModeD_single_0 L 0 R
  | cons p U' ih =>
    rcases p with ⟨d2, z2⟩
    simp only [ValidUTail, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hU
    rcases hU with ⟨rfl, hU'⟩
    rcases z2 with _ | _ | _ | _ | _ | k
    · -- z2 = 0
      refine closes_of_plus_closes (step_D_0_0_z0 L U' R) ?_
      apply ihA U' ((0, 1) :: (0, 0) :: R)
      · simp [Phi1_A, Phi1_D, phi1_U, phi1_R]; omega
      · exact hU'
      · simp
    · -- z2 = 1
      rcases U' with _ | ⟨⟨d3, z3⟩, U''⟩
      · exact mode_DL_n_0_closed ((0, 0) :: (0, 1) :: L) R
      · simp only [ValidUTail, ↓reduceIte] at hU'
        rcases hU' with ⟨hd3, hU''⟩
        have hd3_cases : d3 = 0 ∨ d3 = 1 := by omega
        rcases hd3_cases with rfl | rfl
        · refine closes_of_plus_closes (step_D_0_0_z1_B1 L 0 z3 U'' R) ?_
          apply ihD ((1, z3) :: U'') ((0, 0) :: (0, 0) :: R)
          · simp [Phi1_D, phi1_U, phi1_R]; omega
          · exact ⟨rfl, hU''⟩
          · simp
        · refine closes_of_plus_closes
            (stepPlus_trans (step_D_0_0_z1_B1 L 1 z3 U'' R) (step_D1 L 0 z3 U'' ((0, 0) :: (0,
              0) :: R))) ?_
          apply ihA ((0, z3) :: U'') ((0, 1) :: (0, 0) :: (0, 0) :: R)
          · simp [Phi1_A, Phi1_D, phi1_U, phi1_R]; omega
          · exact ⟨rfl, hU''⟩
          · simp
    · -- z2 = 2
      refine closes_of_plus_closes (step_D_0_0_zge2_B1 L 0 U' R) ?_
      apply ih ((0, 0) :: (0, 0) :: R) (validUTail_of_ne1 (by decide) hU')
      · intro U1 R1 hlt
        apply ihA U1 R1
        simp only [Phi1_D, phi1_U, phi1_R] at hlt ⊢; omega
      · intro U1 R1 hlt
        apply ihB U1 R1
        simp only [Phi1_D, phi1_U, phi1_R] at hlt ⊢; omega
      · intro U1 R1 hlt
        apply ihD U1 R1
        simp only [Phi1_D, phi1_U, phi1_R] at hlt ⊢; omega
    · -- z2 = 3
      refine closes_of_plus_closes
        (stepPlus_trans (step_D_0_0_zge2_B1 L 1 U' R) (step_D5 L U' ((0, 0) :: (0, 0) :: R))) ?_
      apply ihA U' ((2, 0) :: (0, 0) :: (0, 0) :: R)
      · simp [Phi1_A, Phi1_D, phi1_U, phi1_R]; omega
      · exact validUTail_of_ne1 (by decide) hU'
      · simp
    · -- z2 = 4
      rcases U' with _ | ⟨⟨d3, z3⟩, U''⟩
      · exact closes_of_plus_closes (step_D_0_0_zge2_B1 L 2 [] R)
          (close_ModeD_single_2 L 0 ((0, 0) :: (0, 0) :: R))
      · simp only [ValidUTail, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] at hU'
        rcases hU' with ⟨rfl, hU''⟩
        refine closes_of_plus_closes
          (stepPlus_trans (step_D_0_0_zge2_B1 L 2 ((0, z3) :: U'') R) (step_D6B6 L 0 z3 U'' 0 0 ((0,
            0) :: R))) ?_
        apply ihB ((0, 1) :: (1, z3) :: U'') ((1, 0) :: (0, 0) :: R)
        · simp [Phi1_B, Phi1_D, phi1_U, phi1_R]; omega
        · simp [ValidUTail, hU'']
        · simp
    · -- z2 = k + 5
      refine closes_of_plus_closes
        (stepPlus_trans (step_D_0_0_zge2_B1 L (k + 3) U' R) (step_D7B6 L k U' 0 0 ((0, 0) :: R))) ?_
      apply ihB ((0, 1) :: (0, k) :: U') ((1, 0) :: (0, 0) :: R)
      · simp [Phi1_B, Phi1_D, phi1_U, phi1_R]; omega
      · refine ⟨rfl, ?_, validUTail_of_ne1 (by omega) hU'⟩
        simp
      · simp

private theorem close_ModeB_single_R (L U : List (ℕ × ℕ)) (d b : ℕ)
    (hU : ValidUTail 0 U) (hd : d ≥ 1)
    (ih1_A : ∀ U' R',
      Phi1_A U' R' < Phi1_B U [(d, b)] → ValidUTail 0 U' → ValidRA R' → Closes48 (ModeA L U' R'))
    (ih1_B : ∀ U' R',
      Phi1_B U' R' < Phi1_B U [(d, b)] → ValidUTail 0 U' → ValidRB R' → Closes48 (ModeB L U' R'))
    (ih1_D : ∀ U' R',
      Phi1_D U' R' < Phi1_B U [(d, b)] → ValidUD U' → R' ≠ [] → Closes48 (ModeD L U' R'))
    (ih2_A : ∀ U' R',
      Phi1_A U' R' = Phi1_B U [(d, b)] → Phi2_A U' R' < Phi2_B U [(d,
        b)] → ValidUTail 0 U' → ValidRA R' → Closes48 (ModeA L U' R'))
    (ih2_B : ∀ U' R',
      Phi1_B U' R' = Phi1_B U [(d, b)] → Phi2_B U' R' < Phi2_B U [(d,
        b)] → ValidUTail 0 U' → ValidRB R' → Closes48 (ModeB L U' R')) :
    Closes48 (ModeB L U [(d, b)]) := by
  rw [ModeB_mod2]
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hb with hb0 | hb1
  · rw [hb0]
    rcases d with _ | _ | _ | _ | k
    · omega
    · refine closes_of_plus_closes (step_B5B2 L U 0) ?_
      apply close_ModeD_0_0 L U [(0, 0)] hU
      · intro U' R' hlt; apply ih1_A U' R'; simp [Phi1_B, Phi1_D, phi1_U, phi1_R] at hlt ⊢; omega
      · intro U' R' hlt; apply ih1_B U' R'; simp [Phi1_B, Phi1_D, phi1_U, phi1_R] at hlt ⊢; omega
      · intro U' R' hlt; apply ih1_D U' R'; simp [Phi1_B, Phi1_D, phi1_U, phi1_R] at hlt ⊢; omega
    · refine closes_of_plus_closes (step_B5B2_1_D5 L U) ?_
      apply ih2_A U [(2, 0), (0, 0)]
      · simp [Phi1_A, Phi1_B, phi1_R]
      · simp [Phi2_A, Phi2_B, phi2_R, hb0]
      · exact hU
      · simp
    · rcases U with _ | ⟨⟨du, zu⟩, ut⟩
      · exact closes_of_plus_in (step_B5 L [] 2) (in_ModeB_single_2 L 0 [(0, 0)])
      · simp only [ValidUTail, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hU
        rcases hU with ⟨rfl, hut⟩
        refine closes_of_plus_closes (step_B5B2_2_D6B6 L 0 zu ut) ?_
        apply ih2_B ((0, 1) :: (1, zu) :: ut) [(1, 0)]
        · simp [Phi1_B, phi1_U, phi1_R]; omega
        · simp [Phi2_B, phi2_U, phi2_R, hb0]; split_ifs <;> omega
        · simp [ValidUTail, hut]
        · simp
    · refine closes_of_plus_closes (step_B5B2_dge3_D7B6 L U k) ?_
      apply ih2_B ((0, 1) :: (0, k) :: U) [(1, 0)]
      · simp [Phi1_B, phi1_U, phi1_R]; omega
      · simp [Phi2_B, phi2_U, phi2_R, hb0]; split_ifs <;> omega
      · refine ⟨rfl, ?_, validUTail_of_ne1 (by decide) hU⟩; simp
      · simp
  · rw [hb1]
    rcases d with _ | _ | _ | _ | k
    · omega
    · refine closes_of_plus_closes (step_B4B2 L U 0) ?_
      apply close_ModeD_0_0 L U [(0, 0)] hU
      · intro U' R' hlt; apply ih1_A U' R'; simp [Phi1_B, Phi1_D, phi1_U, phi1_R] at hlt ⊢; omega
      · intro U' R' hlt; apply ih1_B U' R'; simp [Phi1_B, Phi1_D, phi1_U, phi1_R] at hlt ⊢; omega
      · intro U' R' hlt; apply ih1_D U' R'; simp [Phi1_B, Phi1_D, phi1_U, phi1_R] at hlt ⊢; omega
    · refine closes_of_plus_closes (step_B4B2_1_D5 L U) ?_
      apply ih2_A U [(2, 0), (0, 0)]
      · simp [Phi1_A, Phi1_B, phi1_R]
      · simp [Phi2_A, Phi2_B, phi2_R, hb1]
      · exact hU
      · simp
    · rcases U with _ | ⟨⟨du, zu⟩, ut⟩
      · exact closes_of_plus_in (step_B4 L [] 2 []) (in_ModeB_single_2 L 0 [(0, 0)])
      · simp only [ValidUTail, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hU
        rcases hU with ⟨rfl, hut⟩
        refine closes_of_plus_closes (step_B4B2_2_D6B6 L 0 zu ut) ?_
        apply ih2_B ((0, 1) :: (1, zu) :: ut) [(1, 0)]
        · simp [Phi1_B, phi1_U, phi1_R]; omega
        · simp [Phi2_B, phi2_U, phi2_R, hb1]; split_ifs <;> omega
        · simp [ValidUTail, hut]
        · simp
    · refine closes_of_plus_closes (step_B4B2_dge3_D7B6 L U k) ?_
      apply ih2_B ((0, 1) :: (0, k) :: U) [(1, 0)]
      · simp [Phi1_B, phi1_U, phi1_R]; omega
      · simp [Phi2_B, phi2_U, phi2_R, hb1]; split_ifs <;> omega
      · refine ⟨rfl, ?_, validUTail_of_ne1 (by decide) hU⟩; simp
      · simp

private theorem close_ModeB_b0_dge6 (L U : List (ℕ × ℕ)) (k b dr br : ℕ) (rt : List (ℕ × ℕ))
    (hU : ValidUTail 0 U) (hb : b % 2 = 0)
    (ih2_B : ∀ U' R', Phi1_B U' R' = Phi1_B U ((k + 6, b) :: (dr, br) :: rt) →
      Phi2_B U' R' < Phi2_B U ((k + 6, b) :: (dr, br) :: rt) →
      ValidUTail 0 U' → ValidRB R' → Closes48 (ModeB L U' R')) :
    Closes48 (ModeB L U ((k + 6, b) :: (dr, br) :: rt)) := by
  rw [ModeB_mod2, hb]
  refine closes_of_plus_closes (step_B6 L U (k + 5) dr br rt) ?_
  apply ih2_B ((0, k + 5) :: U) ((dr + 1, br) :: rt)
  · simp [Phi1_B, phi1_U, phi1_R]; omega
  · simp [Phi2_B, phi2_U, phi2_R, hb]; omega
  · exact ⟨rfl, validUTail_of_ne1 (by decide) hU⟩
  · simp

private theorem close_ModeB_b1_dge4 (L U : List (ℕ × ℕ)) (k b dr br : ℕ) (rt : List (ℕ × ℕ))
    (hU : ValidUTail 0 U) (hb : b % 2 = 1)
    (ih2_B : ∀ U' R', Phi1_B U' R' = Phi1_B U ((k + 4, b) :: (dr, br) :: rt) →
      Phi2_B U' R' < Phi2_B U ((k + 4, b) :: (dr, br) :: rt) →
      ValidUTail 0 U' → ValidRB R' → Closes48 (ModeB L U' R')) :
    Closes48 (ModeB L U ((k + 4, b) :: (dr, br) :: rt)) := by
  rw [ModeB_mod2, hb]
  refine closes_of_plus_closes (step_B4B3_dge3_D7B6 L U k dr br rt) ?_
  apply ih2_B ((0, 1) :: (0, k) :: U) ((dr + 2, br) :: rt)
  · simp [Phi1_B, phi1_U, phi1_R]; omega
  · simp [Phi2_B, phi2_U, phi2_R, hb]; split_ifs <;> omega
  · refine ⟨rfl, ?_, validUTail_of_ne1 (by decide) hU⟩; simp
  · simp

private theorem close_ModeD_zge4 (L : List (ℕ × ℕ)) (k : ℕ) (U R : List (ℕ × ℕ))
    (hU : ValidUTail (k + 4) U)
    (ih2_B : ∀ U' R', Phi1_B U' R' = Phi1_D ((1, k + 4) :: U) R →
      Phi2_B U' R' < Phi2_D ((1, k + 4) :: U) R →
      ValidUTail 0 U' → ValidRB R' → Closes48 (ModeB L U' R')) :
    Closes48 (ModeD L ((1, k + 4) :: U) R) := by
  refine closes_of_plus_closes (step_D3B1_zge4_D7B6 L k U R) ?_
  apply ih2_B ((0, 1) :: (0, k) :: U) ((1, 0) :: R)
  · simp [Phi1_B, Phi1_D, phi1_U, phi1_R]; omega
  · simp [Phi2_B, Phi2_D, phi2_U, phi2_R]; split_ifs <;> omega
  · refine ⟨rfl, ?_, validUTail_of_ne1 (by omega) hU⟩; simp
  · simp

private theorem close_ModeA_zge5 (L : List (ℕ × ℕ)) (k : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (rt :
  List (ℕ × ℕ))
    (hU : ValidUTail (k + 5) U)
    (ih2_B : ∀ U' R', Phi1_B U' R' = Phi1_A ((0, k + 5) :: U) ((dr, br) :: rt) →
      Phi2_B U' R' < Phi2_A ((0, k + 5) :: U) ((dr, br) :: rt) →
      ValidUTail 0 U' → ValidRB R' → Closes48 (ModeB L U' R')) :
    Closes48 (ModeA L ((0, k + 5) :: U) ((dr, br) :: rt)) := by
  refine closes_of_plus_closes (step_A3B3_zge5_D7B6 L k U dr br rt) ?_
  apply ih2_B ((0, 1) :: (0, k) :: U) ((dr + 2, br) :: rt)
  · simp [Phi1_B, Phi1_A, phi1_U, phi1_R]; omega
  · simp [Phi2_B, Phi2_A, phi2_U, phi2_R]; split_ifs <;> omega
  · refine ⟨rfl, ?_, validUTail_of_ne1 (by omega) hU⟩; simp
  · simp

-- ============================================================================
-- Inner-Loop 5-Component Termination Potential (W0, W1, W2, W3, W4)
-- ============================================================================

private def bsel (i k t f : ℕ) : ℕ := match Nat.blt i k with | true => t | false => f

private def w0_c0 (i : ℕ) : ℕ :=
  (bsel i 643 (bsel i 624 (bsel i 574 (bsel i 554 (bsel i 552 (bsel i 550 0 8) (bsel i 553 9 8))
    (bsel i 558 (bsel i 557 9 8) (bsel i 562 9 0))) (bsel i 581 (bsel i 577 (bsel i 576 8 9) (bsel
      i 578 8 9)) (bsel i 598 (bsel i 582 8 9) (bsel i 622 0 8)))) (bsel i 634 (bsel i 628 (bsel i
        626 (bsel i 625 10 8) (bsel i 627 10 1)) (bsel i 630 (bsel i 629 2 8) (bsel i 631 10 1)))
          (bsel i 639 (bsel i 637 (bsel i 636 8 10) (bsel i 638 8 10)) (bsel i 641 (bsel i 640 1 2)
            (bsel i 642 8 10))))) (bsel i 677 (bsel i 654 (bsel i 650 (bsel i 648 (bsel i 646 1 8)
              (bsel i 649 10 8)) (bsel i 652 (bsel i 651 10 1) (bsel i 653 2 8))) (bsel i 673 (bsel
                i 670 (bsel i 655 10 1) (bsel i 672 8 10)) (bsel i 675 (bsel i 674 8 10) (bsel i
                  676 1 2)))) (bsel i 688 (bsel i 684 (bsel i 679 (bsel i 678 8 10) (bsel i 682 1
                    8)) (bsel i 686 (bsel i 685 10 8) (bsel i 687 10 1))) (bsel i 694 (bsel i 690
                      (bsel i 689 2 8) (bsel i 691 10 1)) (bsel i 708 (bsel i 706 0 8) (bsel i 709
                        10 8))))))
private def w0_c1 (i : ℕ) : ℕ :=
  (bsel i 763 (bsel i 732 (bsel i 721 (bsel i 714 (bsel i 712 (bsel i 711 10 1) (bsel i 713 2 8))
    (bsel i 718 (bsel i 715 10 1) (bsel i 720 8 10))) (bsel i 725 (bsel i 723 (bsel i 722 8 10)
      (bsel i 724 1 2)) (bsel i 727 (bsel i 726 8 10) (bsel i 730 1 8)))) (bsel i 754 (bsel i 736
        (bsel i 734 (bsel i 733 10 8) (bsel i 735 10 1)) (bsel i 738 (bsel i 737 2 8) (bsel i 739
          10 1))) (bsel i 759 (bsel i 757 (bsel i 756 8 10) (bsel i 758 8 10)) (bsel i 761 (bsel i
            760 1 2) (bsel i 762 8 10))))) (bsel i 785 (bsel i 774 (bsel i 770 (bsel i 768 (bsel i
              766 1 8) (bsel i 769 10 8)) (bsel i 772 (bsel i 771 10 1) (bsel i 773 2 8))) (bsel i
                781 (bsel i 778 (bsel i 775 10 1) (bsel i 780 8 10)) (bsel i 783 (bsel i 782 8 10)
                  (bsel i 784 1 2)))) (bsel i 825 (bsel i 816 (bsel i 787 (bsel i 786 8 10) (bsel i
                    790 1 0)) (bsel i 822 (bsel i 821 8 0) (bsel i 823 1 8))) (bsel i 849 (bsel i
                      847 (bsel i 842 0 8) (bsel i 848 0 1)) (bsel i 855 (bsel i 851 8 0) (bsel i
                        860 8 4))))))
private def w0_c2 (i : ℕ) : ℕ :=
  (bsel i 939 (bsel i 899 (bsel i 877 (bsel i 873 (bsel i 864 (bsel i 862 5 8) (bsel i 868 4 8))
    (bsel i 875 (bsel i 874 0 1) (bsel i 876 2 8))) (bsel i 888 (bsel i 886 (bsel i 881 0 8) (bsel
      i 887 4 5)) (bsel i 890 (bsel i 889 7 8) (bsel i 894 4 8)))) (bsel i 916 (bsel i 907 (bsel i
        901 (bsel i 900 0 1) (bsel i 903 8 0)) (bsel i 913 (bsel i 912 8 3) (bsel i 914 4 8)))
          (bsel i 927 (bsel i 925 (bsel i 920 3 8) (bsel i 926 0 1)) (bsel i 933 (bsel i 929 8 0)
            (bsel i 938 8 4))))) (bsel i 1128 (bsel i 1030 (bsel i 998 (bsel i 942 (bsel i 940 5 8)
              (bsel i 946 4 0)) (bsel i 1011 (bsel i 1010 8 0) (bsel i 1028 8 0))) (bsel i 1043
                (bsel i 1037 (bsel i 1032 8 0) (bsel i 1042 8 5)) (bsel i 1046 (bsel i 1044 6 8)
                  (bsel i 1102 5 0)))) (bsel i 1161 (bsel i 1137 (bsel i 1134 (bsel i 1133 8 0)
                    (bsel i 1135 1 8)) (bsel i 1159 (bsel i 1154 0 8) (bsel i 1160 0 1))) (bsel i
                      1173 (bsel i 1167 (bsel i 1163 8 0) (bsel i 1172 8 4)) (bsel i 1176 (bsel i
                        1174 5 8) (bsel i 1180 4 8))))))
private def w0_c3 (i : ℕ) : ℕ :=
  (bsel i 1310 (bsel i 1219 (bsel i 1200 (bsel i 1189 (bsel i 1187 (bsel i 1186 0 1) (bsel i 1188 2
    8)) (bsel i 1198 (bsel i 1193 0 8) (bsel i 1199 4 5))) (bsel i 1211 (bsel i 1202 (bsel i 1201 7
      8) (bsel i 1206 4 8)) (bsel i 1213 (bsel i 1212 0 1) (bsel i 1215 8 0)))) (bsel i 1239 (bsel
        i 1228 (bsel i 1225 (bsel i 1224 8 3) (bsel i 1226 4 8)) (bsel i 1237 (bsel i 1232 3 8)
          (bsel i 1238 0 1))) (bsel i 1251 (bsel i 1245 (bsel i 1241 8 0) (bsel i 1250 8 4)) (bsel
            i 1254 (bsel i 1252 5 8) (bsel i 1258 4 0))))) (bsel i 1449 (bsel i 1355 (bsel i 1342
              (bsel i 1323 (bsel i 1322 8 0) (bsel i 1340 8 0)) (bsel i 1349 (bsel i 1344 8 0)
                (bsel i 1354 8 5))) (bsel i 1440 (bsel i 1358 (bsel i 1356 6 8) (bsel i 1414 5 0))
                  (bsel i 1446 (bsel i 1445 8 0) (bsel i 1447 1 8)))) (bsel i 1485 (bsel i 1473
                    (bsel i 1471 (bsel i 1466 0 8) (bsel i 1472 0 1)) (bsel i 1479 (bsel i 1475 8
                      0) (bsel i 1484 8 4))) (bsel i 1497 (bsel i 1488 (bsel i 1486 5 8) (bsel i
                        1492 4 8)) (bsel i 1499 (bsel i 1498 0 1) (bsel i 1500 2 8))))))
private def w0_c4 (i : ℕ) : ℕ :=
  (bsel i 1648 (bsel i 1539 (bsel i 1523 (bsel i 1512 (bsel i 1510 (bsel i 1505 0 8) (bsel i 1511 4
    5)) (bsel i 1514 (bsel i 1513 7 8) (bsel i 1518 4 8))) (bsel i 1531 (bsel i 1526 (bsel i 1524 0
      1) (bsel i 1527 8 0)) (bsel i 1537 (bsel i 1536 8 3) (bsel i 1538 4 6)))) (bsel i 1562 (bsel
        i 1550 (bsel i 1544 (bsel i 1540 8 3) (bsel i 1549 8 0)) (bsel i 1553 (bsel i 1551 1 8)
          (bsel i 1557 0 8))) (bsel i 1570 (bsel i 1564 (bsel i 1563 4 5) (bsel i 1566 8 4)) (bsel
            i 1634 (bsel i 1622 0 1) (bsel i 1635 0 1))))) (bsel i 2095 (bsel i 1670 (bsel i 1661
              (bsel i 1654 (bsel i 1652 8 0) (bsel i 1656 8 0)) (bsel i 1667 (bsel i 1666 8 5)
                (bsel i 1668 6 8))) (bsel i 2070 (bsel i 2064 (bsel i 2038 5 0) (bsel i 2069 8 0))
                  (bsel i 2073 (bsel i 2071 1 8) (bsel i 2090 0 8)))) (bsel i 2112 (bsel i 2103
                    (bsel i 2097 (bsel i 2096 0 1) (bsel i 2099 8 0)) (bsel i 2109 (bsel i 2108 8
                      4) (bsel i 2110 5 8))) (bsel i 2123 (bsel i 2121 (bsel i 2116 4 8) (bsel i
                        2122 0 1)) (bsel i 2125 (bsel i 2124 2 8) (bsel i 2129 0 8))))))
private def w0_c5 (i : ℕ) : ℕ :=
  (bsel i 2265 (bsel i 2173 (bsel i 2149 (bsel i 2138 (bsel i 2136 (bsel i 2135 4 5) (bsel i 2137 7
    8)) (bsel i 2147 (bsel i 2142 4 8) (bsel i 2148 0 1))) (bsel i 2161 (bsel i 2155 (bsel i 2151 8
      0) (bsel i 2160 8 3)) (bsel i 2164 (bsel i 2162 4 8) (bsel i 2168 3 8)))) (bsel i 2190 (bsel
        i 2181 (bsel i 2175 (bsel i 2174 0 1) (bsel i 2177 8 0)) (bsel i 2187 (bsel i 2186 8 4)
          (bsel i 2188 5 8))) (bsel i 2252 (bsel i 2246 (bsel i 2194 4 0) (bsel i 2250 8 0)) (bsel
            i 2259 (bsel i 2254 8 0) (bsel i 2264 8 5))))) (bsel i 2380 (bsel i 2290 (bsel i 2276
              (bsel i 2268 (bsel i 2266 6 8) (bsel i 2272 5 8)) (bsel i 2280 (bsel i 2278 0 8)
                (bsel i 2285 0 8))) (bsel i 2350 (bsel i 2292 (bsel i 2291 5 6) (bsel i 2294 8 5))
                  (bsel i 2378 (bsel i 2376 0 8) (bsel i 2379 9 8)))) (bsel i 2408 (bsel i 2384
                    (bsel i 2382 (bsel i 2381 9 0) (bsel i 2383 1 8)) (bsel i 2402 (bsel i 2385 9
                      0) (bsel i 2407 8 0))) (bsel i 2420 (bsel i 2411 (bsel i 2409 1 8) (bsel i
                        2415 0 8)) (bsel i 2422 (bsel i 2421 4 5) (bsel i 2424 8 4))))))
private def w0_c6 (i : ℕ) : ℕ :=
  (bsel i 2506 (bsel i 2463 (bsel i 2447 (bsel i 2436 (bsel i 2434 (bsel i 2433 8 0) (bsel i 2435 1
    2)) (bsel i 2441 (bsel i 2437 8 0) (bsel i 2446 8 4))) (bsel i 2454 (bsel i 2449 (bsel i 2448 5
      7) (bsel i 2450 8 4)) (bsel i 2460 (bsel i 2459 8 0) (bsel i 2461 1 8)))) (bsel i 2486 (bsel
        i 2474 (bsel i 2472 (bsel i 2467 0 8) (bsel i 2473 3 4)) (bsel i 2480 (bsel i 2476 8 3)
          (bsel i 2485 8 0))) (bsel i 2498 (bsel i 2489 (bsel i 2487 1 8) (bsel i 2493 0 8)) (bsel
            i 2500 (bsel i 2499 4 5) (bsel i 2502 8 4))))) (bsel i 2695 (bsel i 2602 (bsel i 2588
              (bsel i 2570 (bsel i 2558 0 8) (bsel i 2571 0 8)) (bsel i 2592 (bsel i 2590 0 8)
                (bsel i 2597 0 8))) (bsel i 2662 (bsel i 2604 (bsel i 2603 5 6) (bsel i 2606 8 5))
                  (bsel i 2693 (bsel i 2688 0 8) (bsel i 2694 0 1)))) (bsel i 2732 (bsel i 2720
                    (bsel i 2714 (bsel i 2697 8 0) (bsel i 2719 8 0)) (bsel i 2723 (bsel i 2721 1
                      8) (bsel i 2727 0 8))) (bsel i 2740 (bsel i 2734 (bsel i 2733 4 5) (bsel i
                        2736 8 4)) (bsel i 2746 (bsel i 2745 8 0) (bsel i 2747 1 2))))))
private def w0_c7 (i : ℕ) : ℕ :=
  (bsel i 2896 (bsel i 2786 (bsel i 2766 (bsel i 2759 (bsel i 2753 (bsel i 2749 8 0) (bsel i 2758 8
    4)) (bsel i 2761 (bsel i 2760 5 7) (bsel i 2762 8 4))) (bsel i 2775 (bsel i 2772 (bsel i 2771 8
      0) (bsel i 2773 1 8)) (bsel i 2784 (bsel i 2779 0 8) (bsel i 2785 2 3)))) (bsel i 2810 (bsel
        i 2798 (bsel i 2792 (bsel i 2788 8 2) (bsel i 2797 8 0)) (bsel i 2801 (bsel i 2799 1 8)
          (bsel i 2805 0 8))) (bsel i 2818 (bsel i 2812 (bsel i 2811 4 5) (bsel i 2814 8 4)) (bsel
            i 2882 (bsel i 2870 0 9) (bsel i 2883 0 9))))) (bsel i 3031 (bsel i 2918 (bsel i 2909
              (bsel i 2902 (bsel i 2900 8 0) (bsel i 2904 8 0)) (bsel i 2915 (bsel i 2914 8 5)
                (bsel i 2916 6 8))) (bsel i 3006 (bsel i 3000 (bsel i 2974 5 0) (bsel i 3005 8 0))
                  (bsel i 3009 (bsel i 3007 1 8) (bsel i 3026 0 8)))) (bsel i 3048 (bsel i 3039
                    (bsel i 3033 (bsel i 3032 0 1) (bsel i 3035 8 0)) (bsel i 3045 (bsel i 3044 8
                      4) (bsel i 3046 5 8))) (bsel i 3059 (bsel i 3057 (bsel i 3052 4 8) (bsel i
                        3058 0 1)) (bsel i 3061 (bsel i 3060 2 8) (bsel i 3065 0 8))))))
private def w0_c8 (i : ℕ) : ℕ :=
  (bsel i 3216 (bsel i 3109 (bsel i 3085 (bsel i 3074 (bsel i 3072 (bsel i 3071 4 5) (bsel i 3073 7
    8)) (bsel i 3083 (bsel i 3078 4 8) (bsel i 3084 0 1))) (bsel i 3097 (bsel i 3091 (bsel i 3087 8
      0) (bsel i 3096 8 2)) (bsel i 3100 (bsel i 3098 3 8) (bsel i 3104 2 8)))) (bsel i 3126 (bsel
        i 3117 (bsel i 3111 (bsel i 3110 0 1) (bsel i 3113 8 0)) (bsel i 3123 (bsel i 3122 8 4)
          (bsel i 3124 5 8))) (bsel i 3195 (bsel i 3182 (bsel i 3130 4 0) (bsel i 3194 9 0)) (bsel
            i 3212 (bsel i 3208 9 8) (bsel i 3214 0 8))))) (bsel i 3347 (bsel i 3317 (bsel i 3228
              (bsel i 3226 (bsel i 3221 0 8) (bsel i 3227 5 6)) (bsel i 3286 (bsel i 3230 8 5)
                (bsel i 3312 0 8))) (bsel i 3338 (bsel i 3319 (bsel i 3318 0 1) (bsel i 3321 8 0))
                  (bsel i 3344 (bsel i 3343 8 0) (bsel i 3345 1 8)))) (bsel i 3370 (bsel i 3358
                    (bsel i 3356 (bsel i 3351 0 8) (bsel i 3357 4 5)) (bsel i 3364 (bsel i 3360 8
                      4) (bsel i 3369 8 0))) (bsel i 3377 (bsel i 3372 (bsel i 3371 1 2) (bsel i
                        3373 8 0)) (bsel i 3383 (bsel i 3382 8 4) (bsel i 3384 5 7))))))
private def w0_c9 (i : ℕ) : ℕ :=
  (bsel i 3538 (bsel i 3423 (bsel i 3408 (bsel i 3396 (bsel i 3390 (bsel i 3386 8 4) (bsel i 3395 8
    0)) (bsel i 3399 (bsel i 3398 1 8) (bsel i 3403 0 8))) (bsel i 3412 (bsel i 3410 (bsel i 3409 2
      3) (bsel i 3411 5 8)) (bsel i 3421 (bsel i 3416 2 8) (bsel i 3422 0 1)))) (bsel i 3494 (bsel
        i 3435 (bsel i 3429 (bsel i 3425 8 0) (bsel i 3434 8 4)) (bsel i 3438 (bsel i 3436 5 8)
          (bsel i 3442 4 0))) (bsel i 3524 (bsel i 3507 (bsel i 3506 1 0) (bsel i 3520 1 8)) (bsel
            i 3528 (bsel i 3526 0 8) (bsel i 3533 0 8))))) (bsel i 3980 (bsel i 3943 (bsel i 3910
              (bsel i 3540 (bsel i 3539 5 6) (bsel i 3542 8 5)) (bsel i 3941 (bsel i 3936 0 8)
                (bsel i 3942 0 1))) (bsel i 3968 (bsel i 3962 (bsel i 3945 8 0) (bsel i 3967 8 0))
                  (bsel i 3971 (bsel i 3969 1 8) (bsel i 3975 0 8)))) (bsel i 3996 (bsel i 3988
                    (bsel i 3982 (bsel i 3981 4 5) (bsel i 3984 8 4)) (bsel i 3994 (bsel i 3993 8
                      0) (bsel i 3995 1 2))) (bsel i 4007 (bsel i 4001 (bsel i 3997 8 0) (bsel i
                        4006 8 4)) (bsel i 4009 (bsel i 4008 5 7) (bsel i 4010 8 4))))))
private def w0_c10 (i : ℕ) : ℕ :=
  (bsel i 4150 (bsel i 4058 (bsel i 4034 (bsel i 4023 (bsel i 4020 (bsel i 4019 8 0) (bsel i 4021 1
    8)) (bsel i 4032 (bsel i 4027 0 8) (bsel i 4033 2 3))) (bsel i 4046 (bsel i 4040 (bsel i 4036 8
      2) (bsel i 4045 8 0)) (bsel i 4049 (bsel i 4047 1 8) (bsel i 4053 0 8)))) (bsel i 4126 (bsel
        i 4066 (bsel i 4060 (bsel i 4059 4 5) (bsel i 4062 8 4)) (bsel i 4122 (bsel i 4118 0 9)
          (bsel i 4124 0 9))) (bsel i 4138 (bsel i 4136 (bsel i 4131 0 9) (bsel i 4137 5 6)) (bsel
            i 4144 (bsel i 4140 9 5) (bsel i 4148 8 0))))) (bsel i 4281 (bsel i 4248 (bsel i 4163
              (bsel i 4157 (bsel i 4152 8 0) (bsel i 4162 8 5)) (bsel i 4166 (bsel i 4164 6 8)
                (bsel i 4222 5 0))) (bsel i 4257 (bsel i 4254 (bsel i 4253 8 0) (bsel i 4255 1 8))
                  (bsel i 4279 (bsel i 4274 0 8) (bsel i 4280 0 1)))) (bsel i 4305 (bsel i 4293
                    (bsel i 4287 (bsel i 4283 8 0) (bsel i 4292 8 4)) (bsel i 4296 (bsel i 4294 5
                      8) (bsel i 4300 4 8))) (bsel i 4309 (bsel i 4307 (bsel i 4306 0 1) (bsel i
                        4308 2 8)) (bsel i 4318 (bsel i 4313 0 8) (bsel i 4319 4 5))))))
private def w0_c11 (i : ℕ) : ℕ :=
  (bsel i 4475 (bsel i 4359 (bsel i 4339 (bsel i 4331 (bsel i 4322 (bsel i 4321 7 8) (bsel i 4326 4
    8)) (bsel i 4333 (bsel i 4332 0 1) (bsel i 4335 8 0))) (bsel i 4348 (bsel i 4345 (bsel i 4344 8
      2) (bsel i 4346 3 8)) (bsel i 4357 (bsel i 4352 2 8) (bsel i 4358 0 1)))) (bsel i 4430 (bsel
        i 4371 (bsel i 4365 (bsel i 4361 8 0) (bsel i 4370 8 4)) (bsel i 4374 (bsel i 4372 5 8)
          (bsel i 4378 4 0))) (bsel i 4462 (bsel i 4443 (bsel i 4442 8 0) (bsel i 4460 8 0)) (bsel
            i 4469 (bsel i 4464 8 0) (bsel i 4474 8 5))))) (bsel i 4605 (bsel i 4569 (bsel i 4560
              (bsel i 4478 (bsel i 4476 6 8) (bsel i 4534 5 0)) (bsel i 4566 (bsel i 4565 9 0)
                (bsel i 4567 1 9))) (bsel i 4593 (bsel i 4591 (bsel i 4586 0 9) (bsel i 4592 0 1))
                  (bsel i 4599 (bsel i 4595 9 0) (bsel i 4604 9 4)))) (bsel i 4621 (bsel i 4617
                    (bsel i 4608 (bsel i 4606 5 9) (bsel i 4612 4 9)) (bsel i 4619 (bsel i 4618 0
                      1) (bsel i 4620 2 9))) (bsel i 4632 (bsel i 4630 (bsel i 4625 0 9) (bsel i
                        4631 4 5)) (bsel i 4634 (bsel i 4633 7 9) (bsel i 4638 4 10))))))
private def w0_c12 (i : ℕ) : ℕ :=
  (bsel i 4872 (bsel i 4677 (bsel i 4658 (bsel i 4647 (bsel i 4645 (bsel i 4644 0 1) (bsel i 4646 0
    10)) (bsel i 4656 (bsel i 4651 0 12) (bsel i 4657 2 3))) (bsel i 4669 (bsel i 4660 (bsel i 4659
      4 12) (bsel i 4664 2 9)) (bsel i 4671 (bsel i 4670 0 1) (bsel i 4673 9 0)))) (bsel i 4774
        (bsel i 4686 (bsel i 4683 (bsel i 4682 9 4) (bsel i 4684 5 9)) (bsel i 4768 (bsel i 4690 4
          0) (bsel i 4772 9 0))) (bsel i 4787 (bsel i 4781 (bsel i 4776 9 0) (bsel i 4786 9 5))
            (bsel i 4790 (bsel i 4788 6 9) (bsel i 4846 5 0))))) (bsel i 4929 (bsel i 4905 (bsel i
              4881 (bsel i 4878 (bsel i 4877 8 0) (bsel i 4879 1 8)) (bsel i 4903 (bsel i 4898 0 8)
                (bsel i 4904 0 1))) (bsel i 4917 (bsel i 4911 (bsel i 4907 8 0) (bsel i 4916 8 4))
                  (bsel i 4920 (bsel i 4918 5 8) (bsel i 4924 4 8)))) (bsel i 4944 (bsel i 4933
                    (bsel i 4931 (bsel i 4930 0 1) (bsel i 4932 2 8)) (bsel i 4942 (bsel i 4937 0
                      8) (bsel i 4943 4 5))) (bsel i 4955 (bsel i 4946 (bsel i 4945 7 8) (bsel i
                        4950 4 8)) (bsel i 4957 (bsel i 4956 0 1) (bsel i 4959 8 0))))))
private def w0_c13 (i : ℕ) : ℕ :=
  (bsel i 5102 (bsel i 5054 (bsel i 4983 (bsel i 4972 (bsel i 4969 (bsel i 4968 8 1) (bsel i 4970 2
    8)) (bsel i 4981 (bsel i 4976 1 8) (bsel i 4982 0 1))) (bsel i 4995 (bsel i 4989 (bsel i 4985 8
      0) (bsel i 4994 8 4)) (bsel i 4998 (bsel i 4996 5 8) (bsel i 5002 4 0)))) (bsel i 5080 (bsel
        i 5060 (bsel i 5056 (bsel i 5055 9 10) (bsel i 5058 9 10)) (bsel i 5066 (bsel i 5061 9 10)
          (bsel i 5067 0 10))) (bsel i 5093 (bsel i 5086 (bsel i 5084 8 0) (bsel i 5088 8 0)) (bsel
            i 5099 (bsel i 5098 8 5) (bsel i 5100 6 8))))) (bsel i 5232 (bsel i 5215 (bsel i 5190
              (bsel i 5184 (bsel i 5158 5 0) (bsel i 5189 8 0)) (bsel i 5193 (bsel i 5191 1 8)
                (bsel i 5210 0 8))) (bsel i 5223 (bsel i 5217 (bsel i 5216 0 1) (bsel i 5219 8 0))
                  (bsel i 5229 (bsel i 5228 8 4) (bsel i 5230 5 8)))) (bsel i 5254 (bsel i 5243
                    (bsel i 5241 (bsel i 5236 4 8) (bsel i 5242 0 1)) (bsel i 5245 (bsel i 5244 2
                      8) (bsel i 5249 0 8))) (bsel i 5258 (bsel i 5256 (bsel i 5255 4 5) (bsel i
                        5257 7 8)) (bsel i 5267 (bsel i 5262 4 8) (bsel i 5268 0 1))))))
private def w0_c14 (i : ℕ) : ℕ :=
  (bsel i 5411 (bsel i 5310 (bsel i 5293 (bsel i 5281 (bsel i 5275 (bsel i 5271 8 0) (bsel i 5280 8
    1)) (bsel i 5284 (bsel i 5282 2 8) (bsel i 5288 1 8))) (bsel i 5301 (bsel i 5295 (bsel i 5294 0
      1) (bsel i 5297 8 0)) (bsel i 5307 (bsel i 5306 8 4) (bsel i 5308 5 8)))) (bsel i 5378 (bsel
        i 5368 (bsel i 5366 (bsel i 5314 4 0) (bsel i 5367 9 10)) (bsel i 5372 (bsel i 5370 9 10)
          (bsel i 5373 9 10))) (bsel i 5398 (bsel i 5392 (bsel i 5379 0 10) (bsel i 5396 8 0))
            (bsel i 5405 (bsel i 5400 8 0) (bsel i 5410 8 5))))) (bsel i 5541 (bsel i 5505 (bsel i
              5496 (bsel i 5414 (bsel i 5412 6 8) (bsel i 5470 5 0)) (bsel i 5502 (bsel i 5501 8 0)
                (bsel i 5503 1 8))) (bsel i 5529 (bsel i 5527 (bsel i 5522 0 8) (bsel i 5528 0 1))
                  (bsel i 5535 (bsel i 5531 8 0) (bsel i 5540 8 4)))) (bsel i 5557 (bsel i 5553
                    (bsel i 5544 (bsel i 5542 5 8) (bsel i 5548 4 8)) (bsel i 5555 (bsel i 5554 0
                      1) (bsel i 5556 2 8))) (bsel i 5568 (bsel i 5566 (bsel i 5561 0 8) (bsel i
                        5567 4 5)) (bsel i 5570 (bsel i 5569 7 8) (bsel i 5574 4 8))))))
private def w0_c15 (i : ℕ) : ℕ :=
  (bsel i 5722 (bsel i 5613 (bsel i 5594 (bsel i 5583 (bsel i 5581 (bsel i 5580 0 1) (bsel i 5582 3
    8)) (bsel i 5592 (bsel i 5587 0 8) (bsel i 5593 1 2))) (bsel i 5605 (bsel i 5596 (bsel i 5595 4
      8) (bsel i 5600 1 8)) (bsel i 5607 (bsel i 5606 0 1) (bsel i 5609 8 0)))) (bsel i 5682 (bsel
        i 5622 (bsel i 5619 (bsel i 5618 8 4) (bsel i 5620 5 8)) (bsel i 5678 (bsel i 5626 4 0)
          (bsel i 5680 4 3))) (bsel i 5708 (bsel i 5691 (bsel i 5690 4 0) (bsel i 5704 4 8)) (bsel
            i 5712 (bsel i 5710 0 8) (bsel i 5717 0 8))))) (bsel i 6164 (bsel i 6127 (bsel i 6094
              (bsel i 5724 (bsel i 5723 5 6) (bsel i 5726 8 5)) (bsel i 6125 (bsel i 6120 0 8)
                (bsel i 6126 0 1))) (bsel i 6152 (bsel i 6146 (bsel i 6129 8 0) (bsel i 6151 8 0))
                  (bsel i 6155 (bsel i 6153 1 8) (bsel i 6159 0 8)))) (bsel i 6180 (bsel i 6172
                    (bsel i 6166 (bsel i 6165 4 5) (bsel i 6168 8 4)) (bsel i 6178 (bsel i 6177 8
                      0) (bsel i 6179 1 2))) (bsel i 6191 (bsel i 6185 (bsel i 6181 8 0) (bsel i
                        6190 8 4)) (bsel i 6193 (bsel i 6192 5 7) (bsel i 6194 8 4))))))
private def w0_c16 (i : ℕ) : ℕ :=
  (bsel i 6334 (bsel i 6242 (bsel i 6218 (bsel i 6207 (bsel i 6204 (bsel i 6203 8 0) (bsel i 6205 1
    8)) (bsel i 6216 (bsel i 6211 0 8) (bsel i 6217 1 2))) (bsel i 6230 (bsel i 6224 (bsel i 6220 8
      1) (bsel i 6229 8 0)) (bsel i 6233 (bsel i 6231 1 8) (bsel i 6237 0 8)))) (bsel i 6306 (bsel
        i 6250 (bsel i 6244 (bsel i 6243 4 5) (bsel i 6246 8 4)) (bsel i 6303 (bsel i 6302 0 9)
          (bsel i 6304 10 9))) (bsel i 6314 (bsel i 6309 (bsel i 6308 5 9) (bsel i 6310 10 5))
            (bsel i 6328 (bsel i 6315 0 10) (bsel i 6332 8 0))))) (bsel i 6465 (bsel i 6432 (bsel i
              6347 (bsel i 6341 (bsel i 6336 8 0) (bsel i 6346 8 5)) (bsel i 6350 (bsel i 6348 6 8)
                (bsel i 6406 5 0))) (bsel i 6441 (bsel i 6438 (bsel i 6437 8 0) (bsel i 6439 1 8))
                  (bsel i 6463 (bsel i 6458 0 8) (bsel i 6464 0 1)))) (bsel i 6489 (bsel i 6477
                    (bsel i 6471 (bsel i 6467 8 0) (bsel i 6476 8 4)) (bsel i 6480 (bsel i 6478 5
                      8) (bsel i 6484 4 8))) (bsel i 6493 (bsel i 6491 (bsel i 6490 0 1) (bsel i
                        6492 2 8)) (bsel i 6502 (bsel i 6497 0 8) (bsel i 6503 4 5))))))
private def w0_c17 (i : ℕ) : ℕ :=
  (bsel i 6659 (bsel i 6543 (bsel i 6523 (bsel i 6515 (bsel i 6506 (bsel i 6505 7 8) (bsel i 6510 4
    8)) (bsel i 6517 (bsel i 6516 0 1) (bsel i 6519 8 0))) (bsel i 6532 (bsel i 6529 (bsel i 6528 8
      1) (bsel i 6530 2 8)) (bsel i 6541 (bsel i 6536 1 8) (bsel i 6542 0 1)))) (bsel i 6614 (bsel
        i 6555 (bsel i 6549 (bsel i 6545 8 0) (bsel i 6554 8 4)) (bsel i 6558 (bsel i 6556 5 8)
          (bsel i 6562 4 0))) (bsel i 6646 (bsel i 6627 (bsel i 6626 8 0) (bsel i 6644 8 0)) (bsel
            i 6653 (bsel i 6648 8 0) (bsel i 6658 8 5))))) (bsel i 6789 (bsel i 6753 (bsel i 6744
              (bsel i 6662 (bsel i 6660 6 8) (bsel i 6718 5 0)) (bsel i 6750 (bsel i 6749 9 0)
                (bsel i 6751 1 9))) (bsel i 6777 (bsel i 6775 (bsel i 6770 0 9) (bsel i 6776 0 1))
                  (bsel i 6783 (bsel i 6779 9 0) (bsel i 6788 9 4)))) (bsel i 6805 (bsel i 6801
                    (bsel i 6792 (bsel i 6790 5 9) (bsel i 6796 4 9)) (bsel i 6803 (bsel i 6802 0
                      1) (bsel i 6804 2 9))) (bsel i 6816 (bsel i 6814 (bsel i 6809 0 9) (bsel i
                        6815 4 5)) (bsel i 6818 (bsel i 6817 7 9) (bsel i 6822 4 10))))))
private def w0_c18 (i : ℕ) : ℕ :=
  (bsel i 6970 (bsel i 6861 (bsel i 6842 (bsel i 6831 (bsel i 6829 (bsel i 6828 0 1) (bsel i 6830 2
    10)) (bsel i 6840 (bsel i 6835 0 11) (bsel i 6841 1 2))) (bsel i 6853 (bsel i 6844 (bsel i 6843
      3 11) (bsel i 6848 1 9)) (bsel i 6855 (bsel i 6854 0 1) (bsel i 6857 9 0)))) (bsel i 6930
        (bsel i 6870 (bsel i 6867 (bsel i 6866 9 4) (bsel i 6868 5 9)) (bsel i 6926 (bsel i 6874 4
          0) (bsel i 6928 3 2))) (bsel i 6956 (bsel i 6939 (bsel i 6938 3 0) (bsel i 6952 3 9))
            (bsel i 6960 (bsel i 6958 0 9) (bsel i 6965 0 9))))) (bsel i 7089 (bsel i 7036 (bsel i
              7030 (bsel i 6972 (bsel i 6971 5 6) (bsel i 6974 9 5)) (bsel i 7032 (bsel i 7031 8 9)
                (bsel i 7034 8 9))) (bsel i 7063 (bsel i 7057 (bsel i 7037 8 9) (bsel i 7058 8 9))
                  (bsel i 7069 (bsel i 7064 8 9) (bsel i 7088 8 9)))) (bsel i 7161 (bsel i 7136
                    (bsel i 7095 (bsel i 7094 8 9) (bsel i 7135 8 9)) (bsel i 7140 (bsel i 7138 8
                      9) (bsel i 7141 8 9))) (bsel i 7173 (bsel i 7167 (bsel i 7162 8 9) (bsel i
                        7168 8 9)) (bsel i 7193 (bsel i 7192 8 9) (bsel i 7198 8 9))))))
private def w0_c19 (i : ℕ) : ℕ :=
  (bsel i 7584 (bsel i 7473 (bsel i 7453 (bsel i 7448 (bsel i 7446 (bsel i 7238 8 0) (bsel i 7447 8
    9)) (bsel i 7451 (bsel i 7450 8 9) (bsel i 7452 1 2))) (bsel i 7465 (bsel i 7459 (bsel i 7455 9
      1) (bsel i 7464 9 5)) (bsel i 7468 (bsel i 7466 6 9) (bsel i 7472 5 9)))) (bsel i 7551 (bsel
        i 7484 (bsel i 7479 (bsel i 7474 8 9) (bsel i 7480 8 9)) (bsel i 7498 (bsel i 7485 0 8)
          (bsel i 7550 13 8))) (bsel i 7557 (bsel i 7554 (bsel i 7552 9 8) (bsel i 7556 9 8)) (bsel
            i 7578 (bsel i 7577 9 8) (bsel i 7583 9 8))))) (bsel i 7708 (bsel i 7658 (bsel i 7614
              (bsel i 7608 (bsel i 7589 9 8) (bsel i 7609 9 8)) (bsel i 7655 (bsel i 7615 9 8)
                (bsel i 7656 9 8))) (bsel i 7682 (bsel i 7661 (bsel i 7660 9 8) (bsel i 7681 9 8))
                  (bsel i 7688 (bsel i 7687 9 8) (bsel i 7693 9 8)))) (bsel i 7734 (bsel i 7721
                    (bsel i 7714 (bsel i 7713 9 8) (bsel i 7719 9 8)) (bsel i 7727 (bsel i 7726 9
                      8) (bsel i 7732 9 8))) (bsel i 7759 (bsel i 7740 (bsel i 7739 9 8) (bsel i
                        7745 9 8)) (bsel i 7762 (bsel i 7760 9 8) (bsel i 7764 9 8))))))
private def w0_c20 (i : ℕ) : ℕ :=
  (bsel i 8096 (bsel i 7844 (bsel i 7818 (bsel i 7792 (bsel i 7786 (bsel i 7785 9 8) (bsel i 7791 9
    8)) (bsel i 7812 (bsel i 7797 9 8) (bsel i 7817 9 8))) (bsel i 7831 (bsel i 7825 (bsel i 7823 9
      8) (bsel i 7830 9 8)) (bsel i 7838 (bsel i 7836 9 8) (bsel i 7843 9 8)))) (bsel i 8076 (bsel
        i 8071 (bsel i 7862 (bsel i 7849 9 8) (bsel i 8070 1 8)) (bsel i 8074 (bsel i 8072 9 8)
          (bsel i 8075 9 1))) (bsel i 8088 (bsel i 8079 (bsel i 8077 2 9) (bsel i 8083 1 9)) (bsel
            i 8090 (bsel i 8089 5 6) (bsel i 8092 9 5))))) (bsel i 8141 (bsel i 8127 (bsel i 8104
              (bsel i 8098 (bsel i 8097 9 8) (bsel i 8103 9 8)) (bsel i 8109 (bsel i 8108 9 0)
                (bsel i 8124 8 9))) (bsel i 8131 (bsel i 8129 (bsel i 8128 0 1) (bsel i 8130 8 9))
                  (bsel i 8137 (bsel i 8135 0 8) (bsel i 8140 9 0)))) (bsel i 8155 (bsel i 8148
                    (bsel i 8143 (bsel i 8142 1 8) (bsel i 8144 9 0)) (bsel i 8153 (bsel i 8150 8
                      9) (bsel i 8154 1 2))) (bsel i 8166 (bsel i 8157 (bsel i 8156 8 9) (bsel i
                        8161 1 8)) (bsel i 8168 (bsel i 8167 2 3) (bsel i 8170 8 2))))))
private def w0_c21 (i : ℕ) : ℕ :=
  (bsel i 8415 (bsel i 8246 (bsel i 8207 (bsel i 8180 (bsel i 8176 (bsel i 8175 8 9) (bsel i 8178 8
    9)) (bsel i 8201 (bsel i 8181 8 9) (bsel i 8202 8 9))) (bsel i 8233 (bsel i 8213 (bsel i 8208 8
      9) (bsel i 8228 8 9)) (bsel i 8239 (bsel i 8234 8 9) (bsel i 8241 8 9)))) (bsel i 8382 (bsel
        i 8259 (bsel i 8252 (bsel i 8247 8 9) (bsel i 8258 8 9)) (bsel i 8265 (bsel i 8264 8 9)
          (bsel i 8278 8 0))) (bsel i 8388 (bsel i 8384 (bsel i 8383 8 9) (bsel i 8386 8 9)) (bsel
            i 8409 (bsel i 8389 8 9) (bsel i 8410 8 9))))) (bsel i 8488 (bsel i 8454 (bsel i 8441
              (bsel i 8421 (bsel i 8416 8 9) (bsel i 8436 8 11)) (bsel i 8447 (bsel i 8442 8 11)
                (bsel i 8449 8 10))) (bsel i 8467 (bsel i 8460 (bsel i 8455 8 10) (bsel i 8462 8
                  9)) (bsel i 8473 (bsel i 8468 8 9) (bsel i 8487 8 9)))) (bsel i 8525 (bsel i 8513
                    (bsel i 8492 (bsel i 8490 8 9) (bsel i 8493 8 9)) (bsel i 8519 (bsel i 8514 8
                      9) (bsel i 8520 8 9))) (bsel i 8551 (bsel i 8545 (bsel i 8540 8 11) (bsel i
                        8546 8 11)) (bsel i 8558 (bsel i 8553 8 10) (bsel i 8559 8 10))))))
private def w0_c22 (i : ℕ) : ℕ :=
  (bsel i 8871 (bsel i 8825 (bsel i 8668 (bsel i 8577 (bsel i 8571 (bsel i 8566 8 9) (bsel i 8572 8
    9)) (bsel i 8642 (bsel i 8590 8 6) (bsel i 8655 5 4))) (bsel i 8800 (bsel i 8798 (bsel i 8681 3
      2) (bsel i 8799 8 9)) (bsel i 8804 (bsel i 8802 8 9) (bsel i 8805 8 9)))) (bsel i 8857 (bsel
        i 8837 (bsel i 8831 (bsel i 8826 8 9) (bsel i 8832 8 9)) (bsel i 8855 (bsel i 8852 8 11)
          (bsel i 8856 6 7))) (bsel i 8865 (bsel i 8859 (bsel i 8858 8 11) (bsel i 8863 6 8)) (bsel
            i 8869 (bsel i 8868 10 5) (bsel i 8870 6 8))))) (bsel i 8904 (bsel i 8885 (bsel i 8881
              (bsel i 8876 (bsel i 8872 10 5) (bsel i 8878 8 9)) (bsel i 8883 (bsel i 8882 4 5)
                (bsel i 8884 8 9))) (bsel i 8896 (bsel i 8894 (bsel i 8889 4 8) (bsel i 8895 3 4))
                  (bsel i 8902 (bsel i 8898 8 3) (bsel i 8903 8 9)))) (bsel i 8941 (bsel i 8929
                    (bsel i 8908 (bsel i 8906 8 9) (bsel i 8909 8 9)) (bsel i 8935 (bsel i 8930 8
                      9) (bsel i 8936 8 9))) (bsel i 8962 (bsel i 8960 (bsel i 8956 8 10) (bsel i
                        8961 11 8)) (bsel i 8967 (bsel i 8966 10 11) (bsel i 8969 8 9))))))
private def w0_c23 (i : ℕ) : ℕ :=
  (bsel i 8992 (bsel i 8979 (bsel i 8974 10 (bsel i 8975 8 9)) (bsel i 8986 (bsel i 8980 10 8)
    (bsel i 8987 9 8))) (bsel i 9058 (bsel i 8993 9 (bsel i 9006 8 5)) (bsel i 9084 (bsel i 9071 4
      3) (bsel i 9097 2 1))))
private def w0_tbl (i : ℕ) : ℕ :=
  (bsel i 4643 (bsel i 2428 (bsel i 1185 (bsel i 710 (w0_c0 i) (bsel i 861 (w0_c1 i) (w0_c2 i)))
    (bsel i 1501 (w0_c3 i) (bsel i 2134 (w0_c4 i) (w0_c5 i)))) (bsel i 3385 (bsel i 2748 (w0_c6 i)
      (bsel i 3070 (w0_c7 i) (w0_c8 i))) (bsel i 4014 (w0_c9 i) (bsel i 4320 (w0_c10 i) (w0_c11
        i))))) (bsel i 6827 (bsel i 5579 (bsel i 4963 (w0_c12 i) (bsel i 5269 (w0_c13 i) (w0_c14
          i))) (bsel i 6198 (w0_c15 i) (bsel i 6504 (w0_c16 i) (w0_c17 i)))) (bsel i 8174 (bsel i
            7199 (w0_c18 i) (bsel i 7765 (w0_c19 i) (w0_c20 i))) (bsel i 8564 (w0_c21 i) (bsel i
              8973 (w0_c22 i) (w0_c23 i))))))

private def c_stage_c0 (i : ℕ) : ℕ :=
  (bsel i 915 (bsel i 842 (bsel i 719 (bsel i 635 (bsel i 622 (bsel i 550 0 3) (bsel i 634 1 0))
    (bsel i 670 (bsel i 646 1 0) (bsel i 718 1 0))) (bsel i 816 (bsel i 754 (bsel i 730 1 0) (bsel
      i 778 1 0)) (bsel i 823 (bsel i 820 2 0) (bsel i 824 1 0)))) (bsel i 889 (bsel i 868 (bsel i
        844 (bsel i 843 2 0) (bsel i 846 2 0)) (bsel i 876 (bsel i 870 2 1) (bsel i 883 0 1)))
          (bsel i 901 (bsel i 895 (bsel i 894 0 2) (bsel i 898 1 2)) (bsel i 911 (bsel i 907 0 1)
            (bsel i 914 2 0))))) (bsel i 1201 (bsel i 1128 (bsel i 1005 (bsel i 999 (bsel i 920 2
              0) (bsel i 1000 1 0)) (bsel i 1011 (bsel i 1006 1 0) (bsel i 1024 1 0))) (bsel i 1180
                (bsel i 1135 (bsel i 1132 2 0) (bsel i 1136 1 0)) (bsel i 1188 (bsel i 1182 2 1)
                  (bsel i 1195 0 1)))) (bsel i 1470 (bsel i 1448 (bsel i 1444 (bsel i 1440 0 2)
                    (bsel i 1447 0 1)) (bsel i 1467 (bsel i 1466 0 2) (bsel i 1468 0 2))) (bsel i
                      1513 (bsel i 1500 (bsel i 1492 0 1) (bsel i 1507 0 1)) (bsel i 1526 (bsel i
                        1520 0 1) (bsel i 1533 0 1))))))
private def c_stage_c1 (i : ℕ) : ℕ :=
  (bsel i 2402 (bsel i 2146 (bsel i 2091 (bsel i 2068 (bsel i 1648 (bsel i 1544 0 1) (bsel i 2064 0
    2)) (bsel i 2072 (bsel i 2071 0 1) (bsel i 2090 0 2))) (bsel i 2124 (bsel i 2094 (bsel i 2092 0
      2) (bsel i 2116 0 1)) (bsel i 2137 (bsel i 2131 0 1) (bsel i 2142 0 1)))) (bsel i 2253 (bsel
        i 2172 (bsel i 2159 (bsel i 2155 2 1) (bsel i 2170 2 1)) (bsel i 2185 (bsel i 2181 2 1)
          (bsel i 2246 2 0))) (bsel i 2279 (bsel i 2263 (bsel i 2259 2 1) (bsel i 2272 2 0)) (bsel
            i 2289 (bsel i 2285 2 1) (bsel i 2376 2 1))))) (bsel i 2748 (bsel i 2692 (bsel i 2558
              (bsel i 2493 (bsel i 2484 0 2) (bsel i 2497 1 2)) (bsel i 2597 (bsel i 2591 0 2)
                (bsel i 2601 1 2))) (bsel i 2715 (bsel i 2696 (bsel i 2695 0 1) (bsel i 2714 0 1))
                  (bsel i 2718 (bsel i 2716 0 1) (bsel i 2740 0 1)))) (bsel i 2783 (bsel i 2770
                    (bsel i 2761 (bsel i 2755 0 1) (bsel i 2766 0 1)) (bsel i 2774 (bsel i 2773 2
                      0) (bsel i 2779 2 1))) (bsel i 2796 (bsel i 2787 (bsel i 2786 2 0) (bsel i
                        2794 2 1)) (bsel i 2809 (bsel i 2805 2 1) (bsel i 2896 2 0))))))
private def c_stage_c2 (i : ℕ) : ℕ :=
  (bsel i 4157 (bsel i 3964 (bsel i 3416 (bsel i 3392 (bsel i 3379 (bsel i 3372 1 0) (bsel i 3385 1
    0)) (bsel i 3405 (bsel i 3398 1 0) (bsel i 3411 1 0))) (bsel i 3943 (bsel i 3936 (bsel i 3520 1
      0) (bsel i 3940 1 0)) (bsel i 3962 (bsel i 3944 1 0) (bsel i 3963 1 0)))) (bsel i 4027 (bsel
        i 4003 (bsel i 3988 (bsel i 3966 1 0) (bsel i 3996 1 0)) (bsel i 4014 (bsel i 4009 1 0)
          (bsel i 4018 1 2))) (bsel i 4053 (bsel i 4042 (bsel i 4031 1 2) (bsel i 4044 1 2)) (bsel
            i 4144 (bsel i 4057 1 2) (bsel i 4151 0 2))))) (bsel i 4900 (bsel i 4469 (bsel i 4365
              (bsel i 4248 (bsel i 4161 1 2) (bsel i 4356 0 2)) (bsel i 4430 (bsel i 4369 1 2)
                (bsel i 4463 0 2))) (bsel i 4879 (bsel i 4872 (bsel i 4473 1 2) (bsel i 4876 1 0))
                  (bsel i 4898 (bsel i 4880 1 0) (bsel i 4899 1 0)))) (bsel i 4957 (bsel i 4939
                    (bsel i 4924 (bsel i 4902 1 0) (bsel i 4932 1 0)) (bsel i 4950 (bsel i 4945 1
                      0) (bsel i 4954 1 2))) (bsel i 4970 (bsel i 4963 (bsel i 4958 0 2) (bsel i
                        4967 1 2)) (bsel i 4978 (bsel i 4971 0 2) (bsel i 4980 1 2))))))
private def c_stage_c3 (i : ℕ) : ℕ :=
  (bsel i 6215 (bsel i 5704 (bsel i 5556 (bsel i 5093 (bsel i 5080 (bsel i 4993 1 2) (bsel i 5087 0
    2)) (bsel i 5184 (bsel i 5097 1 2) (bsel i 5548 0 1))) (bsel i 5582 (bsel i 5569 (bsel i 5563 0
      1) (bsel i 5576 0 1)) (bsel i 5595 (bsel i 5589 0 1) (bsel i 5600 0 1)))) (bsel i 6150 (bsel
        i 6128 (bsel i 6124 (bsel i 6120 0 1) (bsel i 6127 0 1)) (bsel i 6147 (bsel i 6146 0 1)
          (bsel i 6148 0 1))) (bsel i 6193 (bsel i 6180 (bsel i 6172 0 1) (bsel i 6187 0 1)) (bsel
            i 6202 (bsel i 6198 0 1) (bsel i 6211 2 1))))) (bsel i 6531 (bsel i 6345 (bsel i 6241
              (bsel i 6228 (bsel i 6226 2 1) (bsel i 6237 2 1)) (bsel i 6335 (bsel i 6328 2 0)
                (bsel i 6341 2 1))) (bsel i 6518 (bsel i 6514 (bsel i 6432 2 0) (bsel i 6517 2 3))
                  (bsel i 6527 (bsel i 6523 2 0) (bsel i 6530 2 3)))) (bsel i 6657 (bsel i 6553
                    (bsel i 6540 (bsel i 6538 2 1) (bsel i 6549 2 1)) (bsel i 6647 (bsel i 6614 2
                      0) (bsel i 6653 2 1))) (bsel i 7074 (bsel i 7069 (bsel i 7030 2 3) (bsel i
                        7073 0 1)) (bsel i 7078 (bsel i 7076 0 1) (bsel i 7082 0 3))))))
private def c_stage_c4 (i : ℕ) : ℕ :=
  (bsel i 7550 (bsel i 7186 (bsel i 7128 (bsel i 7102 (bsel i 7090 (bsel i 7087 1 0) (bsel i 7091 1
    0)) (bsel i 7115 (bsel i 7103 3 0) (bsel i 7116 3 0))) (bsel i 7177 (bsel i 7134 (bsel i 7129 3
      0) (bsel i 7173 3 0)) (bsel i 7180 (bsel i 7178 3 0) (bsel i 7182 3 0)))) (bsel i 7232 (bsel
        i 7206 (bsel i 7193 (bsel i 7187 3 0) (bsel i 7194 1 0)) (bsel i 7219 (bsel i 7207 1 0)
          (bsel i 7220 1 0))) (bsel i 7489 (bsel i 7479 (bsel i 7233 1 0) (bsel i 7485 3 0)) (bsel
            i 7492 (bsel i 7490 3 0) (bsel i 7494 3 0))))) (bsel i 7654 (bsel i 7622 (bsel i 7596
              (bsel i 7593 (bsel i 7589 3 0) (bsel i 7594 3 0)) (bsel i 7609 (bsel i 7598 3 0)
                (bsel i 7610 3 0))) (bsel i 7645 (bsel i 7635 (bsel i 7623 3 0) (bsel i 7636 3 0))
                  (bsel i 7648 (bsel i 7646 3 0) (bsel i 7650 3 0)))) (bsel i 7752 (bsel i 7726
                    (bsel i 7713 (bsel i 7681 3 0) (bsel i 7719 3 0)) (bsel i 7739 (bsel i 7732 3
                      0) (bsel i 7745 3 0))) (bsel i 7801 (bsel i 7785 (bsel i 7753 3 0) (bsel i
                        7797 1 0)) (bsel i 7804 (bsel i 7802 1 0) (bsel i 7806 1 0))))))
private def c_stage_c5 (i : ℕ) : ℕ :=
  (bsel i 8246 (bsel i 8142 (bsel i 8103 (bsel i 7843 (bsel i 7830 (bsel i 7823 1 0) (bsel i 7836 1
    0)) (bsel i 7856 (bsel i 7849 1 0) (bsel i 7857 1 0))) (bsel i 8116 (bsel i 8113 (bsel i 8109 3
      0) (bsel i 8114 3 0)) (bsel i 8129 (bsel i 8118 3 0) (bsel i 8135 3 0)))) (bsel i 8201 (bsel
        i 8165 (bsel i 8155 (bsel i 8148 3 0) (bsel i 8161 3 0)) (bsel i 8169 (bsel i 8168 2 3)
          (bsel i 8174 2 0))) (bsel i 8220 (bsel i 8217 (bsel i 8213 3 0) (bsel i 8218 3 0)) (bsel
            i 8233 (bsel i 8222 3 0) (bsel i 8239 3 0))))) (bsel i 8454 (bsel i 8409 (bsel i 8269
              (bsel i 8259 (bsel i 8252 3 0) (bsel i 8260 3 0)) (bsel i 8272 (bsel i 8270 3 0)
                (bsel i 8274 3 0))) (bsel i 8428 (bsel i 8425 (bsel i 8421 3 0) (bsel i 8426 3 0))
                  (bsel i 8441 (bsel i 8430 3 0) (bsel i 8447 3 0)))) (bsel i 8529 (bsel i 8480
                    (bsel i 8467 (bsel i 8460 3 0) (bsel i 8473 3 0)) (bsel i 8513 (bsel i 8481 3
                      0) (bsel i 8525 1 0))) (bsel i 8545 (bsel i 8532 (bsel i 8530 1 0) (bsel i
                        8534 1 0)) (bsel i 8558 (bsel i 8551 1 0) (bsel i 8564 1 0))))))
private def c_stage_c6 (i : ℕ) : ℕ :=
  (bsel i 8897 (bsel i 8846 (bsel i 8825 (bsel i 8584 (bsel i 8577 1 0) (bsel i 8585 1 0)) (bsel i
    8841 (bsel i 8837 3 0) (bsel i 8842 3 (bsel i 8844 0 3)))) (bsel i 8876 (bsel i 8863 (bsel i
      8857 0 3) (bsel i 8870 0 3)) (bsel i 8889 (bsel i 8883 0 3) (bsel i 8893 0 (bsel i 8896 2
        3))))) (bsel i 8967 (bsel i 8945 (bsel i 8929 (bsel i 8902 2 0) (bsel i 8941 3 0)) (bsel i
          8948 (bsel i 8946 3 0) (bsel i 8950 3 (bsel i 8961 0 3)))) (bsel i 8988 (bsel i 8980
            (bsel i 8974 0 3) (bsel i 8987 0 3)) (bsel i 8998 (bsel i 8997 0 3) (bsel i 9000 0
              (bsel i 9002 3 0))))))
private def c_stage_tbl (i : ℕ) : ℕ :=
  (bsel i 4989 (bsel i 1539 (c_stage_c0 i) (bsel i 3364 (c_stage_c1 i) (c_stage_c2 i))) (bsel i
    7817 (bsel i 7084 (c_stage_c3 i) (c_stage_c4 i)) (bsel i 8571 (c_stage_c5 i) (c_stage_c6 i))))

private def w1_c0 (i : ℕ) : ℕ :=
  (bsel i 38 (bsel i 19 (bsel i 10 (bsel i 5 (bsel i 2 (bsel i 1 3996 10356) (bsel i 4 14592
    28056)) (bsel i 7 (bsel i 6 10224 21000) (bsel i 8 21114 21042))) (bsel i 14 (bsel i 12 (bsel i
      11 21054 21060) (bsel i 13 21648 20934)) (bsel i 17 (bsel i 15 20952 21054) (bsel i 18 20946
        20934)))) (bsel i 28 (bsel i 24 (bsel i 21 (bsel i 20 21648 4446) (bsel i 22 10500 15108))
          (bsel i 26 (bsel i 25 27708 10212) (bsel i 27 21342 21330))) (bsel i 33 (bsel i 31 (bsel
            i 30 21078 21342) (bsel i 32 21390 21024)) (bsel i 35 (bsel i 34 21270 21252) (bsel i
              37 20928 21258))))) (bsel i 69 (bsel i 60 (bsel i 42 (bsel i 40 (bsel i 39 21276
                21066) (bsel i 41 4650 10212)) (bsel i 45 (bsel i 44 15774 26898) (bsel i 46 10212
                  21336))) (bsel i 64 (bsel i 62 (bsel i 61 0 5562) (bsel i 63 1026 846)) (bsel i
                    67 (bsel i 66 1122 750) (bsel i 68 0 954)))) (bsel i 79 (bsel i 74 (bsel i 72
                      (bsel i 70 888 870) (bsel i 73 906 942)) (bsel i 76 (bsel i 75 912 918) (bsel
                        i 77 912 852))) (bsel i 124 (bsel i 81 (bsel i 80 918 924) (bsel i 123 912
                          1140)) (bsel i 127 (bsel i 125 720 1236) (bsel i 128 720 768))))))
private def w1_c1 (i : ℕ) : ℕ :=
  (bsel i 186 (bsel i 148 (bsel i 138 (bsel i 134 (bsel i 131 (bsel i 130 1068 870) (bsel i 133 828
    1020)) (bsel i 136 (bsel i 135 1056 912) (bsel i 137 1032 984))) (bsel i 143 (bsel i 141 (bsel
      i 140 828 1032) (bsel i 142 1038 912)) (bsel i 145 (bsel i 144 888 1200) (bsel i 147 270
        1722)))) (bsel i 157 (bsel i 153 (bsel i 150 (bsel i 149 912 936) (bsel i 151 1086 588))
          (bsel i 155 (bsel i 154 1008 990) (bsel i 156 600 972))) (bsel i 162 (bsel i 160 (bsel i
            158 960 600) (bsel i 161 996 972)) (bsel i 184 (bsel i 163 600 912) (bsel i 185 534
              354))))) (bsel i 247 (bsel i 197 (bsel i 192 (bsel i 189 (bsel i 188 828 852) (bsel i
                190 858 846)) (bsel i 195 (bsel i 194 852 798) (bsel i 196 846 912))) (bsel i 202
                  (bsel i 199 (bsel i 198 810 852) (bsel i 201 858 810)) (bsel i 245 (bsel i 203
                    834 912) (bsel i 246 588 678)))) (bsel i 257 (bsel i 252 (bsel i 250 (bsel i
                      249 372 618) (bsel i 251 678 696)) (bsel i 255 (bsel i 253 684 534) (bsel i
                        256 636 666))) (bsel i 262 (bsel i 259 (bsel i 258 936 660) (bsel i 260 642
                          540)) (bsel i 264 (bsel i 263 648 660) (bsel i 265 936 912))))))
private def w1_c2 (i : ℕ) : ℕ :=
  (bsel i 384 (bsel i 325 (bsel i 316 (bsel i 311 (bsel i 308 (bsel i 307 1038 1014) (bsel i 310
    888 1044)) (bsel i 313 (bsel i 312 1146 1014) (bsel i 314 1056 1020))) (bsel i 320 (bsel i 318
      (bsel i 317 966 990) (bsel i 319 1200 978)) (bsel i 323 (bsel i 321 1044 1026) (bsel i 324
        978 984)))) (bsel i 373 (bsel i 369 (bsel i 367 (bsel i 326 1200 912) (bsel i 368 0 5652))
          (bsel i 371 (bsel i 370 11682 17628) (bsel i 372 23658 29598))) (bsel i 377 (bsel i 375
            (bsel i 374 5214 10434) (bsel i 376 17064 21108)) (bsel i 379 (bsel i 378 20412 28518)
              (bsel i 381 5328 17022))))) (bsel i 424 (bsel i 412 (bsel i 408 (bsel i 394 (bsel i
                385 17628 17022) (bsel i 407 4620 5022)) (bsel i 410 (bsel i 409 5532 4176) (bsel i
                  411 5718 5274))) (bsel i 420 (bsel i 414 (bsel i 413 4872 1716) (bsel i 415 5820
                    4872)) (bsel i 422 (bsel i 421 5154 5604) (bsel i 423 4308 6834)))) (bsel i 436
                      (bsel i 428 (bsel i 426 (bsel i 425 5598 4620) (bsel i 427 1848 6336)) (bsel
                        i 434 (bsel i 433 4620 4386) (bsel i 435 4896 3738))) (bsel i 440 (bsel i
                          438 (bsel i 437 4818 4230) (bsel i 439 4590 3456)) (bsel i 442 (bsel i
                            441 4620 2394) (bsel i 444 3792 4590))))))
private def w1_c3 (i : ℕ) : ℕ :=
  (bsel i 495 (bsel i 462 (bsel i 453 (bsel i 449 (bsel i 447 (bsel i 446 4596 3798) (bsel i 448
    4308 3336)) (bsel i 451 (bsel i 450 4572 3936) (bsel i 452 4188 4644))) (bsel i 458 (bsel i 455
      (bsel i 454 4830 2100) (bsel i 457 2652 4188)) (bsel i 460 (bsel i 459 4644 5070) (bsel i 461
        5436 4818)))) (bsel i 485 (bsel i 467 (bsel i 464 (bsel i 463 6078 5442) (bsel i 466 4368
          6336)) (bsel i 470 (bsel i 468 3606 4158) (bsel i 472 4368 4620))) (bsel i 489 (bsel i
            487 (bsel i 486 5712 2844) (bsel i 488 6420 3840)) (bsel i 492 (bsel i 491 4938 7578)
              (bsel i 493 4110 5712))))) (bsel i 515 (bsel i 505 (bsel i 500 (bsel i 498 (bsel i
                497 4938 4872) (bsel i 499 7068 0)) (bsel i 502 (bsel i 501 9072 996) (bsel i 504
                  4788 13590))) (bsel i 511 (bsel i 508 (bsel i 506 1266 6786) (bsel i 510 4788
                    4620)) (bsel i 513 (bsel i 512 4596 3618) (bsel i 514 4596 4614)))) (bsel i 553
                      (bsel i 524 (bsel i 518 (bsel i 517 4596 6468) (bsel i 519 4884 4596)) (bsel
                        i 550 (bsel i 537 4620 4386) (bsel i 551 5730 6240))) (bsel i 577 (bsel i
                          574 (bsel i 557 6426 6528) (bsel i 575 5760 6270)) (bsel i 622 (bsel i
                            581 6456 6558) (bsel i 623 5766 6276))))))
private def w1_c4 (i : ℕ) : ℕ :=
  (bsel i 761 (bsel i 685 (bsel i 649 (bsel i 637 (bsel i 634 (bsel i 629 6462 6564) (bsel i 635
    5821 6204)) (bsel i 646 (bsel i 641 6390 6492) (bsel i 647 5983 6277))) (bsel i 673 (bsel i 670
      (bsel i 653 6391 6493) (bsel i 671 5772 6282)) (bsel i 682 (bsel i 677 6468 6570) (bsel i 683
        5766 6276)))) (bsel i 721 (bsel i 709 (bsel i 706 (bsel i 689 6462 6564) (bsel i 707 5736
          6246)) (bsel i 718 (bsel i 713 6432 6534) (bsel i 719 5761 6234))) (bsel i 737 (bsel i
            730 (bsel i 725 6420 6522) (bsel i 731 6127 6283)) (bsel i 755 (bsel i 754 6319 5760)
              (bsel i 757 6270 6456))))) (bsel i 862 (bsel i 823 (bsel i 773 (bsel i 767 (bsel i
                766 6558 5736) (bsel i 769 6246 6432)) (bsel i 816 (bsel i 778 6534 6283) (bsel i
                  820 6486 6326))) (bsel i 844 (bsel i 842 (bsel i 824 6486 6271) (bsel i 843 6618
                    6440)) (bsel i 849 (bsel i 846 6618 6422) (bsel i 850 6531 6271)))) (bsel i 901
                      (bsel i 881 (bsel i 868 (bsel i 863 6575 6271) (bsel i 876 5952 5948)) (bsel
                        i 889 (bsel i 883 5951 5952) (bsel i 894 5951 6198))) (bsel i 920 (bsel i
                          914 (bsel i 907 6193 6198) (bsel i 915 6196 6198)) (bsel i 999 (bsel i
                            998 6289 6301) (bsel i 1000 6306 6301))))))
private def w1_c5 (i : ℕ) : ℕ :=
  (bsel i 1227 (bsel i 1158 (bsel i 1031 (bsel i 1008 (bsel i 1005 (bsel i 1004 6277 6301) (bsel i
    1006 6306 6301)) (bsel i 1024 (bsel i 1011 6277 6306) (bsel i 1030 6271 6314))) (bsel i 1136
      (bsel i 1132 (bsel i 1128 6319 6306) (bsel i 1135 6271 6306)) (bsel i 1155 (bsel i 1154 6271
        6199) (bsel i 1156 6193 6199)))) (bsel i 1208 (bsel i 1195 (bsel i 1188 (bsel i 1180 6193
          5772) (bsel i 1193 5768 5771)) (bsel i 1206 (bsel i 1201 5772 5771) (bsel i 1207 6338
            6271))) (bsel i 1219 (bsel i 1213 (bsel i 1210 6404 6446) (bsel i 1214 6955 6362))
              (bsel i 1223 (bsel i 1221 6424 6455) (bsel i 1226 6479 6958))))) (bsel i 1447 (bsel i
                1318 (bsel i 1312 (bsel i 1310 (bsel i 1232 6365 6265) (bsel i 1311 6343 6314))
                  (bsel i 1316 (bsel i 1314 6415 6277) (bsel i 1317 6343 6422))) (bsel i 1342 (bsel
                    i 1323 (bsel i 1320 6343 6277) (bsel i 1336 6422 6271)) (bsel i 1440 (bsel i
                      1343 6320 6325) (bsel i 1444 6582 6422)))) (bsel i 1486 (bsel i 1468 (bsel i
                        1466 (bsel i 1448 6582 6271) (bsel i 1467 6714 6536)) (bsel i 1473 (bsel i
                          1470 6714 6518) (bsel i 1474 6627 6271))) (bsel i 1505 (bsel i 1492 (bsel
                            i 1487 6671 6271) (bsel i 1500 6246 6242)) (bsel i 1513 (bsel i 1507
                              6245 6246) (bsel i 1518 6245 6025))))))
private def w1_c6 (i : ℕ) : ℕ :=
  (bsel i 2428 (bsel i 2124 (bsel i 2068 (bsel i 1539 (bsel i 1531 (bsel i 1526 6030 6025) (bsel i
    1533 6028 6030)) (bsel i 1648 (bsel i 1544 6028 6138) (bsel i 2064 6193 6210))) (bsel i 2091
      (bsel i 2072 (bsel i 2071 6205 6210) (bsel i 2090 6205 6198)) (bsel i 2094 (bsel i 2092 6193
        6198) (bsel i 2116 6193 6270)))) (bsel i 2272 (bsel i 2142 (bsel i 2131 (bsel i 2129 6266
          6269) (bsel i 2137 6270 6269)) (bsel i 2246 (bsel i 2168 6234 6294) (bsel i 2253 6271
            6498))) (bsel i 2402 (bsel i 2279 (bsel i 2278 6271 6350) (bsel i 2376 6354 5460))
              (bsel i 2404 (bsel i 2403 6247 6271) (bsel i 2406 6247 6271))))) (bsel i 2484 (bsel i
                2461 (bsel i 2449 (bsel i 2441 (bsel i 2436 6277 6272) (bsel i 2443 6275 6277))
                  (bsel i 2456 (bsel i 2454 6275 6338) (bsel i 2458 6350 6326))) (bsel i 2471 (bsel
                    i 2467 (bsel i 2462 6973 6325) (bsel i 2469 6356 6347)) (bsel i 2475 (bsel i
                      2474 6326 6680) (bsel i 2480 6326 6397)))) (bsel i 2571 (bsel i 2564 (bsel i
                        2560 (bsel i 2558 6396 6343) (bsel i 2562 6463 6277)) (bsel i 2566 (bsel i
                          2565 4465 6386) (bsel i 2568 6343 6277))) (bsel i 2688 (bsel i 2590 (bsel
                            i 2584 6386 6271) (bsel i 2591 6452 6456)) (bsel i 2695 (bsel i 2692
                              6414 6254) (bsel i 2696 6414 6271))))))
private def w1_c7 (i : ℕ) : ℕ :=
  (bsel i 3033 (bsel i 2786 (bsel i 2740 (bsel i 2721 (bsel i 2716 (bsel i 2715 6546 6368) (bsel i
    2718 6546 6350)) (bsel i 2734 (bsel i 2722 6459 6271) (bsel i 2735 6503 6271))) (bsel i 2761
      (bsel i 2753 (bsel i 2748 6264 6260) (bsel i 2755 6263 6264)) (bsel i 2773 (bsel i 2766 6263
        6204) (bsel i 2774 6199 6204)))) (bsel i 3000 (bsel i 2902 (bsel i 2792 (bsel i 2787 6201
          6204) (bsel i 2896 6264 6271)) (bsel i 2910 (bsel i 2903 6254 6259) (bsel i 2911 6271
            6259))) (bsel i 3026 (bsel i 3007 (bsel i 3004 6349 6271) (bsel i 3008 6349 6271))
              (bsel i 3028 (bsel i 3027 6349 6271) (bsel i 3030 6349 6271))))) (bsel i 3095 (bsel i
                3073 (bsel i 3052 (bsel i 3046 (bsel i 3034 6261 6271) (bsel i 3047 6305 6271))
                  (bsel i 3065 (bsel i 3060 6265 6260) (bsel i 3067 6263 6265))) (bsel i 3085 (bsel
                    i 3080 (bsel i 3078 6263 6223) (bsel i 3082 6254 6278)) (bsel i 3091 (bsel i
                      3086 6757 6164) (bsel i 3093 6225 6256)))) (bsel i 3316 (bsel i 3208 (bsel i
                        3099 (bsel i 3098 6280 6759) (bsel i 3104 6166 6307)) (bsel i 3215 (bsel i
                          3214 6277 6278) (bsel i 3312 6283 6331))) (bsel i 3339 (bsel i 3320 (bsel
                            i 3319 6271 6331) (bsel i 3338 6271 6307)) (bsel i 3342 (bsel i 3340
                              6271 6307) (bsel i 3358 6271 6263))))))
private def w1_c8 (i : ℕ) : ℕ :=
  (bsel i 4040 (bsel i 3943 (bsel i 3398 (bsel i 3379 (bsel i 3372 (bsel i 3364 6271 6270) (bsel i
    3377 6266 6269)) (bsel i 3390 (bsel i 3385 6270 6269) (bsel i 3392 6205 6210))) (bsel i 3416
      (bsel i 3405 (bsel i 3403 6205 6207) (bsel i 3411 6210 6207)) (bsel i 3936 (bsel i 3520 6270
        6271) (bsel i 3940 6366 6271)))) (bsel i 3982 (bsel i 3964 (bsel i 3962 (bsel i 3944 6366
          6271) (bsel i 3963 6498 6320)) (bsel i 3969 (bsel i 3966 6498 6302) (bsel i 3970 6411
            6271))) (bsel i 4001 (bsel i 3988 (bsel i 3983 6455 6271) (bsel i 3996 6216 6212))
              (bsel i 4009 (bsel i 4003 6215 6216) (bsel i 4014 6215 6156))))) (bsel i 4300 (bsel i
                4274 (bsel i 4248 (bsel i 4150 (bsel i 4144 6216 6271) (bsel i 4151 6272 6276))
                  (bsel i 4255 (bsel i 4252 6403 6242) (bsel i 4256 6403 6271))) (bsel i 4281 (bsel
                    i 4276 (bsel i 4275 6535 6356) (bsel i 4278 6535 6338)) (bsel i 4294 (bsel i
                      4282 6447 6271) (bsel i 4295 6491 6271)))) (bsel i 4333 (bsel i 4321 (bsel i
                        4313 (bsel i 4308 6265 6260) (bsel i 4315 6263 6265)) (bsel i 4328 (bsel i
                          4326 6263 6211) (bsel i 4330 6200 6181))) (bsel i 4343 (bsel i 4339 (bsel
                            i 4334 6535 6181) (bsel i 4341 6211 6202)) (bsel i 4347 (bsel i 4346
                              6181 6271) (bsel i 4352 6181 6241))))))
private def w1_c9 (i : ℕ) : ℕ :=
  (bsel i 4958 (bsel i 4880 (bsel i 4449 (bsel i 4436 (bsel i 4432 (bsel i 4430 6240 6343) (bsel i
    4434 6403 6277)) (bsel i 4443 (bsel i 4440 6343 6277) (bsel i 4448 6283 6242))) (bsel i 4463
      (bsel i 4456 (bsel i 4454 6283 6242) (bsel i 4462 6271 6296)) (bsel i 4876 (bsel i 4872 6300
        6378) (bsel i 4879 6271 6378)))) (bsel i 4919 (bsel i 4902 (bsel i 4899 (bsel i 4898 6271
          6510) (bsel i 4900 6332 6510)) (bsel i 4906 (bsel i 4905 6314 6423) (bsel i 4918 6271
            6467))) (bsel i 4939 (bsel i 4932 (bsel i 4924 6271 6228) (bsel i 4937 6224 6227))
              (bsel i 4950 (bsel i 4945 6228 6227) (bsel i 4957 6168 6163))))) (bsel i 5218 (bsel i
                5188 (bsel i 5080 (bsel i 4971 (bsel i 4970 6168 6164) (bsel i 4976 6168 6228))
                  (bsel i 5087 (bsel i 5086 6271 6284) (bsel i 5184 6288 6373))) (bsel i 5211 (bsel
                    i 5192 (bsel i 5191 6271 6373) (bsel i 5210 6271 6463)) (bsel i 5214 (bsel i
                      5212 6284 6463) (bsel i 5217 6266 6375)))) (bsel i 5264 (bsel i 5249 (bsel i
                        5231 (bsel i 5230 6271 6419) (bsel i 5244 6271 6266)) (bsel i 5257 (bsel i
                          5251 6269 6271) (bsel i 5262 6269 6181))) (bsel i 5275 (bsel i 5269 (bsel
                            i 5266 6212 6236) (bsel i 5270 6715 6122)) (bsel i 5279 (bsel i 5277
                              6182 6213) (bsel i 5282 6237 6716))))))
private def w1_c10 (i : ℕ) : ℕ :=
  (bsel i 6146 (bsel i 5556 (bsel i 5504 (bsel i 5399 (bsel i 5392 (bsel i 5288 6123 6295) (bsel i
    5398 6235 6236)) (bsel i 5500 (bsel i 5496 6241 6313) (bsel i 5503 6271 6313))) (bsel i 5526
      (bsel i 5523 (bsel i 5522 6271 6307) (bsel i 5524 6271 6307)) (bsel i 5543 (bsel i 5542 6271
        6263) (bsel i 5548 6271 6276)))) (bsel i 5589 (bsel i 5574 (bsel i 5563 (bsel i 5561 6272
          6275) (bsel i 5569 6276 6275)) (bsel i 5582 (bsel i 5576 6211 6216) (bsel i 5587 6211
            6212))) (bsel i 6120 (bsel i 5600 (bsel i 5595 6216 6212) (bsel i 5704 6276 6271))
              (bsel i 6127 (bsel i 6124 6378 6271) (bsel i 6128 6378 6271))))) (bsel i 6334 (bsel i
                6172 (bsel i 6153 (bsel i 6148 (bsel i 6147 6510 6332) (bsel i 6150 6510 6314))
                  (bsel i 6166 (bsel i 6154 6423 6271) (bsel i 6167 6467 6271))) (bsel i 6193 (bsel
                    i 6185 (bsel i 6180 6228 6224) (bsel i 6187 6227 6228)) (bsel i 6224 (bsel i
                      6198 6227 6168) (bsel i 6328 6228 6283)))) (bsel i 6460 (bsel i 6439 (bsel i
                        6432 (bsel i 6335 6284 6288) (bsel i 6436 6385 6224)) (bsel i 6458 (bsel i
                          6440 6385 6091) (bsel i 6459 6517 6338))) (bsel i 6478 (bsel i 6465 (bsel
                            i 6462 6517 6320) (bsel i 6466 6429 6091)) (bsel i 6484 (bsel i 6479
                              6473 6091) (bsel i 6492 6253 6248))))))
private def w1_c11 (i : ℕ) : ℕ :=
  (bsel i 7086 (bsel i 6618 (bsel i 6523 (bsel i 6512 (bsel i 6505 (bsel i 6499 6251 6253) (bsel i
    6510 6251 6176)) (bsel i 6517 (bsel i 6514 6194 6174) (bsel i 6518 5970 6174))) (bsel i 6531
      (bsel i 6527 (bsel i 6525 6177 6195) (bsel i 6530 6174 5970)) (bsel i 6614 (bsel i 6536 6174
        6234) (bsel i 6616 6481 6661)))) (bsel i 7057 (bsel i 6640 (bsel i 6624 (bsel i 6620 6289
          6481) (bsel i 6627 6289 6236)) (bsel i 6647 (bsel i 6646 6271 6290) (bsel i 7030 6294
            1026))) (bsel i 7076 (bsel i 7073 (bsel i 7069 696 697) (bsel i 7074 696 697)) (bsel i
              7082 (bsel i 7078 696 697) (bsel i 7084 900 714))))) (bsel i 7109 (bsel i 7099 (bsel
                i 7091 (bsel i 7089 (bsel i 7087 606 715) (bsel i 7090 487 606)) (bsel i 7095 (bsel
                  i 7093 1453 715) (bsel i 7096 691 631))) (bsel i 7103 (bsel i 7101 (bsel i 7100
                    577 691) (bsel i 7102 703 558)) (bsel i 7107 (bsel i 7106 631 691) (bsel i 7108
                      703 679)))) (bsel i 7121 (bsel i 7115 (bsel i 7113 (bsel i 7112 631 571)
                        (bsel i 7114 685 697)) (bsel i 7119 (bsel i 7116 558 631) (bsel i 7120 685
                          697))) (bsel i 7128 (bsel i 7126 (bsel i 7122 679 559) (bsel i 7127 637
                            655)) (bsel i 7132 (bsel i 7129 558 559) (bsel i 7133 637 661))))))
private def w1_c12 (i : ℕ) : ℕ :=
  (bsel i 7602 (bsel i 7233 (bsel i 7187 (bsel i 7178 (bsel i 7173 (bsel i 7161 846 702) (bsel i
    7177 703 702)) (bsel i 7182 (bsel i 7180 703 702) (bsel i 7186 703 720))) (bsel i 7207 (bsel i
      7194 (bsel i 7193 721 720) (bsel i 7206 721 720)) (bsel i 7220 (bsel i 7219 721 720) (bsel i
        7232 721 720)))) (bsel i 7494 (bsel i 7485 (bsel i 7473 (bsel i 7446 721 745) (bsel i 7479
          727 732)) (bsel i 7490 (bsel i 7489 733 732) (bsel i 7492 733 732))) (bsel i 7593 (bsel i
            7577 (bsel i 7550 733 0) (bsel i 7589 834 835)) (bsel i 7596 (bsel i 7594 834 835)
              (bsel i 7598 834 835))))) (bsel i 7645 (bsel i 7622 (bsel i 7610 (bsel i 7607 (bsel i
                7606 686 685) (bsel i 7609 686 684)) (bsel i 7619 (bsel i 7611 685 686) (bsel i
                  7620 685 686))) (bsel i 7633 (bsel i 7624 (bsel i 7623 684 685) (bsel i 7632 686
                    685)) (bsel i 7636 (bsel i 7635 686 684) (bsel i 7637 685 686)))) (bsel i 7713
                      (bsel i 7654 (bsel i 7648 (bsel i 7646 684 686) (bsel i 7650 684 686)) (bsel
                        i 7706 (bsel i 7681 954 632) (bsel i 7707 698 703))) (bsel i 7732 (bsel i
                          7720 (bsel i 7719 564 686) (bsel i 7726 703 564)) (bsel i 7739 (bsel i
                            7733 686 703) (bsel i 7745 564 686))))))
private def w1_c13 (i : ℕ) : ℕ :=
  (bsel i 8113 (bsel i 7823 (bsel i 7785 (bsel i 7753 (bsel i 7751 (bsel i 7750 566 644) (bsel i
    7752 662 564)) (bsel i 7757 (bsel i 7756 566 644) (bsel i 7758 668 709))) (bsel i 7804 (bsel i
      7801 (bsel i 7797 660 661) (bsel i 7802 660 661)) (bsel i 7810 (bsel i 7806 660 661) (bsel i
        7817 709 522)))) (bsel i 7856 (bsel i 7849 (bsel i 7836 (bsel i 7830 709 522) (bsel i 7843
          709 522)) (bsel i 7854 (bsel i 7850 709 524) (bsel i 7855 667 685))) (bsel i 8070 (bsel i
            7860 (bsel i 7857 522 524) (bsel i 7861 667 685)) (bsel i 8103 (bsel i 8097 782 649)
              (bsel i 8109 654 655))))) (bsel i 8169 (bsel i 8136 (bsel i 8122 (bsel i 8116 (bsel i
                8114 654 655) (bsel i 8118 654 655)) (bsel i 8129 (bsel i 8123 1159 853) (bsel i
                  8135 516 1027))) (bsel i 8161 (bsel i 8148 (bsel i 8142 853 516) (bsel i 8155 757
                    516)) (bsel i 8165 (bsel i 8163 724 742) (bsel i 8168 720 516)))) (bsel i 8226
                      (bsel i 8217 (bsel i 8201 (bsel i 8174 720 709) (bsel i 8213 678 679)) (bsel
                        i 8220 (bsel i 8218 678 679) (bsel i 8222 678 679))) (bsel i 8240 (bsel i
                          8233 (bsel i 8227 709 691) (bsel i 8239 540 703)) (bsel i 8252 (bsel i
                            8246 691 540) (bsel i 8253 703 637))))))
private def w1_c14 (i : ℕ) : ℕ :=
  (bsel i 8478 (bsel i 8421 (bsel i 8270 (bsel i 8263 (bsel i 8259 (bsel i 8257 541 697) (bsel i
    8260 540 637)) (bsel i 8266 (bsel i 8265 697 703) (bsel i 8269 543 540))) (bsel i 8276 (bsel i
      8272 (bsel i 8271 649 667) (bsel i 8274 540 543)) (bsel i 8382 (bsel i 8277 649 673) (bsel i
        8409 718 666)))) (bsel i 8447 (bsel i 8430 (bsel i 8426 (bsel i 8425 667 666) (bsel i 8428
          667 666)) (bsel i 8435 (bsel i 8434 667 654) (bsel i 8441 669 528))) (bsel i 8461 (bsel i
            8454 (bsel i 8448 653 668) (bsel i 8460 528 652)) (bsel i 8473 (bsel i 8467 667 528)
              (bsel i 8474 651 531))))) (bsel i 8551 (bsel i 8525 (bsel i 8484 (bsel i 8480 (bsel i
                8479 609 627) (bsel i 8481 528 531)) (bsel i 8486 (bsel i 8485 609 633) (bsel i
                  8513 718 618))) (bsel i 8534 (bsel i 8530 (bsel i 8529 619 618) (bsel i 8532 619
                    618)) (bsel i 8539 (bsel i 8538 619 671) (bsel i 8545 669 480)))) (bsel i 8582
                      (bsel i 8565 (bsel i 8558 (bsel i 8552 670 668) (bsel i 8564 480 669)) (bsel
                        i 8577 (bsel i 8571 667 480) (bsel i 8578 668 483))) (bsel i 8588 (bsel i
                          8584 (bsel i 8583 626 644) (bsel i 8585 480 483)) (bsel i 8798 (bsel i
                            8589 626 644) (bsel i 8825 915 666))))))
private def w1_c15 (i : ℕ) : ℕ :=
  (bsel i 8950 (bsel i 8883 (bsel i 8850 (bsel i 8842 (bsel i 8841 667 666) (bsel i 8844 667 (bsel
    i 8846 666 667))) (bsel i 8863 (bsel i 8851 1040 (bsel i 8857 866 528)) (bsel i 8870 770 (bsel
      i 8876 528 738)))) (bsel i 8902 (bsel i 8893 (bsel i 8889 528 (bsel i 8891 737 755)) (bsel i
        8896 732 (bsel i 8897 528 732))) (bsel i 8945 (bsel i 8929 735 (bsel i 8941 672 673)) (bsel
          i 8946 672 (bsel i 8948 673 672))))) (bsel i 8987 (bsel i 8968 (bsel i 8955 (bsel i 8954
            673 701) (bsel i 8961 686 (bsel i 8967 534 700))) (bsel i 8981 (bsel i 8974 685 (bsel i
              8980 534 699)) (bsel i 8984 637 (bsel i 8985 535 697)))) (bsel i 8998 (bsel i 8993
                (bsel i 8988 534 (bsel i 8991 637 697)) (bsel i 8994 698 (bsel i 8997 538 534)))
                  (bsel i 9002 (bsel i 8999 644 (bsel i 9000 662 534)) (bsel i 9004 538 (bsel i
                    9005 644 668))))))
private def w1_tbl (i : ℕ) : ℕ :=
  (bsel i 3359 (bsel i 625 (bsel i 306 (bsel i 129 (w1_c0 i) (w1_c1 i)) (bsel i 445 (w1_c2 i)
    (w1_c3 i))) (bsel i 1520 (bsel i 1002 (w1_c4 i) (w1_c5 i)) (bsel i 2714 (w1_c6 i) (w1_c7 i))))
      (bsel i 7134 (bsel i 5283 (bsel i 4356 (w1_c8 i) (w1_c9 i)) (bsel i 6497 (w1_c10 i) (w1_c11
        i))) (bsel i 8256 (bsel i 7746 (w1_c12 i) (w1_c13 i)) (bsel i 8837 (w1_c14 i) (w1_c15 i)))))

private def w2_c0 (i : ℕ) : ℕ :=
  (bsel i 38 (bsel i 19 (bsel i 10 (bsel i 5 (bsel i 2 (bsel i 1 1064 4230) (bsel i 4 5482 11198))
    (bsel i 7 (bsel i 6 4060 9108) (bsel i 8 9582 9062))) (bsel i 14 (bsel i 12 (bsel i 11 9254
      9234) (bsel i 13 9350 9168)) (bsel i 17 (bsel i 15 9802 9172) (bsel i 18 9194 9152)))) (bsel
        i 28 (bsel i 24 (bsel i 21 (bsel i 20 9350 1322) (bsel i 22 4282 6024)) (bsel i 26 (bsel i
          25 11554 4350) (bsel i 27 9306 9634))) (bsel i 33 (bsel i 31 (bsel i 30 9350 9392) (bsel
            i 32 9440 9350)) (bsel i 35 (bsel i 34 9398 9930) (bsel i 37 9350 9412))))) (bsel i 69
              (bsel i 60 (bsel i 42 (bsel i 40 (bsel i 39 9538 9350) (bsel i 41 1850 4350)) (bsel i
                45 (bsel i 44 6850 11850) (bsel i 46 4350 9350))) (bsel i 64 (bsel i 62 (bsel i 61
                  0 2500) (bsel i 63 490 390)) (bsel i 67 (bsel i 66 682 400) (bsel i 68 0 582))))
                    (bsel i 81 (bsel i 75 (bsel i 73 (bsel i 72 650 330) (bsel i 74 838 650)) (bsel
                      i 79 (bsel i 76 850 650) (bsel i 80 264 1014))) (bsel i 127 (bsel i 124 (bsel
                        i 123 650 670) (bsel i 125 650 862)) (bsel i 129 (bsel i 128 516 650) (bsel
                          i 130 774 742))))))
private def w2_c1 (i : ℕ) : ℕ :=
  (bsel i 192 (bsel i 151 (bsel i 141 (bsel i 136 (bsel i 134 (bsel i 133 650 690) (bsel i 135 836
    650)) (bsel i 138 (bsel i 137 852 898) (bsel i 140 650 736))) (bsel i 145 (bsel i 143 (bsel i
      142 1070 650) (bsel i 144 584 582)) (bsel i 148 (bsel i 147 650 354) (bsel i 150 650 510))))
        (bsel i 161 (bsel i 156 (bsel i 154 (bsel i 153 650 518) (bsel i 155 424 650)) (bsel i 158
          (bsel i 157 412 448) (bsel i 160 650 444))) (bsel i 186 (bsel i 184 (bsel i 162 248 650)
            (bsel i 185 640 540)) (bsel i 190 (bsel i 189 390 650) (bsel i 191 390 650))))) (bsel i
              257 (bsel i 247 (bsel i 199 (bsel i 197 (bsel i 195 390 650) (bsel i 198 390 650))
                (bsel i 245 (bsel i 202 390 650) (bsel i 246 360 1166))) (bsel i 252 (bsel i 250
                  (bsel i 249 362 598) (bsel i 251 624 534)) (bsel i 255 (bsel i 253 1166 558)
                    (bsel i 256 598 642)))) (bsel i 308 (bsel i 262 (bsel i 259 (bsel i 258 650
                      630) (bsel i 260 1166 564)) (bsel i 264 (bsel i 263 604 646) (bsel i 307 650
                        1166))) (bsel i 313 (bsel i 311 (bsel i 310 344 584) (bsel i 312 678 420))
                          (bsel i 316 (bsel i 314 650 518) (bsel i 317 530 504))))))
private def w2_c2 (i : ℕ) : ℕ :=
  (bsel i 409 (bsel i 376 (bsel i 368 (bsel i 323 (bsel i 320 (bsel i 319 650 516) (bsel i 321 650
    532)) (bsel i 325 (bsel i 324 536 508) (bsel i 367 650 0))) (bsel i 372 (bsel i 370 (bsel i 369
      2344 5140) (bsel i 371 8110 9790)) (bsel i 374 (bsel i 373 11958 570) (bsel i 375 2904
        5444)))) (bsel i 385 (bsel i 381 (bsel i 378 (bsel i 377 7464 10610) (bsel i 379 13110
          2500)) (bsel i 383 (bsel i 382 7210 7850) (bsel i 384 7708 8110))) (bsel i 392 (bsel i
            388 (bsel i 386 6200 10000) (bsel i 390 6200 11890)) (bsel i 407 (bsel i 394 10000
              1890) (bsel i 408 1554 1886))))) (bsel i 437 (bsel i 422 (bsel i 414 (bsel i 411
                (bsel i 410 1232 2202) (bsel i 413 1890 1332)) (bsel i 420 (bsel i 415 1774 1890)
                  (bsel i 421 2124 1890))) (bsel i 433 (bsel i 426 (bsel i 423 1802 1890) (bsel i
                    427 1902 1890)) (bsel i 435 (bsel i 434 1496 1828) (bsel i 436 1676 2736))))
                      (bsel i 448 (bsel i 441 (bsel i 439 (bsel i 438 1484 1890) (bsel i 440 1402
                        1890)) (bsel i 446 (bsel i 442 1484 1890) (bsel i 447 1702 2548))) (bsel i
                          453 (bsel i 450 (bsel i 449 2416 3598) (bsel i 451 2250 1890)) (bsel i
                            455 (bsel i 454 2298 2060) (bsel i 457 3780 1890))))))
private def w2_c3 (i : ℕ) : ℕ :=
  (bsel i 577 (bsel i 501 (bsel i 468 (bsel i 463 (bsel i 461 (bsel i 460 2108 2376) (bsel i 462
    2252 3340)) (bsel i 466 (bsel i 464 1992 1890) (bsel i 467 2040 1802))) (bsel i 492 (bsel i 486
      (bsel i 470 0 1890) (bsel i 487 1150 1890)) (bsel i 499 (bsel i 493 1598 1890) (bsel i 500
        1512 1890)))) (bsel i 518 (bsel i 512 (bsel i 505 (bsel i 502 3146 1890) (bsel i 506 1960
          1890)) (bsel i 514 (bsel i 513 0 1890) (bsel i 515 2942 1890))) (bsel i 553 (bsel i 550
            (bsel i 519 1756 1890) (bsel i 551 2480 2812)) (bsel i 574 (bsel i 557 3128 2700) (bsel
              i 575 2388 2720))))) (bsel i 706 (bsel i 670 (bsel i 625 (bsel i 622 (bsel i 581 3036
                2608) (bsel i 623 2631 2975)) (bsel i 635 (bsel i 629 3067 2863) (bsel i 641 3067
                  2977))) (bsel i 682 (bsel i 673 (bsel i 671 2439 2951) (bsel i 677 3067 2839))
                    (bsel i 685 (bsel i 683 2879 3029) (bsel i 689 3067 2917)))) (bsel i 755 (bsel
                      i 719 (bsel i 709 (bsel i 707 2867 3021) (bsel i 713 3067 2909)) (bsel i 725
                        (bsel i 721 3169 3239) (bsel i 754 3057 2293))) (bsel i 767 (bsel i 761
                          (bsel i 757 2917 3233) (bsel i 766 2805 2875)) (bsel i 773 (bsel i 769
                            3083 3239) (bsel i 816 2971 2998))))))
private def w2_c4 (i : ℕ) : ℕ :=
  (bsel i 1522 (bsel i 1128 (bsel i 894 (bsel i 870 (bsel i 868 (bsel i 842 2997 2878) (bsel i 869
    2950 2310)) (bsel i 883 (bsel i 872 2447 3336) (bsel i 885 2447 3233))) (bsel i 907 (bsel i 896
      (bsel i 895 3410 2910) (bsel i 898 2895 2400)) (bsel i 999 (bsel i 911 2895 2400) (bsel i
        1005 3020 3017)))) (bsel i 1440 (bsel i 1182 (bsel i 1180 (bsel i 1135 2898 2897) (bsel i
          1181 2850 2210)) (bsel i 1195 (bsel i 1184 2347 3236) (bsel i 1197 2347 3133))) (bsel i
            1496 (bsel i 1466 (bsel i 1447 3190 3189) (bsel i 1492 3070 2895)) (bsel i 1509 (bsel i
              1507 3086 2895) (bsel i 1520 2983 2895))))) (bsel i 2133 (bsel i 2064 (bsel i 1546
                (bsel i 1535 (bsel i 1533 2456 2895) (bsel i 1544 2451 2729)) (bsel i 1557 (bsel i
                  1548 2724 2729) (bsel i 1561 2723 2729))) (bsel i 2117 (bsel i 2090 (bsel i 2071
                    2908 2907) (bsel i 2116 2724 2895)) (bsel i 2120 (bsel i 2118 2681 2823) (bsel
                      i 2131 3086 2823)))) (bsel i 2170 (bsel i 2146 (bsel i 2143 (bsel i 2142 2983
                        3544) (bsel i 2144 3210 3092)) (bsel i 2159 (bsel i 2155 2894 2895) (bsel i
                          2168 2894 2968))) (bsel i 2253 (bsel i 2181 (bsel i 2172 2964 2968) (bsel
                            i 2185 2895 2968)) (bsel i 2263 (bsel i 2259 2644 2639) (bsel i 2279
                              2644 2926))))))
private def w2_c5 (i : ℕ) : ℕ :=
  (bsel i 3381 (bsel i 2757 (bsel i 2597 (bsel i 2484 (bsel i 2376 (bsel i 2289 2895 2926) (bsel i
    2383 2509 2507)) (bsel i 2497 (bsel i 2493 3062 2895) (bsel i 2591 3062 3020))) (bsel i 2714
      (bsel i 2688 (bsel i 2601 2895 3020) (bsel i 2695 3090 3089)) (bsel i 2744 (bsel i 2740 2983
        2895) (bsel i 2755 3086 2895)))) (bsel i 2792 (bsel i 2770 (bsel i 2767 (bsel i 2766 2983
          3914) (bsel i 2768 3222 2942)) (bsel i 2780 (bsel i 2779 2730 2905) (bsel i 2783 2895
            2730))) (bsel i 2809 (bsel i 2796 (bsel i 2794 2804 2800) (bsel i 2805 2804 2799))
              (bsel i 3368 (bsel i 3364 2804 2895) (bsel i 3379 3086 2895))))) (bsel i 3992 (bsel i
                3429 (bsel i 3407 (bsel i 3394 (bsel i 3392 2983 2978) (bsel i 3405 2823 2895))
                  (bsel i 3418 (bsel i 3416 2824 2903) (bsel i 3420 2898 2903))) (bsel i 3962 (bsel
                    i 3936 (bsel i 3433 2897 2903) (bsel i 3943 2839 2837)) (bsel i 3989 (bsel i
                      3988 2899 2895) (bsel i 3990 2735 2877)))) (bsel i 4031 (bsel i 4015 (bsel i
                        4005 (bsel i 4003 3086 2877) (bsel i 4014 2983 3418)) (bsel i 4018 (bsel i
                          4016 3196 3016) (bsel i 4027 2840 2895))) (bsel i 4053 (bsel i 4042 (bsel
                            i 4040 2840 2914) (bsel i 4044 2910 2914)) (bsel i 4151 (bsel i 4057
                              2895 2914) (bsel i 4157 2872 2867))))))
private def w2_c6 (i : ℕ) : ℕ :=
  (bsel i 5549 (bsel i 4950 (bsel i 4879 (bsel i 4463 (bsel i 4365 (bsel i 4356 2872 2888) (bsel i
    4369 2895 2888)) (bsel i 4473 (bsel i 4469 2846 2841) (bsel i 4872 2846 3359))) (bsel i 4926
      (bsel i 4924 (bsel i 4898 3357 3061) (bsel i 4925 2895 2735)) (bsel i 4939 (bsel i 4928 2877
        3086) (bsel i 4941 2877 2983)))) (bsel i 4978 (bsel i 4963 (bsel i 4952 (bsel i 4951 4010
          3318) (bsel i 4954 3038 2826)) (bsel i 4967 (bsel i 4964 3001 2895) (bsel i 4976 2826
            2900))) (bsel i 5087 (bsel i 4989 (bsel i 4980 2896 2900) (bsel i 4993 2895 2900))
              (bsel i 5097 (bsel i 5093 2858 2853) (bsel i 5548 2858 2895))))) (bsel i 6146 (bsel i
                5591 (bsel i 5565 (bsel i 5552 (bsel i 5550 2743 2885) (bsel i 5563 3086 2885))
                  (bsel i 5578 (bsel i 5576 2983 2984) (bsel i 5589 2891 2895))) (bsel i 5613 (bsel
                    i 5602 (bsel i 5600 2891 2917) (bsel i 5604 2912 2917)) (bsel i 6120 (bsel i
                      5617 2895 2917) (bsel i 6127 2773 2771)))) (bsel i 6199 (bsel i 6176 (bsel i
                        6173 (bsel i 6172 2945 2895) (bsel i 6174 2719 2861)) (bsel i 6189 (bsel i
                          6187 3086 2861) (bsel i 6198 2983 3424))) (bsel i 6215 (bsel i 6202 (bsel
                            i 6200 3202 3022) (bsel i 6211 2846 2895)) (bsel i 6226 (bsel i 6224
                              2846 2920) (bsel i 6228 2916 2920))))))
private def w2_c7 (i : ℕ) : ℕ :=
  (bsel i 7161 (bsel i 6553 (bsel i 6518 (bsel i 6341 (bsel i 6241 2895 (bsel i 6335 2920 2878))
    (bsel i 6514 (bsel i 6345 2873 2878) (bsel i 6517 2818 2800))) (bsel i 6536 (bsel i 6530 2818
      (bsel i 6531 2800 2818)) (bsel i 6540 (bsel i 6538 2892 2888) (bsel i 6549 2892 2887))))
        (bsel i 7082 (bsel i 6657 (bsel i 6647 2892 (bsel i 6653 2850 2845)) (bsel i 7057 (bsel i
          7030 2850 614) (bsel i 7073 600 395))) (bsel i 7086 (bsel i 7083 656 (bsel i 7084 142
            123)) (bsel i 7102 (bsel i 7090 97 287) (bsel i 7134 0 514))))) (bsel i 8168 (bsel i
              7654 (bsel i 7479 (bsel i 7186 392 (bsel i 7193 556 395)) (bsel i 7577 (bsel i 7550
                468 124) (bsel i 7609 562 474))) (bsel i 7817 (bsel i 7713 706 (bsel i 7785 330
                  319)) (bsel i 8129 (bsel i 8103 395 414) (bsel i 8165 440 458)))) (bsel i 8545
                    (bsel i 8233 (bsel i 8169 440 (bsel i 8201 458 388)) (bsel i 8441 (bsel i 8409
                      414 400) (bsel i 8513 426 333))) (bsel i 8896 (bsel i 8857 (bsel i 8825 395
                        420) (bsel i 8893 446 464)) (bsel i 8929 (bsel i 8897 446 464) (bsel i 8961
                          392 418))))))
private def w2_tbl (i : ℕ) : ℕ :=
  (bsel i 823 (bsel i 318 (bsel i 131 (w2_c0 i) (w2_c1 i)) (bsel i 459 (w2_c2 i) (w2_c3 i))) (bsel
    i 4161 (bsel i 2285 (w2_c4 i) (w2_c5 i)) (bsel i 6237 (w2_c6 i) (w2_c7 i))))

private def w3a_c0 (i : ℕ) : ℕ :=
  (bsel i 46 (bsel i 22 (bsel i 12 (bsel i 5 (bsel i 2 (bsel i 1 0 444) (bsel i 4 1076 2130)) (bsel
    i 10 (bsel i 6 158 1614) (bsel i 11 1732 1248))) (bsel i 18 (bsel i 14 (bsel i 13 1614 1674)
      (bsel i 17 1614 1782)) (bsel i 20 (bsel i 19 892 1614) (bsel i 21 84 534)))) (bsel i 37 (bsel
        i 30 (bsel i 25 (bsel i 24 1104 2064) (bsel i 26 594 1614)) (bsel i 33 (bsel i 32 1554
          1614) (bsel i 34 1554 1614))) (bsel i 41 (bsel i 39 (bsel i 38 1554 1482) (bsel i 40 1614
            84)) (bsel i 44 (bsel i 42 594 1104) (bsel i 45 2124 594))))) (bsel i 147 (bsel i 68
              (bsel i 63 (bsel i 61 (bsel i 60 1614 0) (bsel i 62 510 412)) (bsel i 66 (bsel i 64
                406 404) (bsel i 67 412 426))) (bsel i 125 (bsel i 123 (bsel i 69 412 426) (bsel i
                  124 376 426)) (bsel i 144 (bsel i 128 376 426) (bsel i 145 366 426)))) (bsel i
                    162 (bsel i 156 (bsel i 153 (bsel i 148 366 426) (bsel i 155 366 426)) (bsel i
                      160 (bsel i 157 366 426) (bsel i 161 366 294))) (bsel i 250 (bsel i 186 (bsel
                        i 185 426 398) (bsel i 249 426 484)) (bsel i 255 (bsel i 251 0 426) (bsel i
                          256 496 0))))))
private def w3a_c1 (i : ℕ) : ℕ :=
  (bsel i 385 (bsel i 367 (bsel i 316 (bsel i 310 (bsel i 263 (bsel i 262 426 464) (bsel i 264 0
    426)) (bsel i 312 (bsel i 311 424 422) (bsel i 313 416 426))) (bsel i 320 (bsel i 318 (bsel i
      317 416 430) (bsel i 319 426 430)) (bsel i 324 (bsel i 323 426 384) (bsel i 325 430 426))))
        (bsel i 375 (bsel i 371 (bsel i 369 (bsel i 368 360 860) (bsel i 370 1100 1844)) (bsel i
          373 (bsel i 372 2560 2896) (bsel i 374 314 2042))) (bsel i 379 (bsel i 377 (bsel i 376
            1252 1754) (bsel i 378 2354 2864)) (bsel i 382 (bsel i 381 510 1810) (bsel i 383 1792
              1844))))) (bsel i 450 (bsel i 411 (bsel i 390 (bsel i 388 (bsel i 386 1986 1844)
                (bsel i 389 2444 1986)) (bsel i 409 (bsel i 394 1844 196) (bsel i 410 230 246)))
                  (bsel i 423 (bsel i 421 (bsel i 420 196 214) (bsel i 422 196 326)) (bsel i 434
                    (bsel i 433 196 216) (bsel i 449 196 260)))) (bsel i 466 (bsel i 455 (bsel i
                      453 (bsel i 451 0 196) (bsel i 454 1292 176)) (bsel i 463 (bsel i 462 196
                        216) (bsel i 464 40 196))) (bsel i 502 (bsel i 468 (bsel i 467 74 132)
                          (bsel i 501 196 1050)) (bsel i 506 (bsel i 505 196 562) (bsel i 514 196
                            146))))))
private def w3a_c2 (i : ℕ) : ℕ :=
  (bsel i 2185 (bsel i 1440 (bsel i 868 (bsel i 818 (bsel i 519 (bsel i 518 196 74) (bsel i 816 196
    785)) (bsel i 842 (bsel i 819 794 792) (bsel i 844 795 839))) (bsel i 1130 (bsel i 894 (bsel i
      869 761 777) (bsel i 898 735 785)) (bsel i 1180 (bsel i 1131 788 786) (bsel i 1181 734
        749)))) (bsel i 2090 (bsel i 1468 (bsel i 1443 (bsel i 1442 783 785) (bsel i 1466 784 795))
          (bsel i 2066 (bsel i 2064 839 785) (bsel i 2067 794 792))) (bsel i 2159 (bsel i 2146
            (bsel i 2092 795 839) (bsel i 2150 785 780)) (bsel i 2168 (bsel i 2163 785 783) (bsel i
              2176 785 796))))) (bsel i 2809 (bsel i 2497 (bsel i 2279 (bsel i 2189 (bsel i 2188
                802 785) (bsel i 2253 800 785)) (bsel i 2487 (bsel i 2484 767 755) (bsel i 2488 785
                  794))) (bsel i 2690 (bsel i 2501 (bsel i 2500 800 785) (bsel i 2591 798 785))
                    (bsel i 2770 (bsel i 2691 794 792) (bsel i 2800 785 788)))) (bsel i 4035 (bsel
                      i 4021 (bsel i 2813 (bsel i 2812 794 785) (bsel i 4018 792 815)) (bsel i 4031
                        (bsel i 4022 785 810) (bsel i 4034 815 980))) (bsel i 4060 (bsel i 4048
                          (bsel i 4040 812 787) (bsel i 4057 788 793)) (bsel i 4151 (bsel i 4061
                            787 792) (bsel i 4356 797 785))))))
private def w3a_c3 (i : ℕ) : ℕ :=
  (bsel i 6241 (bsel i 5087 (bsel i 4463 (bsel i 4372 (bsel i 4369 802 808) (bsel i 4373 785 806))
    (bsel i 4993 (bsel i 4984 785 802) (bsel i 4996 808 (bsel i 4997 785 806)))) (bsel i 6215 (bsel
      i 6205 (bsel i 6202 785 783) (bsel i 6206 1405 778)) (bsel i 6219 (bsel i 6218 783 948) (bsel
        i 6224 779 (bsel i 6232 755 756))))) (bsel i 6556 (bsel i 6514 (bsel i 6245 (bsel i 6244
          761 755) (bsel i 6335 760 765)) (bsel i 6536 (bsel i 6527 785 571) (bsel i 6544 785 (bsel
            i 6553 802 808)))) (bsel i 6661 (bsel i 6647 (bsel i 6557 785 806) (bsel i 6657 785
              (bsel i 6660 848 785))) (bsel i 8169 (bsel i 8165 807 31) (bsel i 8893 275 (bsel i
                8897 0 244))))))
private def w3a_tbl (i : ℕ) : ℕ :=
  (bsel i 515 (bsel i 257 (w3a_c0 i) (w3a_c1 i)) (bsel i 4360 (w3a_c2 i) (w3a_c3 i)))

private def w3b_c0 (i : ℕ) : ℕ :=
  (bsel i 44 (bsel i 21 (bsel i 11 (bsel i 5 (bsel i 2 (bsel i 1 334 595) (bsel i 4 875 1523))
    (bsel i 7 (bsel i 6 727 1172) (bsel i 10 1148 1236))) (bsel i 17 (bsel i 13 (bsel i 12 1187
      1148) (bsel i 14 1177 1148)) (bsel i 19 (bsel i 18 1191 1180) (bsel i 20 1148 291)))) (bsel i
        33 (bsel i 26 (bsel i 24 (bsel i 22 637 847) (bsel i 25 1466 574)) (bsel i 31 (bsel i 30
          1148 1179) (bsel i 32 1174 1148))) (bsel i 39 (bsel i 37 (bsel i 34 1165 1148) (bsel i 38
            1165 1169)) (bsel i 41 (bsel i 40 1148 287) (bsel i 42 574 861))))) (bsel i 147 (bsel i
              69 (bsel i 61 (bsel i 46 (bsel i 45 1435 574) (bsel i 60 1148 0)) (bsel i 64 (bsel i
                62 287 13) (bsel i 67 0 13))) (bsel i 127 (bsel i 124 (bsel i 123 0 7) (bsel i 125
                  0 14)) (bsel i 144 (bsel i 143 0 11) (bsel i 145 63 0)))) (bsel i 161 (bsel i 155
                    (bsel i 153 (bsel i 148 31 0) (bsel i 154 31 26)) (bsel i 157 (bsel i 156 0 17)
                      (bsel i 160 0 17))) (bsel i 249 (bsel i 245 (bsel i 162 21 0) (bsel i 246 24
                        0)) (bsel i 251 (bsel i 250 119 65) (bsel i 252 28 0))))))
private def w3b_c1 (i : ℕ) : ℕ :=
  (bsel i 385 (bsel i 324 (bsel i 310 (bsel i 259 (bsel i 257 (bsel i 256 44 52) (bsel i 258 0 18))
    (bsel i 263 (bsel i 262 0 16) (bsel i 264 2 0))) (bsel i 318 (bsel i 316 (bsel i 312 5 0) (bsel
      i 317 5 33)) (bsel i 320 (bsel i 319 0 25) (bsel i 323 0 11)))) (bsel i 374 (bsel i 370 (bsel
        i 368 (bsel i 325 30 0) (bsel i 369 338 556)) (bsel i 372 (bsel i 371 912 1144) (bsel i 373
          1486 3))) (bsel i 378 (bsel i 376 (bsel i 375 371 561) (bsel i 377 912 1199)) (bsel i 381
            (bsel i 379 1486 287) (bsel i 382 910 912))))) (bsel i 462 (bsel i 436 (bsel i 390
              (bsel i 388 (bsel i 386 304 912) (bsel i 389 1182 752)) (bsel i 422 (bsel i 394 912
                236) (bsel i 423 185 236))) (bsel i 451 (bsel i 449 (bsel i 437 185 236) (bsel i
                  450 0 76)) (bsel i 454 (bsel i 453 236 285) (bsel i 455 204 236)))) (bsel i 506
                    (bsel i 468 (bsel i 464 (bsel i 463 140 204) (bsel i 466 236 204)) (bsel i 502
                      (bsel i 501 236 154) (bsel i 505 236 303))) (bsel i 519 (bsel i 515 (bsel i
                        514 236 204) (bsel i 518 236 204)) (bsel i 557 (bsel i 550 236 351) (bsel i
                          574 344 351))))))
private def w3b_c2 (i : ℕ) : ℕ :=
  (bsel i 7649 (bsel i 7186 (bsel i 7063 (bsel i 6530 (bsel i 581 343 (bsel i 6517 336 420)) (bsel
    i 7032 (bsel i 7030 421 64) (bsel i 7036 52 64))) (bsel i 7134 (bsel i 7082 54 (bsel i 7102 64
      77)) (bsel i 7140 (bsel i 7136 64 53) (bsel i 7161 64 68)))) (bsel i 7583 (bsel i 7492 (bsel
        i 7479 61 (bsel i 7489 60 64)) (bsel i 7552 (bsel i 7493 34 64) (bsel i 7556 52 64))) (bsel
          i 7609 (bsel i 7596 (bsel i 7593 59 64) (bsel i 7597 34 64)) (bsel i 7645 (bsel i 7622
            121 122) (bsel i 7648 0 122))))) (bsel i 8273 (bsel i 8117 (bsel i 7660 (bsel i 7654 43
              (bsel i 7656 64 52)) (bsel i 8113 (bsel i 8103 64 60) (bsel i 8116 64 34))) (bsel i
                8221 (bsel i 8201 (bsel i 8168 64 141) (bsel i 8220 79 78)) (bsel i 8269 (bsel i
                  8233 79 64) (bsel i 8272 0 64)))) (bsel i 8870 (bsel i 8454 (bsel i 8409 43 (bsel
                    i 8441 69 52)) (bsel i 8845 (bsel i 8844 64 52) (bsel i 8857 64 49))) (bsel i
                      8974 (bsel i 8929 (bsel i 8883 65 89) (bsel i 8961 74 46)) (bsel i 8997 (bsel
                        i 8987 45 44) (bsel i 9000 0 43))))))
private def w3b_tbl (i : ℕ) : ℕ := (bsel i 255 (w3b_c0 i) (bsel i 577 (w3b_c1 i) (w3b_c2 i)))


-- ============================================================================
-- Lookaheads, State Evaluation, and Parametric Tail Cancellation
-- ============================================================================

private def evalNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn n (f 0) (fun k => f (Nat.succ k))

@[simp] private theorem evalNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : evalNat n f = f n := by
  cases n <;> rfl

private def mul_pos (a b : ℕ) : ℕ :=
  Nat.casesOn a 0 (fun k => Nat.mul (Nat.succ k) b)

@[simp] private theorem mul_pos_eq (a b : ℕ) : mul_pos a b = a * b := by
  cases a <;> simp [mul_pos]

@[simp] private def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allLt n p

private theorem of_allLt {n : ℕ} {p : ℕ → Bool} (h : allLt n p = true) {k : ℕ} (hk : k < n) : p k =
  true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allLt, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

private theorem of_allLt2 {n1 n2 : ℕ} {p : ℕ → ℕ → Bool}
    (h : allLt n1 (fun x1 => allLt n2 (fun x2 => p x1 x2)) = true)
    {k1 k2 : ℕ} (hk1 : k1 < n1) (hk2 : k2 < n2) : p k1 k2 = true :=
  of_allLt (of_allLt h hk1) hk2

private theorem of_allLt3 {n1 n2 n3 : ℕ} {p : ℕ → ℕ → ℕ → Bool}
    (h : allLt n1 (fun x1 => allLt n2 (fun x2 => allLt n3 (fun x3 => p x1 x2 x3))) = true)
    {k1 k2 k3 : ℕ} (hk1 : k1 < n1) (hk2 : k2 < n2) (hk3 : k3 < n3) : p k1 k2 k3 = true :=
  of_allLt (of_allLt (of_allLt h hk1) hk2) hk3

@[simp] private def nn3_of_u2 (u2 : ℕ) : ℕ :=
  if u2 ≥ 60 then 6
  else evalNat (u2 % 20) fun r =>
    if r < 6 then r else (r - 6) % 7

@[simp] private def ze0_of (z4 u2 : ℕ) : ℕ :=
  if z4 = 3 then
    evalNat u2 fun u =>
      6 + (if u < 60 ∧ u % 20 ≥ 6 then 7 else 0) + nn3_of_u2 u
  else if z4 = 1 then
    evalNat u2 fun u =>
      if 20 ≤ u ∧ u < 60 then 5 else 1
  else z4

@[simp] private def u2_of_du_ze0 (d2 ze0 : ℕ) : ℕ :=
  evalNat ze0 fun z =>
    d2 * 20 + (if d2 = 0 then z else if z = 5 then 1 else z)

@[simp] private def push_u2 (d2 z4 u2 : ℕ) : ℕ :=
  u2_of_du_ze0 d2 (ze0_of z4 u2)

@[simp] private def u2_look_pref : List (ℕ × ℕ) → ℕ → ℕ
  | [], u2_base => u2_base
  | (d, z) :: rest, u2_base =>
    push_u2 (min d 2) (min z 4) (u2_look_pref rest u2_base)

@[simp] private def u2_look (U : List (ℕ × ℕ)) : ℕ := u2_look_pref U 60

private theorem u2_look_pref_append (A B : List (ℕ × ℕ)) (u2_base : ℕ) :
    u2_look_pref (A ++ B) u2_base = u2_look_pref A (u2_look_pref B u2_base) := by
  induction A with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨d, z⟩; simp [u2_look_pref, ih]

@[simp] private def eval_U_pref (w : ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (d, z) :: rest, u2_base =>
    evalNat (u2_look_pref rest u2_base) fun u2 =>
      let d2 := min d 2
      let z4 := min z 4
      (evalNat (push_u2 d2 z4 u2) w + mul_pos (d - 2) (w 60) + mul_pos (z - 4) (w 61) + evalNat (62
        + z4 * 61 + u2) w) +
        eval_U_pref w rest u2_base

@[simp] private def eval_U (w : ℕ → ℕ) (U : List (ℕ × ℕ)) : ℕ := eval_U_pref w U 60

private theorem eval_U_pref_append (w : ℕ → ℕ) (A B : List (ℕ × ℕ)) (u2_base : ℕ) :
    eval_U_pref w (A ++ B) u2_base =
      eval_U_pref w A (u2_look_pref B u2_base) + eval_U_pref w B u2_base := by
  induction A with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨d, z⟩
    simp only [List.cons_append, eval_U_pref, evalNat_eq, u2_look_pref_append, ih, Nat.add_assoc]

@[simp] private def eval_U_tail (w : ℕ → ℕ) (z : ℕ) (ut : List (ℕ × ℕ)) : ℕ :=
  let u2 := u2_look ut
  let z4 := min z 4
  (z - 4) * w 61 + w (62 + z4 * 61 + u2) + eval_U w ut

private theorem eval_U_decomp (w : ℕ → ℕ) (upref : List (ℕ × ℕ)) (du z : ℕ) (ut : List (ℕ × ℕ)) :
    eval_U w (upref ++ ((du, z) :: ut)) =
      (eval_U_pref w upref (u2_of_du_ze0 (min du 2) (ze0_of (min z 4) (u2_look ut))) +
        w (u2_of_du_ze0 (min du 2) (ze0_of (min z 4) (u2_look ut))) + (du - 2) * w 60) +
      eval_U_tail w z ut := by
  simp only [eval_U, eval_U_pref_append, u2_look_pref, push_u2, u2_look, eval_U_pref, eval_U_tail,
    evalNat_eq, mul_pos_eq]
  omega

@[simp] private def push_rl3 (d5 b2 rl3 : ℕ) : ℕ :=
  if d5 = 3 ∧ b2 = 0 then
    evalNat rl3 fun r => if r ≥ 39 then r else r + 13
  else
    b2 * 6 + d5

@[simp] private def rl3_look_pref : List (ℕ × ℕ) → ℕ → ℕ
  | [], rl3_base => rl3_base
  | (d, b) :: rest, rl3_base =>
    push_rl3 (min d 5) (b % 2) (rl3_look_pref rest rl3_base)

@[simp] private def rl3_look (R : List (ℕ × ℕ)) : ℕ := rl3_look_pref R 12

private theorem rl3_look_pref_append (A B : List (ℕ × ℕ)) (rl3_base : ℕ) :
    rl3_look_pref (A ++ B) rl3_base = rl3_look_pref A (rl3_look_pref B rl3_base) := by
  induction A with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨d, b⟩; simp [rl3_look_pref, ih]

@[simp] private def rl_of_rl3 (rl3 : ℕ) : ℕ :=
  if rl3 ≥ 13 then 13 + rl3 % 13 else rl3

@[simp] private def r2_of_rl3 (rl3 : ℕ) : ℕ :=
  if rl3 ≥ 13 then 3 else rl3

@[simp] private def nn30_of_rl3 (rl3 : ℕ) : ℕ := rl3 % 13

@[simp] private def r_base_idx (d5 b2 rl3 : ℕ) : ℕ :=
  if d5 = 3 ∧ b2 = 0 then 367 + 14 + nn30_of_rl3 rl3 else 367 + b2 * 6 + d5

@[simp] private def r_tag_idx (d_plus_p b2 rl3 : ℕ) : ℕ :=
  let tag := b2 * 6 + min d_plus_p 5
  367 + 27 + tag * 13 + r2_of_rl3 rl3

@[simp] private def eval_R_pref (w : ℕ → ℕ) : ℕ → List (ℕ × ℕ) → ℕ → ℕ
  | _, [], _ => 0
  | phase, (d, b) :: rest, rl3_base =>
    evalNat (rl3_look_pref rest rl3_base) fun rl3 =>
      let d5 := min d 5
      let b2 := b % 2
      (evalNat (r_base_idx d5 b2 rl3) w + mul_pos (d - 5) (evalNat (367 + 12 + b2) w) + evalNat
        (r_tag_idx (d + phase) b2 rl3) w) +
        eval_R_pref w 1 rest rl3_base

@[simp] private def eval_R (w : ℕ → ℕ) (phase : ℕ) (R : List (ℕ × ℕ)) : ℕ :=
  eval_R_pref w phase R 12

private theorem eval_R_pref_append (w : ℕ → ℕ) (phase : ℕ) (A B : List (ℕ × ℕ)) (rl3_base : ℕ) :
    eval_R_pref w phase (A ++ B) rl3_base =
      eval_R_pref w phase A (rl3_look_pref B rl3_base) +
        eval_R_pref w (if A.isEmpty then phase else 1) B rl3_base := by
  induction A generalizing phase with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨d, b⟩
    simp only [List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      eval_R_pref, evalNat_eq, rl3_look_pref_append, ih 1]
    have h1 : (if rest.isEmpty = true then 1 else 1) = 1 := by split_ifs <;> rfl
    rw [h1]
    omega

@[simp] private def eval_R_shared_tail (w : ℕ → ℕ) (dr br : ℕ) (rt : List (ℕ × ℕ)) : ℕ :=
  (dr - 5) * w (367 + 12 + br % 2) + eval_R w 1 rt

private theorem min_add_five (dr c : ℕ) : min (dr + c) 5 = min (min dr 5 + c) 5 := by omega
private theorem sub_five_split (dr c : ℕ) : (dr + c) - 5 = (min dr 5 + c - 5) + (dr - 5) := by omega

private theorem eval_R_decomp (w : ℕ → ℕ) (phase : ℕ) (rpref : List (ℕ × ℕ)) (dr c br : ℕ) (rt :
  List (ℕ × ℕ)) :
    eval_R w phase (rpref ++ ((dr + c, br) :: rt)) =
      eval_R_pref w phase (rpref ++ [(min dr 5 + c, br % 2)]) (rl3_look rt) +
        eval_R_shared_tail w dr br rt := by
  have h_rl : rl3_look_pref [(min dr 5 + c, br % 2)] (rl3_look rt) =
      rl3_look_pref ((dr + c, br) :: rt) 12 := by
    simp only [rl3_look_pref, rl3_look, Nat.mod_mod]
    rw [min_add_five dr c]
  rw [eval_R, eval_R_pref_append, eval_R_pref_append, h_rl]
  simp only [eval_R_pref, rl3_look_pref, rl3_look, eval_R_shared_tail, eval_R]
  have hm1 : min (dr + c) 5 = min (min dr 5 + c) 5 := by omega
  have hm2 : ∀ p, min (dr + c + p) 5 = min (min dr 5 + c + p) 5 := by intro p; omega
  have hsub : (dr + c - 5) * w (367 + 12 + br % 2) =
      (min dr 5 + c - 5) * w (367 + 12 + br % 2) + (dr - 5) * w (367 + 12 + br % 2) := by
    rw [← Nat.add_mul, ← sub_five_split]
  simp only [r_tag_idx, evalNat_eq, mul_pos_eq, hm1, hm2, Nat.mod_mod, hsub]
  omega

@[simp] private def mode_idx_from_rl3 (kind zu dr5 br2 rl3 : ℕ) : ℕ :=
  evalNat (rl_of_rl3 rl3) fun rl =>
    if kind = 1 then
      550 + zu * 12 + br2 * 6 + dr5
    else if kind = 0 then
      550 + 240 + (zu * 12 + br2 * 6 + dr5) * 26 + (if dr5 = 1 ∧ br2 = 0 ∧ rl ≥ 13 then 3 else rl)
    else
      550 + 240 + 6240 + zu * 104 +
        (if dr5 = 0 ∧ br2 = 0 then rl else if dr5 = 0 ∧ br2 = 1 then 26 + rl else 52 + rl3)

@[simp] private def mode_from_head_rl3 (kind zu : ℕ) (R : List (ℕ × ℕ)) (rl3_base : ℕ) : ℕ :=
  match R with
  | [] => 0
  | (d0, b0) :: rest =>
    mode_idx_from_rl3 kind zu (min d0 5) (b0 % 2) (rl3_look_pref rest rl3_base)

@[simp] private def mode_caseR (kind : ℕ) (U R : List (ℕ × ℕ)) : ℕ :=
  mode_from_head_rl3 kind (u2_look U % 20) R 12

private theorem mode_caseR_decomp (kind : ℕ) (upref : List (ℕ × ℕ)) (du z : ℕ) (ut : List (ℕ × ℕ))
    (rpref : List (ℕ × ℕ)) (dr c br : ℕ) (rt : List (ℕ × ℕ)) :
    mode_caseR kind (upref ++ ((du, z) :: ut)) (rpref ++ ((dr + c, br) :: rt)) =
      mode_from_head_rl3 kind
        (u2_look_pref upref (u2_of_du_ze0 (min du 2) (ze0_of (min z 4) (u2_look ut))) % 20)
        (rpref ++ [(min dr 5 + c, br % 2)]) (rl3_look rt) := by
  have hu : u2_look (upref ++ ((du, z) :: ut)) =
      u2_look_pref upref (u2_of_du_ze0 (min du 2) (ze0_of (min z 4) (u2_look ut))) := by
    simp only [u2_look, u2_look_pref_append, u2_look_pref, push_u2]
  rw [mode_caseR, hu]
  cases rpref with
  | nil =>
    simp only [List.nil_append, mode_from_head_rl3, rl3_look_pref, rl3_look, Nat.mod_mod]
    rw [min_add_five dr c]
  | cons p rest =>
    rcases p with ⟨d0, b0⟩
    simp only [List.cons_append, mode_from_head_rl3, rl3_look_pref_append, rl3_look_pref, rl3_look,
      Nat.mod_mod]
    rw [min_add_five dr c]

@[simp] private def eval_state (w : ℕ → ℕ) (kind : ℕ) (U R : List (ℕ × ℕ)) : ℕ :=
  eval_U w U + eval_R w kind R + w (mode_caseR kind U R)

@[simp] private def zu_head (upref : List (ℕ × ℕ)) (du ze0 : ℕ) : ℕ :=
  u2_look_pref upref (u2_of_du_ze0 (min du 2) ze0) % 20

@[simp] private def eval_U_head (w : ℕ → ℕ) (upref : List (ℕ × ℕ)) (du ze0 : ℕ) : ℕ :=
  evalNat (u2_of_du_ze0 (min du 2) ze0) fun u2_base =>
    eval_U_pref w upref u2_base + w u2_base + mul_pos (du - 2) (w 60)

private theorem eval_state_decomp (w : ℕ → ℕ) (kind : ℕ) (upref : List (ℕ × ℕ)) (du z : ℕ) (ut :
  List (ℕ × ℕ))
    (rpref : List (ℕ × ℕ)) (dr c br : ℕ) (rt : List (ℕ × ℕ)) :
    eval_state w kind (upref ++ ((du, z) :: ut)) (rpref ++ ((dr + c, br) :: rt)) =
      (eval_U_head w upref du (ze0_of (min z 4) (u2_look ut)) +
        eval_R_pref w kind (rpref ++ [(min dr 5 + c, br % 2)]) (rl3_look rt) +
        w (mode_from_head_rl3 kind (zu_head upref du (ze0_of (min z 4) (u2_look ut)))
            (rpref ++ [(min dr 5 + c, br % 2)]) (rl3_look rt))) +
        (eval_U_tail w z ut + eval_R_shared_tail w dr br rt) := by
  rw [eval_state, eval_U_decomp, eval_R_decomp, mode_caseR_decomp, eval_U_head, zu_head]
  simp only [evalNat_eq, mul_pos_eq]
  omega

@[simp] private def phi_pure_U : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (d, z) :: rest => ((if d = 0 then 2 else 0) + 3 * z + 1) + phi_pure_U rest

@[simp] private def phi_pure_R : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (d, b) :: rest => (2 * d + 10 * (b % 2) + 1) + phi_pure_R rest

private theorem phi_pure_U_append (A B : List (ℕ × ℕ)) :
    phi_pure_U (A ++ B) = phi_pure_U A + phi_pure_U B := by
  induction A with
  | nil => simp
  | cons p rest ih => rcases p with ⟨d, z⟩; simp [phi_pure_U, ih, Nat.add_assoc]

private theorem phi_pure_R_append (A B : List (ℕ × ℕ)) :
    phi_pure_R (A ++ B) = phi_pure_R A + phi_pure_R B := by
  induction A with
  | nil => simp
  | cons p rest ih => rcases p with ⟨d, b⟩; simp [phi_pure_R, ih, Nat.add_assoc]

@[simp] private def Phi_pure (kind : ℕ) (U R : List (ℕ × ℕ)) : ℕ :=
  if kind = 0 then phi_pure_R R else phi_pure_U U

@[simp] private def phi_pure_head (kind : ℕ) (upref : List (ℕ × ℕ)) (du : ℕ) (rpref : List (ℕ × ℕ))
  (c br2 : ℕ) : ℕ :=
  if kind = 0 then
    phi_pure_R rpref + 2 * c + 10 * br2 + 1
  else
    phi_pure_U upref + (if du = 0 then 2 else 0)

@[simp] private def phi_pure_tail (kind : ℕ) (z : ℕ) (ut : List (ℕ × ℕ)) (dr : ℕ) (rt : List (ℕ ×
  ℕ)) : ℕ :=
  if kind = 0 then 2 * dr + phi_pure_R rt else 3 * z + 1 + phi_pure_U ut

private theorem Phi_pure_decomp (kind : ℕ) (upref : List (ℕ × ℕ)) (du z : ℕ) (ut : List (ℕ × ℕ))
    (rpref : List (ℕ × ℕ)) (dr c br : ℕ) (rt : List (ℕ × ℕ)) :
    Phi_pure kind (upref ++ ((du, z) :: ut)) (rpref ++ ((dr + c, br) :: rt)) =
      phi_pure_head kind upref du rpref c (br % 2) + phi_pure_tail kind z ut dr rt := by
  by_cases hk : kind = 0
  · simp only [Phi_pure, phi_pure_head, phi_pure_tail, hk, ↓reduceIte, phi_pure_R_append,
      phi_pure_R]
    omega
  · simp only [Phi_pure, phi_pure_head, phi_pure_tail, hk, ↓reduceIte, phi_pure_U_append,
      phi_pure_U]
    omega

@[simp] private def W_tuple_gen (w0 cs w1 w2 w3a w3b : ℕ → ℕ) (kind : ℕ) (U R : List (ℕ × ℕ)) : ℕ ×
  ℕ × ℕ × ℕ × ℕ :=
  let m := mode_caseR kind U R
  (w0 m,
   if w0 m = 8 then eval_state w1 kind U R else 0,
   if w0 m = 8 ∧ cs m ≥ 1 then eval_state w2 kind U R else 0,
   if w0 m = 8 ∧ cs m = 2 then eval_state w3a kind U R
   else if w0 m = 8 ∧ cs m = 3 then eval_state w3b kind U R
   else 0,
   Phi_pure kind U R)

private def W_tuple (kind : ℕ) (U R : List (ℕ × ℕ)) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  W_tuple_gen w0_tbl c_stage_tbl w1_tbl w2_tbl w3a_tbl w3b_tbl kind U R

private def Lex5LT (a b : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨
  (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨
  (a.2.1 = b.2.1 ∧ (a.2.2.1 < b.2.2.1 ∨
  (a.2.2.1 = b.2.2.1 ∧ (a.2.2.2.1 < b.2.2.2.1 ∨
  (a.2.2.2.1 = b.2.2.2.1 ∧ a.2.2.2.2 < b.2.2.2.2)))))))

@[simp] private def lex5_nat_lt
    (w0_1 w0_2 cs1 cs2 h1_1 h1_2 h2_1 h2_2 h3a_1 h3a_2 h3b_1 h3b_2 b1 b2 p1 p2 : ℕ) : Bool :=
  evalNat w0_1 fun vw0_1 =>
  evalNat w0_2 fun vw0_2 =>
  if vw0_2 < vw0_1 then true
  else if vw0_2 = vw0_1 then
    if vw0_1 = 8 then
      evalNat h1_1 fun vh1_1 =>
      evalNat h1_2 fun vh1_2 =>
      if vh1_2 < vh1_1 then true
      else if vh1_2 = vh1_1 then
        evalNat cs1 fun vcs1 =>
        evalNat cs2 fun vcs2 =>
        if vcs1 ≥ 1 ∧ vcs2 ≥ 1 then
          evalNat h2_1 fun vh2_1 =>
          evalNat h2_2 fun vh2_2 =>
          if vh2_2 < vh2_1 then true
          else if vh2_2 = vh2_1 ∧ vcs1 = vcs2 then
            if vcs1 = 2 then
              evalNat h3a_1 fun vh3a_1 =>
              evalNat h3a_2 fun vh3a_2 =>
              if vh3a_2 < vh3a_1 then true
              else if vh3a_2 = vh3a_1 ∧ b1 = b2 then decide (p2 < p1)
              else false
            else if vcs1 = 3 then
              evalNat h3b_1 fun vh3b_1 =>
              evalNat h3b_2 fun vh3b_2 =>
              if vh3b_2 < vh3b_1 then true
              else if vh3b_2 = vh3b_1 ∧ b1 = b2 then decide (p2 < p1)
              else false
            else if b1 = b2 then decide (p2 < p1)
            else false
          else false
        else if vcs1 = 0 ∧ vcs2 = 0 ∧ b1 = b2 then decide (p2 < p1)
        else false
      else false
    else if b1 = b2 then decide (p2 < p1)
    else false
  else false

private theorem lex5_nat_lt_sound
    (w0_1 w0_2 cs1 cs2 h1_1 h1_2 h2_1 h2_2 h3a_1 h3a_2 h3b_1 h3b_2 b1 b2 p1 p2 t1 t2 t3a t3b t4_1
      t4_2 : ℕ)
    (h : lex5_nat_lt w0_1 w0_2 cs1 cs2 h1_1 h1_2 h2_1 h2_2 h3a_1 h3a_2 h3b_1 h3b_2 b1 b2 p1 p2 =
      true)
    (ht4 : b1 = b2 → t4_1 = t4_2) :
    Lex5LT
      (w0_2,
       if w0_2 = 8 then h1_2 + t1 else 0,
       if w0_2 = 8 ∧ cs2 ≥ 1 then h2_2 + t2 else 0,
       if w0_2 = 8 ∧ cs2 = 2 then h3a_2 + t3a else if w0_2 = 8 ∧ cs2 = 3 then h3b_2 + t3b else 0,
       p2 + t4_2)
      (w0_1,
       if w0_1 = 8 then h1_1 + t1 else 0,
       if w0_1 = 8 ∧ cs1 ≥ 1 then h2_1 + t2 else 0,
       if w0_1 = 8 ∧ cs1 = 2 then h3a_1 + t3a else if w0_1 = 8 ∧ cs1 = 3 then h3b_1 + t3b else 0,
       p1 + t4_1) := by
  unfold Lex5LT
  simp only [lex5_nat_lt, evalNat_eq] at h ⊢
  by_cases hw0 : w0_2 < w0_1
  · exact Or.inl hw0
  · rw [ite_eq_right hw0] at h
    by_cases hw0_eq : w0_2 = w0_1
    · rw [ite_eq_left hw0_eq] at h
      refine Or.inr ⟨hw0_eq, ?_⟩
      subst hw0_eq
      by_cases hw8 : w0_2 = 8
      · simp only [hw8, ↓reduceIte, true_and] at h ⊢
        by_cases hh1 : h1_2 < h1_1
        · exact Or.inl (by omega)
        · rw [ite_eq_right hh1] at h
          by_cases hh1_eq : h1_2 = h1_1
          · rw [ite_eq_left hh1_eq] at h
            subst hh1_eq
            refine Or.inr ⟨rfl, ?_⟩
            by_cases hcs1 : cs1 ≥ 1 ∧ cs2 ≥ 1
            · rw [ite_eq_left hcs1] at h
              simp only [hcs1.1, hcs1.2, ↓reduceIte]
              by_cases hh2 : h2_2 < h2_1
              · exact Or.inl (by omega)
              · rw [ite_eq_right hh2] at h
                by_cases hh2_eq : h2_2 = h2_1 ∧ cs1 = cs2
                · rw [ite_eq_left hh2_eq] at h
                  rcases hh2_eq with ⟨rfl, rfl⟩
                  refine Or.inr ⟨rfl, ?_⟩
                  by_cases hcs2 : cs1 = 2
                  · simp only [hcs2, ↓reduceIte] at h ⊢
                    by_cases hh3a : h3a_2 < h3a_1
                    · exact Or.inl (by omega)
                    · rw [ite_eq_right hh3a] at h
                      by_cases hh3a_eq : h3a_2 = h3a_1 ∧ b1 = b2
                      · rw [ite_eq_left hh3a_eq, decide_eq_true_iff] at h
                        rw [hh3a_eq.1, ht4 hh3a_eq.2]
                        exact Or.inr ⟨rfl, by omega⟩
                      · rw [ite_eq_right hh3a_eq] at h; contradiction
                  · simp only [hcs2, ↓reduceIte] at h ⊢
                    by_cases hcs3 : cs1 = 3
                    · simp only [hcs3, ↓reduceIte] at h ⊢
                      by_cases hh3b : h3b_2 < h3b_1
                      · exact Or.inl (by omega)
                      · rw [ite_eq_right hh3b] at h
                        by_cases hh3b_eq : h3b_2 = h3b_1 ∧ b1 = b2
                        · rw [ite_eq_left hh3b_eq, decide_eq_true_iff] at h
                          rw [hh3b_eq.1, ht4 hh3b_eq.2]
                          exact Or.inr ⟨rfl, by omega⟩
                        · rw [ite_eq_right hh3b_eq] at h; contradiction
                    · simp only [hcs3, ↓reduceIte] at h ⊢
                      by_cases hb : b1 = b2
                      · rw [ite_eq_left hb, decide_eq_true_iff] at h
                        rw [ht4 hb]
                        exact Or.inr ⟨trivial, by omega⟩
                      · rw [ite_eq_right hb] at h; contradiction
                · rw [ite_eq_right hh2_eq] at h; contradiction
            · rw [ite_eq_right hcs1] at h
              by_cases hcs0 : cs1 = 0 ∧ cs2 = 0 ∧ b1 = b2
              · rw [ite_eq_left hcs0, decide_eq_true_iff] at h
                rcases hcs0 with ⟨rfl, rfl, hb⟩
                rw [ht4 hb]
                simp only [show ¬(0 ≥ 1) by omega, show ¬(0 = 2) by omega, show ¬(0 = 3) by omega,
                  ↓reduceIte]
                exact Or.inr ⟨trivial, Or.inr ⟨trivial, by omega⟩⟩
              · rw [ite_eq_right hcs0] at h; contradiction
          · rw [ite_eq_right hh1_eq] at h; contradiction
      · simp only [hw8, ↓reduceIte, false_and] at h ⊢
        by_cases hb : b1 = b2
        · rw [ite_eq_left hb, decide_eq_true_iff] at h
          rw [ht4 hb]
          exact Or.inr ⟨trivial, Or.inr ⟨trivial, Or.inr ⟨trivial, by omega⟩⟩⟩
        · rw [ite_eq_right hb] at h; contradiction
    · rw [ite_eq_right hw0_eq] at h; contradiction

@[simp] private def lex5_head_lt_gen (w0 cs w1 w2 w3a w3b : ℕ → ℕ)
    (k1 : ℕ) (rp1 : List (ℕ × ℕ)) (c1 : ℕ)
    (k2 : ℕ) (rp2 : List (ℕ × ℕ)) (c2 : ℕ)
    (zu1 zu2 u1_1 u1_2 u2_1 u2_2 u3a_1 u3a_2 u3b_1 u3b_2 p1 p2 dr5 br2 rl3 : ℕ) : Bool :=
  evalNat (mode_from_head_rl3 k1 zu1 (rp1 ++ [(dr5 + c1, br2)]) rl3) fun m1 =>
  evalNat (mode_from_head_rl3 k2 zu2 (rp2 ++ [(dr5 + c2, br2)]) rl3) fun m2 =>
  lex5_nat_lt
    (w0 m1) (w0 m2) (cs m1) (cs m2)
    (u1_1 + eval_R_pref w1 k1 (rp1 ++ [(dr5 + c1, br2)]) rl3 + w1 m1)
    (u1_2 + eval_R_pref w1 k2 (rp2 ++ [(dr5 + c2, br2)]) rl3 + w1 m2)
    (u2_1 + eval_R_pref w2 k1 (rp1 ++ [(dr5 + c1, br2)]) rl3 + w2 m1)
    (u2_2 + eval_R_pref w2 k2 (rp2 ++ [(dr5 + c2, br2)]) rl3 + w2 m2)
    (u3a_1 + eval_R_pref w3a k1 (rp1 ++ [(dr5 + c1, br2)]) rl3 + w3a m1)
    (u3a_2 + eval_R_pref w3a k2 (rp2 ++ [(dr5 + c2, br2)]) rl3 + w3a m2)
    (u3b_1 + eval_R_pref w3b k1 (rp1 ++ [(dr5 + c1, br2)]) rl3 + w3b m1)
    (u3b_2 + eval_R_pref w3b k2 (rp2 ++ [(dr5 + c2, br2)]) rl3 + w3b m2)
    (if k1 = 0 then 0 else 1) (if k2 = 0 then 0 else 1)
    p1 p2

private theorem lex5_lt_of_head_gen (w0 cs w1 w2 w3a w3b : ℕ → ℕ)
    (kind1 : ℕ) (upref1 : List (ℕ × ℕ)) (du1 : ℕ) (rpref1 : List (ℕ × ℕ)) (c1 : ℕ)
    (kind2 : ℕ) (upref2 : List (ℕ × ℕ)) (du2 : ℕ) (rpref2 : List (ℕ × ℕ)) (c2 : ℕ)
    (z : ℕ) (ut : List (ℕ × ℕ)) (dr br : ℕ) (rt : List (ℕ × ℕ))
    (h : lex5_head_lt_gen w0 cs w1 w2 w3a w3b kind1 rpref1 c1 kind2 rpref2 c2
           (zu_head upref1 du1 (ze0_of (min z 4) (u2_look ut)))
           (zu_head upref2 du2 (ze0_of (min z 4) (u2_look ut)))
           (eval_U_head w1 upref1 du1 (ze0_of (min z 4) (u2_look ut)))
           (eval_U_head w1 upref2 du2 (ze0_of (min z 4) (u2_look ut)))
           (eval_U_head w2 upref1 du1 (ze0_of (min z 4) (u2_look ut)))
           (eval_U_head w2 upref2 du2 (ze0_of (min z 4) (u2_look ut)))
           (eval_U_head w3a upref1 du1 (ze0_of (min z 4) (u2_look ut)))
           (eval_U_head w3a upref2 du2 (ze0_of (min z 4) (u2_look ut)))
           (eval_U_head w3b upref1 du1 (ze0_of (min z 4) (u2_look ut)))
           (eval_U_head w3b upref2 du2 (ze0_of (min z 4) (u2_look ut)))
           (phi_pure_head kind1 upref1 du1 rpref1 c1 (br % 2))
           (phi_pure_head kind2 upref2 du2 rpref2 c2 (br % 2))
           (min dr 5) (br % 2) (rl3_look rt) = true) :
    Lex5LT (W_tuple_gen w0 cs w1 w2 w3a w3b kind2 (upref2 ++ ((du2, z) :: ut)) (rpref2 ++ ((dr + c2,
      br) :: rt)))
           (W_tuple_gen w0 cs w1 w2 w3a w3b kind1 (upref1 ++ ((du1, z) :: ut)) (rpref1 ++ ((dr + c1,
             br) :: rt))) := by
  unfold W_tuple_gen
  simp only [lex5_head_lt_gen, evalNat_eq] at h
  rw [mode_caseR_decomp kind1 upref1 du1 z ut rpref1 dr c1 br rt,
      mode_caseR_decomp kind2 upref2 du2 z ut rpref2 dr c2 br rt,
      ← zu_head, ← zu_head,
      eval_state_decomp w1 kind1, eval_state_decomp w1 kind2,
      eval_state_decomp w2 kind1, eval_state_decomp w2 kind2,
      eval_state_decomp w3a kind1, eval_state_decomp w3a kind2,
      eval_state_decomp w3b kind1, eval_state_decomp w3b kind2,
      Phi_pure_decomp kind1, Phi_pure_decomp kind2]
  exact lex5_nat_lt_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h (by
    intro hb
    unfold phi_pure_tail
    split_ifs at hb ⊢ <;> rfl)

private def lex5_head_lt := lex5_head_lt_gen w0_tbl c_stage_tbl w1_tbl w2_tbl w3a_tbl w3b_tbl

private theorem lex5_lt_of_head
    (kind1 : ℕ) (upref1 : List (ℕ × ℕ)) (du1 : ℕ) (rpref1 : List (ℕ × ℕ)) (c1 : ℕ)
    (kind2 : ℕ) (upref2 : List (ℕ × ℕ)) (du2 : ℕ) (rpref2 : List (ℕ × ℕ)) (c2 : ℕ)
    (z : ℕ) (ut : List (ℕ × ℕ)) (dr br : ℕ) (rt : List (ℕ × ℕ))
    (h : lex5_head_lt kind1 rpref1 c1 kind2 rpref2 c2
           (zu_head upref1 du1 (ze0_of (min z 4) (u2_look ut)))
           (zu_head upref2 du2 (ze0_of (min z 4) (u2_look ut)))
           (eval_U_head w1_tbl upref1 du1 (ze0_of (min z 4) (u2_look ut)))
           (eval_U_head w1_tbl upref2 du2 (ze0_of (min z 4) (u2_look ut)))
           (eval_U_head w2_tbl upref1 du1 (ze0_of (min z 4) (u2_look ut)))
           (eval_U_head w2_tbl upref2 du2 (ze0_of (min z 4) (u2_look ut)))
           (eval_U_head w3a_tbl upref1 du1 (ze0_of (min z 4) (u2_look ut)))
           (eval_U_head w3a_tbl upref2 du2 (ze0_of (min z 4) (u2_look ut)))
           (eval_U_head w3b_tbl upref1 du1 (ze0_of (min z 4) (u2_look ut)))
           (eval_U_head w3b_tbl upref2 du2 (ze0_of (min z 4) (u2_look ut)))
           (phi_pure_head kind1 upref1 du1 rpref1 c1 (br % 2))
           (phi_pure_head kind2 upref2 du2 rpref2 c2 (br % 2))
           (min dr 5) (br % 2) (rl3_look rt) = true) :
    Lex5LT (W_tuple kind2 (upref2 ++ ((du2, z) :: ut)) (rpref2 ++ ((dr + c2, br) :: rt)))
           (W_tuple kind1 (upref1 ++ ((du1, z) :: ut)) (rpref1 ++ ((dr + c1, br) :: rt))) :=
  lex5_lt_of_head_gen w0_tbl c_stage_tbl w1_tbl w2_tbl w3a_tbl w3b_tbl
    kind1 upref1 du1 rpref1 c1 kind2 upref2 du2 rpref2 c2 z ut dr br rt h

@[simp] private def valid_ze0 (ze0 : ℕ) : Bool :=
  ze0 < 20 && ze0 != 3 && ze0 != 9 && ze0 != 16

@[simp] private def valid_rl3 (rl3 : ℕ) : Bool :=
  rl3 < 52 && rl3 % 13 != 3

@[simp] private def valid_u2 (u2 : ℕ) : Bool :=
  u2 == 60 || (u2 < 60 && valid_ze0 (u2 % 20))

private theorem valid_u2_lt (u2 : ℕ) (h : valid_u2 u2 = true) : u2 < 61 := by
  simp only [valid_u2, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

private theorem push_u2_valid_step :
    allLt 61 (fun u2 => allLt 3 (fun d2 => allLt 5 (fun z4 =>
      !valid_u2 u2 || valid_u2 (push_u2 d2 z4 u2)))) = true := by
  decide

private theorem u2_look_valid (ut : List (ℕ × ℕ)) :
    valid_u2 (u2_look ut) = true := by
  induction ut with
  | nil => decide
  | cons p rest ih =>
    rcases p with ⟨d, z⟩
    have hstep := of_allLt3 push_u2_valid_step (valid_u2_lt _ ih) (k2 := min d 2)
      (by omega) (k3 := min z 4) (by omega)
    simp only [ih, Bool.not_true, Bool.false_or] at hstep
    exact hstep

private theorem ze0_of_valid_aux :
    allLt 61 (fun u2 => allLt 5 (fun z4 =>
      !valid_u2 u2 || valid_ze0 (ze0_of z4 u2))) = true := by
  decide

private theorem ze0_of_valid (z : ℕ) (ut : List (ℕ × ℕ)) :
    valid_ze0 (ze0_of (min z 4) (u2_look ut)) = true := by
  have hu := u2_look_valid ut
  have h := of_allLt2 ze0_of_valid_aux (valid_u2_lt _ hu) (k2 := min z 4) (by omega)
  simp only [hu, Bool.not_true, Bool.false_or] at h
  exact h

@[simp] private def valid_ze0_le2 (ze0 : ℕ) : Bool :=
  ze0 == 0 || ze0 == 1 || ze0 == 2 || ze0 == 5

private theorem ze0_of_le2_aux :
    allLt 61 (fun u2 => allLt 3 (fun z4 =>
      valid_ze0_le2 (ze0_of z4 u2))) = true := by
  decide

private theorem ze0_of_le2 (z : ℕ) (ut : List (ℕ × ℕ)) (hz : z ≤ 2) :
    valid_ze0_le2 (ze0_of (min z 4) (u2_look ut)) = true := by
  have hu := u2_look_valid ut
  exact of_allLt2 ze0_of_le2_aux (valid_u2_lt _ hu) (k2 := min z 4) (by omega)

@[simp] private def valid_ze0_le3 (ze0 : ℕ) : Bool :=
  valid_ze0 ze0 && ze0 != 4

private theorem ze0_of_le3_aux :
    allLt 61 (fun u2 => allLt 4 (fun z4 =>
      !valid_u2 u2 || valid_ze0_le3 (ze0_of z4 u2))) = true := by
  decide

private theorem ze0_of_le3 (z : ℕ) (ut : List (ℕ × ℕ)) (hz : z ≤ 3) :
    valid_ze0_le3 (ze0_of (min z 4) (u2_look ut)) = true := by
  have hu := u2_look_valid ut
  have h := of_allLt2 ze0_of_le3_aux (valid_u2_lt _ hu) (k2 := min z 4) (by omega)
  simp only [hu, Bool.not_true, Bool.false_or] at h
  exact h

private theorem valid_ze0_lt (ze0 : ℕ) (h : valid_ze0 ze0 = true) : ze0 < 20 := by
  simp only [valid_ze0, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

private theorem valid_ze0_le2_lt (ze0 : ℕ) (h : valid_ze0_le2 ze0 = true) : ze0 < 6 := by
  simp only [valid_ze0_le2, Bool.or_eq_true, beq_iff_eq] at h
  omega

private theorem valid_ze0_le3_lt (ze0 : ℕ) (h : valid_ze0_le3 ze0 = true) : ze0 < 20 := by
  simp only [valid_ze0_le3, Bool.and_eq_true] at h
  exact valid_ze0_lt ze0 h.1

private theorem valid_rl3_lt (rl3 : ℕ) (h : valid_rl3 rl3 = true) : rl3 < 52 := by
  simp only [valid_rl3, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem push_rl3_valid_step :
    allLt 52 (fun rl3 => allLt 6 (fun d5 => allLt 2 (fun b2 =>
      !valid_rl3 rl3 || valid_rl3 (push_rl3 d5 b2 rl3)))) = true := by
  decide

private theorem rl3_look_valid (rt : List (ℕ × ℕ)) :
    valid_rl3 (rl3_look rt) = true := by
  induction rt with
  | nil => decide
  | cons p rest ih =>
    rcases p with ⟨d, b⟩
    have hstep := of_allLt3 push_rl3_valid_step (valid_rl3_lt _ ih) (k2 := min d 5)
      (by omega) (k3 := b % 2) (by omega)
    simp only [ih, Bool.not_true, Bool.false_or] at hstep
    exact hstep

@[simp] private def family_check (z_bound : ℕ) (z_cond : ℕ → Bool) (r_cond : ℕ → ℕ → Bool)
    (k1 : ℕ) (up1 : List (ℕ × ℕ)) (du1 : ℕ) (rp1 : List (ℕ × ℕ)) (c1 : ℕ)
    (k2 : ℕ) (up2 : List (ℕ × ℕ)) (du2 : ℕ) (rp2 : List (ℕ × ℕ)) (c2 : ℕ) : Bool :=
  allLt z_bound (fun ze0 =>
    !z_cond ze0 ||
    evalNat (zu_head up1 du1 ze0) fun zu1 =>
    evalNat (zu_head up2 du2 ze0) fun zu2 =>
    evalNat (eval_U_head w1_tbl up1 du1 ze0) fun u1_1 =>
    evalNat (eval_U_head w1_tbl up2 du2 ze0) fun u1_2 =>
    evalNat (eval_U_head w2_tbl up1 du1 ze0) fun u2_1 =>
    evalNat (eval_U_head w2_tbl up2 du2 ze0) fun u2_2 =>
    evalNat (eval_U_head w3a_tbl up1 du1 ze0) fun u3a_1 =>
    evalNat (eval_U_head w3a_tbl up2 du2 ze0) fun u3a_2 =>
    evalNat (eval_U_head w3b_tbl up1 du1 ze0) fun u3b_1 =>
    evalNat (eval_U_head w3b_tbl up2 du2 ze0) fun u3b_2 =>
    allLt 6 (fun dr5 =>
      allLt 2 (fun br2 =>
        !r_cond dr5 br2 ||
        evalNat (phi_pure_head k1 up1 du1 rp1 c1 br2) fun p1 =>
        evalNat (phi_pure_head k2 up2 du2 rp2 c2 br2) fun p2 =>
        allLt 52 (fun rl3 =>
          !valid_rl3 rl3 ||
          lex5_head_lt k1 rp1 c1 k2 rp2 c2
            zu1 zu2 u1_1 u1_2 u2_1 u2_2 u3a_1 u3a_2 u3b_1 u3b_2 p1 p2 dr5 br2 rl3))))

private theorem of_family_decide {z_bound : ℕ} {z_cond : ℕ → Bool} {r_cond : ℕ → ℕ → Bool}
    {k1 : ℕ} {up1 : List (ℕ × ℕ)} {du1 : ℕ} {rp1 : List (ℕ × ℕ)} {c1 : ℕ}
    {k2 : ℕ} {up2 : List (ℕ × ℕ)} {du2 : ℕ} {rp2 : List (ℕ × ℕ)} {c2 : ℕ}
    (hdec : family_check z_bound z_cond r_cond k1 up1 du1 rp1 c1 k2 up2 du2 rp2 c2 = true)
    (z : ℕ) (ut : List (ℕ × ℕ)) (dr br : ℕ) (rt : List (ℕ × ℕ))
    (hz_lt : ze0_of (min z 4) (u2_look ut) < z_bound)
    (hz : z_cond (ze0_of (min z 4) (u2_look ut)) = true)
    (hr : r_cond (min dr 5) (br % 2) = true) :
    Lex5LT (W_tuple k2 (up2 ++ ((du2, z) :: ut)) (rp2 ++ ((dr + c2, br) :: rt)))
           (W_tuple k1 (up1 ++ ((du1, z) :: ut)) (rp1 ++ ((dr + c1, br) :: rt))) := by
  apply lex5_lt_of_head
  have h1 := of_allLt hdec hz_lt
  simp only [hz, Bool.not_true, Bool.false_or, evalNat_eq] at h1
  have h2 := of_allLt2 h1 (k1 := min dr 5) (by omega) (k2 := br % 2) (by omega)
  simp only [hr, Bool.not_true, Bool.false_or] at h2
  have hrl := rl3_look_valid rt
  have h3 := of_allLt h2 (valid_rl3_lt _ hrl)
  simp only [hrl, Bool.not_true, Bool.false_or] at h3
  exact h3

private theorem of_family_ze_all {r_cond : ℕ → ℕ → Bool}
    {k1 : ℕ} {up1 : List (ℕ × ℕ)} {du1 : ℕ} {rp1 : List (ℕ × ℕ)} {c1 : ℕ}
    {k2 : ℕ} {up2 : List (ℕ × ℕ)} {du2 : ℕ} {rp2 : List (ℕ × ℕ)} {c2 : ℕ}
    (hdec : family_check 20 valid_ze0 r_cond k1 up1 du1 rp1 c1 k2 up2 du2 rp2 c2 = true)
    (z : ℕ) (ut : List (ℕ × ℕ)) (dr br : ℕ) (rt : List (ℕ × ℕ))
    (hr : r_cond (min dr 5) (br % 2) = true) :
    Lex5LT (W_tuple k2 (up2 ++ ((du2, z) :: ut)) (rp2 ++ ((dr + c2, br) :: rt)))
           (W_tuple k1 (up1 ++ ((du1, z) :: ut)) (rp1 ++ ((dr + c1, br) :: rt))) :=
  have hz := ze0_of_valid z ut
  of_family_decide hdec z ut dr br rt (valid_ze0_lt _ hz) hz hr

private theorem of_family_ze_le2 {r_cond : ℕ → ℕ → Bool}
    {k1 : ℕ} {up1 : List (ℕ × ℕ)} {du1 : ℕ} {rp1 : List (ℕ × ℕ)} {c1 : ℕ}
    {k2 : ℕ} {up2 : List (ℕ × ℕ)} {du2 : ℕ} {rp2 : List (ℕ × ℕ)} {c2 : ℕ}
    (hdec : family_check 6 valid_ze0_le2 r_cond k1 up1 du1 rp1 c1 k2 up2 du2 rp2 c2 = true)
    (z : ℕ) (ut : List (ℕ × ℕ)) (dr br : ℕ) (rt : List (ℕ × ℕ))
    (hz_le : z ≤ 2) (hr : r_cond (min dr 5) (br % 2) = true) :
    Lex5LT (W_tuple k2 (up2 ++ ((du2, z) :: ut)) (rp2 ++ ((dr + c2, br) :: rt)))
           (W_tuple k1 (up1 ++ ((du1, z) :: ut)) (rp1 ++ ((dr + c1, br) :: rt))) :=
  have hz := ze0_of_le2 z ut hz_le
  of_family_decide hdec z ut dr br rt (valid_ze0_le2_lt _ hz) hz hr

private theorem of_family_ze_le3 {r_cond : ℕ → ℕ → Bool}
    {k1 : ℕ} {up1 : List (ℕ × ℕ)} {du1 : ℕ} {rp1 : List (ℕ × ℕ)} {c1 : ℕ}
    {k2 : ℕ} {up2 : List (ℕ × ℕ)} {du2 : ℕ} {rp2 : List (ℕ × ℕ)} {c2 : ℕ}
    (hdec : family_check 20 valid_ze0_le3 r_cond k1 up1 du1 rp1 c1 k2 up2 du2 rp2 c2 = true)
    (z : ℕ) (ut : List (ℕ × ℕ)) (dr br : ℕ) (rt : List (ℕ × ℕ))
    (hz_le : z ≤ 3) (hr : r_cond (min dr 5) (br % 2) = true) :
    Lex5LT (W_tuple k2 (up2 ++ ((du2, z) :: ut)) (rp2 ++ ((dr + c2, br) :: rt)))
           (W_tuple k1 (up1 ++ ((du1, z) :: ut)) (rp1 ++ ((dr + c1, br) :: rt))) :=
  have hz := ze0_of_le3 z ut hz_le
  of_family_decide hdec z ut dr br rt (valid_ze0_le3_lt _ hz) hz hr

@[simp] private def rcond_all (_ _ : ℕ) : Bool := true
@[simp] private def rcond_au (d b : ℕ) : Bool :=
  (d == 0 && b == 0) || (d == 0 && b == 1) || (d == 2 && b == 0)
@[simp] private def rcond_00 (d b : ℕ) : Bool := d == 0 && b == 0
@[simp] private def rcond_00_20 (d b : ℕ) : Bool := (d == 0 || d == 2) && b == 0
@[simp] private def rcond_b1 (d b : ℕ) : Bool := (b == 0 && d < 5) || (b == 1 && d < 3)
@[simp] private def rcond_b2 (d b : ℕ) : Bool := (b == 0 && d < 4) || (b == 1 && d < 2)
@[simp] private def rcond_b1_not10 (d b : ℕ) : Bool := rcond_b1 d b && !(d == 1 && b == 0)
@[simp] private def rcond_b1_not11 (d b : ℕ) : Bool := rcond_b1 d b && !(d == 1 && b == 1)
@[simp] private def rcond_b1_not11_30 (d b : ℕ) : Bool :=
  rcond_b1 d b && !(d == 1 && b == 1) && !(d == 3 && b == 0)
@[simp] private def rcond_b2_not01 (d b : ℕ) : Bool := rcond_b2 d b && !(d == 0 && b == 1)
@[simp] private def rcond_not11 (d b : ℕ) : Bool := !(d == 1 && b == 1)


-- 40 Verified Rule Family Decide Lemmas

private theorem dec_B4B3_1_D5 : family_check 6 valid_ze0_le2 rcond_all 0 [] 0 [(2, 1)] 0 2 [] 0 [(2,
  0)] 1 = true := by decide
private theorem dec_B4B3_1_03_M4 : family_check 6 valid_ze0_le2 rcond_all 0 [(0, 3)] 0 [(2,
  1)] 0 2 [] 0 [(2, 0), (3, 0)] 1 = true := by decide
private theorem dec_B4B3_1_03_03_D5 : family_check 20 valid_ze0_le3 rcond_all 0 [(0, 3),
  (0, 3)] 0 [(2, 1)] 0 2 [] 0 [(2, 0), (3, 0), (3, 0)] 1 = true := by decide
private theorem dec_B4B3_1_03_03_M11 : family_check 20 valid_ze0 rcond_b2_not01 0 [(0, 3), (0, 3),
  (0, 4)] 0 [(2, 1)] 0 0 [(0, 3), (0, 3), (0, 3), (0, 1)] 1 [] 2 = true := by decide
private theorem dec_B4B3_1_03_03_M22 : family_check 20 valid_ze0 rcond_all 0 [(0, 3), (0, 3),
  (0, 4)] 0 [(2, 1), (0, 1)] 0 2 [] 0 [(0, 1), (3, 0), (3, 0), (3, 0), (3, 0)] 1 = true := by decide
private theorem dec_B4B3_1_03_M8 : family_check 20 valid_ze0 rcond_b2 0 [(0, 3),
  (0, 4)] 0 [(2, 1)] 0 0 [(0, 3), (0, 3), (0, 1)] 1 [] 2 = true := by decide
private theorem dec_B4B3_1_M5 : family_check 20 valid_ze0 rcond_b2 0 [(0, 4)] 0 [(2, 1)] 0 0 [(0,
  3), (0, 1)] 1 [] 2 = true := by decide
private theorem dec_B4B3_2_D6B6 : family_check 20 valid_ze0 rcond_b2 0 [] 0 [(3, 1)] 0 0 [(0,
  1)] 1 [] 2 = true := by decide
private theorem dec_B6_1_not10 : family_check 20 valid_ze0 rcond_b1_not10 0 [] 0 [(1, 0)] 0 0 [(0,
  0)] 0 [] 1 = true := by decide
private theorem dec_B6_1_10 : family_check 20 valid_ze0 rcond_all 0 [] 0 [(1, 0),
  (1, 0)] 0 0 [(0, 0)] 0 [(2, 0)] 0 = true := by decide
private theorem dec_B6_2 : family_check 20 valid_ze0 rcond_b1 0 [] 0 [(2, 0)] 0 0 [(0,
  1)] 0 [] 1 = true := by decide
private theorem dec_B6_3_not11 : family_check 20 valid_ze0 rcond_b1_not11 0 [] 0 [(3, 0)] 0 0 [(0,
  2)] 0 [] 1 = true := by decide
private theorem dec_B6_3_11 : family_check 20 valid_ze0 rcond_all 0 [] 0 [(3, 0),
  (1, 1)] 0 0 [(0, 2)] 0 [(2, 1)] 0 = true := by decide
private theorem dec_B6_4_not11 : family_check 20 valid_ze0 rcond_b1_not11 0 [] 0 [(4, 0)] 0 0 [(0,
  3)] 0 [] 1 = true := by decide
private theorem dec_B6_3_11_M4 : family_check 6 valid_ze0_le2 rcond_all 0 [] 0 [(4, 0),
  (1, 1)] 0 2 [] 0 [(2, 0), (3, 0)] 1 = true := by decide
private theorem dec_B6_3_11_M8 : family_check 20 valid_ze0 rcond_b2 0 [(0, 4)] 0 [(4, 0),
  (1, 1)] 0 0 [(0, 3), (0, 3), (0, 1)] 1 [] 2 = true := by decide
private theorem dec_B6_3_11_03_D5 : family_check 6 valid_ze0_le2 rcond_all 0 [(0, 3)] 0 [(4, 0),
  (1, 1)] 0 2 [] 0 [(2, 0), (3, 0), (3, 0)] 1 = true := by decide
private theorem dec_B6_3_11_03_03_M6 : family_check 20 valid_ze0_le3 rcond_all 0 [(0, 3),
  (0, 3)] 0 [(4, 0), (1, 1)] 0 2 [] 0 [(2, 0), (3, 0), (3, 0), (3, 0)] 1 = true := by decide
private theorem dec_B6_3_11_03_03_M12 : family_check 20 valid_ze0 rcond_all 0 [(0, 3), (0, 3),
  (0, 4)] 0 [(4, 0), (1, 1)] 0 0 [(0, 3), (0, 3), (0, 3), (0, 1)] 1 [(4, 0)] 1 = true := by decide
private theorem dec_B6_3_11_03_M11 : family_check 20 valid_ze0 rcond_b2_not01 0 [(0, 3),
  (0, 4)] 0 [(4, 0), (1, 1)] 0 0 [(0, 3), (0, 3), (0, 3), (0, 1)] 1 [] 2 = true := by decide
private theorem dec_B6_3_11_03_M22 : family_check 20 valid_ze0 rcond_all 0 [(0, 3),
  (0, 4)] 0 [(4, 0), (1, 1), (0, 1)] 0 2 [] 0 [(0, 1), (3, 0), (3, 0), (3, 0),
    (3, 0)] 1 = true := by decide
private theorem dec_B6_5 : family_check 20 valid_ze0 rcond_b1 0 [] 0 [(5, 0)] 0 0 [(0,
  4)] 0 [] 1 = true := by decide
private theorem dec_A1 : family_check 20 valid_ze0 rcond_au 2 [(0, 0)] 0 [] 0 2 [] 0 [(0,
  0)] 0 = true := by decide
private theorem dec_A2B3 : family_check 20 valid_ze0 rcond_au 2 [(0,
  1)] 0 [] 0 1 [] 1 [] 1 = true := by decide
private theorem dec_A2B3_D1 : family_check 20 valid_ze0 rcond_au 2 [(0, 1)] 1 [] 0 2 [] 0 [(0,
  1)] 1 = true := by decide
private theorem dec_A3B3_1_D5 : family_check 20 valid_ze0_le3 rcond_au 2 [(0, 3)] 0 [] 0 2 [] 0 [(2,
  0)] 1 = true := by decide
private theorem dec_A3B3_1_M5 : family_check 20 valid_ze0 rcond_00 2 [(0, 3),
  (0, 4)] 0 [] 0 0 [(0, 3), (0, 1)] 1 [] 2 = true := by decide
private theorem dec_A3B3_1_M11 : family_check 20 valid_ze0 rcond_all 2 [(0, 3),
  (0, 4)] 0 [(0, 1)] 0 2 [] 0 [(0, 1), (3, 0), (3, 0)] 1 = true := by decide
private theorem dec_A3B3_1_M6 : family_check 20 valid_ze0 rcond_b1_not11_30 2 [(0, 3),
  (0, 4)] 0 [(2, 0)] 0 0 [(0, 3), (0, 3), (0, 1)] 1 [] 1 = true := by decide
private theorem dec_A3B3_1_M14 : family_check 20 valid_ze0 rcond_all 2 [(0, 3), (0, 4)] 0 [(2, 0),
  (1, 1)] 0 2 [] 0 [(0, 1), (3, 0), (3, 0), (3, 0)] 1 = true := by decide
private theorem dec_A3B3_1_M7 : family_check 20 valid_ze0 rcond_b1_not11_30 2 [(0, 3),
  (0, 4)] 0 [(2, 0), (3, 0)] 0 0 [(0, 3), (0, 3), (0, 3), (0, 1)] 1 [] 1 = true := by decide
private theorem dec_A3B3_1_M18 : family_check 20 valid_ze0 rcond_all 2 [(0, 3), (0, 4)] 0 [(2, 0),
  (3, 0), (1, 1)] 0 2 [] 0 [(0, 1), (3, 0), (3, 0), (3, 0), (3, 0)] 1 = true := by decide
private theorem dec_A3B3_1_M22 : family_check 20 valid_ze0 rcond_all 2 [(0, 3), (0, 4)] 0 [(2, 0),
  (3, 0), (3, 0), (1, 1)] 0 2 [] 0 [(0, 1), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0)] 1 = true := by
    decide
private theorem dec_A3B3_1_M7_30 : family_check 20 valid_ze0 rcond_not11 2 [(0, 3),
  (0, 4)] 0 [(2, 0), (3, 0), (3, 0)] 0 0 [(0, 3), (0, 3), (0, 3), (0, 1)] 1 [(4, 0)] 0 = true := by
    decide
private theorem dec_A3B3_2_D6B6 : family_check 20 valid_ze0 rcond_00_20 2 [(0, 4)] 0 [] 0 0 [(0,
  1)] 1 [] 2 = true := by decide
private theorem dec_A3B3_2_M6 : family_check 20 valid_ze0 rcond_all 2 [(0, 4)] 0 [(0,
  1)] 0 2 [] 0 [(0, 1), (3, 0)] 1 = true := by decide
private theorem dec_D2B1_0 : family_check 20 valid_ze0 rcond_all 1 [(1, 0)] 0 [] 0 1 [] 1 [(0,
  0)] 0 = true := by decide
private theorem dec_D3B1_1_D5 : family_check 20 valid_ze0_le3 rcond_all 1 [(1,
  2)] 0 [] 0 2 [] 0 [(2, 0), (0, 0)] 0 = true := by decide
private theorem dec_D3B1_1_M5 : family_check 20 valid_ze0 rcond_all 1 [(1, 2),
  (0, 4)] 0 [] 0 0 [(0, 3), (0, 1)] 1 [(1, 0)] 0 = true := by decide
private theorem dec_D3B1_2_D6B6 : family_check 20 valid_ze0 rcond_all 1 [(1, 3)] 0 [] 0 0 [(0,
  1)] 1 [(1, 0)] 0 = true := by decide

-- ============================================================================
-- Inner and Outer Induction & Main Theorem (is_stack_cryptid)
-- ============================================================================

private theorem step_A3B3_1_M7_30 (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (R : List (ℕ ×
  ℕ)) :
    (ModeA L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((2, 0) :: (3, 0) :: (3, 0) :: R)) [tm48]⊢⁺
      (ModeB L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) ((4, 0) :: R)) :=
  step_A3B3_1_M7 L d3 z3 U 3 0 R

private theorem ModeA_mod2_2 (L U : List (ℕ × ℕ)) (d1 b1 d2 b2 : ℕ) (R : List (ℕ × ℕ)) :
    ModeA L U ((d1, b1) :: (d2, b2) :: R) = ModeA L U ((d1, b1 % 2) :: (d2, b2 % 2) :: R) := by
  unfold ModeA; rw [encRight_mod2, encRight_cons, encRight_mod2 d2 b2 R, ← encRight_cons]

private theorem ModeB_mod2_2 (L U : List (ℕ × ℕ)) (d1 b1 d2 b2 : ℕ) (R : List (ℕ × ℕ)) :
    ModeB L U ((d1, b1) :: (d2, b2) :: R) = ModeB L U ((d1, b1 % 2) :: (d2, b2 % 2) :: R) := by
  unfold ModeB; rw [encRight_mod2, encRight_cons, encRight_mod2 d2 b2 R, ← encRight_cons]

private theorem ModeA_mod2_3 (L U : List (ℕ × ℕ)) (d1 b1 d2 b2 d3 b3 : ℕ) (R : List (ℕ × ℕ)) :
    ModeA L U ((d1, b1) :: (d2, b2) :: (d3, b3) :: R) =
      ModeA L U ((d1, b1 % 2) :: (d2, b2 % 2) :: (d3, b3 % 2) :: R) := by
  unfold ModeA
  rw [encRight_mod2, encRight_cons, encRight_mod2 d2 b2, encRight_cons, encRight_mod2 d3 b3 R,
      ← encRight_cons, ← encRight_cons]

private theorem ModeA_mod2_4 (L U : List (ℕ × ℕ)) (d1 b1 d2 b2 d3 b3 d4 b4 : ℕ) (R : List (ℕ × ℕ)) :
    ModeA L U ((d1, b1) :: (d2, b2) :: (d3, b3) :: (d4, b4) :: R) =
      ModeA L U ((d1, b1 % 2) :: (d2, b2 % 2) :: (d3, b3 % 2) :: (d4, b4 % 2) :: R) := by
  unfold ModeA
  rw [encRight_mod2, encRight_cons, encRight_mod2 d2 b2, encRight_cons, encRight_mod2 d3 b3,
      encRight_cons, encRight_mod2 d4 b4 R, ← encRight_cons, ← encRight_cons, ← encRight_cons]

private theorem ModeB_mod2_3 (L U : List (ℕ × ℕ)) (d1 b1 d2 b2 d3 b3 : ℕ) (R : List (ℕ × ℕ)) :
    ModeB L U ((d1, b1) :: (d2, b2) :: (d3, b3) :: R) =
      ModeB L U ((d1, b1 % 2) :: (d2, b2 % 2) :: (d3, b3 % 2) :: R) := by
  unfold ModeB
  rw [encRight_mod2, encRight_cons, encRight_mod2 d2 b2, encRight_cons, encRight_mod2 d3 b3 R,
      ← encRight_cons, ← encRight_cons]

private theorem close_ModeA_single_3 (L : List (ℕ × ℕ)) (dr br : ℕ) (rt : List (ℕ × ℕ)) :
    Closes48 (ModeA L [(0, 3)] ((dr, br) :: rt)) :=
  closes_of_plus_closes (step_A3B3_1_D5 L [] dr br rt) (close_ModeA_nil L ((2, 0) :: (dr + 1,
    br) :: rt))

private theorem close_ModeA_single_4 (L : List (ℕ × ℕ)) (dr br : ℕ) (rt : List (ℕ × ℕ)) :
    Closes48 (ModeA L [(0, 4)] ((dr, br) :: rt)) :=
  closes_of_plus_closes (step_A3B3 L 2 [] dr br rt) (close_ModeD_single_2 L 0 ((dr + 1, br) :: rt))

private theorem lex5_ind {P : ℕ × ℕ × ℕ × ℕ × ℕ → Prop}
    (ih : ∀ w, (∀ w', Lex5LT w' w → P w') → P w) (w : ℕ × ℕ × ℕ × ℕ × ℕ) : P w := by
  rcases w with ⟨a, b, c, d, e⟩
  induction a using Nat.strongRecOn generalizing b c d e with
  | ind a iha =>
    induction b using Nat.strongRecOn generalizing c d e with
    | ind b ihb =>
      induction c using Nat.strongRecOn generalizing d e with
      | ind c ihc =>
        induction d using Nat.strongRecOn generalizing e with
        | ind d ihd =>
          induction e using Nat.strongRecOn with
          | ind e ihe =>
            apply ih (a, b, c, d, e)
            rintro ⟨a', b', c', d', e'⟩ hlt
            rcases hlt with ha | ⟨rfl, hb | ⟨rfl, hc | ⟨rfl, hd | ⟨rfl, he⟩⟩⟩⟩
            · exact iha a' ha b' c' d' e'
            · exact ihb b' hb c' d' e'
            · exact ihc c' hc d' e'
            · exact ihd d' hd e'
            · exact ihe e' he

private theorem lex2_ind {P : ℕ × ℕ → Prop}
    (ih : ∀ w,
      (∀ w', (w'.1 < w.1 ∨ (w'.1 = w.1 ∧ w'.2 < w.2)) → P w') → P w) (w : ℕ × ℕ) : P w := by
  rcases w with ⟨a, b⟩
  induction a using Nat.strongRecOn generalizing b with
  | ind a iha =>
    induction b using Nat.strongRecOn with
    | ind b ihb =>
      apply ih (a, b)
      rintro ⟨a', b'⟩ (ha | ⟨rfl, hb⟩)
      · exact iha a' ha b'
      · exact ihb b' hb

private structure OuterIH (L : List (ℕ × ℕ)) (p1 p2 : ℕ) : Prop where
  ih1_A : ∀ U' R', Phi1_A U' R' < p1 → ValidUTail 0 U' → ValidRA R' → Closes48 (ModeA L U' R')
  ih1_B : ∀ U' R', Phi1_B U' R' < p1 → ValidUTail 0 U' → ValidRB R' → Closes48 (ModeB L U' R')
  ih1_D : ∀ U' R', Phi1_D U' R' < p1 → ValidUD U' → R' ≠ [] → Closes48 (ModeD L U' R')
  ih2_A : ∀ U' R',
    Phi1_A U' R' = p1 → Phi2_A U' R' < p2 → ValidUTail 0 U' → ValidRA R' → Closes48 (ModeA L U' R')
  ih2_B : ∀ U' R',
    Phi1_B U' R' = p1 → Phi2_B U' R' < p2 → ValidUTail 0 U' → ValidRB R' → Closes48 (ModeB L U' R')
  ih2_D : ∀ U' R',
    Phi1_D U' R' = p1 → Phi2_D U' R' < p2 → ValidUD U' → R' ≠ [] → Closes48 (ModeD L U' R')

private def InnerProp (L : List (ℕ × ℕ)) (p1 p2 : ℕ) (w : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  (∀ U R,
    w = W_tuple 0 U R → Phi1_B U R = p1 → Phi2_B U R = p2 → ValidUTail 0 U → U ≠ [] → ValidRB R →
      Closes48 (ModeB L U R)) ∧
  (∀ U R,
    w = W_tuple 1 U R → Phi1_D U R = p1 → Phi2_D U R = p2 → ValidUD U → R ≠ [] → Closes48 (ModeD L
      U R)) ∧
  (∀ U R,
    w = W_tuple 2 U R → Phi1_A U R = p1 → Phi2_A U R = p2 → ValidUTail 0 U → ValidRA R → Closes48
      (ModeA L U R))

private structure InnerIH (L : List (ℕ × ℕ)) (p1 p2 : ℕ) (w : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop where
  ihB : ∀ U' R',
    Lex5LT (W_tuple 0 U' R') w → Phi1_B U' R' = p1 → Phi2_B U' R' = p2 → ValidUTail 0 U' → U' ≠ []
      → ValidRB R' → Closes48 (ModeB L U' R')
  ihD : ∀ U' R',
    Lex5LT (W_tuple 1 U' R') w → Phi1_D U' R' = p1 → Phi2_D U' R' = p2 → ValidUD U' → R' ≠ [] →
      Closes48 (ModeD L U' R')
  ihA : ∀ U' R',
    Lex5LT (W_tuple 2 U' R') w → Phi1_A U' R' = p1 → Phi2_A U' R' = p2 → ValidUTail 0 U' → ValidRA
      R' → Closes48 (ModeA L U' R')

private theorem close_B_c1 (L U : List (ℕ × ℕ)) (p1 p2 dr br : ℕ) (rt : List (ℕ × ℕ))
    (oih : OuterIH L p1 p2)
    (hp1 : Phi1_B U ((dr + 1, br) :: rt) = p1)
    (hp2 : Phi2_B U ((dr + 1, br) :: rt) = p2)
    (hU : ValidUTail 0 U)
    (hr : (br % 2 = 0 ∧ dr ≥ 5) ∨ (br % 2 = 1 ∧ dr ≥ 3)) :
    Closes48 (ModeB L U ((dr + 1, br) :: rt)) := by
  rcases rt with _ | ⟨⟨dr2, br2⟩, rt2⟩
  · apply close_ModeB_single_R L U (dr + 1) br hU (by omega)
    · intro U' R' hlt; apply oih.ih1_A U' R' (by omega)
    · intro U' R' hlt; apply oih.ih1_B U' R' (by omega)
    · intro U' R' hlt; apply oih.ih1_D U' R' (by omega)
    · intro U' R' heq hlt; apply oih.ih2_A U' R' (by omega) (by omega)
    · intro U' R' heq hlt; apply oih.ih2_B U' R' (by omega) (by omega)
  · rcases hr with ⟨hb0, hdr⟩ | ⟨hb1, hdr⟩
    · rw [show dr + 1 = (dr - 5) + 6 by omega]
      rw [show dr + 1 = (dr - 5) + 6 by omega] at hp1 hp2
      apply close_ModeB_b0_dge6 L U (dr - 5) br dr2 br2 rt2 hU hb0
      intro U' R' heq hlt; apply oih.ih2_B U' R' (by omega) (by omega)
    · rw [show dr + 1 = (dr - 3) + 4 by omega]
      rw [show dr + 1 = (dr - 3) + 4 by omega] at hp1 hp2
      apply close_ModeB_b1_dge4 L U (dr - 3) br dr2 br2 rt2 hU hb1
      intro U' R' heq hlt; apply oih.ih2_B U' R' (by omega) (by omega)

private theorem close_B_c2 (L U : List (ℕ × ℕ)) (p1 p2 dr br : ℕ) (rt : List (ℕ × ℕ))
    (oih : OuterIH L p1 p2)
    (hp1 : Phi1_B U ((dr + 2, br) :: rt) = p1)
    (hp2 : Phi2_B U ((dr + 2, br) :: rt) = p2)
    (hU : ValidUTail 0 U)
    (hr : (br % 2 = 0 ∧ dr ≥ 4) ∨ (br % 2 = 1 ∧ dr ≥ 2)) :
    Closes48 (ModeB L U ((dr + 2, br) :: rt)) := by
  rw [show dr + 2 = (dr + 1) + 1 by omega]
  rw [show dr + 2 = (dr + 1) + 1 by omega] at hp1 hp2
  apply close_B_c1 L U p1 p2 (dr + 1) br rt oih hp1 hp2 hU
  rcases hr with ⟨hb0, hdr⟩ | ⟨hb1, hdr⟩
  · exact Or.inl ⟨hb0, by omega⟩
  · exact Or.inr ⟨hb1, by omega⟩


private theorem close_B_single (L U : List (ℕ × ℕ)) (p1 p2 d b : ℕ)
    (oih : OuterIH L p1 p2)
    (hp1 : Phi1_B U [(d, b)] = p1)
    (hp2 : Phi2_B U [(d, b)] = p2)
    (hU : ValidUTail 0 U) (hd : d ≥ 1) :
    Closes48 (ModeB L U [(d, b)]) := by
  apply close_ModeB_single_R L U d b hU hd
  · intro U' R' hlt; apply oih.ih1_A U' R' (by omega)
  · intro U' R' hlt; apply oih.ih1_B U' R' (by omega)
  · intro U' R' hlt; apply oih.ih1_D U' R' (by omega)
  · intro U' R' heq hlt; apply oih.ih2_A U' R' (by omega) (by omega)
  · intro U' R' heq hlt; apply oih.ih2_B U' R' (by omega) (by omega)

private theorem rl3_look_pref_mod2_at (rp : List (ℕ × ℕ)) (d b : ℕ) (rt : List (ℕ × ℕ)) (rl3_base :
  ℕ) :
    rl3_look_pref (rp ++ ((d, b % 2) :: rt)) rl3_base = rl3_look_pref (rp ++ ((d,
      b) :: rt)) rl3_base := by
  rw [rl3_look_pref_append, rl3_look_pref_append]
  simp [rl3_look_pref]

private theorem eval_R_pref_mod2_at (w : ℕ → ℕ) (phase : ℕ) (rp : List (ℕ × ℕ)) (d b : ℕ) (rt :
  List (ℕ × ℕ)) (rl3_base : ℕ) :
    eval_R_pref w phase (rp ++ ((d, b % 2) :: rt)) rl3_base = eval_R_pref w phase (rp ++ ((d,
      b) :: rt)) rl3_base := by
  rw [eval_R_pref_append, eval_R_pref_append]
  simp [eval_R_pref, rl3_look_pref]

private theorem mode_caseR_mod2_at (kind : ℕ) (U rp : List (ℕ × ℕ)) (d b : ℕ) (rt : List (ℕ × ℕ)) :
    mode_caseR kind U (rp ++ ((d, b % 2) :: rt)) = mode_caseR kind U (rp ++ ((d, b) :: rt)) := by
  rcases rp with _ | ⟨⟨d0, b0⟩, rp'⟩
  · simp [mode_caseR, mode_from_head_rl3]
  · simp [mode_caseR, mode_from_head_rl3, rl3_look_pref_mod2_at]

private theorem phi_pure_R_mod2_at (rp : List (ℕ × ℕ)) (d b : ℕ) (rt : List (ℕ × ℕ)) :
    phi_pure_R (rp ++ ((d, b % 2) :: rt)) = phi_pure_R (rp ++ ((d, b) :: rt)) := by
  rw [phi_pure_R_append, phi_pure_R_append]
  simp [phi_pure_R]

private theorem W_tuple_mod2_at (kind : ℕ) (U rp : List (ℕ × ℕ)) (d b : ℕ) (rt : List (ℕ × ℕ)) :
    W_tuple kind U (rp ++ ((d, b % 2) :: rt)) = W_tuple kind U (rp ++ ((d, b) :: rt)) := by
  unfold W_tuple W_tuple_gen eval_state eval_R Phi_pure
  rw [mode_caseR_mod2_at, phi_pure_R_mod2_at]
  simp only [eval_R_pref_mod2_at]

private theorem W_tuple_mod2 (kind : ℕ) (U : List (ℕ × ℕ)) (d b : ℕ) (rt : List (ℕ × ℕ)) :
    W_tuple kind U ((d, b % 2) :: rt) = W_tuple kind U ((d, b) :: rt) :=
  W_tuple_mod2_at kind U [] d b rt

private theorem W_tuple_mod2_2 (kind : ℕ) (U : List (ℕ × ℕ)) (d1 b1 d2 b2 : ℕ) (rt : List (ℕ × ℕ)) :
    W_tuple kind U ((d1, b1) :: (d2, b2 % 2) :: rt) = W_tuple kind U ((d1, b1) :: (d2, b2) :: rt) :=
  W_tuple_mod2_at kind U [(d1, b1)] d2 b2 rt

private theorem W_tuple_mod2_3 (kind : ℕ) (U : List (ℕ × ℕ)) (d1 b1 d2 b2 d3 b3 : ℕ) (rt : List (ℕ
  × ℕ)) :
    W_tuple kind U ((d1, b1) :: (d2, b2) :: (d3, b3 % 2) :: rt) = W_tuple kind U ((d1, b1) :: (d2,
      b2) :: (d3, b3) :: rt) :=
  W_tuple_mod2_at kind U [(d1, b1), (d2, b2)] d3 b3 rt

private theorem W_tuple_mod2_4 (kind : ℕ) (U : List (ℕ × ℕ)) (d1 b1 d2 b2 d3 b3 d4 b4 : ℕ) (rt :
  List (ℕ × ℕ)) :
    W_tuple kind U ((d1, b1) :: (d2, b2) :: (d3, b3) :: (d4, b4 % 2) :: rt) = W_tuple kind U ((d1,
      b1) :: (d2, b2) :: (d3, b3) :: (d4, b4) :: rt) :=
  W_tuple_mod2_at kind U [(d1, b1), (d2, b2), (d3, b3)] d4 b4 rt

private theorem inner_step_D (L : List (ℕ × ℕ)) (p1 p2 : ℕ) (w : ℕ × ℕ × ℕ × ℕ × ℕ)
    (oih : OuterIH L p1 p2) (iih : InnerIH L p1 p2 w)
    (U R : List (ℕ × ℕ)) (hw : w = W_tuple 1 U R)
    (hp1 : Phi1_D U R = p1) (hp2 : Phi2_D U R = p2)
    (hU : ValidUD U) (hR : R ≠ []) :
    Closes48 (ModeD L U R) := by
  subst hw
  rcases R with _ | ⟨⟨dr, br⟩, rt⟩
  · exact absurd rfl hR
  rcases U with _ | ⟨⟨d1, z1⟩, ut⟩
  · exact close_ModeD_nil L ((dr, br) :: rt)
  rcases hU with ⟨rfl, hut⟩
  rcases z1 with _ | _ | _ | _ | k
  · -- z1 = 0
    rcases ut with _ | ⟨⟨d2, z2⟩, ut'⟩
    · exact close_ModeD_single_0 L 1 ((dr, br) :: rt)
    · simp only [ValidUTail, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut
      rcases hut with ⟨rfl, hut'⟩
      refine closes_of_plus_closes (step_D2B1 L 0 z2 ut' ((dr, br) :: rt)) ?_
      apply iih.ihD ((1, z2) :: ut') ((0, 0) :: (dr, br) :: rt)
      · simpa using of_family_ze_all dec_D2B1_0 z2 ut' dr br rt rfl
      · simp [Phi1_D, phi1_U, phi1_R] at hp1 ⊢; omega
      · simp [Phi2_D, phi2_U, phi2_R] at hp2 ⊢; omega
      · exact ⟨rfl, hut'⟩
      · simp
  · -- z1 = 1
    rcases ut with _ | ⟨⟨d2, z2⟩, ut'⟩
    · exact close_ModeD_single_1 L 1 ((dr, br) :: rt)
    · simp only [ValidUTail, ↓reduceIte] at hut
      rcases hut with ⟨hd2, hut'⟩
      refine closes_of_plus_closes (step_D3B1 L 0 ((d2, z2) :: ut') ((dr, br) :: rt)) ?_
      have hd2_cases : d2 = 0 ∨ d2 = 1 := by omega
      rcases hd2_cases with rfl | rfl
      · apply close_ModeD_0_0 L ((0, z2) :: ut') ((0, 0) :: (dr, br) :: rt) ⟨rfl, hut'⟩
        · intro U' R' hlt; apply oih.ih1_A U' R'; simp [Phi1_D, phi1_U, phi1_R] at hp1 hlt ⊢; omega
        · intro U' R' hlt; apply oih.ih1_B U' R'; simp [Phi1_D, phi1_U, phi1_R] at hp1 hlt ⊢; omega
        · intro U' R' hlt; apply oih.ih1_D U' R'; simp [Phi1_D, phi1_U, phi1_R] at hp1 hlt ⊢; omega
      · exact close_D_0_0_dpos L 0 z2 ut' ((0, 0) :: (dr, br) :: rt)
  · -- z1 = 2
    rcases ut with _ | ⟨⟨d2, z2⟩, ut'⟩
    · exact close_ModeD_single_2 L 1 ((dr, br) :: rt)
    · simp only [ValidUTail, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut
      rcases hut with ⟨rfl, hut'⟩
      by_cases hz2 : z2 ≤ 3
      · refine closes_of_plus_closes (step_D3B1_1_D5 L ((0, z2) :: ut') ((dr, br) :: rt)) ?_
        apply iih.ihA ((0, z2) :: ut') ((2, 0) :: (0, 0) :: (dr, br) :: rt)
        · simpa using of_family_ze_le3 dec_D3B1_1_D5 z2 ut' dr br rt hz2 rfl
        · simp [Phi1_A, Phi1_D, phi1_U, phi1_R] at hp1 ⊢; omega
        · simp [Phi2_A, Phi2_D, phi2_U, phi2_R] at hp2 ⊢; omega
        · exact ⟨rfl, hut'⟩
        · simp
      · by_cases hz2_4 : z2 = 4
        · subst hz2_4
          rcases ut' with _ | ⟨⟨d3, z3⟩, ut''⟩
          · exact closes_of_plus_closes (step_D3B1_1_D5 L [(0, 4)] ((dr, br) :: rt))
              (close_ModeA_single_4 L 2 0 ((0, 0) :: (dr, br) :: rt))
          · simp only [ValidUTail, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut'
            rcases hut' with ⟨rfl, hut''⟩
            refine closes_of_plus_closes (step_D3B1_1_M5 L 0 z3 ut'' ((dr, br) :: rt)) ?_
            apply iih.ihB ((0, 3) :: (0, 1) :: (1, z3) :: ut'') ((1, 0) :: (dr, br) :: rt)
            · simpa using of_family_ze_all dec_D3B1_1_M5 z3 ut'' dr br rt rfl
            · simp [Phi1_B, Phi1_D, phi1_U, phi1_R] at hp1 ⊢; omega
            · simp [Phi2_B, Phi2_D, phi2_U, phi2_R] at hp2 ⊢; omega
            · simp [ValidUTail, hut'']
            · simp
            · simp
        · refine closes_of_plus_closes (step_D3B1_1_D5 L ((0, z2) :: ut') ((dr, br) :: rt)) ?_
          rw [show z2 = (z2 - 5) + 5 by omega] at hut' hp1 hp2 ⊢
          apply close_ModeA_zge5 L (z2 - 5) ut' 2 0 ((0, 0) :: (dr, br) :: rt) hut'
          intro U' R' heq hlt
          apply oih.ih2_B U' R'
          · simp [Phi1_A, Phi1_D, phi1_U, phi1_R] at hp1 heq ⊢; omega
          · simp [Phi2_A, Phi2_D, phi2_U, phi2_R] at hp2 hlt ⊢; omega
  · -- z1 = 3
    rcases ut with _ | ⟨⟨d2, z2⟩, ut'⟩
    · exact closes_of_plus_closes (step_D3B1 L 2 [] ((dr, br) :: rt))
        (close_ModeD_single_2 L 0 ((0, 0) :: (dr, br) :: rt))
    · simp only [ValidUTail, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut
      rcases hut with ⟨rfl, hut'⟩
      refine closes_of_plus_closes (step_D3B1_2_D6B6 L 0 z2 ut' ((dr, br) :: rt)) ?_
      apply iih.ihB ((0, 1) :: (1, z2) :: ut') ((1, 0) :: (dr, br) :: rt)
      · simpa using of_family_ze_all dec_D3B1_2_D6B6 z2 ut' dr br rt rfl
      · simp [Phi1_B, Phi1_D, phi1_U, phi1_R] at hp1 ⊢; omega
      · simp [Phi2_B, Phi2_D, phi2_U, phi2_R] at hp2 ⊢; omega
      · simp [ValidUTail, hut']
      · simp
      · simp
  · -- z1 = k + 4
    apply close_ModeD_zge4 L k ut ((dr, br) :: rt) hut
    intro U' R' heq hlt
    apply oih.ih2_B U' R'
    · simp [Phi1_D, phi1_U] at hp1 heq ⊢; omega
    · simp [Phi2_D, phi2_U] at hp2 hlt ⊢; omega

private theorem inner_step_A (L : List (ℕ × ℕ)) (p1 p2 : ℕ) (w : ℕ × ℕ × ℕ × ℕ × ℕ)
    (oih : OuterIH L p1 p2) (iih : InnerIH L p1 p2 w)
    (U R : List (ℕ × ℕ)) (hw : w = W_tuple 2 U R)
    (hp1 : Phi1_A U R = p1) (hp2 : Phi2_A U R = p2)
    (hU : ValidUTail 0 U) (hR : ValidRA R) :
    Closes48 (ModeA L U R) := by
  subst hw
  rcases R with _ | ⟨⟨dr, br⟩, rt⟩
  · exact absurd hR id
  rcases U with _ | ⟨⟨d1, z1⟩, ut⟩
  · exact close_ModeA_nil L ((dr, br) :: rt)
  simp only [ValidUTail, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hU
  rcases hU with ⟨rfl, hut⟩
  have hr_au : rcond_au (min dr 5) (br % 2) = true := by
    simp only [ValidRA] at hR
    rcases hR with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> simp [rcond_au, hb]
  rcases z1 with _ | _ | _ | _ | _ | k
  · -- z1 = 0
    rcases ut with _ | ⟨⟨d2, z2⟩, ut'⟩
    · exact close_ModeA_single_0 L 0 ((dr, br) :: rt)
    · simp only [ValidUTail, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut
      rcases hut with ⟨rfl, hut'⟩
      refine closes_of_plus_closes (step_A1 L ((0, z2) :: ut') ((dr, br) :: rt)) ?_
      apply iih.ihA ((0, z2) :: ut') ((0, 0) :: (dr, br) :: rt)
      · simpa using of_family_ze_all dec_A1 z2 ut' dr br rt hr_au
      · simp [Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
      · simp [Phi2_A, phi2_U, phi2_R] at hp2 ⊢; omega
      · exact ⟨rfl, hut'⟩
      · simp
  · -- z1 = 1
    rcases ut with _ | ⟨⟨d2, z2⟩, ut'⟩
    · exact close_ModeA_single_1 L 0 ((dr, br) :: rt)
    · simp only [ValidUTail, ↓reduceIte] at hut
      rcases hut with ⟨hd2, hut'⟩
      have hd2_cases : d2 = 0 ∨ d2 = 1 := by omega
      rcases hd2_cases with rfl | rfl
      · refine closes_of_plus_closes (step_A2B3 L 0 z2 ut' dr br rt) ?_
        apply iih.ihD ((1, z2) :: ut') ((dr + 1, br) :: rt)
        · simpa using of_family_ze_all dec_A2B3 z2 ut' dr br rt hr_au
        · simp [Phi1_D, Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
        · simp [Phi2_D, Phi2_A, phi2_U, phi2_R] at hp2 ⊢; omega
        · exact ⟨rfl, hut'⟩
        · simp
      · refine closes_of_plus_closes (step_A2B3_D1 L 0 z2 ut' dr br rt) ?_
        apply iih.ihA ((0, z2) :: ut') ((0, 1) :: (dr + 1, br) :: rt)
        · simpa using of_family_ze_all dec_A2B3_D1 z2 ut' dr br rt hr_au
        · simp [Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
        · simp [Phi2_A, phi2_U, phi2_R] at hp2 ⊢; omega
        · exact ⟨rfl, hut'⟩
        · simp
  · -- z1 = 2
    rcases ut with _ | ⟨⟨d2, z2⟩, ut'⟩
    · exact close_ModeA_single_2 L 0 ((dr, br) :: rt)
    · simp only [ValidUTail, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut
      rcases hut with ⟨rfl, hut'⟩
      refine closes_of_plus_closes (step_A3B3 L 0 ((0, z2) :: ut') dr br rt) ?_
      apply close_ModeD_0_0 L ((0, z2) :: ut') ((dr + 1, br) :: rt) ⟨rfl, hut'⟩
      · intro U' R' hlt; apply oih.ih1_A U' R'; simp [Phi1_A, Phi1_D, phi1_U, phi1_R] at hp1 hlt ⊢;
          omega
      · intro U' R' hlt; apply oih.ih1_B U' R'; simp [Phi1_A, Phi1_D, phi1_U, phi1_R] at hp1 hlt ⊢;
          omega
      · intro U' R' hlt; apply oih.ih1_D U' R'; simp [Phi1_A, Phi1_D, phi1_U, phi1_R] at hp1 hlt ⊢;
          omega
  · -- z1 = 3
    rcases ut with _ | ⟨⟨d2, z2⟩, ut'⟩
    · exact close_ModeA_single_3 L dr br rt
    · simp only [ValidUTail, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut
      rcases hut with ⟨rfl, hut'⟩
      by_cases hz2 : z2 ≤ 3
      · refine closes_of_plus_closes (step_A3B3_1_D5 L ((0, z2) :: ut') dr br rt) ?_
        apply iih.ihA ((0, z2) :: ut') ((2, 0) :: (dr + 1, br) :: rt)
        · simpa using of_family_ze_le3 dec_A3B3_1_D5 z2 ut' dr br rt hz2 hr_au
        · simp [Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
        · simp [Phi2_A, phi2_U, phi2_R] at hp2 ⊢; omega
        · exact ⟨rfl, hut'⟩
        · simp
      · by_cases hz2_4 : z2 = 4
        · subst hz2_4
          rcases ut' with _ | ⟨⟨d3, z3⟩, ut''⟩
          · exact closes_of_plus_closes (step_A3B3_1_D5 L [(0, 4)] dr br rt)
              (close_ModeA_single_4 L 2 0 ((dr + 1, br) :: rt))
          · simp only [ValidUTail, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut'
            rcases hut' with ⟨rfl, hut''⟩
            simp only [ValidRA] at hR
            rcases hR with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
            · -- dr = 0, br % 2 = 0
              refine closes_of_plus_closes (step_A3B3_1_M5 L 0 z3 ut'' 0 br rt) ?_
              apply iih.ihB ((0, 3) :: (0, 1) :: (1, z3) :: ut'') ((2, br) :: rt)
              · simpa using of_family_ze_all dec_A3B3_1_M5 z3 ut'' 0 br rt (by simp [rcond_00, hb])
              · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
              · simp [Phi2_B, Phi2_A, phi2_U, phi2_R] at hp2 ⊢; omega
              · simp [ValidUTail, hut'']
              · simp
              · simp
            · -- dr = 0, br % 2 = 1
              rw [ModeA_mod2, hb]
              rcases rt with _ | ⟨⟨dr2, br2⟩, rt2⟩
              · refine closes_of_plus_closes (step_A3B3_1_M5 L 0 z3 ut'' 0 1 []) ?_
                have hU_next : ValidUTail 0 ((0, 3) :: (0, 1) :: (1, z3) :: ut'') := by
                  simp [ValidUTail, hut'']
                apply close_ModeB_single_R L ((0, 3) :: (0, 1) :: (1, z3) :: ut'') 2 1 hU_next
                  (by decide)
                · intro U' R' hlt; apply oih.ih1_A U' R';
                    simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 hlt ⊢; omega
                · intro U' R' hlt; apply oih.ih1_B U' R';
                    simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 hlt ⊢; omega
                · intro U' R' hlt; apply oih.ih1_D U' R';
                    simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 hlt ⊢; omega
                · intro U' R' heq hlt; apply oih.ih2_A U' R'
                  · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 heq ⊢; omega
                  · simp [Phi2_B, Phi2_A, phi2_U, phi2_R, hb] at hp2 hlt ⊢; omega
                · intro U' R' heq hlt; apply oih.ih2_B U' R'
                  · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 heq ⊢; omega
                  · simp [Phi2_B, Phi2_A, phi2_U, phi2_R, hb] at hp2 hlt ⊢; omega
              · refine closes_of_plus_closes (step_A3B3_1_M11 L 0 z3 ut'' dr2 br2 rt2) ?_
                apply iih.ihA ((0, z3) :: ut'') ((0, 1) :: (3, 0) :: (3, 0) :: (dr2 + 1,
                  br2) :: rt2)
                ·have hdec := of_family_ze_all dec_A3B3_1_M11 z3 ut'' dr2 br2 rt2 rfl
                 rw [← W_tuple_mod2 2 ((0, 3) :: (0, 4) :: (0, z3) :: ut'') 0 br ((dr2,
                   br2) :: rt2), hb]
                 simpa using hdec
                · simp [Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
                · simp [Phi2_A, phi2_U, phi2_R, hb] at hp2 ⊢; omega
                · exact ⟨rfl, hut''⟩
                · simp
            · -- dr = 2, br % 2 = 0
              rw [ModeA_mod2, hb]
              rcases rt with _ | ⟨⟨dr2, br2⟩, rt2⟩
              · refine closes_of_plus_closes (step_A3B3_1_M5 L 0 z3 ut'' 2 0 []) ?_
                have hU_next : ValidUTail 0 ((0, 3) :: (0, 1) :: (1, z3) :: ut'') := by
                  simp [ValidUTail, hut'']
                apply close_ModeB_single_R L ((0, 3) :: (0, 1) :: (1, z3) :: ut'') 4 0 hU_next
                  (by decide)
                · intro U' R' hlt; apply oih.ih1_A U' R';
                    simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 hlt ⊢; omega
                · intro U' R' hlt; apply oih.ih1_B U' R';
                    simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 hlt ⊢; omega
                · intro U' R' hlt; apply oih.ih1_D U' R';
                    simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 hlt ⊢; omega
                · intro U' R' heq hlt; apply oih.ih2_A U' R'
                  · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 heq ⊢; omega
                  · simp [Phi2_B, Phi2_A, phi2_U, phi2_R, hb] at hp2 hlt ⊢; omega
                · intro U' R' heq hlt; apply oih.ih2_B U' R'
                  · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 heq ⊢; omega
                  · simp [Phi2_B, Phi2_A, phi2_U, phi2_R, hb] at hp2 hlt ⊢; omega
              · have hU_m6 : ValidUTail 0 ((0, 3) :: (0, 3) :: (0, 1) :: (1, z3) :: ut'') := by
                  simp [ValidUTail, hut'']
                by_cases h_out2 : (br2 % 2 = 0 ∧ dr2 ≥ 5) ∨ (br2 % 2 = 1 ∧ dr2 ≥ 3)
                · refine closes_of_plus_closes (step_A3B3_1_M6 L 0 z3 ut'' dr2 br2 rt2) ?_
                  apply close_B_c1 L ((0, 3) :: (0, 3) :: (0, 1) :: (1,
                    z3) :: ut'') p1 p2 dr2 br2 rt2 oih
                  · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
                  · simp [Phi2_B, Phi2_A, phi2_U, phi2_R, hb] at hp2 ⊢; omega
                  · exact hU_m6
                  · exact h_out2
                · by_cases h_11 : dr2 = 1 ∧ br2 % 2 = 1
                  · rcases h_11 with ⟨rfl, hb2⟩
                    rw [ModeA_mod2_2, hb2]
                    rcases rt2 with _ | ⟨⟨dr3, br3⟩, rt3⟩
                    · refine closes_of_plus_closes (step_A3B3_1_M6 L 0 z3 ut'' 1 1 []) ?_
                      apply close_B_single L ((0, 3) :: (0, 3) :: (0, 1) :: (1,
                        z3) :: ut'') p1 p2 2 1 oih
                      · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
                      · simp [Phi2_B, Phi2_A, phi2_U, phi2_R, hb, hb2] at hp2 ⊢; omega
                      · exact hU_m6
                      · decide
                    · refine closes_of_plus_closes (step_A3B3_1_M14 L 0 z3 ut'' dr3 br3 rt3) ?_
                      apply iih.ihA ((0, z3) :: ut'') ((0, 1) :: (3, 0) :: (3, 0) :: (3,
                        0) :: (dr3 + 1, br3) :: rt3)
                      · rw [← W_tuple_mod2 2 ((0, 3) :: (0, 4) :: (0, z3) :: ut'') 2 br ((1,
                          br2) :: (dr3, br3) :: rt3), hb,
                            ← W_tuple_mod2_2 2 ((0, 3) :: (0, 4) :: (0,
                              z3) :: ut'') 2 0 1 br2 ((dr3, br3) :: rt3), hb2]
                        simpa using of_family_ze_all dec_A3B3_1_M14 z3 ut'' dr3 br3 rt3 rfl
                      · simp [Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
                      · simp [Phi2_A, phi2_U, phi2_R, hb, hb2] at hp2 ⊢; omega
                      · exact ⟨rfl, hut''⟩
                      · simp
                  · by_cases h_30 : dr2 = 3 ∧ br2 % 2 = 0
                    · rcases h_30 with ⟨rfl, hb2⟩
                      rw [ModeA_mod2_2, hb2]
                      rcases rt2 with _ | ⟨⟨dr3, br3⟩, rt3⟩
                      · refine closes_of_plus_closes (step_A3B3_1_M6 L 0 z3 ut'' 3 0 []) ?_
                        apply close_B_single L ((0, 3) :: (0, 3) :: (0, 1) :: (1,
                          z3) :: ut'') p1 p2 4 0 oih
                        · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
                        · simp [Phi2_B, Phi2_A, phi2_U, phi2_R, hb, hb2] at hp2 ⊢; omega
                        · exact hU_m6
                        · decide
                      · have hU_m7 : ValidUTail 0 ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (1,
                          z3) :: ut'') := by simp [ValidUTail, hut'']
                        by_cases h_out3 : (br3 % 2 = 0 ∧ dr3 ≥ 5) ∨ (br3 % 2 = 1 ∧ dr3 ≥ 3)
                        · refine closes_of_plus_closes (step_A3B3_1_M7 L 0 z3 ut'' dr3 br3 rt3) ?_
                          apply close_B_c1 L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (1,
                            z3) :: ut'') p1 p2 dr3 br3 rt3 oih
                          · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
                          · simp [Phi2_B, Phi2_A, phi2_U, phi2_R, hb, hb2] at hp2 ⊢; omega
                          · exact hU_m7
                          · exact h_out3
                        · by_cases h3_11 : dr3 = 1 ∧ br3 % 2 = 1
                          · rcases h3_11 with ⟨rfl, hb3⟩
                            rw [ModeA_mod2_3, hb3]
                            rcases rt3 with _ | ⟨⟨dr4, br4⟩, rt4⟩
                            · refine closes_of_plus_closes (step_A3B3_1_M7 L 0 z3 ut'' 1 1 []) ?_
                              apply close_B_single L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (1,
                                z3) :: ut'') p1 p2 2 1 oih
                              · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
                              · simp [Phi2_B, Phi2_A, phi2_U, phi2_R, hb, hb2, hb3] at hp2 ⊢; omega
                              · exact hU_m7
                              · decide
                            · refine closes_of_plus_closes (step_A3B3_1_M18 L 0 z3 ut'' dr4 br4
                                rt4) ?_
                              apply iih.ihA ((0, z3) :: ut'') ((0, 1) :: (3, 0) :: (3, 0) :: (3,
                                0) :: (3, 0) :: (dr4 + 1, br4) :: rt4)
                              · rw [← W_tuple_mod2 2 ((0, 3) :: (0, 4) :: (0, z3) :: ut'') 2 br ((3,
                                  br2) :: (1, br3) :: (dr4, br4) :: rt4), hb,
                                    ← W_tuple_mod2_2 2 ((0, 3) :: (0, 4) :: (0,
                                      z3) :: ut'') 2 0 3 br2 ((1, br3) :: (dr4, br4) :: rt4), hb2,
                                    ← W_tuple_mod2_3 2 ((0, 3) :: (0, 4) :: (0,
                                      z3) :: ut'') 2 0 3 0 1 br3 ((dr4, br4) :: rt4), hb3]
                                simpa using of_family_ze_all dec_A3B3_1_M18 z3 ut'' dr4 br4 rt4 rfl
                              · simp [Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
                              · simp [Phi2_A, phi2_U, phi2_R, hb, hb2, hb3] at hp2 ⊢; omega
                              · exact ⟨rfl, hut''⟩
                              · simp
                          · by_cases h3_30 : dr3 = 3 ∧ br3 % 2 = 0
                            · rcases h3_30 with ⟨rfl, hb3⟩
                              rw [ModeA_mod2_3, hb3]
                              rcases rt3 with _ | ⟨⟨dr4, br4⟩, rt4⟩
                              · refine closes_of_plus_closes (step_A3B3_1_M7 L 0 z3 ut'' 3 0 []) ?_
                                apply close_B_single L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (1,
                                  z3) :: ut'') p1 p2 4 0 oih
                                · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
                                · simp [Phi2_B, Phi2_A, phi2_U, phi2_R, hb, hb2, hb3] at hp2 ⊢;
                                    omega
                                · exact hU_m7
                                · decide
                              · by_cases h4_11 : dr4 = 1 ∧ br4 % 2 = 1
                                · rcases h4_11 with ⟨rfl, hb4⟩
                                  rw [ModeA_mod2_4, hb4]
                                  rcases rt4 with _ | ⟨⟨dr5, br5⟩, rt5⟩
                                  · refine closes_of_plus_closes
                                      (stepPlus_trans (step_A3B3_1_M7 L 0 z3 ut'' 3 0 [(1, 1)])
                                        (step_B6 L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (1,
                                          z3) :: ut'') 3 1 1 [])) ?_
                                    apply close_B_single L ((0, 3) :: (0, 3) :: (0, 3) :: (0,
                                      3) :: (0, 1) :: (1, z3) :: ut'') p1 p2 2 1 oih
                                    · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
                                    · simp [Phi2_B, Phi2_A, phi2_U, phi2_R, hb, hb2,
                                        hb3, hb4] at hp2 ⊢; omega
                                    · simp [ValidUTail, hut'']
                                    · decide
                                  · refine closes_of_plus_closes (step_A3B3_1_M22 L 0 z3 ut'' dr5
                                      br5 rt5) ?_
                                    apply iih.ihA ((0, z3) :: ut'') ((0, 1) :: (3, 0) :: (3,
                                      0) :: (3, 0) :: (3, 0) :: (3, 0) :: (dr5 + 1, br5) :: rt5)
                                    · rw [← W_tuple_mod2 2 ((0, 3) :: (0, 4) :: (0,
                                        z3) :: ut'') 2 br ((3, br2) :: (3, br3) :: (1, br4) :: (dr5,
                                          br5) :: rt5), hb,
                                          ← W_tuple_mod2_2 2 ((0, 3) :: (0, 4) :: (0,
                                            z3) :: ut'') 2 0 3 br2 ((3, br3) :: (1, br4) :: (dr5,
                                              br5) :: rt5), hb2,
                                          ← W_tuple_mod2_3 2 ((0, 3) :: (0, 4) :: (0,
                                            z3) :: ut'') 2 0 3 0 3 br3 ((1, br4) :: (dr5,
                                              br5) :: rt5), hb3,
                                          ← W_tuple_mod2_4 2 ((0, 3) :: (0, 4) :: (0,
                                            z3) :: ut'') 2 0 3 0 3 0 1 br4 ((dr5, br5) :: rt5), hb4]
                                      simpa using of_family_ze_all dec_A3B3_1_M22 z3 ut'' dr5 br5
                                        rt5 rfl
                                    · simp [Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
                                    · simp [Phi2_A, phi2_U, phi2_R, hb, hb2, hb3, hb4] at hp2 ⊢;
                                        omega
                                    · exact ⟨rfl, hut''⟩
                                    · simp
                                · refine closes_of_plus_closes (step_A3B3_1_M7_30 L 0 z3 ut'' ((dr4,
                                    br4) :: rt4)) ?_
                                  apply iih.ihB ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (1,
                                    z3) :: ut'') ((4, 0) :: (dr4, br4) :: rt4)
                                  · rw [← W_tuple_mod2 2 ((0, 3) :: (0, 4) :: (0,
                                      z3) :: ut'') 2 br ((3, br2) :: (3, br3) :: (dr4, br4) :: rt4),
                                        hb,
                                        ← W_tuple_mod2_2 2 ((0, 3) :: (0, 4) :: (0,
                                          z3) :: ut'') 2 0 3 br2 ((3, br3) :: (dr4, br4) :: rt4),
                                            hb2,
                                        ← W_tuple_mod2_3 2 ((0, 3) :: (0, 4) :: (0,
                                          z3) :: ut'') 2 0 3 0 3 br3 ((dr4, br4) :: rt4), hb3]
                                    have hr4 : rcond_not11 (min dr4 5) (br4 % 2) = true := by
                                      simp [rcond_not11]; omega
                                    simpa using of_family_ze_all dec_A3B3_1_M7_30 z3 ut'' dr4 br4
                                      rt4 hr4
                                  · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
                                  · simp [Phi2_B, Phi2_A, phi2_U, phi2_R, hb, hb2, hb3] at hp2 ⊢;
                                      omega
                                  · exact hU_m7
                                  · simp
                                  · simp
                            · refine closes_of_plus_closes (step_A3B3_1_M7 L 0 z3 ut'' dr3 br3 rt3)
                                ?_
                              apply iih.ihB ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (1,
                                z3) :: ut'') ((dr3 + 1, br3) :: rt3)
                              · rw [← W_tuple_mod2 2 ((0, 3) :: (0, 4) :: (0, z3) :: ut'') 2 br ((3,
                                  br2) :: (dr3, br3) :: rt3), hb,
                                    ← W_tuple_mod2_2 2 ((0, 3) :: (0, 4) :: (0,
                                      z3) :: ut'') 2 0 3 br2 ((dr3, br3) :: rt3), hb2]
                                have hr3 : rcond_b1_not11_30 (min dr3 5) (br3 % 2) = true := by
                                  simp [rcond_b1_not11_30, rcond_b1]; omega
                                simpa using of_family_ze_all dec_A3B3_1_M7 z3 ut'' dr3 br3 rt3 hr3
                              · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
                              · simp [Phi2_B, Phi2_A, phi2_U, phi2_R, hb, hb2] at hp2 ⊢; omega
                              · exact hU_m7
                              · simp
                              · simp
                    · refine closes_of_plus_closes (step_A3B3_1_M6 L 0 z3 ut'' dr2 br2 rt2) ?_
                      apply iih.ihB ((0, 3) :: (0, 3) :: (0, 1) :: (1, z3) :: ut'') ((dr2 + 1,
                        br2) :: rt2)
                      · rw [← W_tuple_mod2 2 ((0, 3) :: (0, 4) :: (0, z3) :: ut'') 2 br ((dr2,
                          br2) :: rt2), hb]
                        have hr2 : rcond_b1_not11_30 (min dr2 5) (br2 % 2) = true := by
                          simp [rcond_b1_not11_30, rcond_b1]; omega
                        simpa using of_family_ze_all dec_A3B3_1_M6 z3 ut'' dr2 br2 rt2 hr2
                      · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
                      · simp [Phi2_B, Phi2_A, phi2_U, phi2_R, hb] at hp2 ⊢; omega
                      · exact hU_m6
                      · simp
                      · simp
        · refine closes_of_plus_closes (step_A3B3_1_D5 L ((0, z2) :: ut') dr br rt) ?_
          rw [show z2 = (z2 - 5) + 5 by omega] at hut' hp1 hp2 ⊢
          apply close_ModeA_zge5 L (z2 - 5) ut' 2 0 ((dr + 1, br) :: rt) hut'
          intro U' R' heq hlt
          apply oih.ih2_B U' R'
          · simp [Phi1_A, phi1_U, phi1_R] at hp1 heq ⊢; omega
          · simp [Phi2_A, phi2_U, phi2_R] at hp2 hlt ⊢; omega
  · -- z1 = 4
    rcases ut with _ | ⟨⟨d2, z2⟩, ut'⟩
    · exact close_ModeA_single_4 L dr br rt
    · simp only [ValidUTail, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut
      rcases hut with ⟨rfl, hut'⟩
      simp only [ValidRA] at hR
      rcases hR with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · -- dr = 0, br % 2 = 0
        refine closes_of_plus_closes (step_A3B3_2_D6B6 L 0 z2 ut' 0 br rt) ?_
        apply iih.ihB ((0, 1) :: (1, z2) :: ut') ((2, br) :: rt)
        · simpa using of_family_ze_all dec_A3B3_2_D6B6 z2 ut' 0 br rt (by simp [rcond_00_20, hb])
        · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
        · simp [Phi2_B, Phi2_A, phi2_U, phi2_R] at hp2 ⊢; omega
        · simp [ValidUTail, hut']
        · simp
        · simp
      · -- dr = 0, br % 2 = 1
        rw [ModeA_mod2, hb]
        rcases rt with _ | ⟨⟨dr2, br2⟩, rt2⟩
        · refine closes_of_plus_closes (step_A3B3_2_D6B6 L 0 z2 ut' 0 1 []) ?_
          have hU_next : ValidUTail 0 ((0, 1) :: (1, z2) :: ut') := by simp [ValidUTail, hut']
          apply close_ModeB_single_R L ((0, 1) :: (1, z2) :: ut') 2 1 hU_next (by decide)
          · intro U' R' hlt; apply oih.ih1_A U' R';
              simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 hlt ⊢; omega
          · intro U' R' hlt; apply oih.ih1_B U' R';
              simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 hlt ⊢; omega
          · intro U' R' hlt; apply oih.ih1_D U' R';
              simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 hlt ⊢; omega
          · intro U' R' heq hlt; apply oih.ih2_A U' R'
            · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 heq ⊢; omega
            · simp [Phi2_B, Phi2_A, phi2_U, phi2_R, hb] at hp2 hlt ⊢; omega
          · intro U' R' heq hlt; apply oih.ih2_B U' R'
            · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 heq ⊢; omega
            · simp [Phi2_B, Phi2_A, phi2_U, phi2_R, hb] at hp2 hlt ⊢; omega
        · refine closes_of_plus_closes (step_A3B3_2_M6 L 0 z2 ut' dr2 br2 rt2) ?_
          apply iih.ihA ((0, z2) :: ut') ((0, 1) :: (3, 0) :: (dr2 + 1, br2) :: rt2)
          · rw [← W_tuple_mod2 2 ((0, 4) :: (0, z2) :: ut') 0 br ((dr2, br2) :: rt2), hb]
            simpa using of_family_ze_all dec_A3B3_2_M6 z2 ut' dr2 br2 rt2 rfl
          · simp [Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
          · simp [Phi2_A, phi2_U, phi2_R, hb] at hp2 ⊢; omega
          · exact ⟨rfl, hut'⟩
          · simp
      · -- dr = 2, br % 2 = 0
        refine closes_of_plus_closes (step_A3B3_2_D6B6 L 0 z2 ut' 2 br rt) ?_
        apply iih.ihB ((0, 1) :: (1, z2) :: ut') ((4, br) :: rt)
        · simpa using of_family_ze_all dec_A3B3_2_D6B6 z2 ut' 2 br rt (by simp [rcond_00_20, hb])
        · simp [Phi1_B, Phi1_A, phi1_U, phi1_R] at hp1 ⊢; omega
        · simp [Phi2_B, Phi2_A, phi2_U, phi2_R] at hp2 ⊢; omega
        · simp [ValidUTail, hut']
        · simp
        · simp
  · -- z1 = k + 5
    apply close_ModeA_zge5 L k ut dr br rt hut
    intro U' R' heq hlt
    apply oih.ih2_B U' R'
    · simp [Phi1_A, phi1_U] at hp1 heq ⊢; omega
    · simp [Phi2_A, phi2_U] at hp2 hlt ⊢; omega

private theorem inner_step_B (L : List (ℕ × ℕ)) (p1 p2 : ℕ) (w : ℕ × ℕ × ℕ × ℕ × ℕ)
    (oih : OuterIH L p1 p2) (iih : InnerIH L p1 p2 w)
    (U R : List (ℕ × ℕ)) (hw : w = W_tuple 0 U R)
    (hp1 : Phi1_B U R = p1) (hp2 : Phi2_B U R = p2)
    (hU : ValidUTail 0 U) (hU_ne : U ≠ []) (hR : ValidRB R) :
    Closes48 (ModeB L U R) := by
  subst hw
  rcases U with _ | ⟨⟨du1, z⟩, ut⟩
  · exact absurd rfl hU_ne
  simp only [ValidUTail, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hU
  rcases hU with ⟨rfl, hut⟩
  rcases R with _ | ⟨⟨d1, b1⟩, rt⟩
  · exact absurd hR id
  simp only [ValidRB] at hR
  rcases rt with _ | ⟨⟨d2, b2⟩, rt2⟩
  · apply close_ModeB_single_R L ((0, z) :: ut) d1 b1 ⟨rfl, hut⟩ hR
    · intro U' R' hlt; apply oih.ih1_A U' R' (by omega)
    · intro U' R' hlt; apply oih.ih1_B U' R' (by omega)
    · intro U' R' hlt; apply oih.ih1_D U' R' (by omega)
    · intro U' R' heq hlt; apply oih.ih2_A U' R' (by omega) (by omega)
    · intro U' R' heq hlt; apply oih.ih2_B U' R' (by omega) (by omega)
  · have hb1_cases : b1 % 2 = 1 ∨ b1 % 2 = 0 := by omega
    rcases hb1_cases with hb1 | hb1
    · -- b1 % 2 = 1
      rw [ModeB_mod2, hb1]
      rcases d1 with _ | _ | _ | _ | k
      · omega
      · -- d1 = 1
        refine closes_of_plus_closes (step_B4B3 L ((0, z) :: ut) 0 d2 b2 rt2) ?_
        apply close_ModeD_0_0 L ((0, z) :: ut) ((d2 + 1, b2) :: rt2) ⟨rfl, hut⟩
        · intro U' R' hlt; apply oih.ih1_A U' R';
            simp [Phi1_B, Phi1_D, phi1_U, phi1_R] at hp1 hlt ⊢; omega
        · intro U' R' hlt; apply oih.ih1_B U' R';
            simp [Phi1_B, Phi1_D, phi1_U, phi1_R] at hp1 hlt ⊢; omega
        · intro U' R' hlt; apply oih.ih1_D U' R';
            simp [Phi1_B, Phi1_D, phi1_U, phi1_R] at hp1 hlt ⊢; omega
      · -- d1 = 2
        by_cases hz : z ≤ 2
        · refine closes_of_plus_closes (step_B4B3_1_D5 L ((0, z) :: ut) d2 b2 rt2) ?_
          apply iih.ihA ((0, z) :: ut) ((2, 0) :: (d2 + 1, b2) :: rt2)
          · rw [← W_tuple_mod2 0 ((0, z) :: ut) 2 b1 ((d2, b2) :: rt2), hb1]
            simpa using of_family_ze_le2 dec_B4B3_1_D5 z ut d2 b2 rt2 hz rfl
          · simp [Phi1_A, Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
          · simp [Phi2_A, Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
          · exact ⟨rfl, hut⟩
          · simp
        · by_cases hz3 : z = 3
          · subst hz3
            rcases ut with _ | ⟨⟨du2, z2⟩, ut2⟩
            · exact closes_of_plus_closes (step_B4B3_1_03_M4 L [] d2 b2 rt2)
                (close_ModeA_nil L ((2, 0) :: (3, 0) :: (d2 + 1, b2) :: rt2))
            · simp only [ValidUTail, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut
              rcases hut with ⟨rfl, hut2⟩
              by_cases hz2 : z2 ≤ 2
              · refine closes_of_plus_closes (step_B4B3_1_03_M4 L ((0, z2) :: ut2) d2 b2 rt2) ?_
                apply iih.ihA ((0, z2) :: ut2) ((2, 0) :: (3, 0) :: (d2 + 1, b2) :: rt2)
                · rw [← W_tuple_mod2 0 ((0, 3) :: (0, z2) :: ut2) 2 b1 ((d2, b2) :: rt2), hb1]
                  simpa using of_family_ze_le2 dec_B4B3_1_03_M4 z2 ut2 d2 b2 rt2 hz2 rfl
                · simp [Phi1_A, Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                · simp [Phi2_A, Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
                · exact ⟨rfl, hut2⟩
                · simp
              · by_cases hz2_3 : z2 = 3
                · subst hz2_3
                  rcases ut2 with _ | ⟨⟨du3, z3⟩, ut3⟩
                  · exact closes_of_plus_closes (step_B4B3_1_03_03_D5 L [] d2 b2 rt2)
                      (close_ModeA_nil L ((2, 0) :: (3, 0) :: (3, 0) :: (d2 + 1, b2) :: rt2))
                  · simp only [ValidUTail, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut2
                    rcases hut2 with ⟨rfl, hut3⟩
                    by_cases hz3_le : z3 ≤ 3
                    · refine closes_of_plus_closes (step_B4B3_1_03_03_D5 L ((0,
                        z3) :: ut3) d2 b2 rt2) ?_
                      apply iih.ihA ((0, z3) :: ut3) ((2, 0) :: (3, 0) :: (3, 0) :: (d2 + 1,
                        b2) :: rt2)
                      · rw [← W_tuple_mod2 0 ((0, 3) :: (0, 3) :: (0, z3) :: ut3) 2 b1 ((d2,
                          b2) :: rt2), hb1]
                        simpa using of_family_ze_le3 dec_B4B3_1_03_03_D5 z3 ut3 d2 b2 rt2 hz3_le rfl
                      · simp [Phi1_A, Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                      · simp [Phi2_A, Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
                      · exact ⟨rfl, hut3⟩
                      · simp
                    · by_cases hz3_4 : z3 = 4
                      · subst hz3_4
                        rcases ut3 with _ | ⟨⟨du4, z4⟩, ut4⟩
                        · exact closes_of_plus_closes (step_B4B3_1_03_03_D5 L [(0, 4)] d2 b2 rt2)
                            (close_ModeA_single_4 L 2 0 ((3, 0) :: (3, 0) :: (d2 + 1, b2) :: rt2))
                        · simp only [ValidUTail, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut3
                          rcases hut3 with ⟨rfl, hut4⟩
                          have hU_m11 : ValidUTail 0 ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (1,
                            z4) :: ut4) := by simp [ValidUTail, hut4]
                          by_cases h_out2 : (b2 % 2 = 0 ∧ d2 ≥ 4) ∨ (b2 % 2 = 1 ∧ d2 ≥ 2)
                          · refine closes_of_plus_closes (step_B4B3_1_03_03_M11 L 0 z4 ut4 d2 b2
                              rt2) ?_
                            apply close_B_c2 L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (1,
                              z4) :: ut4) p1 p2 d2 b2 rt2 oih
                            · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                            · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
                            · exact hU_m11
                            · exact h_out2
                          · by_cases h_01 : d2 = 0 ∧ b2 % 2 = 1
                            · rcases h_01 with ⟨rfl, hb2⟩
                              rw [ModeB_mod2_2, hb2]
                              rcases rt2 with _ | ⟨⟨d3, b3⟩, rt3⟩
                              · refine closes_of_plus_closes (step_B4B3_1_03_03_M11 L 0 z4 ut4 0 1
                                  []) ?_
                                apply close_B_single L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (1,
                                  z4) :: ut4) p1 p2 2 1 oih
                                · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                                · simp [Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 ⊢; omega
                                · exact hU_m11
                                · decide
                              · refine closes_of_plus_closes (step_B4B3_1_03_03_M22 L 0 z4 ut4 d3
                                  b3 rt3) ?_
                                apply iih.ihA ((0, z4) :: ut4) ((0, 1) :: (3, 0) :: (3, 0) :: (3,
                                  0) :: (3, 0) :: (d3 + 1, b3) :: rt3)
                                · rw [← W_tuple_mod2 0 ((0, 3) :: (0, 3) :: (0, 4) :: (0,
                                    z4) :: ut4) 2 b1 ((0, b2) :: (d3, b3) :: rt3), hb1,
                                      ← W_tuple_mod2_2 0 ((0, 3) :: (0, 3) :: (0, 4) :: (0,
                                        z4) :: ut4) 2 1 0 b2 ((d3, b3) :: rt3), hb2]
                                  simpa using of_family_ze_all dec_B4B3_1_03_03_M22 z4 ut4 d3 b3
                                    rt3 rfl
                                · simp [Phi1_A, Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                                · simp [Phi2_A, Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 ⊢; omega
                                · exact ⟨rfl, hut4⟩
                                · simp
                            · refine closes_of_plus_closes (step_B4B3_1_03_03_M11 L 0 z4 ut4 d2 b2
                                rt2) ?_
                              apply iih.ihB ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (1,
                                z4) :: ut4) ((d2 + 2, b2) :: rt2)
                              · rw [← W_tuple_mod2 0 ((0, 3) :: (0, 3) :: (0, 4) :: (0,
                                  z4) :: ut4) 2 b1 ((d2, b2) :: rt2), hb1]
                                have hr2 : rcond_b2_not01 (min d2 5) (b2 % 2) = true := by
                                  simp [rcond_b2_not01, rcond_b2]; omega
                                simpa using of_family_ze_all dec_B4B3_1_03_03_M11 z4 ut4 d2 b2 rt2
                                  hr2
                              · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                              · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
                              · exact hU_m11
                              · simp
                              · simp
                      · refine closes_of_plus_closes (step_B4B3_1_03_03_D5 L ((0,
                          z3) :: ut3) d2 b2 rt2) ?_
                        rw [show z3 = (z3 - 5) + 5 by omega] at hut3 hp1 hp2 ⊢
                        apply close_ModeA_zge5 L (z3 - 5) ut3 2 0 ((3, 0) :: (3, 0) :: (d2 + 1,
                          b2) :: rt2) hut3
                        intro U' R' heq hlt; apply oih.ih2_B U' R'
                        · simp [Phi1_A, Phi1_B, phi1_U, phi1_R] at hp1 heq ⊢; omega
                        · simp [Phi2_A, Phi2_B, phi2_U, phi2_R, hb1] at hp2 hlt ⊢; omega
                · by_cases hz2_4 : z2 = 4
                  · subst hz2_4
                    rcases ut2 with _ | ⟨⟨du3, z3⟩, ut3⟩
                    · exact closes_of_plus_closes (step_B4B3_1_03_M4 L [(0, 4)] d2 b2 rt2)
                        (close_ModeA_single_4 L 2 0 ((3, 0) :: (d2 + 1, b2) :: rt2))
                    · simp only [ValidUTail, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut2
                      rcases hut2 with ⟨rfl, hut3⟩
                      have hU_m8 : ValidUTail 0 ((0, 3) :: (0, 3) :: (0, 1) :: (1, z3) :: ut3) := by
                        simp [ValidUTail, hut3]
                      by_cases h_out2 : (b2 % 2 = 0 ∧ d2 ≥ 4) ∨ (b2 % 2 = 1 ∧ d2 ≥ 2)
                      · refine closes_of_plus_closes (step_B4B3_1_03_M8 L 0 z3 ut3 d2 b2 rt2) ?_
                        apply close_B_c2 L ((0, 3) :: (0, 3) :: (0, 1) :: (1,
                          z3) :: ut3) p1 p2 d2 b2 rt2 oih
                        · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                        · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
                        · exact hU_m8
                        · exact h_out2
                      · refine closes_of_plus_closes (step_B4B3_1_03_M8 L 0 z3 ut3 d2 b2 rt2) ?_
                        apply iih.ihB ((0, 3) :: (0, 3) :: (0, 1) :: (1, z3) :: ut3) ((d2 + 2,
                          b2) :: rt2)
                        · rw [← W_tuple_mod2 0 ((0, 3) :: (0, 4) :: (0, z3) :: ut3) 2 b1 ((d2,
                            b2) :: rt2), hb1]
                          have hr2 : rcond_b2 (min d2 5) (b2 % 2) = true := by
                            simp [rcond_b2]; omega
                          simpa using of_family_ze_all dec_B4B3_1_03_M8 z3 ut3 d2 b2 rt2 hr2
                        · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                        · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
                        · exact hU_m8
                        · simp
                        · simp
                  · refine closes_of_plus_closes (step_B4B3_1_03_M4 L ((0, z2) :: ut2) d2 b2 rt2) ?_
                    rw [show z2 = (z2 - 5) + 5 by omega] at hut2 hp1 hp2 ⊢
                    apply close_ModeA_zge5 L (z2 - 5) ut2 2 0 ((3, 0) :: (d2 + 1, b2) :: rt2) hut2
                    intro U' R' heq hlt; apply oih.ih2_B U' R'
                    · simp [Phi1_A, Phi1_B, phi1_U, phi1_R] at hp1 heq ⊢; omega
                    · simp [Phi2_A, Phi2_B, phi2_U, phi2_R, hb1] at hp2 hlt ⊢; omega
          · by_cases hz4 : z = 4
            · subst hz4
              rcases ut with _ | ⟨⟨du2, z2⟩, ut2⟩
              · exact closes_of_plus_closes (step_B4B3_1_D5 L [(0, 4)] d2 b2 rt2)
                  (close_ModeA_single_4 L 2 0 ((d2 + 1, b2) :: rt2))
              · simp only [ValidUTail, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut
                rcases hut with ⟨rfl, hut2⟩
                have hU_m5 : ValidUTail 0 ((0, 3) :: (0, 1) :: (1, z2) :: ut2) := by
                  simp [ValidUTail, hut2]
                by_cases h_out2 : (b2 % 2 = 0 ∧ d2 ≥ 4) ∨ (b2 % 2 = 1 ∧ d2 ≥ 2)
                · refine closes_of_plus_closes (step_B4B3_1_M5 L 0 z2 ut2 d2 b2 rt2) ?_
                  apply close_B_c2 L ((0, 3) :: (0, 1) :: (1, z2) :: ut2) p1 p2 d2 b2 rt2 oih
                  · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                  · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
                  · exact hU_m5
                  · exact h_out2
                · refine closes_of_plus_closes (step_B4B3_1_M5 L 0 z2 ut2 d2 b2 rt2) ?_
                  apply iih.ihB ((0, 3) :: (0, 1) :: (1, z2) :: ut2) ((d2 + 2, b2) :: rt2)
                  · rw [← W_tuple_mod2 0 ((0, 4) :: (0, z2) :: ut2) 2 b1 ((d2, b2) :: rt2), hb1]
                    have hr2 : rcond_b2 (min d2 5) (b2 % 2) = true := by
                      simp [rcond_b2]; omega
                    simpa using of_family_ze_all dec_B4B3_1_M5 z2 ut2 d2 b2 rt2 hr2
                  · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                  · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
                  · exact hU_m5
                  · simp
                  · simp
            · refine closes_of_plus_closes (step_B4B3_1_D5 L ((0, z) :: ut) d2 b2 rt2) ?_
              rw [show z = (z - 5) + 5 by omega] at hut hp1 hp2 ⊢
              apply close_ModeA_zge5 L (z - 5) ut 2 0 ((d2 + 1, b2) :: rt2) hut
              intro U' R' heq hlt; apply oih.ih2_B U' R'
              · simp [Phi1_A, Phi1_B, phi1_U, phi1_R] at hp1 heq ⊢; omega
              · simp [Phi2_A, Phi2_B, phi2_U, phi2_R, hb1] at hp2 hlt ⊢; omega
      · -- d1 = 3
        have hU_next : ValidUTail 0 ((0, 1) :: (1, z) :: ut) := by simp [ValidUTail, hut]
        by_cases h_out2 : (b2 % 2 = 0 ∧ d2 ≥ 4) ∨ (b2 % 2 = 1 ∧ d2 ≥ 2)
        · refine closes_of_plus_closes (step_B4B3_2_D6B6 L 0 z ut d2 b2 rt2) ?_
          apply close_B_c2 L ((0, 1) :: (1, z) :: ut) p1 p2 d2 b2 rt2 oih
          · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
          · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; split_ifs at hp2 ⊢ <;> omega
          · exact hU_next
          · exact h_out2
        · refine closes_of_plus_closes (step_B4B3_2_D6B6 L 0 z ut d2 b2 rt2) ?_
          apply iih.ihB ((0, 1) :: (1, z) :: ut) ((d2 + 2, b2) :: rt2)
          · rw [← W_tuple_mod2 0 ((0, z) :: ut) 3 b1 ((d2, b2) :: rt2), hb1]
            have hr2 : rcond_b2 (min d2 5) (b2 % 2) = true := by
              simp [rcond_b2]; omega
            simpa using of_family_ze_all dec_B4B3_2_D6B6 z ut d2 b2 rt2 hr2
          · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
          · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; split_ifs at hp2 ⊢ <;> omega
          · exact hU_next
          · simp
          · simp
      · -- d1 = k + 4
        apply close_ModeB_b1_dge4 L ((0, z) :: ut) k 1 d2 b2 rt2 ⟨rfl, hut⟩ rfl
        intro U' R' heq hlt; apply oih.ih2_B U' R'
        · simp [Phi1_B, phi1_R] at hp1 heq ⊢; omega
        · simp [Phi2_B, phi2_R, hb1] at hp2 hlt ⊢; omega
    · -- b1 % 2 = 0
      rw [ModeB_mod2, hb1]
      rcases d1 with _ | _ | _ | _ | _ | _ | k
      · omega
      · -- d1 = 1
        have hU_next : ValidUTail 0 ((0, 0) :: (0, z) :: ut) := ⟨rfl, rfl, hut⟩
        by_cases h_10 : d2 = 1 ∧ b2 % 2 = 0
        · rcases h_10 with ⟨rfl, hb2⟩
          rw [ModeB_mod2_2, hb2]
          rcases rt2 with _ | ⟨⟨d3, b3⟩, rt3⟩
          · refine closes_of_plus_closes (step_B6 L ((0, z) :: ut) 0 1 0 []) ?_
            apply close_B_single L ((0, 0) :: (0, z) :: ut) p1 p2 2 0 oih
            · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
            · simp [Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 ⊢; omega
            · exact hU_next
            · decide
          · refine closes_of_plus_closes (step_B6 L ((0, z) :: ut) 0 1 0 ((d3, b3) :: rt3)) ?_
            apply iih.ihB ((0, 0) :: (0, z) :: ut) ((2, 0) :: (d3, b3) :: rt3)
            · rw [← W_tuple_mod2 0 ((0, z) :: ut) 1 b1 ((1, b2) :: (d3, b3) :: rt3), hb1,
                  ← W_tuple_mod2_2 0 ((0, z) :: ut) 1 0 1 b2 ((d3, b3) :: rt3), hb2]
              simpa using of_family_ze_all dec_B6_1_10 z ut d3 b3 rt3 rfl
            · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
            · simp [Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 ⊢; omega
            · exact hU_next
            · simp
            · simp
        · by_cases h_out1 : (b2 % 2 = 0 ∧ d2 ≥ 5) ∨ (b2 % 2 = 1 ∧ d2 ≥ 3)
          · refine closes_of_plus_closes (step_B6 L ((0, z) :: ut) 0 d2 b2 rt2) ?_
            apply close_B_c1 L ((0, 0) :: (0, z) :: ut) p1 p2 d2 b2 rt2 oih
            · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
            · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
            · exact hU_next
            · exact h_out1
          · refine closes_of_plus_closes (step_B6 L ((0, z) :: ut) 0 d2 b2 rt2) ?_
            apply iih.ihB ((0, 0) :: (0, z) :: ut) ((d2 + 1, b2) :: rt2)
            · rw [← W_tuple_mod2 0 ((0, z) :: ut) 1 b1 ((d2, b2) :: rt2), hb1]
              have hr1 : rcond_b1_not10 (min d2 5) (b2 % 2) = true := by
                simp [rcond_b1_not10, rcond_b1]; omega
              simpa using of_family_ze_all dec_B6_1_not10 z ut d2 b2 rt2 hr1
            · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
            · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
            · exact hU_next
            · simp
            · simp
      · -- d1 = 2
        have hU_next : ValidUTail 0 ((0, 1) :: (0, z) :: ut) := by simp [ValidUTail, hut]
        by_cases h_out1 : (b2 % 2 = 0 ∧ d2 ≥ 5) ∨ (b2 % 2 = 1 ∧ d2 ≥ 3)
        · refine closes_of_plus_closes (step_B6 L ((0, z) :: ut) 1 d2 b2 rt2) ?_
          apply close_B_c1 L ((0, 1) :: (0, z) :: ut) p1 p2 d2 b2 rt2 oih
          · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
          · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
          · exact hU_next
          · exact h_out1
        · refine closes_of_plus_closes (step_B6 L ((0, z) :: ut) 1 d2 b2 rt2) ?_
          apply iih.ihB ((0, 1) :: (0, z) :: ut) ((d2 + 1, b2) :: rt2)
          · rw [← W_tuple_mod2 0 ((0, z) :: ut) 2 b1 ((d2, b2) :: rt2), hb1]
            have hr1 : rcond_b1 (min d2 5) (b2 % 2) = true := by
              simp [rcond_b1]; omega
            simpa using of_family_ze_all dec_B6_2 z ut d2 b2 rt2 hr1
          · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
          · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
          · exact hU_next
          · simp
          · simp
      · -- d1 = 3
        have hU_next : ValidUTail 0 ((0, 2) :: (0, z) :: ut) := ⟨rfl, rfl, hut⟩
        by_cases h_11 : d2 = 1 ∧ b2 % 2 = 1
        · rcases h_11 with ⟨rfl, hb2⟩
          rw [ModeB_mod2_2, hb2]
          rcases rt2 with _ | ⟨⟨d3, b3⟩, rt3⟩
          · refine closes_of_plus_closes (step_B6 L ((0, z) :: ut) 2 1 1 []) ?_
            apply close_B_single L ((0, 2) :: (0, z) :: ut) p1 p2 2 1 oih
            · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
            · simp [Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 ⊢; omega
            · exact hU_next
            · decide
          · refine closes_of_plus_closes (step_B6 L ((0, z) :: ut) 2 1 1 ((d3, b3) :: rt3)) ?_
            apply iih.ihB ((0, 2) :: (0, z) :: ut) ((2, 1) :: (d3, b3) :: rt3)
            · rw [← W_tuple_mod2 0 ((0, z) :: ut) 3 b1 ((1, b2) :: (d3, b3) :: rt3), hb1,
                  ← W_tuple_mod2_2 0 ((0, z) :: ut) 3 0 1 b2 ((d3, b3) :: rt3), hb2]
              simpa using of_family_ze_all dec_B6_3_11 z ut d3 b3 rt3 rfl
            · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
            · simp [Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 ⊢; omega
            · exact hU_next
            · simp
            · simp
        · by_cases h_out1 : (b2 % 2 = 0 ∧ d2 ≥ 5) ∨ (b2 % 2 = 1 ∧ d2 ≥ 3)
          · refine closes_of_plus_closes (step_B6 L ((0, z) :: ut) 2 d2 b2 rt2) ?_
            apply close_B_c1 L ((0, 2) :: (0, z) :: ut) p1 p2 d2 b2 rt2 oih
            · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
            · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
            · exact hU_next
            · exact h_out1
          · refine closes_of_plus_closes (step_B6 L ((0, z) :: ut) 2 d2 b2 rt2) ?_
            apply iih.ihB ((0, 2) :: (0, z) :: ut) ((d2 + 1, b2) :: rt2)
            · rw [← W_tuple_mod2 0 ((0, z) :: ut) 3 b1 ((d2, b2) :: rt2), hb1]
              have hr1 : rcond_b1_not11 (min d2 5) (b2 % 2) = true := by
                simp [rcond_b1_not11, rcond_b1]; omega
              simpa using of_family_ze_all dec_B6_3_not11 z ut d2 b2 rt2 hr1
            · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
            · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
            · exact hU_next
            · simp
            · simp
      · -- d1 = 4
        have hU_next : ValidUTail 0 ((0, 3) :: (0, z) :: ut) := ⟨rfl, rfl, hut⟩
        by_cases h_11 : d2 = 1 ∧ b2 % 2 = 1
        · rcases h_11 with ⟨rfl, hb2⟩
          rw [ModeB_mod2_2, hb2]
          rcases rt2 with _ | ⟨⟨d3, b3⟩, rt3⟩
          · refine closes_of_plus_closes (step_B6 L ((0, z) :: ut) 3 1 1 []) ?_
            apply close_B_single L ((0, 3) :: (0, z) :: ut) p1 p2 2 1 oih
            · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
            · simp [Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 ⊢; omega
            · exact hU_next
            · decide
          · by_cases hz : z ≤ 2
            · refine closes_of_plus_closes (step_B6_3_11_M4 L ((0, z) :: ut) d3 b3 rt3) ?_
              apply iih.ihA ((0, z) :: ut) ((2, 0) :: (3, 0) :: (d3 + 1, b3) :: rt3)
              · rw [← W_tuple_mod2 0 ((0, z) :: ut) 4 b1 ((1, b2) :: (d3, b3) :: rt3), hb1,
                    ← W_tuple_mod2_2 0 ((0, z) :: ut) 4 0 1 b2 ((d3, b3) :: rt3), hb2]
                simpa using of_family_ze_le2 dec_B6_3_11_M4 z ut d3 b3 rt3 hz rfl
              · simp [Phi1_A, Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
              · simp [Phi2_A, Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 ⊢; omega
              · exact ⟨rfl, hut⟩
              · simp
            · by_cases hz3 : z = 3
              · subst hz3
                rcases ut with _ | ⟨⟨du2, z2⟩, ut2⟩
                · exact closes_of_plus_closes (step_B6_3_11_03_D5 L [] d3 b3 rt3)
                    (close_ModeA_nil L ((2, 0) :: (3, 0) :: (3, 0) :: (d3 + 1, b3) :: rt3))
                · simp only [ValidUTail, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut
                  rcases hut with ⟨rfl, hut2⟩
                  by_cases hz2 : z2 ≤ 2
                  · refine closes_of_plus_closes (step_B6_3_11_03_D5 L ((0,
                      z2) :: ut2) d3 b3 rt3) ?_
                    apply iih.ihA ((0, z2) :: ut2) ((2, 0) :: (3, 0) :: (3, 0) :: (d3 + 1,
                      b3) :: rt3)
                    · rw [← W_tuple_mod2 0 ((0, 3) :: (0, z2) :: ut2) 4 b1 ((1, b2) :: (d3,
                        b3) :: rt3), hb1,
                          ← W_tuple_mod2_2 0 ((0, 3) :: (0, z2) :: ut2) 4 0 1 b2 ((d3, b3) :: rt3),
                            hb2]
                      simpa using of_family_ze_le2 dec_B6_3_11_03_D5 z2 ut2 d3 b3 rt3 hz2 rfl
                    · simp [Phi1_A, Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                    · simp [Phi2_A, Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 ⊢; omega
                    · exact ⟨rfl, hut2⟩
                    · simp
                  · by_cases hz2_3 : z2 = 3
                    · subst hz2_3
                      rcases ut2 with _ | ⟨⟨du3, z3⟩, ut3⟩
                      · exact closes_of_plus_closes (step_B6_3_11_03_03_M6 L [] d3 b3 rt3)
                          (close_ModeA_nil L ((2, 0) :: (3, 0) :: (3, 0) :: (3, 0) :: (d3 + 1,
                            b3) :: rt3))
                      · simp only [ValidUTail, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut2
                        rcases hut2 with ⟨rfl, hut3⟩
                        by_cases hz3_le : z3 ≤ 3
                        · refine closes_of_plus_closes (step_B6_3_11_03_03_M6 L ((0,
                            z3) :: ut3) d3 b3 rt3) ?_
                          apply iih.ihA ((0, z3) :: ut3) ((2, 0) :: (3, 0) :: (3, 0) :: (3,
                            0) :: (d3 + 1, b3) :: rt3)
                          · rw [← W_tuple_mod2 0 ((0, 3) :: (0, 3) :: (0, z3) :: ut3) 4 b1 ((1,
                              b2) :: (d3, b3) :: rt3), hb1,
                                ← W_tuple_mod2_2 0 ((0, 3) :: (0, 3) :: (0,
                                  z3) :: ut3) 4 0 1 b2 ((d3, b3) :: rt3), hb2]
                            simpa using of_family_ze_le3 dec_B6_3_11_03_03_M6 z3 ut3 d3 b3 rt3
                              hz3_le rfl
                          · simp [Phi1_A, Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                          · simp [Phi2_A, Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 ⊢; omega
                          · exact ⟨rfl, hut3⟩
                          · simp
                        · by_cases hz3_4 : z3 = 4
                          · subst hz3_4
                            rcases ut3 with _ | ⟨⟨du4, z4⟩, ut4⟩
                            · exact closes_of_plus_closes (step_B6_3_11_03_03_M6 L [(0,
                                4)] d3 b3 rt3)
                                (close_ModeA_single_4 L 2 0 ((3, 0) :: (3, 0) :: (3, 0) :: (d3 + 1,
                                  b3) :: rt3))
                            · simp only [ValidUTail, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut3
                              rcases hut3 with ⟨rfl, hut4⟩
                              refine closes_of_plus_closes (step_B6_3_11_03_03_M12 L 0 z4 ut4 d3 b3
                                rt3) ?_
                              apply iih.ihB ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (1,
                                z4) :: ut4) ((4, 0) :: (d3 + 1, b3) :: rt3)
                              · rw [← W_tuple_mod2 0 ((0, 3) :: (0, 3) :: (0, 4) :: (0,
                                  z4) :: ut4) 4 b1 ((1, b2) :: (d3, b3) :: rt3), hb1,
                                    ← W_tuple_mod2_2 0 ((0, 3) :: (0, 3) :: (0, 4) :: (0,
                                      z4) :: ut4) 4 0 1 b2 ((d3, b3) :: rt3), hb2]
                                simpa using of_family_ze_all dec_B6_3_11_03_03_M12 z4 ut4 d3 b3 rt3
                                  rfl
                              · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                              · simp [Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 ⊢; omega
                              · simp [ValidUTail, hut4]
                              · simp
                              · simp
                          · refine closes_of_plus_closes (step_B6_3_11_03_03_M6 L ((0,
                              z3) :: ut3) d3 b3 rt3) ?_
                            rw [show z3 = (z3 - 5) + 5 by omega] at hut3 hp1 hp2 ⊢
                            apply close_ModeA_zge5 L (z3 - 5) ut3 2 0 ((3, 0) :: (3, 0) :: (3,
                              0) :: (d3 + 1, b3) :: rt3) hut3
                            intro U' R' heq hlt; apply oih.ih2_B U' R'
                            · simp [Phi1_A, Phi1_B, phi1_U, phi1_R] at hp1 heq ⊢; omega
                            · simp [Phi2_A, Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 hlt ⊢; omega
                    · by_cases hz2_4 : z2 = 4
                      · subst hz2_4
                        rcases ut2 with _ | ⟨⟨du3, z3⟩, ut3⟩
                        · exact closes_of_plus_closes (step_B6_3_11_03_D5 L [(0, 4)] d3 b3 rt3)
                            (close_ModeA_single_4 L 2 0 ((3, 0) :: (3, 0) :: (d3 + 1, b3) :: rt3))
                        · simp only [ValidUTail, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut2
                          rcases hut2 with ⟨rfl, hut3⟩
                          have hU_m11 : ValidUTail 0 ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (1,
                            z3) :: ut3) := by simp [ValidUTail, hut3]
                          by_cases h_out3 : (b3 % 2 = 0 ∧ d3 ≥ 4) ∨ (b3 % 2 = 1 ∧ d3 ≥ 2)
                          · refine closes_of_plus_closes (step_B6_3_11_03_M11 L 0 z3 ut3 d3 b3 rt3)
                              ?_
                            apply close_B_c2 L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (1,
                              z3) :: ut3) p1 p2 d3 b3 rt3 oih
                            · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                            · simp [Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 ⊢; omega
                            · exact hU_m11
                            · exact h_out3
                          · by_cases h3_01 : d3 = 0 ∧ b3 % 2 = 1
                            · rcases h3_01 with ⟨rfl, hb3⟩
                              rw [ModeB_mod2_3, hb3]
                              rcases rt3 with _ | ⟨⟨d4, b4⟩, rt4⟩
                              · refine closes_of_plus_closes (step_B6_3_11_03_M11 L 0 z3 ut3 0 1
                                  []) ?_
                                apply close_B_single L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (1,
                                  z3) :: ut3) p1 p2 2 1 oih
                                · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                                · simp [Phi2_B, phi2_U, phi2_R, hb1, hb2, hb3] at hp2 ⊢; omega
                                · exact hU_m11
                                · decide
                              · refine closes_of_plus_closes (step_B6_3_11_03_M22 L 0 z3 ut3 d4 b4
                                  rt4) ?_
                                apply iih.ihA ((0, z3) :: ut3) ((0, 1) :: (3, 0) :: (3, 0) :: (3,
                                  0) :: (3, 0) :: (d4 + 1, b4) :: rt4)
                                · rw [← W_tuple_mod2 0 ((0, 3) :: (0, 4) :: (0,
                                    z3) :: ut3) 4 b1 ((1, b2) :: (0, b3) :: (d4, b4) :: rt4), hb1,
                                      ← W_tuple_mod2_2 0 ((0, 3) :: (0, 4) :: (0,
                                        z3) :: ut3) 4 0 1 b2 ((0, b3) :: (d4, b4) :: rt4), hb2,
                                      ← W_tuple_mod2_3 0 ((0, 3) :: (0, 4) :: (0,
                                        z3) :: ut3) 4 0 1 1 0 b3 ((d4, b4) :: rt4), hb3]
                                  simpa using of_family_ze_all dec_B6_3_11_03_M22 z3 ut3 d4 b4 rt4
                                    rfl
                                · simp [Phi1_A, Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                                · simp [Phi2_A, Phi2_B, phi2_U, phi2_R, hb1, hb2, hb3] at hp2 ⊢;
                                    omega
                                · exact ⟨rfl, hut3⟩
                                · simp
                            · refine closes_of_plus_closes (step_B6_3_11_03_M11 L 0 z3 ut3 d3 b3
                                rt3) ?_
                              apply iih.ihB ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (1,
                                z3) :: ut3) ((d3 + 2, b3) :: rt3)
                              · rw [← W_tuple_mod2 0 ((0, 3) :: (0, 4) :: (0, z3) :: ut3) 4 b1 ((1,
                                  b2) :: (d3, b3) :: rt3), hb1,
                                    ← W_tuple_mod2_2 0 ((0, 3) :: (0, 4) :: (0,
                                      z3) :: ut3) 4 0 1 b2 ((d3, b3) :: rt3), hb2]
                                have hr3 : rcond_b2_not01 (min d3 5) (b3 % 2) = true := by
                                  simp [rcond_b2_not01, rcond_b2]; omega
                                simpa using of_family_ze_all dec_B6_3_11_03_M11 z3 ut3 d3 b3 rt3 hr3
                              · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                              · simp [Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 ⊢; omega
                              · exact hU_m11
                              · simp
                              · simp
                      · refine closes_of_plus_closes (step_B6_3_11_03_D5 L ((0,
                          z2) :: ut2) d3 b3 rt3) ?_
                        rw [show z2 = (z2 - 5) + 5 by omega] at hut2 hp1 hp2 ⊢
                        apply close_ModeA_zge5 L (z2 - 5) ut2 2 0 ((3, 0) :: (3, 0) :: (d3 + 1,
                          b3) :: rt3) hut2
                        intro U' R' heq hlt; apply oih.ih2_B U' R'
                        · simp [Phi1_A, Phi1_B, phi1_U, phi1_R] at hp1 heq ⊢; omega
                        · simp [Phi2_A, Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 hlt ⊢; omega
              · by_cases hz4 : z = 4
                · subst hz4
                  rcases ut with _ | ⟨⟨du2, z2⟩, ut2⟩
                  · exact closes_of_plus_closes (step_B6_3_11_M4 L [(0, 4)] d3 b3 rt3)
                      (close_ModeA_single_4 L 2 0 ((3, 0) :: (d3 + 1, b3) :: rt3))
                  · simp only [ValidUTail, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] at hut
                    rcases hut with ⟨rfl, hut2⟩
                    have hU_m8 : ValidUTail 0 ((0, 3) :: (0, 3) :: (0, 1) :: (1, z2) :: ut2) := by
                      simp [ValidUTail, hut2]
                    by_cases h_out3 : (b3 % 2 = 0 ∧ d3 ≥ 4) ∨ (b3 % 2 = 1 ∧ d3 ≥ 2)
                    · refine closes_of_plus_closes (step_B6_3_11_M8 L 0 z2 ut2 d3 b3 rt3) ?_
                      apply close_B_c2 L ((0, 3) :: (0, 3) :: (0, 1) :: (1,
                        z2) :: ut2) p1 p2 d3 b3 rt3 oih
                      · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                      · simp [Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 ⊢; omega
                      · exact hU_m8
                      · exact h_out3
                    · refine closes_of_plus_closes (step_B6_3_11_M8 L 0 z2 ut2 d3 b3 rt3) ?_
                      apply iih.ihB ((0, 3) :: (0, 3) :: (0, 1) :: (1, z2) :: ut2) ((d3 + 2,
                        b3) :: rt3)
                      · rw [← W_tuple_mod2 0 ((0, 4) :: (0, z2) :: ut2) 4 b1 ((1, b2) :: (d3,
                          b3) :: rt3), hb1,
                            ← W_tuple_mod2_2 0 ((0, 4) :: (0, z2) :: ut2) 4 0 1 b2 ((d3,
                              b3) :: rt3), hb2]
                        have hr3 : rcond_b2 (min d3 5) (b3 % 2) = true := by
                          simp [rcond_b2]; omega
                        simpa using of_family_ze_all dec_B6_3_11_M8 z2 ut2 d3 b3 rt3 hr3
                      · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
                      · simp [Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 ⊢; omega
                      · exact hU_m8
                      · simp
                      · simp
                · refine closes_of_plus_closes (step_B6_3_11_M4 L ((0, z) :: ut) d3 b3 rt3) ?_
                  rw [show z = (z - 5) + 5 by omega] at hut hp1 hp2 ⊢
                  apply close_ModeA_zge5 L (z - 5) ut 2 0 ((3, 0) :: (d3 + 1, b3) :: rt3) hut
                  intro U' R' heq hlt; apply oih.ih2_B U' R'
                  · simp [Phi1_A, Phi1_B, phi1_U, phi1_R] at hp1 heq ⊢; omega
                  · simp [Phi2_A, Phi2_B, phi2_U, phi2_R, hb1, hb2] at hp2 hlt ⊢; omega
        · by_cases h_out1 : (b2 % 2 = 0 ∧ d2 ≥ 5) ∨ (b2 % 2 = 1 ∧ d2 ≥ 3)
          · refine closes_of_plus_closes (step_B6 L ((0, z) :: ut) 3 d2 b2 rt2) ?_
            apply close_B_c1 L ((0, 3) :: (0, z) :: ut) p1 p2 d2 b2 rt2 oih
            · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
            · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
            · exact hU_next
            · exact h_out1
          · refine closes_of_plus_closes (step_B6 L ((0, z) :: ut) 3 d2 b2 rt2) ?_
            apply iih.ihB ((0, 3) :: (0, z) :: ut) ((d2 + 1, b2) :: rt2)
            · rw [← W_tuple_mod2 0 ((0, z) :: ut) 4 b1 ((d2, b2) :: rt2), hb1]
              have hr1 : rcond_b1_not11 (min d2 5) (b2 % 2) = true := by
                simp [rcond_b1_not11, rcond_b1]; omega
              simpa using of_family_ze_all dec_B6_4_not11 z ut d2 b2 rt2 hr1
            · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
            · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
            · exact hU_next
            · simp
            · simp
      · -- d1 = 5
        have hU_next : ValidUTail 0 ((0, 4) :: (0, z) :: ut) := ⟨rfl, rfl, hut⟩
        by_cases h_out1 : (b2 % 2 = 0 ∧ d2 ≥ 5) ∨ (b2 % 2 = 1 ∧ d2 ≥ 3)
        · refine closes_of_plus_closes (step_B6 L ((0, z) :: ut) 4 d2 b2 rt2) ?_
          apply close_B_c1 L ((0, 4) :: (0, z) :: ut) p1 p2 d2 b2 rt2 oih
          · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
          · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
          · exact hU_next
          · exact h_out1
        · refine closes_of_plus_closes (step_B6 L ((0, z) :: ut) 4 d2 b2 rt2) ?_
          apply iih.ihB ((0, 4) :: (0, z) :: ut) ((d2 + 1, b2) :: rt2)
          · rw [← W_tuple_mod2 0 ((0, z) :: ut) 5 b1 ((d2, b2) :: rt2), hb1]
            have hr1 : rcond_b1 (min d2 5) (b2 % 2) = true := by
              simp [rcond_b1]; omega
            simpa using of_family_ze_all dec_B6_5 z ut d2 b2 rt2 hr1
          · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
          · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
          · exact hU_next
          · simp
          · simp
      · -- d1 = k + 6
        apply close_ModeB_b0_dge6 L ((0, z) :: ut) k 0 d2 b2 rt2 ⟨rfl, hut⟩ rfl
        intro U' R' heq hlt; apply oih.ih2_B U' R'
        · simp [Phi1_B, phi1_R] at hp1 heq ⊢; omega
        · simp [Phi2_B, phi2_R, hb1] at hp2 hlt ⊢; omega

private theorem inner_loop_closes (L : List (ℕ × ℕ)) (p1 p2 : ℕ) (oih : OuterIH L p1 p2)
    (w : ℕ × ℕ × ℕ × ℕ × ℕ) : InnerProp L p1 p2 w := by
  induction w using lex5_ind with
  | ih w ihw =>
    have iih : InnerIH L p1 p2 w :=
      { ihB := fun U' R' hlt hp1 hp2 hU hU_ne hR => (ihw _ hlt).1 U' R' rfl hp1 hp2 hU hU_ne hR
        ihD := fun U' R' hlt hp1 hp2 hU hR => (ihw _ hlt).2.1 U' R' rfl hp1 hp2 hU hR
        ihA := fun U' R' hlt hp1 hp2 hU hR => (ihw _ hlt).2.2 U' R' rfl hp1 hp2 hU hR }
    exact
      ⟨inner_step_B L p1 p2 w oih iih, inner_step_D L p1 p2 w oih iih,
        inner_step_A L p1 p2 w oih iih⟩

private theorem close_ModeB_all (L : List (ℕ × ℕ)) (p1 p2 : ℕ) (oih : OuterIH L p1 p2)
    (U R : List (ℕ × ℕ)) (hp1 : Phi1_B U R = p1) (hp2 : Phi2_B U R = p2)
    (hU : ValidUTail 0 U) (hR : ValidRB R) : Closes48 (ModeB L U R) := by
  rcases U with _ | ⟨p, ut⟩
  · rcases R with _ | ⟨⟨d1, b1⟩, rt⟩
    · exact absurd hR id
    simp only [ValidRB] at hR
    rcases rt with _ | ⟨⟨d2, b2⟩, rt2⟩
    · apply close_ModeB_single_R L [] d1 b1 trivial hR
      · intro U' R' hlt; apply oih.ih1_A U' R' (by omega)
      · intro U' R' hlt; apply oih.ih1_B U' R' (by omega)
      · intro U' R' hlt; apply oih.ih1_D U' R' (by omega)
      · intro U' R' heq hlt; apply oih.ih2_A U' R' (by omega) (by omega)
      · intro U' R' heq hlt; apply oih.ih2_B U' R' (by omega) (by omega)
    · have hb1_cases : b1 % 2 = 1 ∨ b1 % 2 = 0 := by omega
      rcases hb1_cases with hb1 | hb1
      · rw [ModeB_mod2, hb1]
        rcases d1 with _ | _ | _ | _ | k
        · omega
        · exact closes_of_plus_closes (step_B4B3 L [] 0 d2 b2 rt2) (close_ModeD_single_0 L 0 ((d2 +
            1, b2) :: rt2))
        · exact closes_of_plus_closes (step_B4B3_1_D5 L [] d2 b2 rt2) (close_ModeA_nil L ((2,
            0) :: (d2 + 1, b2) :: rt2))
        · exact closes_of_plus_closes (step_B4B3 L [] 2 d2 b2 rt2) (close_ModeD_single_2 L 0 ((d2 +
            1, b2) :: rt2))
        · apply close_ModeB_b1_dge4 L [] k 1 d2 b2 rt2 trivial rfl
          intro U' R' heq hlt; apply oih.ih2_B U' R'
          · simp [Phi1_B, phi1_R] at hp1 heq ⊢; omega
          · simp [Phi2_B, phi2_R, hb1] at hp2 hlt ⊢; omega
      · rw [ModeB_mod2, hb1]
        rcases d1 with _ | _ | _ | _ | _ | _ | k
        · omega
        · exact closes_of_plus_in (step_B6 L [] 0 d2 b2 rt2) (in_ModeB_single_0 L 0 ((d2 + 1,
            b2) :: rt2))
        · exact closes_of_plus_in (step_B6 L [] 1 d2 b2 rt2) (in_ModeB_single_1 L 0 ((d2 + 1,
            b2) :: rt2))
        · exact closes_of_plus_in (step_B6 L [] 2 d2 b2 rt2) (in_ModeB_single_2 L 0 ((d2 + 1,
            b2) :: rt2))
        · refine closes_of_plus_closes (step_B6 L [] 3 d2 b2 rt2) ?_
          apply (inner_loop_closes L p1 p2 oih (W_tuple 0 [(0, 3)] ((d2 + 1, b2) :: rt2))).1 [(0,
            3)] ((d2 + 1, b2) :: rt2) rfl
          · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
          · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
          · simp [ValidUTail]
          · simp
          · simp
        · refine closes_of_plus_closes (step_B6 L [] 4 d2 b2 rt2) ?_
          apply (inner_loop_closes L p1 p2 oih (W_tuple 0 [(0, 4)] ((d2 + 1, b2) :: rt2))).1 [(0,
            4)] ((d2 + 1, b2) :: rt2) rfl
          · simp [Phi1_B, phi1_U, phi1_R] at hp1 ⊢; omega
          · simp [Phi2_B, phi2_U, phi2_R, hb1] at hp2 ⊢; omega
          · simp [ValidUTail]
          · simp
          · simp
        · apply close_ModeB_b0_dge6 L [] k 0 d2 b2 rt2 trivial rfl
          intro U' R' heq hlt; apply oih.ih2_B U' R'
          · simp [Phi1_B, phi1_R] at hp1 heq ⊢; omega
          · simp [Phi2_B, phi2_R, hb1] at hp2 hlt ⊢; omega
  · exact (inner_loop_closes L p1 p2 oih (W_tuple 0 (p :: ut) R)).1 (p :: ut) R rfl hp1 hp2 hU
      (by simp) hR

private def OuterProp (L : List (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  (∀ U R,
    Phi1_B U R = p.1 → Phi2_B U R = p.2 → ValidUTail 0 U → ValidRB R → Closes48 (ModeB L U R)) ∧
  (∀ U R, Phi1_D U R = p.1 → Phi2_D U R = p.2 → ValidUD U → R ≠ [] → Closes48 (ModeD L U R)) ∧
  (∀ U R, Phi1_A U R = p.1 → Phi2_A U R = p.2 → ValidUTail 0 U → ValidRA R → Closes48 (ModeA L U R))

private theorem all_modes_close (L : List (ℕ × ℕ)) (p : ℕ × ℕ) : OuterProp L p := by
  induction p using lex2_ind with
  | ih p ihp =>
    rcases p with ⟨p1, p2⟩
    have oih : OuterIH L p1 p2 :=
      { ih1_A := fun U' R' hlt hU hR => (ihp (Phi1_A U' R',
        Phi2_A U' R') (Or.inl hlt)).2.2 U' R' rfl rfl hU hR
        ih1_B := fun U' R' hlt hU hR => (ihp (Phi1_B U' R',
          Phi2_B U' R') (Or.inl hlt)).1 U' R' rfl rfl hU hR
        ih1_D := fun U' R' hlt hU hR => (ihp (Phi1_D U' R',
          Phi2_D U' R') (Or.inl hlt)).2.1 U' R' rfl rfl hU hR
        ih2_A := fun U' R' heq hlt hU hR => (ihp (Phi1_A U' R', Phi2_A U' R') (Or.inr
          ⟨heq, hlt⟩)).2.2 U' R' rfl rfl hU hR
        ih2_B := fun U' R' heq hlt hU hR => (ihp (Phi1_B U' R', Phi2_B U' R') (Or.inr
          ⟨heq, hlt⟩)).1 U' R' rfl rfl hU hR
        ih2_D := fun U' R' heq hlt hU hR => (ihp (Phi1_D U' R', Phi2_D U' R') (Or.inr
          ⟨heq, hlt⟩)).2.1 U' R' rfl rfl hU hR }
    refine ⟨?_, ?_, ?_⟩
    · intro U R hp1 hp2 hU hR
      exact close_ModeB_all L p1 p2 oih U R hp1 hp2 hU hR
    · intro U R hp1 hp2 hU hR
      exact (inner_loop_closes L p1 p2 oih (W_tuple 1 U R)).2.1 U R rfl hp1 hp2 hU hR
    · intro U R hp1 hp2 hU hR
      exact (inner_loop_closes L p1 p2 oih (W_tuple 2 U R)).2.2 U R rfl hp1 hp2 hU hR

private theorem mode_BR_n_n_closed (L R : List (ℕ × ℕ)) : Closes48 (cfg_BR_n_n L R) := by
  rcases R with _ | ⟨⟨d1, b1⟩, rt⟩
  · exact close_BR_empty L
  · rcases d1 with _ | k
    · change Closes48 (ModeB L [] ((0, b1) :: rt))
      rw [ModeB_mod2]
      have hb : b1 % 2 = 0 ∨ b1 % 2 = 1 := by omega
      rcases hb with hb0 | hb1
      · rw [hb0]
        rcases rt with _ | ⟨⟨d2, b2⟩, rt2⟩
        · exact closes_of_plus_closes (step_B2 L []) (close_ModeD_nil L [(0, 0)])
        · exact closes_of_plus_closes (step_B3 L [] d2 b2 rt2) (close_ModeD_nil L ((d2 + 1,
            b2) :: rt2))
      · rw [hb1]
        exact closes_of_plus_closes (step_B1 L [] rt) (close_ModeD_nil L ((0, 0) :: rt))
    · change Closes48 (ModeB L [] ((k + 1, b1) :: rt))
      exact (all_modes_close L (Phi1_B [] ((k + 1, b1) :: rt), Phi2_B [] ((k + 1, b1) :: rt))).1
        [] ((k + 1, b1) :: rt) rfl rfl trivial (by simp)


private theorem stack_system_closed48 (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem48 cfg) :
    ∃ cfg', (cfg [tm48]⊢⁺ cfg') ∧
            (IsInStackSystem48 cfg' ∨ (step tm48 cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | BR_n_n => exact mode_BR_n_n_closed L R
  | AL_n_n => exact mode_AL_n_n_closed L R
  | DL_n_0 => exact mode_DL_n_0_closed L R


private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 := by
  rw [encLeft_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
      default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod3] at h
    rcases mod3_cases b with hb0 | hb1 | hb2
    · rw [hb0, encLeft_run_s0] at h
      rcases a with _ | a'
      · rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.head) h
          normalize_at h1
          rw [audit_encLeft_head a' b' L''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction
    · rw [hb1, encLeft_run_s1] at h
      rcases a with _ | a'
      · rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
          normalize_at h1
          rw [audit_encLeft_head a' b' L''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction
    · rw [hb2, encLeft_run_s2] at h
      rcases a with _ | a'
      · rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
          normalize_at h1
          rw [audit_encLeft_head a' b' L''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction

private theorem audit_encRight_head (a b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((a, b) :: R)).head = 1 := by
  rw [encRight_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encRight_run_s0] at h
      rcases a with _ | a'
      · rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.head) h
          normalize_at h1
          rw [audit_encRight_head a' b' R''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction
    · rw [hb1, encRight_run_s1] at h
      rcases a with _ | a'
      · rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
          normalize_at h1
          rw [audit_encRight_head a' b' R''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction


private def σ_DABCFE : Fin 6 → Fin 6
  | 0 => 3
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 4
  | 5 => 5

private def flipDir : Dir → Dir
  | Dir.left => Dir.right
  | Dir.right => Dir.left

private def conjStmt (f : Bool) : Stmt Γ → Stmt Γ
  | ⟨w, d⟩ => ⟨w, if f then flipDir d else d⟩

private def conjOut (σ : Λ → Λ) (f : Bool) : Option Λ × Stmt Γ → Option Λ × Stmt Γ
  | (q', st) => (q'.map σ, conjStmt f st)

private def mirrorTape (f : Bool) (T : Tape Γ) : Tape Γ :=
  if f then ⟨T.head, T.right, T.left⟩ else T

private def conjCfg (σ : Λ → Λ) (f : Bool) (c : Cfg Γ Λ) : Cfg Γ Λ :=
  ⟨c.q.map σ, mirrorTape f c.tape⟩

private def TableIso (M' : Machine Γ Λ) (M : Machine Γ Λ) (σ : Λ → Λ) (f : Bool) : Prop :=
  ∀ q a, M' (σ q) a = (M q a).map (conjOut σ f)

private theorem tableIso_48_56 : TableIso target_tm tm48 σ_DABCFE true
  | 0, 0 => rfl | 0, 1 => rfl
  | 1, 0 => rfl | 1, 1 => rfl
  | 2, 0 => rfl | 2, 1 => rfl
  | 3, 0 => rfl | 3, 1 => rfl
  | 4, 0 => rfl | 4, 1 => rfl
  | 5, 0 => rfl | 5, 1 => rfl

private theorem head_mirrorTape (f : Bool) (T : Tape Γ) : (mirrorTape f T).head = T.head := by
  cases f <;> rfl

private theorem mirrorTape_write (f : Bool) (T : Tape Γ) (w : Γ) :
    mirrorTape f (T.write w) = (mirrorTape f T).write w := by
  cases f <;> rfl

private theorem mirrorTape_move (f : Bool) (T : Tape Γ) (d : Dir) :
    mirrorTape f (T.move d) = (mirrorTape f T).move (if f then flipDir d else d) := by
  cases f <;> cases d <;> rfl

private theorem step_conj_eq {M' : Machine Γ Λ} {M : Machine Γ Λ} {σ : Λ → Λ} {f : Bool}
    (h : TableIso M' M σ f) (c : Cfg Γ Λ) :
    step M' (conjCfg σ f c) = (step M c).map (conjCfg σ f) := by
  rcases c with ⟨_ | q, T⟩
  · rfl
  · simp only [conjCfg, step, Option.map_some, head_mirrorTape, h q T.head, Option.map_map]
    congr 1
    funext ⟨q', w, d⟩
    simp only [Function.comp_apply, conjOut, conjStmt, conjCfg, mirrorTape_write, mirrorTape_move]

private theorem multiStep_conj_eq {M' : Machine Γ Λ} {M : Machine Γ Λ} {σ : Λ → Λ} {f : Bool}
    (h : TableIso M' M σ f) (c : Cfg Γ Λ) (k : ℕ) :
    multiStep M' (conjCfg σ f c) k = (multiStep M c k).map (conjCfg σ f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [multiStep_succ', multiStep_succ', ih]
    cases multiStep M c k with
    | none => rfl
    | some W => simp [step_conj_eq h]

private def evalStackCfg (m : StackMode) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  conjCfg σ_DABCFE true (evalStackCfg48 m R L)

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private theorem audit_valid_stack_modes : IsValidStackModes encRight encLeft evalStackCfg := by
  intro m
  cases m with
  | BR_n_n => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | AL_n_n => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | DL_n_0 => exact ⟨C, .id [0], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.BR_n_n, [(2, 0), (0, 0)], [(0, 0)], ?_, by decide, ⟨(2, 0), by decide, by decide⟩⟩
  rw [init_nil]
  simp only [evalStackCfg, evalStackCfg48, cfg_BR_n_n, conjCfg, mirrorTape, σ_DABCFE,
    Option.map_some, ite_true]
  rw [encRight_succ 1 0 [(0, 0)], encRight_succ 0 0 [(0, 0)], encRight_d0_s0 [(0, 0)],
    encRight_d0_s0 [], encRight_nil, encLeft_d0_s0 [], encLeft_nil]
  execute 13

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  obtain ⟨cfg', ⟨k, hk, hstep⟩, hnext⟩ := stack_system_closed48 (evalStackCfg48 m R L)
    ⟨m, R, L, rfl⟩
  refine ⟨conjCfg σ_DABCFE true cfg', ⟨k, hk, ?_⟩, ?_⟩
  · change multiStep target_tm (conjCfg σ_DABCFE true (evalStackCfg48 m R L)) k = some (conjCfg
      σ_DABCFE true cfg')
    rw [multiStep_conj_eq tableIso_48_56, hstep, Option.map_some]
  · rcases hnext with ⟨m', R', L', rfl⟩ | hhalt
    · exact Or.inl ⟨m', L', R', rfl⟩
    · right
      rw [step_conj_eq tableIso_48_56, Option.isNone_map]
      exact hhalt

private theorem audit_block_encoding :
    ∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ a b L, encRight ((a, b) :: L) =
        (encRight L <+ (([(0 : Fin 2)] : List (Fin 2)) ^ (sepL + b % maxSepL))) <+
          (([(1 : Fin 2)] : List (Fin 2)) ^ (strideL * a + offsetL))) ∧
      (∀ d b R, encLeft ((d, b) :: R) =
        (([(1 : Fin 2)] : List (Fin 2)) ^ (strideR * d + offsetR)) +>
          ((([(0 : Fin 2)] : List (Fin 2)) ^ (sepR + b % maxSepR)) +> encLeft R)) :=
  ⟨1, 1, 1, 2, 1, 1, 1, 3, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.BR_n_n, .AL_n_n, .DL_n_0], by decide, fun m => by cases m <;> decide⟩

-- ============================================================================
-- Wave 17: Multi-Step Contractions, Non-Halting Closures, & ValidStack56 Shield
-- ============================================================================

private theorem stepStar_conj_48_56 {c1 c2 : Cfg (Fin 2) (Fin 6)} (h : c1 [tm48]⊢* c2) :
    (conjCfg σ_DABCFE true c1) [target_tm]⊢* (conjCfg σ_DABCFE true c2) := by
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [multiStep_conj_eq tableIso_48_56, hk, Option.map_some]

private theorem stepPlus_conj_48_56 {c1 c2 : Cfg (Fin 2) (Fin 6)} (h : c1 [tm48]⊢⁺ c2) :
    (conjCfg σ_DABCFE true c1) [target_tm]⊢⁺ (conjCfg σ_DABCFE true c2) := by
  rcases h with ⟨k, hk_pos, hk⟩
  refine ⟨k, hk_pos, ?_⟩
  rw [multiStep_conj_eq tableIso_48_56, hk, Option.map_some]

private theorem replicate_append_cons {α : Type*} (k : ℕ) (x : α) (xs : List α) :
    List.replicate k x ++ x :: xs = x :: (List.replicate k x ++ xs) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, ih]

private theorem al48_zero_sep0_step (L R : List (ℕ × ℕ)) :
    (cfg_AL_n_n ((0, 0) :: L) R) [tm48]⊢⁺ cfg_AL_n_n L ((0, 0) :: R) := by
  unfold cfg_AL_n_n
  rw [encLeft_d0_s0 L, encRight_d0_s0 R]
  execute 2

private theorem al48_zero_sep0_sweep (k : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_AL_n_n (List.replicate k (0, 0) ++ L) R) [tm48]⊢*
      cfg_AL_n_n L (List.replicate k (0, 0) ++ R) := by
  induction k generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    have h1 := stepPlus_stepStar (al48_zero_sep0_step (List.replicate k (0, 0) ++ L) R)
    have h2 := ih ((0, 0) :: R)
    rw [replicate_append_cons] at h2
    exact stepStar_trans h1 h2

private theorem al_zero_sep0_step (L R : List (ℕ × ℕ)) :
    (evalStackCfg .AL_n_n L ((0, 0) :: R)) [target_tm]⊢⁺
      evalStackCfg .AL_n_n ((0, 0) :: L) R :=
  stepPlus_conj_48_56 (al48_zero_sep0_step R L)

private theorem al_zero_sep0_sweep (k : ℕ) (L R : List (ℕ × ℕ)) :
    (evalStackCfg .AL_n_n L (List.replicate k (0, 0) ++ R)) [target_tm]⊢*
      evalStackCfg .AL_n_n (List.replicate k (0, 0) ++ L) R :=
  stepStar_conj_48_56 (al48_zero_sep0_sweep k R L)

private theorem modeA48_zero_z0_sweep (k : ℕ) (L U R : List (ℕ × ℕ)) :
    (ModeA L (List.replicate k (0, 0) ++ U) R) [tm48]⊢*
      ModeA L U (List.replicate k (0, 0) ++ R) := by
  induction k generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    have h1 := stepPlus_stepStar (step_A1 L (List.replicate k (0, 0) ++ U) R)
    have h2 := ih ((0, 0) :: R)
    rw [replicate_append_cons] at h2
    exact stepStar_trans h1 h2

private theorem modeA_zero_z0_sweep (k : ℕ) (L U R : List (ℕ × ℕ)) :
    (conjCfg σ_DABCFE true (ModeA R (List.replicate k (0, 0) ++ U) L)) [target_tm]⊢*
      conjCfg σ_DABCFE true (ModeA R U (List.replicate k (0, 0) ++ L)) :=
  stepStar_conj_48_56 (modeA48_zero_z0_sweep k R U L)

private theorem modeD48_drain_zero_z2_sweep (k : ℕ) (L U R : List (ℕ × ℕ)) :
    (ModeD L ((0, 0) :: (List.replicate k (0, 2) ++ U)) R) [tm48]⊢*
      ModeD L ((0, 0) :: U) (List.replicate (2 * k) (0, 0) ++ R) := by
  induction k generalizing R with
  | zero => simp only [Nat.mul_zero, List.replicate_zero, List.nil_append]; exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    have h1 := stepPlus_stepStar (step_D_0_0_zge2_B1 L 0 (List.replicate k (0, 2) ++ U) R)
    have h2 := ih ((0, 0) :: (0, 0) :: R)
    rw [replicate_append_cons, replicate_append_cons] at h2
    have hrep : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [hrep]
    simp only [List.replicate_succ, List.cons_append]
    exact stepStar_trans h1 h2

private theorem modeD_drain_zero_z2_sweep (k : ℕ) (L U R : List (ℕ × ℕ)) :
    (conjCfg σ_DABCFE true (ModeD R ((0, 0) :: (List.replicate k (0, 2) ++ U)) L)) [target_tm]⊢*
      conjCfg σ_DABCFE true (ModeD R ((0, 0) :: U) (List.replicate (2 * k) (0, 0) ++ L)) :=
  stepStar_conj_48_56 (modeD48_drain_zero_z2_sweep k R U L)

private theorem dl48_peel2_step (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_DL_n_0 ((a + 2, b) :: L) R) [tm48]⊢⁺ cfg_AL_n_n ((a, b) :: L) ((0, 1) :: R) := by
  unfold cfg_DL_n_0 cfg_AL_n_n
  rw [encLeft_succ (a + 1) b L, encLeft_succ a b L, encRight_d0_s1 R]
  execute 4

private theorem dl_peel2_step (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (evalStackCfg .DL_n_0 L ((a + 2, b) :: R)) [target_tm]⊢⁺
      evalStackCfg .AL_n_n ((0, 1) :: L) ((a, b) :: R) :=
  stepPlus_conj_48_56 (dl48_peel2_step a b R L)

private theorem lift_nonhalting_48_56 {m : StackMode} {L R : List (ℕ × ℕ)}
    (h : ∃ cfg', ((evalStackCfg48 m R L) [tm48]⊢⁺ cfg') ∧ IsInStackSystem48 cfg') :
    ∃ cfg', ((evalStackCfg m L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases h with ⟨_, hstep, ⟨m', R', L', rfl⟩⟩
  exact ⟨evalStackCfg m' L' R', stepPlus_conj_48_56 hstep, ⟨m', L', R', rfl⟩⟩

private theorem mode_BR_nil_L_nonhalting (R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .BR_n_n [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  apply lift_nonhalting_48_56
  dsimp only [evalStackCfg48]
  rcases R with _ | ⟨⟨_ | a', b⟩, R'⟩
  · refine ⟨cfg_DL_n_0 [] [(0, 0)], ?_, in_DL_n_0 [] [(0, 0)]⟩
    unfold cfg_BR_n_n cfg_DL_n_0
    rw [encRight_d0_s0 []]
    execute 2
  · rcases mod3_cases b with hb0 | hb1 | hb2
    · refine ⟨cfg_BR_n_n (bumpHead R') [(1, 0)], ?_, in_BR_n_n (bumpHead R') [(1, 0)]⟩
      unfold cfg_BR_n_n
      rw [encLeft_mod3 0 b R', hb0, encLeft_d0_s0 R', ← encLeft_cons_one R', encRight_d1_s0 []]
      execute 3
    · refine ⟨cfg_BR_n_n ((0, 0) :: R') [(1, 0)], ?_, in_BR_n_n ((0, 0) :: R') [(1, 0)]⟩
      unfold cfg_BR_n_n
      rw [encLeft_mod3 0 b R', hb1, encLeft_d0_s1 R', encLeft_d0_s0 R', encRight_d1_s0 []]
      execute 3
    · refine ⟨cfg_BR_n_n ((0, 1) :: R') [(1, 0)], ?_, in_BR_n_n ((0, 1) :: R') [(1, 0)]⟩
      unfold cfg_BR_n_n
      rw [encLeft_mod3 0 b R', hb2, encLeft_d0_s2 R', encLeft_d0_s1 R', encRight_d1_s0 []]
      execute 3
  · refine ⟨cfg_AL_n_n ((a', b) :: R') [(1, 0)], ?_, in_AL_n_n ((a', b) :: R') [(1, 0)]⟩
    unfold cfg_BR_n_n cfg_AL_n_n
    rw [encLeft_succ a' b R', encRight_d1_s0 []]
    execute 2

private theorem mode_AL_nil_R_nonhalting (L : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .AL_n_n L []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  apply lift_nonhalting_48_56
  dsimp only [evalStackCfg48]
  refine ⟨cfg_BR_n_n [(0, 0)] L, ?_, in_BR_n_n [(0, 0)] L⟩
  unfold cfg_AL_n_n cfg_BR_n_n
  rw [encLeft_d0_s0 []]
  execute 1

private theorem mode_AL_zero_R_nonhalting (b : ℕ) (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .AL_n_n L ((0, b) :: R)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  apply lift_nonhalting_48_56
  dsimp only [evalStackCfg48]
  rcases mod3_cases b with hb0 | hb1 | hb2
  · refine ⟨cfg_AL_n_n R ((0, 0) :: L), ?_, in_AL_n_n R ((0, 0) :: L)⟩
    have heq : cfg_AL_n_n ((0, b) :: R) L = cfg_AL_n_n ((0, 0) :: R) L := by
      unfold cfg_AL_n_n; rw [encLeft_mod3 0 b R, hb0]
    rw [heq]
    exact al48_zero_sep0_step R L
  · refine ⟨cfg_BR_n_n (bumpHead R) ((0, 0) :: L), ?_, in_BR_n_n (bumpHead R) ((0, 0) :: L)⟩
    unfold cfg_AL_n_n cfg_BR_n_n
    rw [encLeft_mod3 0 b R, hb1, encLeft_d0_s1 R, ← encLeft_cons_one R, encRight_d0_s0 L]
    execute 3
  · refine ⟨cfg_BR_n_n ((0, 0) :: R) ((0, 0) :: L), ?_, in_BR_n_n ((0, 0) :: R) ((0, 0) :: L)⟩
    unfold cfg_AL_n_n cfg_BR_n_n
    rw [encLeft_mod3 0 b R, hb2, encLeft_d0_s2 R, encLeft_d0_s0 R, encRight_d0_s0 L]
    execute 3

private theorem mode_DL_nil_R_nonhalting (L : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .DL_n_0 L []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  apply lift_nonhalting_48_56
  dsimp only [evalStackCfg48]
  refine ⟨cfg_AL_n_n [] L, ?_, in_AL_n_n [] L⟩
  unfold cfg_DL_n_0 cfg_AL_n_n
  execute 1

private theorem mode_DL_ge1_R_nonhalting (a b : ℕ) (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .DL_n_0 L ((a + 1, b) :: R)) [target_tm]⊢⁺ cfg') ∧
      IsInStackSystem cfg' := by
  apply lift_nonhalting_48_56
  dsimp only [evalStackCfg48]
  rcases a with _ | a'
  · rcases mod3_cases b with hb0 | hb1 | hb2
    · refine ⟨cfg_BR_n_n (bumpHead R) ((0, 1) :: L), ?_, in_BR_n_n (bumpHead R) ((0, 1) :: L)⟩
      unfold cfg_DL_n_0 cfg_BR_n_n
      rw [encLeft_mod3 (0 + 1) b R, hb0, encLeft_d1_s0 R, ← encLeft_cons_one R, encRight_d0_s1 L]
      execute 5
    · refine ⟨cfg_BR_n_n ((0, 0) :: R) ((0, 1) :: L), ?_, in_BR_n_n ((0, 0) :: R) ((0, 1) :: L)⟩
      unfold cfg_DL_n_0 cfg_BR_n_n
      rw [encLeft_mod3 (0 + 1) b R, hb1, encLeft_d1_s1 R, encLeft_d0_s0 R, encRight_d0_s1 L]
      execute 5
    · refine ⟨cfg_BR_n_n ((0, 1) :: R) ((0, 1) :: L), ?_, in_BR_n_n ((0, 1) :: R) ((0, 1) :: L)⟩
      unfold cfg_DL_n_0 cfg_BR_n_n
      rw [encLeft_mod3 (0 + 1) b R, hb2, encLeft_d1_s2 R, encLeft_d0_s1 R, encRight_d0_s1 L]
      execute 5
  · exact ⟨cfg_AL_n_n ((a', b) :: R) ((0, 1) :: L), dl48_peel2_step a' b R L,
      in_AL_n_n ((a', b) :: R) ((0, 1) :: L)⟩

private theorem mode_DL_zero_sep1_R_nonhalting (b : ℕ) (L R : List (ℕ × ℕ)) (hb : b % 3 = 1) :
    ∃ cfg', ((evalStackCfg .DL_n_0 L ((0, b) :: R)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  apply lift_nonhalting_48_56
  dsimp only [evalStackCfg48]
  refine ⟨cfg_AL_n_n R ((2, 0) :: L), ?_, in_AL_n_n R ((2, 0) :: L)⟩
  unfold cfg_DL_n_0 cfg_AL_n_n
  rw [encLeft_mod3 0 b R, hb, encLeft_d0_s1 R, encRight_d2_s0 L]
  execute 5

private theorem mode_DL_zero_sep2_R_nonhalting (b : ℕ) (L R : List (ℕ × ℕ)) (hb : b % 3 = 2) :
    ∃ cfg', ((evalStackCfg .DL_n_0 L ((0, b) :: R)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  apply lift_nonhalting_48_56
  dsimp only [evalStackCfg48]
  refine ⟨cfg_BR_n_n (bumpHead R) ((2, 0) :: L), ?_, in_BR_n_n (bumpHead R) ((2, 0) :: L)⟩
  unfold cfg_DL_n_0 cfg_BR_n_n
  rw [encLeft_mod3 0 b R, hb, encLeft_d0_s2 R, ← encLeft_cons_one R, encRight_d2_s0 L]
  execute 6

private def normStackL2 (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.map (fun p => (p.1, p.2 % 2))

private def normStackR3 (R : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  R.map (fun p => (p.1, p.2 % 3))

private theorem encRight_normStackL2 (L : List (ℕ × ℕ)) :
    encRight (normStackL2 L) = encRight L := by
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨d, b⟩
    change encRight ((d, b % 2) :: normStackL2 L') = encRight ((d, b) :: L')
    rw [encRight_cons, encRight_cons, ih, Nat.mod_mod]

private theorem encLeft_normStackR3 (R : List (ℕ × ℕ)) :
    encLeft (normStackR3 R) = encLeft R := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨a, b⟩
    change encLeft ((a, b % 3) :: normStackR3 R') = encLeft ((a, b) :: R')
    rw [encLeft_cons, encLeft_cons, ih, Nat.mod_mod]

private theorem normStackL2_valid (L : List (ℕ × ℕ)) :
    ∀ p ∈ normStackL2 L, p.2 < 2 := by
  intro p hp
  simp only [normStackL2, List.mem_map] at hp
  rcases hp with ⟨⟨d, b⟩, _, rfl⟩
  exact Nat.mod_lt b (by decide)

private theorem normStackR3_valid (R : List (ℕ × ℕ)) :
    ∀ p ∈ normStackR3 R, p.2 < 3 := by
  intro p hp
  simp only [normStackR3, List.mem_map] at hp
  rcases hp with ⟨⟨a, b⟩, _, rfl⟩
  exact Nat.mod_lt b (by decide)

private theorem evalStackCfg_norm (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m (normStackL2 L) (normStackR3 R) = evalStackCfg m L R := by
  cases m <;> simp only [evalStackCfg, evalStackCfg48, cfg_BR_n_n, cfg_AL_n_n, cfg_DL_n_0,
    encRight_normStackL2, encLeft_normStackR3]

private def ValidStack56 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, (∀ p ∈ L, p.2 < 2) ∧ (∀ p ∈ R, p.2 < 3) ∧ cfg = evalStackCfg m L R

private theorem validStack56_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack56 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, _, _, hcfg⟩
  exact ⟨m, L, R, hcfg⟩

private theorem isInStackSystem_iff_validStack56 (cfg : Cfg (Fin 2) (Fin 6)) :
    IsInStackSystem cfg ↔ ValidStack56 cfg := by
  constructor
  · rintro ⟨m, L, R, rfl⟩
    exact ⟨m, normStackL2 L, normStackR3 R, normStackL2_valid L, normStackR3_valid R,
      (evalStackCfg_norm m L R).symm⟩
  · exact validStack56_subset cfg

private theorem init_reaches_validStack56 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack56 cfg₀ := by
  rcases init_reaches_stack_system with ⟨m_g, L_g, R_g, hstep, _, _⟩
  exact ⟨evalStackCfg m_g L_g R_g, hstep,
    (isInStackSystem_iff_validStack56 (evalStackCfg m_g L_g R_g)).mp ⟨m_g, L_g, R_g, rfl⟩⟩

private theorem validStack56_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack56 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (ValidStack56 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases stack_system_closed cfg (validStack56_subset cfg h) with ⟨cfg', hstep, hin | hhalt⟩
  · exact ⟨cfg', hstep, Or.inl ((isInStackSystem_iff_validStack56 cfg').mp hin)⟩
  · exact ⟨cfg', hstep, Or.inr hhalt⟩

-- ============================================================================
-- Section 7B: Sub-Alphabet Non-Halting Shields, Turnarounds, and Halting
-- Counterexamples in ValidStack56
-- ============================================================================

private theorem lift_halts_48_56 {c : Cfg (Fin 2) (Fin 6)}
    (h : ∃ cfg', (c [tm48]⊢⁺ cfg') ∧ (step tm48 cfg').isNone) :
    ∃ cfg', ((conjCfg σ_DABCFE true c) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  rcases h with ⟨cfg', hstep, hhalt⟩
  refine ⟨conjCfg σ_DABCFE true cfg', stepPlus_conj_48_56 hstep, ?_⟩
  rw [step_conj_eq tableIso_48_56, Option.isNone_map]
  exact hhalt

/-- Non-halting transition in mode `DL_n_0` for a singleton `(0, b)` on `R` with `b % 3 = 0`. -/
private theorem mode_DL_zero_sep0_nil_R_nonhalting (b : ℕ) (L : List (ℕ × ℕ)) (hb : b % 3 = 0) :
    ∃ cfg', ((evalStackCfg .DL_n_0 L [(0, b)]) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  apply lift_nonhalting_48_56
  dsimp only [evalStackCfg48]
  refine ⟨cfg_AL_n_n [] ((2, 0) :: L), ?_, in_AL_n_n [] ((2, 0) :: L)⟩
  unfold cfg_DL_n_0 cfg_AL_n_n
  rw [encLeft_mod3 0 b [], hb, encLeft_d0_s0 [], encRight_d2_s0 L]
  execute 5

/-- Non-halting transition in mode `DL_n_0` when `R = (0, b1) :: (0, b2) :: R'` with `b1 % 3 =
  0`. -/
private theorem mode_DL_zero_sep0_zero_R_nonhalting (b1 b2 : ℕ) (L R : List (ℕ × ℕ)) (hb1 : b1 % 3
  = 0) :
    ∃ cfg', ((evalStackCfg .DL_n_0 L ((0, b1) :: (0, b2) :: R)) [target_tm]⊢⁺ cfg') ∧
      IsInStackSystem cfg' := by
  apply lift_nonhalting_48_56
  dsimp only [evalStackCfg48]
  rcases mod3_cases b2 with hb2_0 | hb2_1 | hb2_2
  · refine ⟨cfg_AL_n_n R ((0, 1) :: (0, 0) :: L), ?_, in_AL_n_n R ((0, 1) :: (0, 0) :: L)⟩
    unfold cfg_DL_n_0 cfg_AL_n_n
    rw [encLeft_mod3 0 b1 ((0, b2) :: R), hb1, encLeft_d0_s0 ((0, b2) :: R),
      encLeft_mod3 0 b2 R, hb2_0, encLeft_d0_s0 R, encRight_d0_s1 ((0, 0) :: L), encRight_d0_s0 L]
    execute 4
  · refine ⟨cfg_BR_n_n (bumpHead R) ((0, 1) :: (0, 0) :: L), ?_,
      in_BR_n_n (bumpHead R) ((0, 1) :: (0, 0) :: L)⟩
    unfold cfg_DL_n_0 cfg_BR_n_n
    rw [encLeft_mod3 0 b1 ((0, b2) :: R), hb1, encLeft_d0_s0 ((0, b2) :: R),
      encLeft_mod3 0 b2 R, hb2_1, encLeft_d0_s1 R, ← encLeft_cons_one R,
      encRight_d0_s1 ((0, 0) :: L), encRight_d0_s0 L]
    execute 5
  · refine ⟨cfg_BR_n_n ((0, 0) :: R) ((0, 1) :: (0, 0) :: L), ?_,
      in_BR_n_n ((0, 0) :: R) ((0, 1) :: (0, 0) :: L)⟩
    unfold cfg_DL_n_0 cfg_BR_n_n
    rw [encLeft_mod3 0 b1 ((0, b2) :: R), hb1, encLeft_d0_s0 ((0, b2) :: R),
      encLeft_mod3 0 b2 R, hb2_2, encLeft_d0_s2 R, encLeft_d0_s0 R,
      encRight_d0_s1 ((0, 0) :: L), encRight_d0_s0 L]
    execute 5

/-- Right-stack sub-alphabet shield where every block on `R` has `a = 0`. -/
private def AllZeroFirst (R : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ R, p.1 = 0

/-- Under `AllZeroFirst R`, mode `AL_n_n` is unconditionally non-halting and steps into
  `ValidStack56`. -/
private theorem mode_AL_allZeroFirst_R_nonhalting (L R : List (ℕ × ℕ)) (hR : AllZeroFirst R) :
    ∃ cfg', ((evalStackCfg .AL_n_n L R) [target_tm]⊢⁺ cfg') ∧ ValidStack56 cfg' := by
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · obtain ⟨cfg', hstep, hin⟩ := mode_AL_nil_R_nonhalting L
    exact ⟨cfg', hstep, (isInStackSystem_iff_validStack56 cfg').mp hin⟩
  · have ha : a = 0 := hR (a, b) (List.mem_cons.mpr (Or.inl rfl))
    subst ha
    obtain ⟨cfg', hstep, hin⟩ := mode_AL_zero_R_nonhalting b L R'
    exact ⟨cfg', hstep, (isInStackSystem_iff_validStack56 cfg').mp hin⟩

/-- Under `AllZeroFirst R`, mode `DL_n_0` is unconditionally non-halting and steps into
  `ValidStack56`. -/
private theorem mode_DL_allZeroFirst_R_nonhalting (L R : List (ℕ × ℕ)) (hR : AllZeroFirst R) :
    ∃ cfg', ((evalStackCfg .DL_n_0 L R) [target_tm]⊢⁺ cfg') ∧ ValidStack56 cfg' := by
  rcases R with _ | ⟨⟨a1, b1⟩, R1⟩
  · obtain ⟨cfg', hstep, hin⟩ := mode_DL_nil_R_nonhalting L
    exact ⟨cfg', hstep, (isInStackSystem_iff_validStack56 cfg').mp hin⟩
  · have ha1 : a1 = 0 := hR (a1, b1) (List.mem_cons.mpr (Or.inl rfl))
    subst ha1
    rcases mod3_cases b1 with hb0 | hb1 | hb2
    · rcases R1 with _ | ⟨⟨a2, b2⟩, R2⟩
      · obtain ⟨cfg', hstep, hin⟩ := mode_DL_zero_sep0_nil_R_nonhalting b1 L hb0
        exact ⟨cfg', hstep, (isInStackSystem_iff_validStack56 cfg').mp hin⟩
      · have ha2 : a2 = 0 := hR (a2,
          b2) (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
        subst ha2
        obtain ⟨cfg', hstep, hin⟩ := mode_DL_zero_sep0_zero_R_nonhalting b1 b2 L R2 hb0
        exact ⟨cfg', hstep, (isInStackSystem_iff_validStack56 cfg').mp hin⟩
    · obtain ⟨cfg', hstep, hin⟩ := mode_DL_zero_sep1_R_nonhalting b1 L R1 hb1
      exact ⟨cfg', hstep, (isInStackSystem_iff_validStack56 cfg').mp hin⟩
    · obtain ⟨cfg', hstep, hin⟩ := mode_DL_zero_sep2_R_nonhalting b1 L R1 hb2
      exact ⟨cfg', hstep, (isInStackSystem_iff_validStack56 cfg').mp hin⟩

/-- Boundary turnaround at `L = []` in mode `BR_n_n` when the top of `R` is `(a + 1, b)`. -/
private theorem turnaround_BR_nil_L_ge1_to_AL (a b : ℕ) (R : List (ℕ × ℕ)) :
    (evalStackCfg .BR_n_n [] ((a + 1, b) :: R)) [target_tm]⊢⁺
      evalStackCfg .AL_n_n [(1, 0)] ((a, b) :: R) := by
  apply stepPlus_conj_48_56
  dsimp only [evalStackCfg48]
  unfold cfg_BR_n_n cfg_AL_n_n
  rw [encLeft_succ a b R, encRight_d1_s0 []]
  execute 2

/-- Explicit halting branch in mode `AL_n_n`: when the top block on `R` has `a ≥ 1`,
`evalStackCfg .AL_n_n L ((a + 1, b) :: R)` halts in 1 TM step. -/
private theorem mode_AL_ge1_R_halts (a b : ℕ) (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .AL_n_n L ((a + 1, b) :: R)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  apply lift_halts_48_56
  dsimp only [evalStackCfg48]
  rcases mod3_cases b with hb4_0 | hb4_1 | hb4_2
  · refine ⟨⟨some F, ⟨1, (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encLeft R),
      (0 : Fin 2) >> encRight L⟩⟩, ?_, rfl⟩
    unfold cfg_AL_n_n
    rw [encLeft_mod3 (a + 1) b R, hb4_0, encLeft_succ a 0 R, encLeft_run_s0 a R]
    iterate 1 step
    finish
  · refine ⟨⟨some F, ⟨1, (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> (0 : Fin 2) >> encLeft R),
      (0 : Fin 2) >> encRight L⟩⟩, ?_, rfl⟩
    unfold cfg_AL_n_n
    rw [encLeft_mod3 (a + 1) b R, hb4_1, encLeft_succ a 1 R, encLeft_run_s1 a R]
    iterate 1 step
    finish
  · refine
      ⟨⟨some F,
        ⟨1, (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft R),
      (0 : Fin 2) >> encRight L⟩⟩, ?_, rfl⟩
    unfold cfg_AL_n_n
    rw [encLeft_mod3 (a + 1) b R, hb4_2, encLeft_succ a 2 R, encLeft_run_s2 a R]
    iterate 1 step
    finish

/-- Explicit halting branch in mode `DL_n_0`: when `R = (0, b1) :: (a2 + 1, b2) :: R'` with
`b1 % 3 = 0`, the machine halts in 3 TM steps. -/
private theorem mode_DL_zero_sep0_ge1_R_halts (b1 a2 b2 : ℕ) (L R : List (ℕ × ℕ)) (hb1 : b1 % 3 =
  0) :
    ∃ cfg', ((evalStackCfg .DL_n_0 L ((0, b1) :: (a2 + 1, b2) :: R)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  apply lift_halts_48_56
  dsimp only [evalStackCfg48]
  rcases mod3_cases b2 with hb12_0 | hb12_1 | hb12_2
  · refine ⟨⟨some F, ⟨1, (([1] : List (Fin 2)) ^ a2) +> ((0 : Fin 2) >> encLeft R),
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight L⟩⟩, ?_, rfl⟩
    unfold cfg_DL_n_0
    rw [encLeft_mod3 0 b1 ((a2 + 1, b2) :: R), hb1, encLeft_d0_s0 ((a2 + 1, b2) :: R),
      encLeft_mod3 (a2 + 1) b2 R, hb12_0, encLeft_succ a2 0 R, encLeft_run_s0 a2 R]
    iterate 3 step
    finish
  · refine ⟨⟨some F, ⟨1, (([1] : List (Fin 2)) ^ a2) +> ((0 : Fin 2) >> (0 : Fin 2) >> encLeft R),
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight L⟩⟩, ?_, rfl⟩
    unfold cfg_DL_n_0
    rw [encLeft_mod3 0 b1 ((a2 + 1, b2) :: R), hb1, encLeft_d0_s0 ((a2 + 1, b2) :: R),
      encLeft_mod3 (a2 + 1) b2 R, hb12_1, encLeft_succ a2 1 R, encLeft_run_s1 a2 R]
    iterate 3 step
    finish
  · refine
      ⟨⟨some F,
        ⟨1, (([1] : List (Fin 2)) ^ a2) +> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft R),
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight L⟩⟩, ?_, rfl⟩
    unfold cfg_DL_n_0
    rw [encLeft_mod3 0 b1 ((a2 + 1, b2) :: R), hb1, encLeft_d0_s0 ((a2 + 1, b2) :: R),
      encLeft_mod3 (a2 + 1) b2 R, hb12_2, encLeft_succ a2 2 R, encLeft_run_s2 a2 R]
    iterate 3 step
    finish

/-- Explicit halting counterexample inside `ValidStack56` in mode `AL_n_n`. -/
private theorem counterexample_validStack_AL_ge1_R_halts (a : ℕ) :
    ValidStack56 (evalStackCfg .AL_n_n [] [(a + 1, 0)]) ∧
      ∃ cfg', ((evalStackCfg .AL_n_n [] [(a + 1, 0)]) [target_tm]⊢⁺ cfg') ∧
        (step target_tm cfg').isNone :=
  ⟨(isInStackSystem_iff_validStack56 _).mp ⟨.AL_n_n, [], [(a + 1, 0)], rfl⟩,
    mode_AL_ge1_R_halts a 0 [] []⟩

/-- Multi-step halting preimage inside `ValidStack56` starting from the 1-step halt-free mode
`BR_n_n`:
`evalStackCfg .BR_n_n [] [(a + 2, 0)]` turns around into `evalStackCfg .AL_n_n [(1, 0)] [(a + 1,
  0)]`
and halts. -/
private theorem counterexample_validStack_BR_nil_L_ge2_halts (a : ℕ) :
    ValidStack56 (evalStackCfg .BR_n_n [] [(a + 2, 0)]) ∧
      ∃ cfg', ((evalStackCfg .BR_n_n [] [(a + 2, 0)]) [target_tm]⊢⁺ cfg') ∧
        (step target_tm cfg').isNone := by
  refine ⟨(isInStackSystem_iff_validStack56 _).mp ⟨.BR_n_n, [], [(a + 2, 0)], rfl⟩, ?_⟩
  obtain ⟨cfg', hstep, hhalt⟩ := mode_AL_ge1_R_halts a 0 [(1, 0)] []
  exact ⟨cfg', stepPlus_trans (turnaround_BR_nil_L_ge1_to_AL (a + 1) 0 []) hstep, hhalt⟩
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
  refine Or.inr ⟨.AL_n_n, .AL_n_n, (0, 0), id, fun L => (0, 0) :: L, fun s => by simp, ?_⟩
  intro z L R
  exact al_zero_sep0_step L (z :: R)

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  ⟨StackMode, (1 : Fin 2), (0 : Fin 2), encRight, encLeft, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩, rfl, rfl, audit_encRight_head, audit_encLeft_head,
    audit_encRight_not_surjective, audit_encLeft_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RDHHH
