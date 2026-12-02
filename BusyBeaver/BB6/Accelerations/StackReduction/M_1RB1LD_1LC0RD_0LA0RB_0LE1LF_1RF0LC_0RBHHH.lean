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
# Busy Beaver Holdout `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`

Formal `HasStackReduction` proof for `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`,
a 5-mode (`FB_n_n`, `CL_n_n`, `DB_n_n`, `DL_n_n`, `BR_0_n`) asymmetric `(1, 3)`-separator
pair-stack (`dSym = 1, sSym = 0`). The nested `BR0` token loop is closed by nested strong
induction on `(zTotal, countW1)` together with the well-founded prefix-decrement order
`ChargeLt` on `chargesU` (`acc_chargeLt`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RBHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 1 => none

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

-- ============================================================================
-- 2nd-Order Digit-Stack Encodings (left: stride 1, offset 1, maxSep 1;
-- right: stride 1, offset 1, maxSep 3)
-- ============================================================================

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

private theorem encLeft_mod1 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 1) :: L) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons]
  rw [show 1 * (a + 1) + 1 = 1 + (1 * a + 1) by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_d0_s0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d1_s0 (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d2_s0 (L : List (ℕ × ℕ)) :
    encLeft ((2,
      0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_run_s0 (a : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      0) :: L) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encLeft L) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encLeft_succ, ih]; normalize

private theorem encRight_mod3 (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a, b) :: R) = encRight ((a, b % 3) :: R) := by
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

private theorem encRight_d0_s2 (R : List (ℕ × ℕ)) :
    encRight ((0,
      2) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d1_s0 (R : List (ℕ × ℕ)) :
    encRight ((1, 0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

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

private theorem encRight_run_s2 (a : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a,
      2) :: R) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R) := by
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

@[simp] private theorem encRight_head (a b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((a, b) :: R)).head = 1 := by
  rw [encRight_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

@[simp] private theorem cons_one_encRight_tail (a b : ℕ) (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> (encRight ((a, b) :: R)).tail = encRight ((a, b) :: R) := by
  have h := Turing.ListBlank.cons_head_tail (encRight ((a, b) :: R))
  rwa [encRight_head] at h

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [encLeft_nil, encRight_nil, encLeft_cons_one, encRight_cons_one, encRight_head,
    cons_one_encRight_tail, multiStep_zero, listblank_append_cons, listblank_append_nil,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head, default_tail,
        zero_cons_default, pow_zero_list, pow_succ_list, nil_append_list, cons_append_list,
          ones_append_cons_one, zeros_append_cons_zero, pow_append_pow, zeros_append_default,
            Nat.mul_zero, Nat.mul_add, Nat.mul_one]
  try rfl))
local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

private def cfg_FB_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_CL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{C}} (encRight R)

private def cfg_DB_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_DL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{D}} (encRight R)

private def cfg_BR_0_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((0 : Fin 2) >> encLeft L) {{B}}> (encRight R)

private inductive StackMode
  | FB_n_n
  | CL_n_n
  | DB_n_n
  | DL_n_n
  | BR_0_n
  deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .FB_n_n, L, R => cfg_FB_n_n L R
  | .CL_n_n, L, R => cfg_CL_n_n L R
  | .DB_n_n, L, R => cfg_DB_n_n L R
  | .DL_n_n, L, R => cfg_DL_n_n L R
  | .BR_0_n, L, R => cfg_BR_0_n L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- Inner Transducer over LTok
-- ============================================================================

private inductive LTok where
  | Z
  | D (a : ℕ)

@[simp] private def encLTok : List LTok → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], Z => Z
  | .Z :: U, Z => (0 : Fin 2) >> encLTok U Z
  | .D a :: U, Z => (([1] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> encLTok U Z)

@[simp] private def isAllDig : List LTok → Bool
  | [] => true
  | .Z :: _ => false
  | .D _ :: U => isAllDig U

@[simp] private def toStack : List LTok → List (ℕ × ℕ)
  | [] => []
  | .Z :: U => toStack U
  | .D a :: U => (a, 0) :: toStack U

private theorem encLTok_Da_zero (U : List LTok) (Z : ListBlank (Fin 2)) :
    encLTok (.D 0 :: U) Z = (1 : Fin 2) >> (0 : Fin 2) >> encLTok U Z := rfl

private theorem encLTok_Da_succ (a : ℕ) (U : List LTok) (Z : ListBlank (Fin 2)) :
    encLTok (.D (a + 1) :: U) Z = (1 : Fin 2) >> encLTok (.D a :: U) Z := by
  simp only [encLTok, pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]

private theorem encLTok_allDig (U : List LTok) (hU : isAllDig U = true) (L : List (ℕ × ℕ)) :
    encLTok U (encLeft L) = encLeft (toStack U ++ L) := by
  induction U with
  | nil => rfl
  | cons t U1 ih =>
    cases t with
    | Z => simp [isAllDig] at hU
    | D a =>
      simp only [isAllDig] at hU
      simp only [toStack, List.cons_append]
      rw [encLeft_run_s0 a (toStack U1 ++ L), ← ih hU]
      simp only [encLTok, pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]

private def cfg_BR0_tok (U : List LTok) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((0 : Fin 2) >> encLTok U (encLeft L)) {{B}}> (encRight R)

private def cfg_DB_tok (U : List LTok) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, encLTok U (encLeft L), encRight R⟩⟩

private theorem br0_tok_in_stack (U : List LTok) (hU : isAllDig U = true) (L R : List (ℕ × ℕ)) :
    IsInStackSystem (cfg_BR0_tok U L R) := by
  refine ⟨.BR_0_n, toStack U ++ L, R, ?_⟩
  unfold cfg_BR0_tok evalStackCfg cfg_BR_0_n
  rw [encLTok_allDig U hU L]

private theorem db_tok_in_stack (U : List LTok) (hU : isAllDig U = true) (L R : List (ℕ × ℕ)) :
    IsInStackSystem (cfg_DB_tok U L R) := by
  refine ⟨.DB_n_n, toStack U ++ L, R, ?_⟩
  unfold cfg_DB_tok evalStackCfg cfg_DB_n_n
  rw [encLTok_allDig U hU L]

-- ============================================================================
-- 21 Constant-Step Micro-Step Lemmas for Inner Transducer
-- ============================================================================

private theorem db_exit_Z (L R : List (ℕ × ℕ)) :
    (cfg_DB_tok [.Z] L R) [target_tm]⊢⁺ (cfg_FB_n_n (bumpHead L) R) := by
  unfold cfg_DB_tok cfg_FB_n_n
  simp only [encLTok]
  rw [← encLeft_cons_one L]
  execute 2

private theorem db_step_Z_Z (U2 : List LTok) (L R : List (ℕ × ℕ)) :
    (cfg_DB_tok (.Z :: .Z :: U2) L R) [target_tm]⊢⁺ (cfg_BR0_tok (.D 0 :: U2) L R) := by
  unfold cfg_DB_tok cfg_BR0_tok
  simp only [encLTok]
  execute 3

private theorem db_step_Z_Da (a : ℕ) (U2 : List LTok) (L R : List (ℕ × ℕ)) :
    (cfg_DB_tok (.Z :: .D a :: U2) L R) [target_tm]⊢⁺ (cfg_BR0_tok (.D (a + 1) :: U2) L R) := by
  unfold cfg_DB_tok cfg_BR0_tok
  rw [encLTok_Da_succ a U2 (encLeft L)]
  simp only [encLTok]
  execute 3

private theorem db_step_D0_Z (U2 : List LTok) (L R : List (ℕ × ℕ)) :
    (cfg_DB_tok (.D 0 :: .Z :: U2) L R) [target_tm]⊢⁺ (cfg_DB_tok U2 L ((0, 0) :: bumpHead R)) := by
  unfold cfg_DB_tok
  rw [encRight_d0_s0 (bumpHead R), ← encRight_cons_one R]
  simp only [encLTok]
  execute 13

private theorem db_step_D0_D0 (U2 : List LTok) (L R : List (ℕ × ℕ)) :
    (cfg_DB_tok (.D 0 :: .D 0 :: U2) L R) [target_tm]⊢⁺ (cfg_DB_tok U2 L ((0, 2) :: R)) := by
  unfold cfg_DB_tok
  rw [encRight_d0_s2 R]
  simp only [encLTok]
  execute 4

private theorem db_step_D0_D1_nil (L R : List (ℕ × ℕ)) :
    (cfg_DB_tok [.D 0,
      .D 1] L R) [target_tm]⊢⁺ (cfg_FB_n_n (bumpHead L) ((0, 0) :: (0, 0) :: R)) := by
  unfold cfg_DB_tok cfg_FB_n_n
  rw [encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R, ← encLeft_cons_one L]
  simp only [encLTok]
  execute 18

private theorem db_step_D0_D1_Z (U3 : List LTok) (L R : List (ℕ × ℕ)) :
    (cfg_DB_tok (.D 0 :: .D 1 :: .Z :: U3) L R) [target_tm]⊢⁺ (cfg_BR0_tok (.D 0 :: U3) L ((0,
      0) :: (0, 0) :: R)) := by
  unfold cfg_DB_tok cfg_BR0_tok
  rw [encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R]
  simp only [encLTok]
  execute 19

private theorem db_step_D0_D1_Da (a : ℕ) (U3 : List LTok) (L R : List (ℕ × ℕ)) :
    (cfg_DB_tok (.D 0 :: .D 1 :: .D a :: U3) L R) [target_tm]⊢⁺ (cfg_BR0_tok (.D (a + 1) :: U3) L
      ((0, 0) :: (0, 0) :: R)) := by
  unfold cfg_DB_tok cfg_BR0_tok
  rw [encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R, encLTok_Da_succ a U3 (encLeft L)]
  simp only [encLTok]
  execute 19

private theorem db_step_D0_Da2 (a : ℕ) (U2 : List LTok) (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DB_tok (.D 0 :: .D (a + 2) :: U2) L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine ⟨⟨some F, ⟨1, (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encLTok U2 (encLeft L)),
    (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩,
      ?_, Or.inr rfl⟩
  unfold cfg_DB_tok
  rw [encLTok_Da_zero, encLTok_Da_succ (a + 1), encLTok_Da_succ a]
  simp only [encLTok]
  execute 5

private theorem db_step_D1 (U1 : List LTok) (L R : List (ℕ × ℕ)) :
    (cfg_DB_tok (.D 1 :: U1) L R) [target_tm]⊢⁺ (cfg_BR0_tok (.D 0 :: .Z :: U1) L R) := by
  unfold cfg_DB_tok cfg_BR0_tok
  simp only [encLTok]
  execute 15

private theorem db_step_D2 (U1 : List LTok) (L R : List (ℕ × ℕ)) :
    (cfg_DB_tok (.D 2 :: U1) L R) [target_tm]⊢⁺ (cfg_DB_tok U1 L ((0, 0) :: (0, 0) :: R)) := by
  unfold cfg_DB_tok
  rw [encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R]
  simp only [encLTok]
  execute 6

private theorem db_step_D3 (U1 : List LTok) (L R : List (ℕ × ℕ)) :
    (cfg_DB_tok (.D 3 :: U1) L R) [target_tm]⊢⁺ (cfg_BR0_tok (.D 0 :: .D 0 :: .Z :: U1) L R) := by
  unfold cfg_DB_tok cfg_BR0_tok
  simp only [encLTok]
  execute 19

private theorem db_step_Da4 (a : ℕ) (U1 : List LTok) (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DB_tok (.D (a + 4) :: U1) L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine ⟨⟨some F, ⟨1, (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encLTok U1 (encLeft L)),
    (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩,
      ?_, Or.inr rfl⟩
  unfold cfg_DB_tok
  rw [encLTok_Da_succ (a + 3), encLTok_Da_succ (a + 2), encLTok_Da_succ (a + 1), encLTok_Da_succ a]
  simp only [encLTok]
  execute 7

private theorem br0_step_R_succ (U : List LTok) (L : List (ℕ × ℕ)) (a b : ℕ) (R1 : List (ℕ × ℕ)) :
    (cfg_BR0_tok U L ((a + 1, b) :: R1)) [target_tm]⊢⁺ (cfg_BR0_tok (.Z :: U) L ((a,
      b) :: R1)) := by
  unfold cfg_BR0_tok
  rw [encRight_succ a b R1]
  simp only [encLTok]
  iterate 1 step
  simp only [encRight_head]
  iterate 2 step
  finish

private theorem br0_step_R_0_0 (U : List LTok) (L R1 : List (ℕ × ℕ)) :
    (cfg_BR0_tok U L ((0, 0) :: R1)) [target_tm]⊢⁺ (cfg_BR0_tok (.D 0 :: U) L R1) := by
  unfold cfg_BR0_tok
  rw [encRight_d0_s0 R1]
  simp only [encLTok]
  execute 4

private theorem br0_step_R_0_1 (U : List LTok) (L R1 : List (ℕ × ℕ)) :
    (cfg_BR0_tok U L ((0, 1) :: R1)) [target_tm]⊢⁺ (cfg_DB_tok U L ((0, 0) :: bumpHead R1)) := by
  unfold cfg_BR0_tok cfg_DB_tok
  rw [encRight_d0_s1 R1, encRight_d0_s0 (bumpHead R1), ← encRight_cons_one R1]
  execute 7

private theorem br0_step_R_0_2 (U : List LTok) (L R1 : List (ℕ × ℕ)) :
    (cfg_BR0_tok U L ((0, 2) :: R1)) [target_tm]⊢⁺ (cfg_DB_tok U L ((0, 0) :: (0, 0) :: R1)) := by
  unfold cfg_BR0_tok cfg_DB_tok
  rw [encRight_d0_s2 R1, encRight_d0_s0 ((0, 0) :: R1), encRight_d0_s0 R1]
  execute 7

private theorem br0_step_nil_Z (U1 : List LTok) (L : List (ℕ × ℕ)) :
    (cfg_BR0_tok (.Z :: U1) L []) [target_tm]⊢⁺ (cfg_DB_tok (.Z :: U1) L [(0, 0), (0, 0)]) := by
  unfold cfg_BR0_tok cfg_DB_tok
  rw [encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
  simp only [encLTok, encRight_nil]
  execute 15

private theorem br0_step_nil_D0 (U1 : List LTok) (L : List (ℕ × ℕ)) :
    (cfg_BR0_tok (.D 0 :: U1) L []) [target_tm]⊢⁺ (cfg_DB_tok U1 L [(0, 0), (0, 0)]) := by
  unfold cfg_BR0_tok cfg_DB_tok
  rw [encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
  simp only [encLTok, encRight_nil]
  execute 3

private theorem br0_step_nil_D1 (U1 : List LTok) (L : List (ℕ × ℕ)) :
    (cfg_BR0_tok (.D 1 :: U1) L []) [target_tm]⊢⁺ (cfg_DB_tok U1 L [(0, 0), (1, 0), (0, 0)]) := by
  unfold cfg_BR0_tok cfg_DB_tok
  rw [encRight_d0_s0 [(1, 0), (0, 0)], encRight_d1_s0 [(0, 0)], encRight_d0_s0 []]
  simp only [encLTok, encRight_nil]
  execute 32

private theorem br0_step_nil_Da2 (a : ℕ) (U1 : List LTok) (L : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR0_tok (.D (a + 2) :: U1) L []) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine ⟨⟨some F, ⟨1, (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encLTok U1 (encLeft L)),
    (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default⟩⟩, ?_, Or.inr rfl⟩
  unfold cfg_BR0_tok
  rw [encLTok_Da_succ (a + 1), encLTok_Da_succ a]
  simp only [encLTok, encRight_nil]
  execute 4

-- ============================================================================
-- Termination Measure and Odometer Ordering for Inner Transducer
-- ============================================================================

private def w1Bit (w : ℕ) : ℕ := if w % 3 = 1 then 1 else 0

@[simp] private theorem w1Bit_0 : w1Bit 0 = 0 := rfl
@[simp] private theorem w1Bit_1 : w1Bit 1 = 1 := rfl
@[simp] private theorem w1Bit_2 : w1Bit 2 = 0 := rfl

@[simp] private def zU : List LTok → ℕ
  | [] => 0
  | .Z :: U => zU U + 1
  | .D a :: U => zU U + a

@[simp] private def zR : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, w) :: R => zR R + a + w1Bit w

@[simp] private def zTotal (U : List LTok) (R : List (ℕ × ℕ)) : ℕ :=
  zU U + zR R

@[simp] private def countW1 : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, w) :: R => countW1 R + w1Bit w

@[simp] private def numD : List LTok → ℕ
  | [] => 0
  | .Z :: U => numD U
  | .D _ :: U => numD U + 1

@[simp] private def chargesU : List LTok → List ℕ
  | [] => []
  | .Z :: U => chargesU U ++ [2 * numD U]
  | .D a :: U => chargesU U ++ List.replicate a (2 * numD U + 1)

private theorem list_replicate_succ_snoc (n : ℕ) (x : ℕ) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc List.replicate (k + 1 + 1) x
      _ = x :: List.replicate (k + 1) x := rfl
      _ = x :: (List.replicate k x ++ [x]) := by rw [ih]
      _ = List.replicate (k + 1) x ++ [x] := rfl

private theorem chargesU_Da_succ (a : ℕ) (U : List LTok) :
    chargesU (.D (a + 1) :: U) = chargesU (.D a :: U) ++ [2 * numD U + 1] := by
  simp only [chargesU, list_replicate_succ_snoc a (2 * numD U + 1), List.append_assoc]

private theorem chargesU_length (U : List LTok) : (chargesU U).length = zU U := by
  induction U with
  | nil => rfl
  | cons t U1 ih =>
    cases t with
    | Z => simp [chargesU, zU, ih]
    | D a => simp [chargesU, zU, ih]

private inductive PrefixDecr : List ℕ → List ℕ → Prop
  | head {x y : ℕ} {xs ys : List ℕ} (h : x < y) : PrefixDecr (x :: xs) (y :: ys)
  | tail (x : ℕ) {xs ys : List ℕ} (h : PrefixDecr xs ys) : PrefixDecr (x :: xs) (x :: ys)

private inductive ChargeLt : List ℕ → List ℕ → Prop
  | nil_cons (x : ℕ) (xs : List ℕ) : ChargeLt (x :: xs) []
  | head {x y : ℕ} {xs ys : List ℕ} (h : x < y) : ChargeLt (x :: xs) (y :: ys)
  | tail (x : ℕ) {xs ys : List ℕ} (h : ChargeLt xs ys) : ChargeLt (x :: xs) (x :: ys)

private theorem prefixDecr_to_chargeLt {L1 L2 : List ℕ} (h : PrefixDecr L1 L2) : ChargeLt L1 L2 :=
  by
  induction h with
  | head hlt => exact ChargeLt.head hlt
  | tail x _ ih => exact ChargeLt.tail x ih

private theorem prefixDecr_append_right {L1 L2 : List ℕ} (extra : List ℕ) (h : PrefixDecr L1 L2) :
    PrefixDecr L1 (L2 ++ extra) := by
  induction h with
  | head hlt => exact PrefixDecr.head hlt
  | tail x _ ih => exact PrefixDecr.tail x ih

private theorem prefixDecr_snoc (L : List ℕ) {x y : ℕ} (h : x < y) (xs ys : List ℕ) :
    PrefixDecr (L ++ x :: xs) (L ++ y :: ys) := by
  induction L with
  | nil => exact PrefixDecr.head h
  | cons z zs ih => exact PrefixDecr.tail z ih

private theorem chargeLt_snoc (L : List ℕ) (x : ℕ) (xs : List ℕ) :
    ChargeLt (L ++ x :: xs) L := by
  induction L with
  | nil => exact ChargeLt.nil_cons x xs
  | cons z zs ih => exact ChargeLt.tail z ih

private theorem db_phase : ∀ (n : ℕ) (U : List LTok) (L R : List (ℕ × ℕ)),
    U.length ≤ n → isAllDig U = false →
    (∃ cfg', ((cfg_DB_tok U L R) [target_tm]⊢⁺ cfg') ∧
             (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)) ∨
    (∃ U' R', ((cfg_DB_tok U L R) [target_tm]⊢⁺ (cfg_BR0_tok U' L R')) ∧
      isAllDig U' = false ∧
      (zTotal U' R' < zTotal U R ∨
       (zTotal U' R' = zTotal U R ∧ countW1 R' < countW1 R) ∨
       (zTotal U' R' = zTotal U R ∧ countW1 R' = countW1 R ∧
        PrefixDecr (chargesU U') (chargesU U)))) := by
  intro n
  induction n with
  | zero =>
    intro U L R hn hU
    cases U with
    | nil => simp [isAllDig] at hU
    | cons _ _ => simp at hn
  | succ k ih =>
    intro U L R hn hU
    rcases U with _ | ⟨t1, U1⟩
    · simp [isAllDig] at hU
    · cases t1 with
      | Z =>
        rcases U1 with _ | ⟨t2, U2⟩
        · exact Or.inl
            ⟨cfg_FB_n_n (bumpHead L) R, db_exit_Z L R, Or.inl ⟨.FB_n_n, bumpHead L, R, rfl⟩⟩
        · cases t2 with
          | Z =>
            have hstep := db_step_Z_Z U2 L R
            cases hdig : isAllDig (.D 0 :: U2)
            · refine Or.inr ⟨.D 0 :: U2, R, hstep, hdig, Or.inl ?_⟩
              simp only [zTotal, zU]; omega
            · exact Or.inl ⟨_, hstep, Or.inl (br0_tok_in_stack _ hdig L R)⟩
          | D a =>
            have hstep := db_step_Z_Da a U2 L R
            cases hdig : isAllDig (.D (a + 1) :: U2)
            · refine Or.inr ⟨.D (a + 1) :: U2, R, hstep, hdig, Or.inr (Or.inr ⟨?_, rfl, ?_⟩)⟩
              · simp only [zTotal, zU]; omega
              · rw [chargesU_Da_succ a U2]
                simp only [chargesU, numD]
                exact prefixDecr_snoc (chargesU (.D a :: U2)) (by omega) [] []
            · exact Or.inl ⟨_, hstep, Or.inl (br0_tok_in_stack _ hdig L R)⟩
      | D a =>
        rcases a with _ | a1
        · rcases U1 with _ | ⟨t2, U2⟩
          · simp [isAllDig] at hU
          · cases t2 with
            | Z =>
              have hstep := db_step_D0_Z U2 L R
              cases hdig : isAllDig U2
              · have hrec := ih U2 L ((0, 0) :: bumpHead R) (by simp at hn; omega) hdig
                rcases hrec with ⟨cfg', hstep2, hout⟩ | ⟨U', R', hstep2, hdig', hmeas⟩
                · exact Or.inl ⟨cfg', stepPlus_trans hstep hstep2, hout⟩
                · refine Or.inr ⟨U', R', stepPlus_trans hstep hstep2, hdig', ?_⟩
                  rcases R with _ | ⟨⟨ar, wr⟩, R1⟩
                  · left
                    have hzt : zTotal U2 ((0,
                      0) :: bumpHead []) < zTotal (.D 0 :: .Z :: U2) [] := by
                      simp only [bumpHead, zTotal, zU, zR, w1Bit_0]; omega
                    rcases hmeas with hlt | ⟨heq1, _⟩ | ⟨heq1, _⟩ <;> omega
                  · have hzt : zTotal U2 ((0, 0) :: bumpHead ((ar, wr) :: R1)) =
                        zTotal (.D 0 :: .Z :: U2) ((ar, wr) :: R1) := by
                      simp only [bumpHead, zTotal, zU, zR, w1Bit_0]; omega
                    have hcw : countW1 ((0, 0) :: bumpHead ((ar, wr) :: R1)) =
                        countW1 ((ar, wr) :: R1) := by
                      simp only [bumpHead, countW1, w1Bit_0]; omega
                    rcases hmeas with hlt | ⟨heq1, hlt⟩ | ⟨heq1, heq2, hp⟩
                    · exact Or.inl (by omega)
                    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
                    · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
                      simp only [chargesU, List.replicate, List.append_nil]
                      exact prefixDecr_append_right [2 * numD U2] hp
              · exact Or.inl ⟨_, hstep, Or.inl (db_tok_in_stack U2 hdig L ((0, 0) :: bumpHead R))⟩
            | D a2 =>
              rcases a2 with _ | a3
              · have hstep := db_step_D0_D0 U2 L R
                have hdig : isAllDig U2 = false := by simpa [isAllDig] using hU
                have hrec := ih U2 L ((0, 2) :: R) (by simp at hn; omega) hdig
                rcases hrec with ⟨cfg', hstep2, hout⟩ | ⟨U', R', hstep2, hdig', hmeas⟩
                · exact Or.inl ⟨cfg', stepPlus_trans hstep hstep2, hout⟩
                · refine Or.inr ⟨U', R', stepPlus_trans hstep hstep2, hdig', ?_⟩
                  have hzt : zTotal U2 ((0, 2) :: R) = zTotal (.D 0 :: .D 0 :: U2) R := by
                    simp only [zTotal, zU, zR, w1Bit_2]; omega
                  have hcw : countW1 ((0, 2) :: R) = countW1 R := by
                    simp only [countW1, w1Bit_2]; omega
                  have hcu : chargesU (.D 0 :: .D 0 :: U2) = chargesU U2 := by
                    simp only [chargesU, List.replicate, List.append_nil]
                  rw [hzt, hcw, ← hcu] at hmeas
                  exact hmeas
              · rcases a3 with _ | a4
                · rcases U2 with _ | ⟨t3, U3⟩
                  · exact Or.inl
                      ⟨_, db_step_D0_D1_nil L R, Or.inl
                        ⟨.FB_n_n, bumpHead L, (0, 0) :: (0, 0) :: R, rfl⟩⟩
                  · cases t3 with
                    | Z =>
                      have hstep := db_step_D0_D1_Z U3 L R
                      cases hdig : isAllDig (.D 0 :: U3)
                      · refine Or.inr ⟨.D 0 :: U3, (0, 0) :: (0, 0) :: R, hstep, hdig, Or.inl ?_⟩
                        simp only [zTotal, zU, zR, w1Bit_0]; omega
                      · exact Or.inl ⟨_, hstep, Or.inl (br0_tok_in_stack _ hdig L _)⟩
                    | D a5 =>
                      have hstep := db_step_D0_D1_Da a5 U3 L R
                      cases hdig : isAllDig (.D (a5 + 1) :: U3)
                      · refine Or.inr
                          ⟨.D (a5 + 1) :: U3, (0, 0) :: (0, 0) :: R, hstep, hdig, Or.inr (Or.inr
                            ⟨?_, ?_, ?_⟩)⟩
                        · simp only [zTotal, zU, zR, w1Bit_0]; omega
                        · simp only [countW1, w1Bit_0]; omega
                        · rw [chargesU_Da_succ a5 U3]
                          simp only [chargesU, numD, List.replicate, List.append_nil]
                          exact prefixDecr_snoc (chargesU (.D a5 :: U3)) (by omega) [] []
                      · exact Or.inl ⟨_, hstep, Or.inl (br0_tok_in_stack _ hdig L _)⟩
                · exact Or.inl (db_step_D0_Da2 a4 U2 L R)
        · rcases a1 with _ | a2
          · have hstep := db_step_D1 U1 L R
            refine Or.inr
              ⟨.D 0 :: .Z :: U1, R, hstep, rfl, Or.inr (Or.inr
                ⟨by simp only [zTotal, zU], rfl, ?_⟩)⟩
            simp only [chargesU, List.replicate, List.append_nil]
            exact prefixDecr_snoc (chargesU U1) (by omega) [] []
          · rcases a2 with _ | a3
            · have hstep := db_step_D2 U1 L R
              cases hdig : isAllDig U1
              · have hrec := ih U1 L ((0, 0) :: (0, 0) :: R) (by simp at hn; omega) hdig
                rcases hrec with ⟨cfg', hstep2, hout⟩ | ⟨U', R', hstep2, hdig', hmeas⟩
                · exact Or.inl ⟨cfg', stepPlus_trans hstep hstep2, hout⟩
                · refine Or.inr ⟨U', R', stepPlus_trans hstep hstep2, hdig', Or.inl ?_⟩
                  have hzt : zTotal U1 ((0, 0) :: (0,
                    0) :: R) < zTotal (.D (0 + 1 + 1) :: U1) R := by
                    simp only [zTotal, zU, zR, w1Bit_0]; omega
                  rcases hmeas with hlt | ⟨heq1, _⟩ | ⟨heq1, _⟩ <;> omega
              · exact Or.inl ⟨_, hstep, Or.inl (db_tok_in_stack U1 hdig L ((0, 0) :: (0, 0) :: R))⟩
            · rcases a3 with _ | a4
              · have hstep := db_step_D3 U1 L R
                refine Or.inr ⟨.D 0 :: .D 0 :: .Z :: U1, R, hstep, rfl, Or.inl ?_⟩
                simp only [zTotal, zU]; omega
              · exact Or.inl (db_step_Da4 a4 U1 L R)

-- ============================================================================
-- Well-Founded Accessibility of ChargeLt and BR_0 Loop
-- ============================================================================

private theorem acc_chargeLt_aux (k : ℕ)
    (ih_k : ∀ s : List ℕ, s.length ≤ k → Acc (fun s1 s2 => s1.length ≤ k ∧ ChargeLt s1 s2) s) :
    ∀ (x : ℕ) (xs : List ℕ), xs.length ≤ k →
      Acc (fun s1 s2 => s1.length ≤ k + 1 ∧ ChargeLt s1 s2) (x :: xs) := by
  intro x
  refine Nat.strongRecOn x (fun x ih_x xs hxs => ?_)
  have h_acc_xs := ih_k xs hxs
  induction h_acc_xs with
  | intro xs _ ih_xs =>
    refine Acc.intro (x :: xs) (fun s1 ⟨hs1_len, hlt⟩ => ?_)
    cases s1 with
    | nil => cases hlt
    | cons y ys =>
      have hys_len : ys.length ≤ k := by simp at hs1_len; omega
      cases hlt with
      | head hlt_x => exact ih_x y hlt_x ys hys_len
      | tail _ hlt_xs => exact ih_xs ys ⟨hys_len, hlt_xs⟩ hys_len

private theorem acc_chargeLt (K : ℕ) :
    ∀ s : List ℕ, s.length ≤ K → Acc (fun s1 s2 => s1.length ≤ K ∧ ChargeLt s1 s2) s := by
  induction K with
  | zero =>
    intro s hs
    refine Acc.intro s (fun s1 ⟨hs1_len, hlt⟩ => ?_)
    cases s1 with
    | nil => cases hlt
    | cons x xs => simp at hs1_len
  | succ k ih_k =>
    intro s hs
    cases s with
    | cons x xs =>
      exact acc_chargeLt_aux k ih_k x xs (by simp at hs; omega)
    | nil =>
      refine Acc.intro [] (fun s1 ⟨hs1_len, hlt⟩ => ?_)
      cases hlt with
      | nil_cons x xs =>
        exact acc_chargeLt_aux k ih_k x xs (by simp at hs1_len; omega)

private theorem br0_ind_R (L : List (ℕ × ℕ)) (Z W : ℕ) (s : List ℕ)
    (ih_Z : ∀ z' < Z, ∀ U' R', zTotal U' R' = z' → isAllDig U' = false →
      ∃ cfg', ((cfg_BR0_tok U' L R') [target_tm]⊢⁺ cfg') ∧
        (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone))
    (ih_W : ∀ w' < W, ∀ U' R', zTotal U' R' = Z → countW1 R' = w' → isAllDig U' = false →
      ∃ cfg', ((cfg_BR0_tok U' L R') [target_tm]⊢⁺ cfg') ∧
        (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone))
    (ih_s : ∀ s1, (s1.length ≤ Z ∧
      ChargeLt s1 s) → ∀ U' R',
        zTotal U' R' = Z → countW1 R' = W → chargesU U' = s1 → isAllDig U' = false →
      ∃ cfg', ((cfg_BR0_tok U' L R') [target_tm]⊢⁺ cfg') ∧
        (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)) :
    ∀ (R : List (ℕ × ℕ)) (U : List LTok),
      zTotal U R = Z → countW1 R = W → chargesU U = s → isAllDig U = false →
      ∃ cfg', ((cfg_BR0_tok U L R) [target_tm]⊢⁺ cfg') ∧
        (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  intro R
  induction R with
  | nil =>
    intro U hZ hW hs hU
    rcases U with _ | ⟨t1, U1⟩
    · simp [isAllDig] at hU
    · cases t1 with
      | Z =>
        have hstep := br0_step_nil_Z U1 L
        have hdb := db_phase (.Z :: U1).length (.Z :: U1) L [(0, 0), (0, 0)] (le_refl _) hU
        rcases hdb with ⟨cfg', hstep2, hout⟩ | ⟨U', R', hstep2, hdig', hmeas⟩
        · exact ⟨cfg', stepPlus_trans hstep hstep2, hout⟩
        · have hzt0 : zTotal (.Z :: U1) [(0, 0), (0, 0)] = Z := by
            rw [← hZ]; simp [zTotal, zU, zR]
          have hcw0 : countW1 [(0, 0), (0, 0)] = W := by
            rw [← hW]; simp [countW1]
          rcases hmeas with hlt | ⟨heq1, hlt⟩ | ⟨heq1, heq2, hp⟩
          · obtain ⟨cfg', hstep3, hout⟩ := ih_Z (zTotal U' R') (by omega) U' R' rfl hdig'
            exact ⟨cfg', stepPlus_trans (stepPlus_trans hstep hstep2) hstep3, hout⟩
          · obtain ⟨cfg', hstep3, hout⟩ := ih_W (countW1 R') (by omega) U' R' (by omega) rfl hdig'
            exact ⟨cfg', stepPlus_trans (stepPlus_trans hstep hstep2) hstep3, hout⟩
          · have hlen' : (chargesU U').length ≤ Z := by
              rw [chargesU_length]; have : zU U' ≤ zTotal U' R' := by simp [zTotal]
              omega
            rw [hs] at hp
            obtain ⟨cfg', hstep3, hout⟩ := ih_s (chargesU U')
              ⟨hlen', prefixDecr_to_chargeLt hp⟩ U' R' (by omega) (by omega) rfl hdig'
            exact ⟨cfg', stepPlus_trans (stepPlus_trans hstep hstep2) hstep3, hout⟩
      | D a =>
        rcases a with _ | a1
        · have hstep := br0_step_nil_D0 U1 L
          have hdig : isAllDig U1 = false := by simpa [isAllDig] using hU
          have hdb := db_phase U1.length U1 L [(0, 0), (0, 0)] (le_refl _) hdig
          rcases hdb with ⟨cfg', hstep2, hout⟩ | ⟨U', R', hstep2, hdig', hmeas⟩
          · exact ⟨cfg', stepPlus_trans hstep hstep2, hout⟩
          · have hzt0 : zTotal U1 [(0, 0), (0, 0)] = Z := by
              rw [← hZ]; simp [zTotal, zU, zR]
            have hcw0 : countW1 [(0, 0), (0, 0)] = W := by
              rw [← hW]; simp [countW1]
            have hs0 : chargesU U1 = s := by
              rw [← hs]; simp [chargesU]
            rcases hmeas with hlt | ⟨heq1, hlt⟩ | ⟨heq1, heq2, hp⟩
            · obtain ⟨cfg', hstep3, hout⟩ := ih_Z (zTotal U' R') (by omega) U' R' rfl hdig'
              exact ⟨cfg', stepPlus_trans (stepPlus_trans hstep hstep2) hstep3, hout⟩
            · obtain ⟨cfg', hstep3, hout⟩ := ih_W (countW1 R') (by omega) U' R' (by omega) rfl hdig'
              exact ⟨cfg', stepPlus_trans (stepPlus_trans hstep hstep2) hstep3, hout⟩
            · have hlen' : (chargesU U').length ≤ Z := by
                rw [chargesU_length]; have : zU U' ≤ zTotal U' R' := by simp [zTotal]
                omega
              rw [hs0] at hp
              obtain ⟨cfg', hstep3, hout⟩ := ih_s (chargesU U')
                ⟨hlen', prefixDecr_to_chargeLt hp⟩ U' R' (by omega) (by omega) rfl hdig'
              exact ⟨cfg', stepPlus_trans (stepPlus_trans hstep hstep2) hstep3, hout⟩
        · rcases a1 with _ | a2
          · have hstep := br0_step_nil_D1 U1 L
            cases hdig : isAllDig U1
            · have hdb := db_phase U1.length U1 L [(0, 0), (1, 0), (0, 0)] (le_refl _) hdig
              rcases hdb with ⟨cfg', hstep2, hout⟩ | ⟨U', R', hstep2, hdig', hmeas⟩
              · exact ⟨cfg', stepPlus_trans hstep hstep2, hout⟩
              · have hzt0 : zTotal U1 [(0, 0), (1, 0), (0, 0)] = Z := by
                  rw [← hZ]; simp only [zTotal, zU, zR, w1Bit_0]
                have hcw0 : countW1 [(0, 0), (1, 0), (0, 0)] = W := by
                  rw [← hW]; simp [countW1]
                rcases hmeas with hlt | ⟨heq1, hlt⟩ | ⟨heq1, heq2, hp⟩
                · obtain ⟨cfg', hstep3, hout⟩ := ih_Z (zTotal U' R') (by omega) U' R' rfl hdig'
                  exact ⟨cfg', stepPlus_trans (stepPlus_trans hstep hstep2) hstep3, hout⟩
                · obtain ⟨cfg', hstep3, hout⟩ := ih_W (countW1 R') (by omega) U' R'
                    (by omega) rfl hdig'
                  exact ⟨cfg', stepPlus_trans (stepPlus_trans hstep hstep2) hstep3, hout⟩
                · have hlen' : (chargesU U').length ≤ Z := by
                    rw [chargesU_length]; have : zU U' ≤ zTotal U' R' := by simp [zTotal]
                    omega
                  have hp' : PrefixDecr (chargesU U') s := by
                    rw [← hs]; simp only [chargesU, List.replicate]
                    exact prefixDecr_append_right [2 * numD U1 + 1] hp
                  obtain ⟨cfg', hstep3, hout⟩ := ih_s (chargesU U')
                    ⟨hlen', prefixDecr_to_chargeLt hp'⟩ U' R' (by omega) (by omega) rfl hdig'
                  exact ⟨cfg', stepPlus_trans (stepPlus_trans hstep hstep2) hstep3, hout⟩
            · exact ⟨_, hstep, Or.inl (db_tok_in_stack U1 hdig L [(0, 0), (1, 0), (0, 0)])⟩
          · exact br0_step_nil_Da2 a2 U1 L
  | cons hd R1 ih_R =>
    intro U hZ hW hs hU
    rcases hd with ⟨a, w⟩
    rcases a with _ | a1
    · have hmod : cfg_BR0_tok U L ((0, w) :: R1) = cfg_BR0_tok U L ((0, w % 3) :: R1) := by
        unfold cfg_BR0_tok; rw [encRight_mod3 0 w R1]
      rcases mod3_cases w with hw0 | hw1 | hw2
      · rw [hmod, hw0]
        have hstep := br0_step_R_0_0 U L R1
        have hwbit : w1Bit w = 0 := by unfold w1Bit; rw [hw0]; rfl
        have hZ' : zTotal (.D 0 :: U) R1 = Z := by
          rw [← hZ]; simp only [zTotal, zU, zR, hwbit]; omega
        have hW' : countW1 R1 = W := by
          rw [← hW]; simp only [countW1, hwbit]; omega
        have hs' : chargesU (.D 0 :: U) = s := by
          rw [← hs]; simp [chargesU]
        have hU' : isAllDig (.D 0 :: U) = false := by simpa [isAllDig] using hU
        obtain ⟨cfg', hstep2, hout⟩ := ih_R (.D 0 :: U) hZ' hW' hs' hU'
        exact ⟨cfg', stepPlus_trans hstep hstep2, hout⟩
      · rw [hmod, hw1]
        have hstep := br0_step_R_0_1 U L R1
        have hwbit : w1Bit w = 1 := by unfold w1Bit; rw [hw1]; rfl
        have hdb := db_phase U.length U L ((0, 0) :: bumpHead R1) (le_refl _) hU
        rcases hdb with ⟨cfg', hstep2, hout⟩ | ⟨U', R', hstep2, hdig', hmeas⟩
        · exact ⟨cfg', stepPlus_trans hstep hstep2, hout⟩
        · rcases R1 with _ | ⟨⟨ar, wr⟩, R2⟩
          · have hzt0 : zTotal U ((0, 0) :: bumpHead []) < Z := by
              rw [← hZ]; simp only [bumpHead, zTotal, zR, w1Bit_0, hwbit]; omega
            have hlt_Z : zTotal U' R' < Z := by
              rcases hmeas with hlt | ⟨heq1, _⟩ | ⟨heq1, _⟩ <;> omega
            obtain ⟨cfg', hstep3, hout⟩ := ih_Z (zTotal U' R') hlt_Z U' R' rfl hdig'
            exact ⟨cfg', stepPlus_trans (stepPlus_trans hstep hstep2) hstep3, hout⟩
          · have hzt0 : zTotal U ((0, 0) :: bumpHead ((ar, wr) :: R2)) = Z := by
              rw [← hZ]; simp only [bumpHead, zTotal, zR, w1Bit_0, hwbit]; omega
            have hcw0 : countW1 ((0, 0) :: bumpHead ((ar, wr) :: R2)) < W := by
              rw [← hW]; simp only [bumpHead, countW1, w1Bit_0, hwbit]; omega
            rcases hmeas with hlt | ⟨heq1, hlt⟩ | ⟨heq1, heq2, _⟩
            · obtain ⟨cfg', hstep3, hout⟩ := ih_Z (zTotal U' R') (by omega) U' R' rfl hdig'
              exact ⟨cfg', stepPlus_trans (stepPlus_trans hstep hstep2) hstep3, hout⟩
            · obtain ⟨cfg', hstep3, hout⟩ := ih_W (countW1 R') (by omega) U' R' (by omega) rfl hdig'
              exact ⟨cfg', stepPlus_trans (stepPlus_trans hstep hstep2) hstep3, hout⟩
            · obtain ⟨cfg', hstep3, hout⟩ := ih_W (countW1 R') (by omega) U' R' (by omega) rfl hdig'
              exact ⟨cfg', stepPlus_trans (stepPlus_trans hstep hstep2) hstep3, hout⟩
      · rw [hmod, hw2]
        have hstep := br0_step_R_0_2 U L R1
        have hwbit : w1Bit w = 0 := by unfold w1Bit; rw [hw2]; rfl
        have hdb := db_phase U.length U L ((0, 0) :: (0, 0) :: R1) (le_refl _) hU
        rcases hdb with ⟨cfg', hstep2, hout⟩ | ⟨U', R', hstep2, hdig', hmeas⟩
        · exact ⟨cfg', stepPlus_trans hstep hstep2, hout⟩
        · have hzt0 : zTotal U ((0, 0) :: (0, 0) :: R1) = Z := by
            rw [← hZ]; simp only [zTotal, zR, w1Bit_0, hwbit]
          have hcw0 : countW1 ((0, 0) :: (0, 0) :: R1) = W := by
            rw [← hW]; simp only [countW1, w1Bit_0, hwbit]
          rcases hmeas with hlt | ⟨heq1, hlt⟩ | ⟨heq1, heq2, hp⟩
          · obtain ⟨cfg', hstep3, hout⟩ := ih_Z (zTotal U' R') (by omega) U' R' rfl hdig'
            exact ⟨cfg', stepPlus_trans (stepPlus_trans hstep hstep2) hstep3, hout⟩
          · obtain ⟨cfg', hstep3, hout⟩ := ih_W (countW1 R') (by omega) U' R' (by omega) rfl hdig'
            exact ⟨cfg', stepPlus_trans (stepPlus_trans hstep hstep2) hstep3, hout⟩
          · have hlen' : (chargesU U').length ≤ Z := by
              rw [chargesU_length]; have : zU U' ≤ zTotal U' R' := by simp [zTotal]
              omega
            rw [hs] at hp
            obtain ⟨cfg', hstep3, hout⟩ := ih_s (chargesU U')
              ⟨hlen', prefixDecr_to_chargeLt hp⟩ U' R' (by omega) (by omega) rfl hdig'
            exact ⟨cfg', stepPlus_trans (stepPlus_trans hstep hstep2) hstep3, hout⟩
    · have hstep := br0_step_R_succ U L a1 w R1
      have hZ' : zTotal (.Z :: U) ((a1, w) :: R1) = Z := by
        rw [← hZ]; simp only [zTotal, zU, zR]; omega
      have hW' : countW1 ((a1, w) :: R1) = W := by
        rw [← hW]; rfl
      have hlen' : (chargesU (.Z :: U)).length ≤ Z := by
        rw [chargesU_length, ← hZ']; simp only [zTotal]; omega
      have hlt_s : ChargeLt (chargesU (.Z :: U)) s := by
        rw [← hs]; simp only [chargesU]
        exact chargeLt_snoc (chargesU U) (2 * numD U) []
      obtain ⟨cfg', hstep2, hout⟩ := ih_s (chargesU (.Z :: U))
        ⟨hlen', hlt_s⟩ (.Z :: U) ((a1, w) :: R1) hZ' hW' rfl rfl
      exact ⟨cfg', stepPlus_trans hstep hstep2, hout⟩

private theorem br0_loop_Z (L : List (ℕ × ℕ)) (Z : ℕ) :
    ∀ U R, zTotal U R = Z → isAllDig U = false →
      ∃ cfg', ((cfg_BR0_tok U L R) [target_tm]⊢⁺ cfg') ∧
        (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine Nat.strongRecOn Z (fun Z ih_Z => ?_)
  have hW_step : ∀ W : ℕ, ∀ U R, zTotal U R = Z → countW1 R = W → isAllDig U = false →
      ∃ cfg', ((cfg_BR0_tok U L R) [target_tm]⊢⁺ cfg') ∧
        (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
    intro W
    refine Nat.strongRecOn W (fun W ih_W => ?_)
    have hs_step : ∀ s : List ℕ, s.length ≤ Z → ∀ U R,
      zTotal U R = Z → countW1 R = W → chargesU U = s → isAllDig U = false →
        ∃ cfg', ((cfg_BR0_tok U L R) [target_tm]⊢⁺ cfg') ∧
          (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
      intro s hs_len
      have h_acc := acc_chargeLt Z s hs_len
      induction h_acc with
      | intro s _ ih_s =>
        intro U R hZ hW hs hU
        exact br0_ind_R L Z W s ih_Z ih_W (fun s1 hs1 => ih_s s1 hs1 hs1.1) R U hZ hW hs hU
    intro U R hZ hW hU
    have hs_len : (chargesU U).length ≤ Z := by
      rw [chargesU_length, ← hZ]; simp only [zTotal]; omega
    exact hs_step (chargesU U) hs_len U R hZ hW rfl hU
  intro U R hZ hU
  exact hW_step (countW1 R) U R hZ rfl hU

private theorem br0_00_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR0_tok [.Z] L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) :=
  br0_loop_Z L (zTotal [.Z] R) [.Z] R rfl rfl

-- ============================================================================
-- 5 Outer Mode Closure Theorems
-- ============================================================================

private theorem mode_FB_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_FB_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine ⟨cfg_BR_0_n L R, ?_, Or.inl ⟨.BR_0_n, L, R, rfl⟩⟩
  unfold cfg_FB_n_n cfg_BR_0_n
  execute 1

private theorem mode_CL_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CL_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_CL_n_n [(0, 0)] (bumpHead R), ?_, Or.inl ⟨.CL_n_n, [(0, 0)], bumpHead R, rfl⟩⟩
    unfold cfg_CL_n_n
    rw [encLeft_d0_s0 [], ← encRight_cons_one R]
    execute 3
  · rcases a1 with _ | a12
    · have hstep : (cfg_CL_n_n ((0, b2) :: L3) R) [target_tm]⊢⁺ (cfg_BR0_tok [.Z] L3 R) := by
        unfold cfg_CL_n_n cfg_BR0_tok
        rw [encLeft_mod1 0 b2 L3, Nat.mod_one b2, encLeft_d0_s0 L3]
        simp only [encLTok]
        execute 1
      obtain ⟨cfg', hstep2, hout⟩ := br0_00_closed L3 R
      exact ⟨cfg', stepPlus_trans hstep hstep2, hout⟩
    · refine ⟨cfg_BR_0_n ((a12, 0) :: L3) R, ?_, Or.inl ⟨.BR_0_n, (a12, 0) :: L3, R, rfl⟩⟩
      unfold cfg_CL_n_n cfg_BR_0_n
      rw [encLeft_mod1 (a12 + 1) b2 L3, Nat.mod_one b2, encLeft_succ a12 0 L3]
      execute 1

private theorem mode_DB_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DB_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_FB_n_n [(0, 0)] R, ?_, Or.inl ⟨.FB_n_n, [(0, 0)], R, rfl⟩⟩
    unfold cfg_DB_n_n cfg_FB_n_n
    rw [encLeft_d0_s0 []]
    execute 2
  · rcases a1 with _ | a5
    · rcases L3 with _ | ⟨⟨a6, b7⟩, L8⟩
      · refine ⟨cfg_CL_n_n [(0, 0)] ((0, 1) :: R), ?_, Or.inl ⟨.CL_n_n, [(0, 0)], (0, 1) :: R, rfl⟩⟩
        unfold cfg_DB_n_n cfg_CL_n_n
        rw [encLeft_mod1 0 b2 [], Nat.mod_one b2, encLeft_d0_s0 [], encRight_d0_s1 R]
        execute 5
      · rcases a6 with _ | a10
        · refine ⟨cfg_DB_n_n L8 ((0, 2) :: R), ?_, Or.inl ⟨.DB_n_n, L8, (0, 2) :: R, rfl⟩⟩
          unfold cfg_DB_n_n
          rw [encLeft_mod1 0 b2 ((0, b7) :: L8), Nat.mod_one b2, encLeft_d0_s0 ((0, b7) :: L8),
            encLeft_mod1 0 b7 L8, Nat.mod_one b7, encLeft_d0_s0 L8, encRight_d0_s2 R]
          execute 4
        · refine
            ⟨cfg_DL_n_n ((a10, 0) :: L8) ((0, 2) :: R), ?_, Or.inl
              ⟨.DL_n_n, (a10, 0) :: L8, (0, 2) :: R, rfl⟩⟩
          unfold cfg_DB_n_n cfg_DL_n_n
          rw [encLeft_mod1 0 b2 ((a10 + 1, b7) :: L8), Nat.mod_one b2,
            encLeft_d0_s0 ((a10 + 1, b7) :: L8), encLeft_mod1 (a10 + 1) b7 L8, Nat.mod_one b7,
              encLeft_succ a10 0 L8, encLeft_run_s0 a10 L8, encRight_d0_s2 R]
          execute 4
    · rcases a5 with _ | a11
      · refine
          ⟨cfg_CL_n_n (bumpHead L3) ((1, 0) :: R), ?_, Or.inl
            ⟨.CL_n_n, bumpHead L3, (1, 0) :: R, rfl⟩⟩
        unfold cfg_DB_n_n cfg_CL_n_n
        rw [encLeft_mod1 (0 + 1) b2 L3, Nat.mod_one b2, encLeft_d1_s0 L3, ← encLeft_cons_one L3,
          encRight_d1_s0 R]
        execute 7
      · rcases a11 with _ | a12
        · refine
            ⟨cfg_DB_n_n L3 ((0, 0) :: (0, 0) :: R), ?_, Or.inl
              ⟨.DB_n_n, L3, (0, 0) :: (0, 0) :: R, rfl⟩⟩
          unfold cfg_DB_n_n
          rw [encLeft_mod1 (0 + 1 + 1) b2 L3, Nat.mod_one b2, encLeft_d2_s0 L3,
            encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R]
          execute 6
        · refine
            ⟨cfg_DL_n_n ((a12, 0) :: L3) ((0, 0) :: (0, 0) :: R), ?_, Or.inl
              ⟨.DL_n_n, (a12, 0) :: L3, (0, 0) :: (0, 0) :: R, rfl⟩⟩
          unfold cfg_DB_n_n cfg_DL_n_n
          rw [encLeft_mod1 (a12 + 1 + 1 + 1) b2 L3, Nat.mod_one b2, encLeft_succ (a12 + 1 + 1) 0 L3,
            encLeft_succ (a12 + 1) 0 L3, encLeft_succ a12 0 L3, encLeft_run_s0 a12 L3,
              encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R]
          execute 6

private theorem mode_DL_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DL_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_FB_n_n [(0, 0)] R, ?_, Or.inl ⟨.FB_n_n, [(0, 0)], R, rfl⟩⟩
    unfold cfg_DL_n_n cfg_FB_n_n
    rw [encLeft_d0_s0 []]
    execute 2
  · rcases a1 with _ | a5
    · refine ⟨cfg_FB_n_n L3 (bumpHead R), ?_, Or.inl ⟨.FB_n_n, L3, bumpHead R, rfl⟩⟩
      unfold cfg_DL_n_n cfg_FB_n_n
      rw [encLeft_mod1 0 b2 L3, Nat.mod_one b2, encLeft_d0_s0 L3, ← encRight_cons_one R]
      execute 1
    · refine
        ⟨⟨some F,
          ⟨1, (([1] : List (Fin 2)) ^ a5) +> ((0 : Fin 2) >> encLeft L3),
            (1 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
      unfold cfg_DL_n_n
      rw [encLeft_mod1 (a5 + 1) b2 L3, Nat.mod_one b2, encLeft_succ a5 0 L3, encLeft_run_s0 a5 L3]
      execute 1

private theorem mode_BR_0_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR_0_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · rcases L with _ | ⟨⟨a8, b9⟩, L10⟩
    · refine ⟨cfg_CL_n_n [(0, 0)] [(1, 0)], ?_, Or.inl ⟨.CL_n_n, [(0, 0)], [(1, 0)], rfl⟩⟩
      unfold cfg_BR_0_n cfg_CL_n_n
      rw [encLeft_d0_s0 [], encRight_d1_s0 []]
      execute 4
    · rcases a8 with _ | a12
      · refine ⟨cfg_DB_n_n L10 [(0, 0), (0, 0)], ?_, Or.inl ⟨.DB_n_n, L10, [(0, 0), (0, 0)], rfl⟩⟩
        unfold cfg_BR_0_n cfg_DB_n_n
        rw [encLeft_mod1 0 b9 L10, Nat.mod_one b9, encLeft_d0_s0 L10, encRight_d0_s0 [(0, 0)],
          encRight_d0_s0 []]
        execute 3
      · refine
          ⟨cfg_DL_n_n ((a12, 0) :: L10) [(0, 0), (0, 0)], ?_, Or.inl
            ⟨.DL_n_n, (a12, 0) :: L10, [(0, 0), (0, 0)], rfl⟩⟩
        unfold cfg_BR_0_n cfg_DL_n_n
        rw [encLeft_mod1 (a12 + 1) b9 L10, Nat.mod_one b9, encLeft_succ a12 0 L10,
          encLeft_run_s0 a12 L10, encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
        execute 3
  · rcases a1 with _ | a13
    · rcases mod3_cases b2 with hb0 | hb1 | hb2
      · refine ⟨cfg_FB_n_n ((0, 0) :: L) R3, ?_, Or.inl ⟨.FB_n_n, (0, 0) :: L, R3, rfl⟩⟩
        unfold cfg_BR_0_n cfg_FB_n_n
        rw [encRight_mod3 0 b2 R3, hb0, encRight_d0_s0 R3, encLeft_d0_s0 L]
        execute 3
      · refine
          ⟨cfg_DB_n_n L ((0, 0) :: bumpHead R3), ?_, Or.inl
            ⟨.DB_n_n, L, (0, 0) :: bumpHead R3, rfl⟩⟩
        unfold cfg_BR_0_n cfg_DB_n_n
        rw [encRight_mod3 0 b2 R3, hb1, encRight_d0_s1 R3, encRight_d0_s0 (bumpHead R3),
          ← encRight_cons_one R3]
        execute 7
      · refine
          ⟨cfg_DB_n_n L ((0, 0) :: (0, 0) :: R3), ?_, Or.inl
            ⟨.DB_n_n, L, (0, 0) :: (0, 0) :: R3, rfl⟩⟩
        unfold cfg_BR_0_n cfg_DB_n_n
        rw [encRight_mod3 0 b2 R3, hb2, encRight_d0_s2 R3, encRight_d0_s0 ((0, 0) :: R3),
          encRight_d0_s0 R3]
        execute 7
    · have hstep := br0_step_R_succ [] L a13 b2 R3
      obtain ⟨cfg', hstep2, hout⟩ := br0_00_closed L ((a13, b2) :: R3)
      exact ⟨cfg', stepPlus_trans hstep hstep2, hout⟩

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | FB_n_n => exact mode_FB_n_n_closed L R
  | CL_n_n => exact mode_CL_n_n_closed L R
  | DB_n_n => exact mode_DB_n_n_closed L R
  | DL_n_n => exact mode_DL_n_n_closed L R
  | BR_0_n => exact mode_BR_0_n_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine
    ⟨.DB_n_n, [], [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0)], ?_, by decide,
      ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_DB_n_n
  rw [encLeft_nil, encRight_d0_s0 [(1, 0), (0, 0), (0, 0), (0, 0)],
    encRight_succ 0 0 [(0, 0), (0, 0), (0, 0)], encRight_d0_s0 [(0, 0), (0, 0), (0, 0)],
      encRight_d0_s0 [(0, 0), (0, 0)], encRight_d0_s0 [(0, 0)], encRight_d0_s0 [], encRight_nil]
  execute 51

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
  refine Or.inl ⟨.DL_n_n, .FB_n_n, (0, 0), id, bumpHead, ?_, ?_⟩
  · intro s
    cases s <;> simp [bumpHead]
  · intro z L R
    dsimp only [evalStackCfg]
    unfold cfg_DL_n_n cfg_FB_n_n
    rw [encLeft_d0_s0 (z :: L), ← encRight_cons_one R]
    execute 1

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 := by
  rw [encLeft_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod1] at h
    have hb0 : b % 1 = 0 := Nat.mod_one b
    rw [hb0, encLeft_run_s0] at h
    rcases a with _ | a'
    · rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
        simp at h2
      · have h1 := congrArg (fun s => s.tail.tail.head) h
        normalize_at h1
        rw [audit_encLeft_head a' b' L''] at h1; contradiction
    · have h1 := congrArg (fun s => s.tail.head) h
      normalize_at h1
      contradiction

private theorem audit_encRight_head (a b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((a, b) :: R)).head = 1 := encRight_head a b R

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
      default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_mod3] at h
    rcases mod3_cases b with hb0 | hb1 | hb2
    · rw [hb0, encRight_run_s0] at h
      rcases a with _ | a'
      · rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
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
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
          normalize_at h1
          rw [audit_encRight_head a' b' R''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction
    · rw [hb2, encRight_run_s2] at h
      rcases a with _ | a'
      · rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
          normalize_at h1
          rw [audit_encRight_head a' b' R''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | FB_n_n => exact ⟨F, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | CL_n_n => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | DB_n_n => exact ⟨D, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | DL_n_n => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | BR_0_n => exact ⟨B, .id [0], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩

private theorem audit_block_encoding :
    ∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ a b L, encLeft ((a, b) :: L) =
        (encLeft L <+ (([(0 : Fin 2)] : List (Fin 2)) ^ (sepL + b % maxSepL))) <+
          (([(1 : Fin 2)] : List (Fin 2)) ^ (strideL * a + offsetL))) ∧
      (∀ d b R, encRight ((d, b) :: R) =
        (([(1 : Fin 2)] : List (Fin 2)) ^ (strideR * d + offsetR)) +>
          ((([(0 : Fin 2)] : List (Fin 2)) ^ (sepR + b % maxSepR)) +> encRight R)) :=
  ⟨1, 1, 1, 1, 1, 1, 1, 3, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.FB_n_n, .CL_n_n, .DB_n_n, .DL_n_n, .BR_0_n], by decide, fun m => by cases m <;> decide⟩

-- ============================================================================
-- Wave 17: Multi-Step Contractions, Non-Halting Closures, and Trajectory Shield
-- ============================================================================

private theorem stepStar_refl (c : Cfg (Fin 2) (Fin 6)) : c [target_tm]⊢* c :=
  ⟨0, rfl⟩

private theorem replicate_succ_snoc {α : Type*} (n : ℕ) (x : α) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (x :: ·) ih

private theorem br0_step_R_drain (k a b : ℕ) (U : List LTok) (L R1 : List (ℕ × ℕ)) :
    (cfg_BR0_tok U L ((a + k, b) :: R1)) [target_tm]⊢*
      cfg_BR0_tok (List.replicate k LTok.Z ++ U) L ((a, b) :: R1) := by
  induction k generalizing a with
  | zero => exact stepStar_refl _
  | succ k ih =>
    have h1 : a + (k + 1) = (a + 1) + k := by omega
    rw [h1, List.replicate_succ, List.cons_append]
    exact stepStar_trans (ih (a + 1))
      (stepPlus_stepStar (br0_step_R_succ (List.replicate k LTok.Z ++ U) L a b R1))

private theorem br0_step_R_0_0_drain (k : ℕ) (U : List LTok) (L R1 : List (ℕ × ℕ)) :
    (cfg_BR0_tok U L (List.replicate k (0, 0) ++ R1)) [target_tm]⊢*
      cfg_BR0_tok (List.replicate k (LTok.D 0) ++ U) L R1 := by
  induction k generalizing R1 with
  | zero => exact stepStar_refl _
  | succ k ih =>
    have hR : List.replicate (k + 1) (0, 0) ++ R1 =
        List.replicate k (0, 0) ++ ((0, 0) :: R1) := by
      rw [replicate_succ_snoc k (0, 0), List.append_assoc]; rfl
    have hU : List.replicate (k + 1) (LTok.D 0) ++ U =
        LTok.D 0 :: (List.replicate k (LTok.D 0) ++ U) := by
      rw [List.replicate_succ, List.cons_append]
    rw [hR, hU]
    exact stepStar_trans (ih ((0, 0) :: R1))
      (stepPlus_stepStar (br0_step_R_0_0 (List.replicate k (LTok.D 0) ++ U) L R1))

private theorem db_step_D0_D0_drain (k : ℕ) (U2 : List LTok) (L R : List (ℕ × ℕ)) :
    (cfg_DB_tok (List.replicate (2 * k) (LTok.D 0) ++ U2) L R) [target_tm]⊢*
      cfg_DB_tok U2 L (List.replicate k (0, 2) ++ R) := by
  induction k generalizing R with
  | zero => exact stepStar_refl _
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have hU : List.replicate (2 * (k + 1)) (LTok.D 0) ++ U2 =
        LTok.D 0 :: LTok.D 0 :: (List.replicate (2 * k) (LTok.D 0) ++ U2) := by
      rw [h1, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    have hR : List.replicate (k + 1) (0, 2) ++ R =
        List.replicate k (0, 2) ++ ((0, 2) :: R) := by
      rw [replicate_succ_snoc k (0, 2), List.append_assoc]; rfl
    rw [hU, hR]
    exact stepPlus_stepStar (stepPlus_stepStar_stepPlus
      (db_step_D0_D0 (List.replicate (2 * k) (LTok.D 0) ++ U2) L R) (ih ((0, 2) :: R)))

private theorem db_step_D2_drain (k : ℕ) (U1 : List LTok) (L R : List (ℕ × ℕ)) :
    (cfg_DB_tok (List.replicate k (LTok.D 2) ++ U1) L R) [target_tm]⊢*
      cfg_DB_tok U1 L (List.replicate (2 * k) (0, 0) ++ R) := by
  induction k generalizing U1 with
  | zero => exact stepStar_refl _
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have hU : List.replicate (k + 1) (LTok.D 2) ++ U1 =
        List.replicate k (LTok.D 2) ++ (LTok.D 2 :: U1) := by
      rw [replicate_succ_snoc k (LTok.D 2), List.append_assoc]; rfl
    have hR : List.replicate (2 * (k + 1)) (0, 0) ++ R =
        (0, 0) :: (0, 0) :: (List.replicate (2 * k) (0, 0) ++ R) := by
      rw [h1, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    rw [hU, hR]
    exact stepStar_trans (ih (LTok.D 2 :: U1))
      (stepPlus_stepStar (db_step_D2 U1 L (List.replicate (2 * k) (0, 0) ++ R)))

private theorem mode_FB_n_n_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_FB_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨cfg_BR_0_n L R, ?_, ⟨.BR_0_n, L, R, rfl⟩⟩
  unfold cfg_FB_n_n cfg_BR_0_n
  execute 1

private theorem mode_DB_n_n_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DB_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_FB_n_n [(0, 0)] R, ?_, ⟨.FB_n_n, [(0, 0)], R, rfl⟩⟩
    unfold cfg_DB_n_n cfg_FB_n_n
    rw [encLeft_d0_s0 []]
    execute 2
  · rcases a1 with _ | a5
    · rcases L3 with _ | ⟨⟨a6, b7⟩, L8⟩
      · refine ⟨cfg_CL_n_n [(0, 0)] ((0, 1) :: R), ?_, ⟨.CL_n_n, [(0, 0)], (0, 1) :: R, rfl⟩⟩
        unfold cfg_DB_n_n cfg_CL_n_n
        rw [encLeft_mod1 0 b2 [], Nat.mod_one b2, encLeft_d0_s0 [], encRight_d0_s1 R]
        execute 5
      · rcases a6 with _ | a10
        · refine ⟨cfg_DB_n_n L8 ((0, 2) :: R), ?_, ⟨.DB_n_n, L8, (0, 2) :: R, rfl⟩⟩
          unfold cfg_DB_n_n
          rw [encLeft_mod1 0 b2 ((0, b7) :: L8), Nat.mod_one b2, encLeft_d0_s0 ((0, b7) :: L8),
            encLeft_mod1 0 b7 L8, Nat.mod_one b7, encLeft_d0_s0 L8, encRight_d0_s2 R]
          execute 4
        · refine
            ⟨cfg_DL_n_n ((a10, 0) :: L8) ((0, 2) :: R), ?_,
              ⟨.DL_n_n, (a10, 0) :: L8, (0, 2) :: R, rfl⟩⟩
          unfold cfg_DB_n_n cfg_DL_n_n
          rw [encLeft_mod1 0 b2 ((a10 + 1, b7) :: L8), Nat.mod_one b2,
            encLeft_d0_s0 ((a10 + 1, b7) :: L8), encLeft_mod1 (a10 + 1) b7 L8, Nat.mod_one b7,
              encLeft_succ a10 0 L8, encLeft_run_s0 a10 L8, encRight_d0_s2 R]
          execute 4
    · rcases a5 with _ | a11
      · refine
          ⟨cfg_CL_n_n (bumpHead L3) ((1, 0) :: R), ?_, ⟨.CL_n_n, bumpHead L3, (1, 0) :: R, rfl⟩⟩
        unfold cfg_DB_n_n cfg_CL_n_n
        rw [encLeft_mod1 (0 + 1) b2 L3, Nat.mod_one b2, encLeft_d1_s0 L3, ← encLeft_cons_one L3,
          encRight_d1_s0 R]
        execute 7
      · rcases a11 with _ | a12
        · refine
            ⟨cfg_DB_n_n L3 ((0, 0) :: (0, 0) :: R), ?_, ⟨.DB_n_n, L3, (0, 0) :: (0, 0) :: R, rfl⟩⟩
          unfold cfg_DB_n_n
          rw [encLeft_mod1 (0 + 1 + 1) b2 L3, Nat.mod_one b2, encLeft_d2_s0 L3,
            encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R]
          execute 6
        · refine
            ⟨cfg_DL_n_n ((a12, 0) :: L3) ((0, 0) :: (0, 0) :: R), ?_,
              ⟨.DL_n_n, (a12, 0) :: L3, (0, 0) :: (0, 0) :: R, rfl⟩⟩
          unfold cfg_DB_n_n cfg_DL_n_n
          rw [encLeft_mod1 (a12 + 1 + 1 + 1) b2 L3, Nat.mod_one b2, encLeft_succ (a12 + 1 + 1) 0 L3,
            encLeft_succ (a12 + 1) 0 L3, encLeft_succ a12 0 L3, encLeft_run_s0 a12 L3,
              encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R]
          execute 6

private theorem mode_CL_n_n_non_zero_nonhalting (L R : List (ℕ × ℕ))
    (hL : ∀ b L', L ≠ (0, b) :: L') :
    ∃ cfg', ((cfg_CL_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_CL_n_n [(0, 0)] (bumpHead R), ?_, ⟨.CL_n_n, [(0, 0)], bumpHead R, rfl⟩⟩
    unfold cfg_CL_n_n
    rw [encLeft_d0_s0 [], ← encRight_cons_one R]
    execute 3
  · rcases a1 with _ | a12
    · exact (hL b2 L3 rfl).elim
    · refine ⟨cfg_BR_0_n ((a12, 0) :: L3) R, ?_, ⟨.BR_0_n, (a12, 0) :: L3, R, rfl⟩⟩
      unfold cfg_CL_n_n cfg_BR_0_n
      rw [encLeft_mod1 (a12 + 1) b2 L3, Nat.mod_one b2, encLeft_succ a12 0 L3]
      execute 1

private theorem mode_DL_n_n_le_zero_nonhalting (L R : List (ℕ × ℕ))
    (hL : ∀ a b L', L ≠ (a + 1, b) :: L') :
    ∃ cfg', ((cfg_DL_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_FB_n_n [(0, 0)] R, ?_, ⟨.FB_n_n, [(0, 0)], R, rfl⟩⟩
    unfold cfg_DL_n_n cfg_FB_n_n
    rw [encLeft_d0_s0 []]
    execute 2
  · rcases a1 with _ | a5
    · refine ⟨cfg_FB_n_n L3 (bumpHead R), ?_, ⟨.FB_n_n, L3, bumpHead R, rfl⟩⟩
      unfold cfg_DL_n_n cfg_FB_n_n
      rw [encLeft_mod1 0 b2 L3, Nat.mod_one b2, encLeft_d0_s0 L3, ← encRight_cons_one R]
      execute 1
    · exact (hL a5 b2 L3 rfl).elim

private theorem mode_BR_0_n_le_zero_nonhalting (L R : List (ℕ × ℕ))
    (hR : ∀ a b R', R ≠ (a + 1, b) :: R') :
    ∃ cfg', ((cfg_BR_0_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · rcases L with _ | ⟨⟨a8, b9⟩, L10⟩
    · refine ⟨cfg_CL_n_n [(0, 0)] [(1, 0)], ?_, ⟨.CL_n_n, [(0, 0)], [(1, 0)], rfl⟩⟩
      unfold cfg_BR_0_n cfg_CL_n_n
      rw [encLeft_d0_s0 [], encRight_d1_s0 []]
      execute 4
    · rcases a8 with _ | a12
      · refine ⟨cfg_DB_n_n L10 [(0, 0), (0, 0)], ?_, ⟨.DB_n_n, L10, [(0, 0), (0, 0)], rfl⟩⟩
        unfold cfg_BR_0_n cfg_DB_n_n
        rw [encLeft_mod1 0 b9 L10, Nat.mod_one b9, encLeft_d0_s0 L10, encRight_d0_s0 [(0, 0)],
          encRight_d0_s0 []]
        execute 3
      · refine
          ⟨cfg_DL_n_n ((a12, 0) :: L10) [(0, 0), (0, 0)], ?_,
            ⟨.DL_n_n, (a12, 0) :: L10, [(0, 0), (0, 0)], rfl⟩⟩
        unfold cfg_BR_0_n cfg_DL_n_n
        rw [encLeft_mod1 (a12 + 1) b9 L10, Nat.mod_one b9, encLeft_succ a12 0 L10,
          encLeft_run_s0 a12 L10, encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
        execute 3
  · rcases a1 with _ | a13
    · rcases mod3_cases b2 with hb0 | hb1 | hb2
      · refine ⟨cfg_FB_n_n ((0, 0) :: L) R3, ?_, ⟨.FB_n_n, (0, 0) :: L, R3, rfl⟩⟩
        unfold cfg_BR_0_n cfg_FB_n_n
        rw [encRight_mod3 0 b2 R3, hb0, encRight_d0_s0 R3, encLeft_d0_s0 L]
        execute 3
      · refine ⟨cfg_DB_n_n L ((0, 0) :: bumpHead R3), ?_, ⟨.DB_n_n, L, (0, 0) :: bumpHead R3, rfl⟩⟩
        unfold cfg_BR_0_n cfg_DB_n_n
        rw [encRight_mod3 0 b2 R3, hb1, encRight_d0_s1 R3, encRight_d0_s0 (bumpHead R3),
          ← encRight_cons_one R3]
        execute 7
      · refine
          ⟨cfg_DB_n_n L ((0, 0) :: (0, 0) :: R3), ?_, ⟨.DB_n_n, L, (0, 0) :: (0, 0) :: R3, rfl⟩⟩
        unfold cfg_BR_0_n cfg_DB_n_n
        rw [encRight_mod3 0 b2 R3, hb2, encRight_d0_s2 R3, encRight_d0_s0 ((0, 0) :: R3),
          encRight_d0_s0 R3]
        execute 7
    · exact (hR a13 b2 R3 rfl).elim

private def normStackL1 (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.map (fun p => (p.1, 0))

private def normStackR3 (R : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  R.map (fun p => (p.1, p.2 % 3))

private theorem encLeft_normStackL1 (L : List (ℕ × ℕ)) :
    encLeft (normStackL1 L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    change encLeft ((a, 0) :: normStackL1 L) = encLeft ((a, b) :: L)
    rw [encLeft_mod1 a b L, Nat.mod_one b, encLeft_cons, encLeft_cons, ih]

private theorem encRight_normStackR3 (R : List (ℕ × ℕ)) :
    encRight (normStackR3 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons p R ih =>
    rcases p with ⟨a, b⟩
    change encRight ((a, b % 3) :: normStackR3 R) = encRight ((a, b) :: R)
    rw [encRight_mod3 a b R, encRight_cons, encRight_cons, ih]

private theorem evalStackCfg_normStack62 (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m (normStackL1 L) (normStackR3 R) = evalStackCfg m L R := by
  cases m <;>
    simp only [evalStackCfg, cfg_FB_n_n, cfg_CL_n_n, cfg_DB_n_n, cfg_DL_n_n, cfg_BR_0_n,
      encLeft_normStackL1, encRight_normStackR3]

private def AllSepL1 (L : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ L, p.2 = 0

private def AllSepR3 (R : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ R, p.2 < 3

private theorem allSepL1_normStackL1 (L : List (ℕ × ℕ)) : AllSepL1 (normStackL1 L) := by
  intro p hp
  rw [normStackL1, List.mem_map] at hp
  rcases hp with ⟨q, _, rfl⟩
  rfl

private theorem allSepR3_normStackR3 (R : List (ℕ × ℕ)) : AllSepR3 (normStackR3 R) := by
  intro p hp
  rw [normStackR3, List.mem_map] at hp
  rcases hp with ⟨q, _, rfl⟩
  exact Nat.mod_lt q.2 (by decide)

private def ValidStack62 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, AllSepL1 L ∧ AllSepR3 R ∧ cfg = evalStackCfg m L R

private theorem validStack62_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack62 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, _, _, rfl⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_to_validStack62 (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem
  cfg) :
    ValidStack62 cfg := by
  rcases h with ⟨m, L, R, rfl⟩
  exact ⟨m, normStackL1 L, normStackR3 R, allSepL1_normStackL1 L, allSepR3_normStackR3 R,
    (evalStackCfg_normStack62 m L R).symm⟩

private theorem validStack62_iff_isInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) :
    ValidStack62 cfg ↔ IsInStackSystem cfg :=
  ⟨validStack62_subset cfg, isInStackSystem_to_validStack62 cfg⟩

private theorem init_reaches_validStack62 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack62 cfg₀ := by
  obtain ⟨m_g, L_g, R_g, hstep, _, _⟩ := init_reaches_stack_system
  exact ⟨evalStackCfg m_g L_g R_g, hstep,
    isInStackSystem_to_validStack62 (evalStackCfg m_g L_g R_g) ⟨m_g, L_g, R_g, rfl⟩⟩

private theorem validStack62_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack62 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack62 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hstep, hnext⟩ := stack_system_closed cfg (validStack62_subset cfg h)
  refine ⟨cfg', hstep, ?_⟩
  rcases hnext with hin | hhalt
  · exact Or.inl (isInStackSystem_to_validStack62 cfg' hin)
  · exact Or.inr hhalt

-- ============================================================================
-- Section 7B: Boundary Non-Halting Closures & Halting Preimages
-- ============================================================================

/-- Entry step from `cfg_CL_n_n ((0, b) :: L) R` into the inner token transducer `cfg_BR0_tok [.Z] L
  R`. -/
private theorem step_CL_zero_to_br0 (b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_CL_n_n ((0, b) :: L) R) [target_tm]⊢⁺ cfg_BR0_tok [.Z] L R := by
  unfold cfg_CL_n_n cfg_BR0_tok
  rw [encLeft_mod1 0 b L, Nat.mod_one b, encLeft_d0_s0 L]
  simp only [encLTok]
  execute 1

/-- Non-halting right-boundary turnaround for `cfg_CL_n_n ((0, b) :: L) []`:
 steps in 18 TM steps to `cfg_FB_n_n (bumpHead L) [(0, 0), (0, 0)]`. -/
private theorem mode_CL_zero_nil_nonhalting (b : ℕ) (L : List (ℕ × ℕ)) :
    (cfg_CL_n_n ((0, b) :: L) []) [target_tm]⊢⁺ cfg_FB_n_n (bumpHead L) [(0, 0), (0, 0)] :=
  stepPlus_trans (step_CL_zero_to_br0 b L [])
    (stepPlus_trans (br0_step_nil_Z [] L) (db_exit_Z L [(0, 0), (0, 0)]))

/-- Non-halting `R = (0, 1) :: R'` bounce for `cfg_CL_n_n ((0, b) :: L)`:
 steps in 10 TM steps to `cfg_FB_n_n (bumpHead L) ((0, 0) :: bumpHead R')`. -/
private theorem mode_CL_zero_01_nonhalting (b : ℕ) (L R' : List (ℕ × ℕ)) :
    (cfg_CL_n_n ((0, b) :: L) ((0, 1) :: R')) [target_tm]⊢⁺
    cfg_FB_n_n (bumpHead L) ((0, 0) :: bumpHead R') :=
  stepPlus_trans (step_CL_zero_to_br0 b L ((0, 1) :: R'))
    (stepPlus_trans (br0_step_R_0_1 [.Z] L R') (db_exit_Z L ((0, 0) :: bumpHead R')))

/-- Non-halting `R = (0, 2) :: R'` bounce for `cfg_CL_n_n ((0, b) :: L)`:
 steps in 10 TM steps to `cfg_FB_n_n (bumpHead L) ((0, 0) :: (0, 0) :: R')`. -/
private theorem mode_CL_zero_02_nonhalting (b : ℕ) (L R' : List (ℕ × ℕ)) :
    (cfg_CL_n_n ((0, b) :: L) ((0, 2) :: R')) [target_tm]⊢⁺
    cfg_FB_n_n (bumpHead L) ((0, 0) :: (0, 0) :: R') :=
  stepPlus_trans (step_CL_zero_to_br0 b L ((0, 2) :: R'))
    (stepPlus_trans (br0_step_R_0_2 [.Z] L R') (db_exit_Z L ((0, 0) :: (0, 0) :: R')))

/-- Direct halting counterexample in `DL_n_n` inside `ValidStack62`:
 `cfg_DL_n_n ((a + 1, 0) :: L) R` halts in 1 TM step at state `F` reading `1`. -/
private theorem counterexample_validStack62_DL_succ_halts (a : ℕ) (L R : List (ℕ × ℕ)) :
    ValidStack62 (cfg_DL_n_n ((a + 1, 0) :: L) R) ∧
    ∃ cfg', ((cfg_DL_n_n ((a + 1, 0) :: L) R) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨isInStackSystem_to_validStack62 _ ⟨.DL_n_n, (a + 1, 0) :: L, R, rfl⟩, ?_⟩
  refine ⟨⟨some F, ⟨1, (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encLeft L),
    (1 : Fin 2) >> encRight R⟩⟩, ?_, rfl⟩
  unfold cfg_DL_n_n
  rw [encLeft_succ a 0 L, encLeft_run_s0 a L]
  execute 1

/-- Halting preimage in the 100%-halt-free mode `DB_n_n` (`(0, 0) :: (a + 2, 0) :: L`):
 steps in 4 TM steps to `cfg_DL_n_n ((a + 1, 0) :: L) ((0, 2) :: R)` and halts in 1 more step. -/
private theorem counterexample_validStack62_DB_zero_ge2_halts (a : ℕ) (L R : List (ℕ × ℕ)) :
    ValidStack62 (cfg_DB_n_n ((0, 0) :: (a + 2, 0) :: L) R) ∧
    ∃ cfg', ((cfg_DB_n_n ((0, 0) :: (a + 2, 0) :: L) R) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨isInStackSystem_to_validStack62 _ ⟨.DB_n_n, (0, 0) :: (a + 2, 0) :: L, R, rfl⟩, ?_⟩
  have h1 : (cfg_DB_n_n ((0, 0) :: (a + 2, 0) :: L) R) [target_tm]⊢⁺
      cfg_DL_n_n ((a + 1, 0) :: L) ((0, 2) :: R) := by
    unfold cfg_DB_n_n cfg_DL_n_n
    rw [encLeft_d0_s0 ((a + 2, 0) :: L), encLeft_succ (a + 1) 0 L, encLeft_run_s0 (a + 1) L,
      encRight_d0_s2 R]
    execute 4
  obtain ⟨_, cfg', h2, hnone⟩ := counterexample_validStack62_DL_succ_halts a L ((0, 2) :: R)
  exact ⟨cfg', stepPlus_trans h1 h2, hnone⟩

/-- Halting preimage in the 100%-halt-free mode `DB_n_n` (`(a + 4, 0) :: L`):
 steps in 6 TM steps to `cfg_DL_n_n ((a + 1, 0) :: L) ((0, 0) :: (0, 0) :: R)` and halts. -/
private theorem counterexample_validStack62_DB_ge4_halts (a : ℕ) (L R : List (ℕ × ℕ)) :
    ValidStack62 (cfg_DB_n_n ((a + 4, 0) :: L) R) ∧
    ∃ cfg', ((cfg_DB_n_n ((a + 4, 0) :: L) R) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨isInStackSystem_to_validStack62 _ ⟨.DB_n_n, (a + 4, 0) :: L, R, rfl⟩, ?_⟩
  have h1 : (cfg_DB_n_n ((a + 4, 0) :: L) R) [target_tm]⊢⁺
      cfg_DL_n_n ((a + 1, 0) :: L) ((0, 0) :: (0, 0) :: R) := by
    unfold cfg_DB_n_n cfg_DL_n_n
    rw [encLeft_succ (a + 3) 0 L, encLeft_succ (a + 2) 0 L, encLeft_succ (a + 1) 0 L,
      encLeft_run_s0 (a + 1) L, encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R]
    execute 6
  obtain ⟨_, cfg', h2, hnone⟩ :=
    counterexample_validStack62_DL_succ_halts a L ((0, 0) :: (0, 0) :: R)
  exact ⟨cfg', stepPlus_trans h1 h2, hnone⟩

/-- Right-boundary turnaround halting preimage in `BR_0_n`:
 `cfg_BR_0_n ((a + 2, 0) :: L) []` steps in 3 TM steps to
 `cfg_DL_n_n ((a + 1, 0) :: L) [(0, 0), (0, 0)]` and halts. -/
private theorem counterexample_validStack62_BR0_ge2_nil_halts (a : ℕ) (L : List (ℕ × ℕ)) :
    ValidStack62 (cfg_BR_0_n ((a + 2, 0) :: L) []) ∧
    ∃ cfg', ((cfg_BR_0_n ((a + 2, 0) :: L) []) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨isInStackSystem_to_validStack62 _ ⟨.BR_0_n, (a + 2, 0) :: L, [], rfl⟩, ?_⟩
  have h1 : (cfg_BR_0_n ((a + 2, 0) :: L) []) [target_tm]⊢⁺
      cfg_DL_n_n ((a + 1, 0) :: L) [(0, 0), (0, 0)] := by
    unfold cfg_BR_0_n cfg_DL_n_n
    rw [encLeft_succ (a + 1) 0 L, encLeft_run_s0 (a + 1) L,
      encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
    execute 3
  obtain ⟨_, cfg', h2, hnone⟩ :=
    counterexample_validStack62_DL_succ_halts a L [(0, 0), (0, 0)]
  exact ⟨cfg', stepPlus_trans h1 h2, hnone⟩

/-- 3-mode halting preimage starting in `CL_n_n` (`cfg_CL_n_n ((a + 3, 0) :: L) []`):
 steps in 1 step to `cfg_BR_0_n ((a + 2, 0) :: L) []`, then in 3 steps to
 `cfg_DL_n_n ((a + 1, 0) :: L) [(0, 0), (0, 0)]`, and halts in 1 step (5 TM steps total). -/
private theorem counterexample_validStack62_CL_ge3_nil_halts (a : ℕ) (L : List (ℕ × ℕ)) :
    ValidStack62 (cfg_CL_n_n ((a + 3, 0) :: L) []) ∧
    ∃ cfg', ((cfg_CL_n_n ((a + 3, 0) :: L) []) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨isInStackSystem_to_validStack62 _ ⟨.CL_n_n, (a + 3, 0) :: L, [], rfl⟩, ?_⟩
  have h1 : (cfg_CL_n_n ((a + 3, 0) :: L) []) [target_tm]⊢⁺
      cfg_BR_0_n ((a + 2, 0) :: L) [] := by
    unfold cfg_CL_n_n cfg_BR_0_n
    rw [encLeft_succ (a + 2) 0 L]
    execute 1
  obtain ⟨_, cfg', h2, hnone⟩ := counterexample_validStack62_BR0_ge2_nil_halts a L
  exact ⟨cfg', stepPlus_trans h1 h2, hnone⟩
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  ⟨StackMode, (1 : Fin 2), (0 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RBHHH
