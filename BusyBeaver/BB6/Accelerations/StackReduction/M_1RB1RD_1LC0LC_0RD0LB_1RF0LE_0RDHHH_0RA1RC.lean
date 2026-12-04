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
# Busy Beaver Holdout `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC`

Formal `HasStackReduction` proof for `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC`,
an asymmetric `(3, 2)`-separator zero-digit pair-stack (`dSym = 0, sSym = 1`), mirrored
E1 sibling of `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RDHHH_0RA1RC

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 4, 1 => none
  | 5, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 2, Stmt.write 1 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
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
-- 2nd-Order Zero-Stack Encodings (left: stride 1, offset 1, maxSep 3;
-- right: stride 1, offset 1, maxSep 2)
-- ============================================================================

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([1] : List (Fin 2)) ^ (1 + b % 3))) <+ (([0] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([0] : List (Fin 2)) ^ (1 * d + 1)) +> ((([1] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([1] : List (Fin 2)) ^ (1 + b % 3))) <+
        (([0] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([0] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([1] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R) := rfl

private theorem encLeft_mod3 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 3) :: L) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (0 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons]
  rw [show 1 * (a + 1) + 1 = 1 + (1 * a + 1) by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_d0_s0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d0_s1 (L : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d0_s2 (L : List (ℕ × ℕ)) :
    encLeft ((0,
      2) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

private theorem encLeft_run_s0 (a : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      0) :: L) = (0 : Fin 2) >> (([0] : List (Fin 2)) ^ a) +> ((1 : Fin 2) >> encLeft L) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encLeft_succ, ih]; normalize

private theorem encLeft_run_s1 (a : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      1) :: L) = (0 : Fin 2) >> (([0] : List (Fin 2)) ^ a) +>
        ((1 : Fin 2) >> (1 : Fin 2) >> encLeft L) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encLeft_succ, ih]; normalize

private theorem encLeft_run_s2 (a : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      2) :: L) = (0 : Fin 2) >> (([0] : List (Fin 2)) ^ a) +>
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encLeft_succ, ih]; normalize

private theorem encRight_mod2 (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a, b) :: R) = encRight ((a, b % 2) :: R) := by
  simp only [encRight_cons, Nat.mod_mod]

private theorem encRight_succ (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a + 1, b) :: R) = (0 : Fin 2) >> encRight ((a, b) :: R) := by
  simp only [encRight_cons]
  rw [show 1 * (a + 1) + 1 = 1 + (1 * a + 1) by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_d0_s0 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

private theorem encRight_d0_s1 (R : List (ℕ × ℕ)) :
    encRight ((0, 1) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

private theorem encRight_d1_s0 (R : List (ℕ × ℕ)) :
    encRight ((1, 0) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

private theorem encRight_d1_s1 (R : List (ℕ × ℕ)) :
    encRight ((1,
      1) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

private theorem encRight_d2_s0 (R : List (ℕ × ℕ)) :
    encRight ((2,
      0) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

private theorem encRight_d2_s1 (R : List (ℕ × ℕ)) :
    encRight ((2,
      1) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encRight R := rfl

private theorem encRight_run_s0 (a : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a,
      0) :: R) = (0 : Fin 2) >> (([0] : List (Fin 2)) ^ a) +> ((1 : Fin 2) >> encRight R) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encRight_succ, ih]; normalize

private theorem encRight_run_s1 (a : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a,
      1) :: R) = (0 : Fin 2) >> (([0] : List (Fin 2)) ^ a) +>
        ((1 : Fin 2) >> (1 : Fin 2) >> encRight R) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encRight_succ, ih]; normalize

private def bumpHead : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: L => (a + 1, b) :: L

@[simp] private theorem encLeft_cons_one (L : List (ℕ × ℕ)) :
    (0 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead, encLeft]
  · exact (encLeft_succ a b L').symm

@[simp] private theorem encRight_cons_one (R : List (ℕ × ℕ)) :
    (0 : Fin 2) >> encRight R = encRight (bumpHead R) := by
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

private def cfg_BL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{B}} (encRight R)

private def cfg_DR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{D}}> (encRight R)

private def cfg_AR_n_1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{A}}> ([1] +> encRight R)

private def cfg_BR_1_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ([1] +> encLeft L) {{B}}> (encRight R)

private def cfg_CL_1_1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ([1] +> encLeft L) <{{C}} ([1] +> encRight R)

private def cfg_CL_1_11 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ([1] +> encLeft L) <{{C}} ([1, 1] +> encRight R)

private inductive StackMode
  | BL_n_n
  | DR_n_n
  | AR_n_1
  | BR_1_n
  | CL_1_1
  | CL_1_11
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .BL_n_n, L, R => cfg_BL_n_n L R
  | .DR_n_n, L, R => cfg_DR_n_n L R
  | .AR_n_1, L, R => cfg_AR_n_1 L R
  | .BR_1_n, L, R => cfg_BR_1_n L R
  | .CL_1_1, L, R => cfg_CL_1_1 L R
  | .CL_1_11, L, R => cfg_CL_1_11 L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private def cfg_CL_1_111 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ([1] +> encLeft L) <{{C}} ([1, 1, 1] +> encRight R)

-- ============================================================================
-- Mode Closure Lemmas
-- ============================================================================


private inductive BRTok
  | t0
  | t1
  | t2
deriving DecidableEq

private def encBRToks : List BRTok → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], s => s
  | .t0 :: ts, s => (0 : Fin 2) >> (1 : Fin 2) >> encBRToks ts s
  | .t1 :: ts, s => (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encBRToks ts s
  | .t2 :: ts, s => (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encBRToks ts s

@[simp] private theorem encBRToks_nil (s : ListBlank (Fin 2)) : encBRToks [] s = s := rfl
@[simp] private theorem encBRToks_t0 (ts : List BRTok) (s : ListBlank (Fin 2)) :
    encBRToks (.t0 :: ts) s = (0 : Fin 2) >> (1 : Fin 2) >> encBRToks ts s := rfl
@[simp] private theorem encBRToks_t1 (ts : List BRTok) (s : ListBlank (Fin 2)) :
    encBRToks (.t1 :: ts) s = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encBRToks ts s := rfl
@[simp] private theorem encBRToks_t2 (ts : List BRTok) (s : ListBlank (Fin 2)) :
    encBRToks (.t2 :: ts) s = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encBRToks
      ts s := rfl

private theorem encLeft_eq_zero_cons_tail (L : List (ℕ × ℕ)) :
    encLeft L = (0 : Fin 2) >> (encLeft L).tail := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact zero_cons_default.symm
  · simp only [encLeft_cons]; rw [show 1 * a + 1 = (1 * a) + 1 by rfl, pow_succ_list]; normalize

private theorem encBRToks_eq_zero_cons_tail (T : List BRTok) (s : ListBlank (Fin 2)) :
    encBRToks T ((0 : Fin 2) >> s) = (0 : Fin 2) >> (encBRToks T ((0 : Fin 2) >> s)).tail := by
  cases T with
  | nil => simp only [encBRToks_nil, Turing.ListBlank.tail_cons]
  | cons t ts =>
    cases t <;> simp only [encBRToks_t0, encBRToks_t1, encBRToks_t2, Turing.ListBlank.tail_cons]

private def cfg_cl_B (T : List BRTok) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{B}} (encBRToks T ([0, 1, 1, 1] +> encRight R))

private def cfg_cl_D (T : List BRTok) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{D}}> ((0 : Fin 2) >> encBRToks T ([0, 1, 1, 1] +> encRight R))

private def cfg_cl_A1 (T : List BRTok) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{A}}> ((1 : Fin 2) >> encBRToks T ([0, 1, 1, 1] +> encRight R))

private def cfg_cl_A (T : List BRTok) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft ((0, 1) :: (0, 0) :: L)) {{A}}> (encBRToks T ([0, 1, 1, 1] +> encRight R))

private def cfg_cl_C (T : List BRTok) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ([1, 1] +> encLeft L) {{C}}> (encBRToks T ([0, 1, 1, 1] +> encRight R))

private theorem cl_A1_nil (L R : List (ℕ × ℕ)) :
    (cfg_cl_A1 [] L R) [target_tm]⊢⁺ cfg_CL_1_11 ((0, 0) :: L) R := by
  unfold cfg_cl_A1 cfg_CL_1_11
  rw [encBRToks_nil, encLeft_d0_s0 L, encLeft_eq_zero_cons_tail L]
  iterate 12 step
  rw [← encLeft_eq_zero_cons_tail L]
  finish

private theorem cl_A1_t1 (T' : List BRTok) (L R : List (ℕ × ℕ)) :
    (cfg_cl_A1 (.t1 :: T') L R) [target_tm]⊢⁺ cfg_cl_B (.t0 :: .t0 :: T') L R := by
  unfold cfg_cl_A1 cfg_cl_B
  rw [encBRToks_t1, encBRToks_t0, encBRToks_t0, encLeft_eq_zero_cons_tail L, listblank_append_cons,
    encBRToks_eq_zero_cons_tail T']
  iterate 15 step
  rw [← encBRToks_eq_zero_cons_tail T']
  finish

private theorem cl_A1_t2 (T' : List BRTok) (L R : List (ℕ × ℕ)) :
    (cfg_cl_A1 (.t2 :: T') L R) [target_tm]⊢⁺ cfg_cl_A T' L R := by
  unfold cfg_cl_A1 cfg_cl_A
  rw [encBRToks_t2, encLeft_d0_s1 ((0, 0) :: L), encLeft_d0_s0 L, encLeft_eq_zero_cons_tail L]
  iterate 15 step
  rw [← encLeft_eq_zero_cons_tail L]
  finish

private theorem cl_A1_t0_nil (L R : List (ℕ × ℕ)) :
    (cfg_cl_A1 [.t0] L R) [target_tm]⊢⁺ cfg_BL_n_n ((0,
      2) :: L) (bumpHead (bumpHead (bumpHead R))) := by
  unfold cfg_cl_A1 cfg_BL_n_n
  rw [encBRToks_t0, encBRToks_nil, ← encRight_cons_one (bumpHead (bumpHead R)),
    ← encRight_cons_one (bumpHead R), ← encRight_cons_one R, encLeft_d0_s2 L]
  iterate 11 step
  finish

private theorem cl_A1_t0_t0 (T' : List BRTok) (L R : List (ℕ × ℕ)) :
    (cfg_cl_A1 (.t0 :: .t0 :: T') L R) [target_tm]⊢⁺ cfg_cl_D T' ((0, 2) :: L) R := by
  unfold cfg_cl_A1 cfg_cl_D
  rw [encBRToks_t0, encBRToks_t0, encLeft_d0_s2 L]
  iterate 6 step
  finish

private theorem cl_A1_t0_t1 (T' : List BRTok) (L R : List (ℕ × ℕ)) :
    (cfg_cl_A1 (.t0 :: .t1 :: T') L R) [target_tm]⊢⁺ cfg_cl_C T' ((0, 2) :: L) R := by
  unfold cfg_cl_A1 cfg_cl_C
  rw [encBRToks_t0, encBRToks_t1, encLeft_d0_s2 L]
  iterate 8 step
  finish

private theorem cl_A1_t0_t2 (T' : List BRTok) (L R : List (ℕ × ℕ)) :
    (cfg_cl_A1 (.t0 :: .t2 :: T') L R) [target_tm]⊢⁺ cfg_cl_D (.t0 :: T') ((0, 2) :: L) R := by
  unfold cfg_cl_A1 cfg_cl_D
  rw [encBRToks_t0, encBRToks_t2, encBRToks_t0, encLeft_d0_s2 L]
  iterate 4 step
  finish

private theorem cl_D_nil (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_cl_D [] L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine
    ⟨⟨some E, ⟨1, [0, 1] +> encLeft L, (0 : Fin 2) >> (1 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
  unfold cfg_cl_D
  rw [encBRToks_nil]
  iterate 4 step
  finish

private theorem cl_D_t0 (T' : List BRTok) (L R : List (ℕ × ℕ)) :
    (cfg_cl_D (.t0 :: T') L R) [target_tm]⊢⁺ cfg_cl_A1 T' ((0, 0) :: L) R := by
  unfold cfg_cl_D cfg_cl_A1
  rw [encBRToks_t0, encLeft_d0_s0 L]
  iterate 2 step
  finish

private theorem cl_D_t1 (T' : List BRTok) (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_cl_D (.t1 :: T') L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine
    ⟨⟨some E,
      ⟨1, [0, 1] +> encLeft L, (0 : Fin 2) >> encBRToks T' ([0, 1, 1, 1] +> encRight R)⟩⟩, ?_,
        Or.inr rfl⟩
  unfold cfg_cl_D
  rw [encBRToks_t1]
  iterate 4 step
  finish

private theorem cl_D_t2 (T' : List BRTok) (L R : List (ℕ × ℕ)) :
    (cfg_cl_D (.t2 :: T') L R) [target_tm]⊢⁺ cfg_cl_B (.t0 :: .t1 :: T') L R := by
  unfold cfg_cl_D cfg_cl_B
  rw [encBRToks_t2, encBRToks_t0, encBRToks_t1, listblank_append_cons,
    encBRToks_eq_zero_cons_tail T']
  iterate 7 step
  rw [← encBRToks_eq_zero_cons_tail T']
  finish

private inductive BRMode
  | A | D | F1 | F | B
  deriving DecidableEq

private def cfg_br (m : BRMode) (T : List BRTok) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  match m with
  | .A  => cfg_cl_B T L R
  | .D  => cfg_cl_D T L R
  | .F1 => cfg_cl_A1 T L R
  | .F  => cfg_cl_A T L R
  | .B  => cfg_cl_C T L R

private def next_q (t : BRTok) (q : Fin 7) : Fin 7 :=
  match q, t with
  | 0, .t0 => 1 | 0, .t1 => 3 | 0, .t2 => 4
  | 1, .t0 => 3 | 1, .t1 => 3 | 1, .t2 => 4
  | 2, .t0 => 5 | 2, .t1 => 3 | 2, .t2 => 4
  | 3, .t0 => 0 | 3, .t1 => 6 | 3, .t2 => 4
  | 4, .t0 => 2 | 4, .t1 => 6 | 4, .t2 => 4
  | 5, .t0 => 4 | 5, .t1 => 6 | 5, .t2 => 4
  | 6, .t0 => 6 | 6, .t1 => 6 | 6, .t2 => 4

private def dm_q (t : BRTok) (q : Fin 7) : ℕ :=
  match q, t with
  | 0, .t1 => 1 | 1, .t1 => 1 | 2, .t1 => 1
  | 3, .t1 => 2 | 3, .t2 => 1
  | 4, .t1 => 2 | 4, .t2 => 1
  | 5, .t1 => 2 | 5, .t2 => 1
  | 6, .t1 => 1
  | _, _ => 0

@[simp] private def qT : List BRTok → Fin 7
  | [] => 0
  | t :: T => next_q t (qT T)

@[simp] private def wT : List BRTok → ℕ
  | [] => 0
  | t :: T => wT T + dm_q t (qT T)

private def p00 : Fin 6 → Fin 6
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 5 | 5 => 3

private def c01 : Fin 6 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 1

private def c02 : Fin 6 → ℕ
  | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 0 | 5 => 1

private def next_z (a : ℕ) (s : Fin 3) (z : Fin 6) : Fin 6 :=
  match a with
  | 0 =>
    match s with
    | 0 => p00 z
    | 1 => 3
    | 2 => 0
  | _ + 1 => 0

private def dm_z (a : ℕ) (s : Fin 3) (z : Fin 6) : ℕ :=
  match a with
  | 0 =>
    match s with
    | 0 => 0
    | 1 => c01 z
    | 2 => c02 z
  | a' + 1 => 3 * (a' + 1)

private def mod3Fin (b : ℕ) : Fin 3 := ⟨b % 3, Nat.mod_lt b (by decide)⟩

@[simp] private theorem mod3Fin_0 : mod3Fin 0 = 0 := rfl
@[simp] private theorem mod3Fin_1 : mod3Fin 1 = 1 := rfl
@[simp] private theorem mod3Fin_2 : mod3Fin 2 = 2 := rfl

private theorem mod3Fin_of_eq0 {b : ℕ} (hb : b % 3 = 0) : mod3Fin b = 0 := Fin.ext hb
private theorem mod3Fin_of_eq1 {b : ℕ} (hb : b % 3 = 1) : mod3Fin b = 1 := Fin.ext hb
private theorem mod3Fin_of_eq2 {b : ℕ} (hb : b % 3 = 2) : mod3Fin b = 2 := Fin.ext hb

@[simp] private def zR : List (ℕ × ℕ) → Fin 6
  | [] => 0
  | (a, b) :: R => next_z a (mod3Fin b) (zR R)

@[simp] private def wR : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b) :: R => wR R + dm_z a (mod3Fin b) (zR R)

private def tabA (q : Fin 7) (z : Fin 6) : ℕ :=
  match q, z with
  | 0, 2 => 1 | 0, 5 => 1
  | 1, 1 => 1 | 1, 4 => 1
  | 2, 1 => 1 | 2, 2 => 1 | 2, 4 => 1
  | 3, 0 => 1 | 3, 3 => 1
  | 4, 0 => 1 | 4, 2 => 1 | 4, 5 => 1
  | 5, 0 => 1 | 5, 1 => 1 | 5, 3 => 1
  | _, _ => 0

private def tabD (q : Fin 7) (z : Fin 6) : ℕ :=
  match q, z with
  | 0, 1 => 1 | 0, 2 => 1 | 0, 4 => 1 | 0, 5 => 1
  | 1, 1 => 1 | 1, 2 => 1 | 1, 4 => 1
  | 2, 1 => 1 | 2, 2 => 1 | 2, 4 => 1
  | 3, 1 => 1 | 3, 2 => 1 | 3, 4 => 1
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 2 | 4, 3 => 1 | 4, 4 => 2 | 4, 5 => 2
  | 5, 1 => 1 | 5, 2 => 1 | 5, 4 => 1
  | 6, 1 => 1 | 6, 2 => 1 | 6, 4 => 1
  | _, _ => 0

private def tabF1 (q : Fin 7) (z : Fin 6) : ℕ :=
  match q, z with
  | 3, 0 => 1 | 3, 2 => 1 | 3, 3 => 1 | 3, 5 => 1
  | 5, 0 => 2 | 5, 1 => 1 | 5, 2 => 2 | 5, 3 => 1 | 5, 4 => 1 | 5, 5 => 2
  | _, 0 => 1 | _, 2 => 1 | _, 5 => 1
  | _, _ => 0

private def tabF (q : Fin 7) (z : Fin 6) : ℕ :=
  match q, z with
  | 2, 0 => 1 | 2, 2 => 1 | 2, 5 => 1
  | 4, 0 => 1 | 4, 1 => 1 | 4, 3 => 1
  | 5, 1 => 1 | 5, 2 => 1 | 5, 4 => 1
  | _, _ => 0

private def tabB (q : Fin 7) (z : Fin 6) : ℕ :=
  match q, z with
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 1 | 2, 4 => 2 | 2, 5 => 2
  | _, 1 => 1 | _, 2 => 1 | _, 4 => 1 | _, 5 => 1
  | _, _ => 0

private def tab (m : BRMode) (q : Fin 7) (z : Fin 6) : ℕ :=
  match m with
  | .A => tabA q z
  | .D => tabD q z
  | .F1 => tabF1 q z
  | .F => tabF q z
  | .B => tabB q z

private def M1 (m : BRMode) (T : List BRTok) (R : List (ℕ × ℕ)) : ℕ :=
  wT T + wR R + tab m (qT T) (zR R)

@[simp] private def wt_K : BRTok → ℕ
  | .t0 => 2 | .t1 => 1 | .t2 => 4

@[simp] private def wT_K : List BRTok → ℕ
  | [] => 0
  | t :: T => wt_K t + wT_K T

@[simp] private def wr_K (s : Fin 3) : ℕ :=
  match s with
  | 0 => 2 | 1 => 1 | 2 => 4

@[simp] private def wR_K : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, b) :: R => wr_K (mod3Fin b) + wR_K R

@[simp] private def wm_K : BRMode → ℕ
  | .A => 2 | .D => 1 | .F1 => 1 | .F => 5 | .B => 0

private def M2 (m : BRMode) (T : List BRTok) (R : List (ℕ × ℕ)) : ℕ :=
  wT_K T + wR_K R + wm_K m

private def Mu1 (m : BRMode) (T : List BRTok) (R : List (ℕ × ℕ)) : ℕ :=
  5 * M1 m T R + M2 m T R

@[simp] private def eT : List BRTok → ℕ
  | [] => 0
  | .t0 :: T => 1 + eT T
  | .t1 :: T => 1 + eT T
  | .t2 :: T => 2 + eT T

@[simp] private def wT_above : List BRTok → ℕ
  | [] => 0
  | .t0 :: T => wT_above T
  | .t1 :: T => wT_above T + eT T
  | .t2 :: T => wT_above T

@[simp] private def r1 : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, b) :: R => (if mod3Fin b == 1 then 1 else 0) + r1 R

@[simp] private def wR_below : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, b) :: R => (if mod3Fin b == 2 then 2 else 1) * r1 R + wR_below R

@[simp] private def wm_J : BRMode → ℕ
  | .A => 0 | .D => 1 | .F1 => 1 | .F => 1 | .B => 2

private def M3 (m : BRMode) (T : List BRTok) (R : List (ℕ × ℕ)) : ℕ :=
  wT_above T + wR_below R + (r1 R + wm_J m) * (eT T + (if m == .F then 2 else 0)) + (if m == .A
    then 1 else 0)

private def Mu2 (m : BRMode) (T : List BRTok) (R : List (ℕ × ℕ)) : ℕ :=
  2 * M3 m T R + 2 * R.length + T.length

private def LtBr (m' : BRMode) (T' : List BRTok) (R' : List (ℕ × ℕ))
    (m : BRMode) (T : List BRTok) (R : List (ℕ × ℕ)) : Prop :=
  Mu1 m' T' R' < Mu1 m T R ∨ (Mu1 m' T' R' ≤ Mu1 m T R ∧ Mu2 m' T' R' < Mu2 m T R)

private theorem br_lex2_ind (P : BRMode → List BRTok → List (ℕ × ℕ) → Prop)
    (hstep : ∀ m T R, (∀ m' T' R', LtBr m' T' R' m T R → P m' T' R') → P m T R) :
    ∀ m T R, P m T R := by
  have hmain : ∀ u1 u2 m T R, Mu1 m T R = u1 → Mu2 m T R = u2 → P m T R := by
    intro u1
    refine Nat.strong_induction_on u1 ?_
    intro u1 ih1 u2
    refine Nat.strong_induction_on u2 ?_
    intro u2 ih2 m T R hu1 hu2
    apply hstep m T R
    intro m' T' R' hlt
    rcases hlt with h1 | ⟨h1, h2⟩
    · exact ih1 (Mu1 m' T' R') (hu1 ▸ h1) (Mu2 m' T' R') m' T' R' rfl rfl
    · rcases Nat.lt_or_eq_of_le (hu1 ▸ h1) with h1lt | h1eq
      · exact ih1 (Mu1 m' T' R') h1lt (Mu2 m' T' R') m' T' R' rfl rfl
      · exact ih2 (Mu2 m' T' R') (hu2 ▸ h2) m' T' R' h1eq rfl
  intro m T R
  exact hmain (Mu1 m T R) (Mu2 m T R) m T R rfl rfl

private theorem lt_A_nil (T : List BRTok) : LtBr .D T [] .A T [] := by
  left
  dsimp [Mu1, M1, M2]
  have h : ∀ (q : Fin 7), tab .D q 0 ≤ tab .A q 0 := by decide
  have hq := h (qT T)
  omega

private theorem M1_A_pos_aux (a' : ℕ) (s : Fin 3) (q : Fin 7) (z : Fin 6) :
    dm_z a' s z + tab .D q (next_z a' s z) < 3 * (a' + 1) + tab .A q 0 := by
  rcases a' with _ | a''
  · revert s q z; decide
  · have hq : tab .D q 0 < 3 + tab .A q 0 := by revert q; decide
    dsimp [dm_z, next_z]
    omega

private theorem lt_A_pos_0 (T : List BRTok) (a' b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 0) :
    LtBr .D T ((a', 0) :: R) .A T ((a' + 1, b) :: R) := by
  left
  dsimp [Mu1, M1, M2]
  rw [mod3Fin_of_eq0 hb]
  have h := M1_A_pos_aux a' 0 (qT T) (zR R)
  dsimp [dm_z, next_z, wr_K] at h ⊢
  omega

private theorem lt_A_pos_1 (T : List BRTok) (a' b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 1) :
    LtBr .D T ((a', 1) :: R) .A T ((a' + 1, b) :: R) := by
  left
  dsimp [Mu1, M1, M2]
  rw [mod3Fin_of_eq1 hb]
  have h := M1_A_pos_aux a' 1 (qT T) (zR R)
  dsimp [dm_z, next_z, wr_K] at h ⊢
  omega

private theorem lt_A_pos_2 (T : List BRTok) (a' b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 2) :
    LtBr .D T ((a', 2) :: R) .A T ((a' + 1, b) :: R) := by
  left
  dsimp [Mu1, M1, M2]
  rw [mod3Fin_of_eq2 hb]
  have h := M1_A_pos_aux a' 2 (qT T) (zR R)
  dsimp [dm_z, next_z, wr_K] at h ⊢
  omega

private theorem lt_F1_t1 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .A (.t0 :: .t0 :: T) R .F1 (.t1 :: T) R := by
  left
  dsimp [Mu1, M1, M2]
  have h : ∀ (q : Fin 7) (z : Fin 6),
      dm_q .t0 q + dm_q .t0 (next_q .t0 q) + tab .A (next_q .t0 (next_q .t0 q)) z <
      dm_q .t1 q + tab .F1 (next_q .t1 q) z := by decide
  have hqz := h (qT T) (zR R)
  omega

private theorem lt_A_0_0 (T : List BRTok) (b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 0) :
    LtBr .A (.t0 :: T) R .A T ((0, b) :: R) := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    rw [mod3Fin_of_eq0 hb]
    dsimp
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_q .t0 q + tab .A (next_q .t0 q) z ≤ dm_z 0 0 z + tab .A q (next_z 0 0 z) := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; rw [mod3Fin_of_eq0 hb]; dsimp; ring_nf; omega

private theorem lt_A_0_1 (T : List BRTok) (b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 1) :
    LtBr .D (.t0 :: T) R .A T ((0, b) :: R) := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    rw [mod3Fin_of_eq1 hb]
    dsimp
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_q .t0 q + tab .D (next_q .t0 q) z ≤ dm_z 0 1 z + tab .A q (next_z 0 1 z) := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; rw [mod3Fin_of_eq1 hb]; dsimp; ring_nf; omega

private theorem lt_A_0_2 (T : List BRTok) (b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 2) :
    LtBr .A (.t2 :: T) R .A T ((0, b) :: R) := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    rw [mod3Fin_of_eq2 hb]
    dsimp
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_q .t2 q + tab .A (next_q .t2 q) z ≤ dm_z 0 2 z + tab .A q (next_z 0 2 z) := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; rw [mod3Fin_of_eq2 hb]; dsimp; ring_nf; omega

private theorem lt_D_t0 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .F1 T ((0, 0) :: R) .D (.t0 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_z 0 0 z + tab .F1 q (next_z 0 0 z) ≤ dm_q .t0 q + tab .D (next_q .t0 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_D_t2 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .A (.t0 :: .t1 :: T) R .D (.t2 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_q .t1 q + dm_q .t0 (next_q .t1 q) + tab .A (next_q .t0 (next_q .t1 q)) z ≤
        dm_q .t2 q + tab .D (next_q .t2 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_F1_t2 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .F T R .F1 (.t2 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        tab .F q z ≤ dm_q .t2 q + tab .F1 (next_q .t2 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_F1_t0_t0 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .D T ((0, 2) :: R) .F1 (.t0 :: .t0 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_z 0 2 z + tab .D q (next_z 0 2 z) ≤
        dm_q .t0 q + dm_q .t0 (next_q .t0 q) + tab .F1 (next_q .t0 (next_q .t0 q)) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_F1_t0_t1 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .B T ((0, 2) :: R) .F1 (.t0 :: .t1 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_z 0 2 z + tab .B q (next_z 0 2 z) ≤
        dm_q .t1 q + dm_q .t0 (next_q .t1 q) + tab .F1 (next_q .t0 (next_q .t1 q)) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_F1_t0_t2 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .D (.t0 :: T) ((0, 2) :: R) .F1 (.t0 :: .t2 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_q .t0 q + dm_z 0 2 z + tab .D (next_q .t0 q) (next_z 0 2 z) ≤
        dm_q .t2 q + dm_q .t0 (next_q .t2 q) + tab .F1 (next_q .t0 (next_q .t2 q)) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_F_t0 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .F T ((0, 0) :: R) .F (.t0 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_z 0 0 z + tab .F q (next_z 0 0 z) ≤ dm_q .t0 q + tab .F (next_q .t0 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_F_t1 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .F1 T ((0, 1) :: (0, 0) :: (0, 0) :: R) .F (.t1 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_z 0 0 z + dm_z 0 0 (next_z 0 0 z) + dm_z 0 1 (next_z 0 0 (next_z 0 0 z)) +
        tab .F1 q (next_z 0 1 (next_z 0 0 (next_z 0 0 z))) ≤
        dm_q .t1 q + tab .F (next_q .t1 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_F_t2 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .D T ((0, 2) :: (0, 0) :: (0, 0) :: R) .F (.t2 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_z 0 0 z + dm_z 0 0 (next_z 0 0 z) + dm_z 0 2 (next_z 0 0 (next_z 0 0 z)) +
        tab .D q (next_z 0 2 (next_z 0 0 (next_z 0 0 z))) ≤
        dm_q .t2 q + tab .F (next_q .t2 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_B_t0 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .D T ((0, 1) :: R) .B (.t0 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_z 0 1 z + tab .D q (next_z 0 1 z) ≤ dm_q .t0 q + tab .B (next_q .t0 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_B_t1 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .B T ((0, 1) :: R) .B (.t1 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_z 0 1 z + tab .B q (next_z 0 1 z) ≤ dm_q .t1 q + tab .B (next_q .t1 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_B_t2 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .D (.t0 :: T) ((0, 1) :: R) .B (.t2 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_q .t0 q + dm_z 0 1 z + tab .D (next_q .t0 q) (next_z 0 1 z) ≤
        dm_q .t2 q + tab .B (next_q .t2 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega


private theorem mode_CL_1_111_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CL_1_111 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  have hstep : (cfg_CL_1_111 L R) [target_tm]⊢⁺ cfg_cl_B [] L R := by
    unfold cfg_CL_1_111 cfg_cl_B
    rw [encBRToks_nil]
    iterate 1 step
    finish
  have hbr : ∀ m T L',
      ∃ cfg', ((cfg_br m T L' R) [target_tm]⊢⁺ cfg') ∧
              (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
    apply br_lex2_ind
    intro m T L' ih
    cases m with
    | A =>
      rcases L' with _ | ⟨⟨a, b⟩, L''⟩
      · obtain ⟨cfg', hsteps, hout⟩ := ih .D T [] (lt_A_nil T)
        refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
        unfold cfg_br cfg_cl_B cfg_cl_D
        iterate 4 step
        finish
      · rcases mod3_cases b with hb0 | hb1 | hb2
        · rcases a with _ | a'
          · obtain ⟨cfg', hsteps, hout⟩ := ih .A (.t0 :: T) L'' (lt_A_0_0 T b L'' hb0)
            refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
            unfold cfg_br cfg_cl_B
            rw [encLeft_mod3 0 b L'', hb0, encLeft_d0_s0 L'', encBRToks_t0]
            iterate 2 step
            finish
          · obtain ⟨cfg', hsteps, hout⟩ := ih .D T ((a', 0) :: L'') (lt_A_pos_0 T a' b L'' hb0)
            refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
            unfold cfg_br cfg_cl_B cfg_cl_D
            rw [encLeft_mod3 (a' + 1) b L'', hb0, encLeft_succ a' 0 L'', encLeft_run_s0 a' L'']
            iterate 4 step
            finish
        · rcases a with _ | a'
          · obtain ⟨cfg', hsteps, hout⟩ := ih .D (.t0 :: T) L'' (lt_A_0_1 T b L'' hb1)
            refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
            unfold cfg_br cfg_cl_B cfg_cl_D
            rw [encLeft_mod3 0 b L'', hb1, encLeft_d0_s1 L'', encBRToks_t0,
              encLeft_eq_zero_cons_tail L'']
            iterate 4 step
            finish
          · obtain ⟨cfg', hsteps, hout⟩ := ih .D T ((a', 1) :: L'') (lt_A_pos_1 T a' b L'' hb1)
            refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
            unfold cfg_br cfg_cl_B cfg_cl_D
            rw [encLeft_mod3 (a' + 1) b L'', hb1, encLeft_succ a' 1 L'', encLeft_run_s1 a' L'']
            iterate 4 step
            finish
        · rcases a with _ | a'
          · obtain ⟨cfg', hsteps, hout⟩ := ih .A (.t2 :: T) L'' (lt_A_0_2 T b L'' hb2)
            refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
            unfold cfg_br cfg_cl_B
            rw [encLeft_mod3 0 b L'', hb2, encLeft_d0_s2 L'', encBRToks_t2]
            iterate 4 step
            finish
          · obtain ⟨cfg', hsteps, hout⟩ := ih .D T ((a', 2) :: L'') (lt_A_pos_2 T a' b L'' hb2)
            refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
            unfold cfg_br cfg_cl_B cfg_cl_D
            rw [encLeft_mod3 (a' + 1) b L'', hb2, encLeft_succ a' 2 L'', encLeft_run_s2 a' L'']
            iterate 4 step
            finish
    | D =>
      rcases T with _ | ⟨t, T'⟩
      · exact cl_D_nil L' R
      · cases t with
        | t0 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .F1 T' ((0, 0) :: L') (lt_D_t0 T' L')
          exact
            ⟨cfg', stepPlus_stepStar_stepPlus (cl_D_t0 T' L' R) (stepPlus_stepStar hsteps), hout⟩
        | t1 => exact cl_D_t1 T' L' R
        | t2 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .A (.t0 :: .t1 :: T') L' (lt_D_t2 T' L')
          exact
            ⟨cfg', stepPlus_stepStar_stepPlus (cl_D_t2 T' L' R) (stepPlus_stepStar hsteps), hout⟩
    | F1 =>
      rcases T with _ | ⟨t, T'⟩
      · exact
          ⟨cfg_CL_1_11 ((0, 0) :: L') R, cl_A1_nil L' R, Or.inl ⟨.CL_1_11, (0, 0) :: L', R, rfl⟩⟩
      · cases t with
        | t1 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .A (.t0 :: .t0 :: T') L' (lt_F1_t1 T' L')
          exact
            ⟨cfg', stepPlus_stepStar_stepPlus (cl_A1_t1 T' L' R) (stepPlus_stepStar hsteps), hout⟩
        | t2 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .F T' L' (lt_F1_t2 T' L')
          exact
            ⟨cfg', stepPlus_stepStar_stepPlus (cl_A1_t2 T' L' R) (stepPlus_stepStar hsteps), hout⟩
        | t0 =>
          rcases T' with _ | ⟨t', T''⟩
          · exact ⟨cfg_BL_n_n ((0, 2) :: L') (bumpHead (bumpHead (bumpHead R))), cl_A1_t0_nil L' R,
              Or.inl ⟨.BL_n_n, (0, 2) :: L', bumpHead (bumpHead (bumpHead R)), rfl⟩⟩
          · cases t' with
            | t0 =>
              obtain ⟨cfg', hsteps, hout⟩ := ih .D T'' ((0, 2) :: L') (lt_F1_t0_t0 T'' L')
              exact
                ⟨cfg', stepPlus_stepStar_stepPlus (cl_A1_t0_t0 T'' L' R) (stepPlus_stepStar hsteps),
                  hout⟩
            | t1 =>
              obtain ⟨cfg', hsteps, hout⟩ := ih .B T'' ((0, 2) :: L') (lt_F1_t0_t1 T'' L')
              exact
                ⟨cfg', stepPlus_stepStar_stepPlus (cl_A1_t0_t1 T'' L' R) (stepPlus_stepStar hsteps),
                  hout⟩
            | t2 =>
              obtain ⟨cfg', hsteps, hout⟩ := ih .D (.t0 :: T'') ((0, 2) :: L') (lt_F1_t0_t2 T'' L')
              exact
                ⟨cfg', stepPlus_stepStar_stepPlus (cl_A1_t0_t2 T'' L' R) (stepPlus_stepStar hsteps),
                  hout⟩
    | F =>
      rcases T with _ | ⟨t, T'⟩
      · refine
          ⟨⟨some E,
            ⟨1, [0, 1, 1, 0, 1, 0, 1] +> encLeft L', (0 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
        unfold cfg_br cfg_cl_A
        rw [encBRToks_nil, encLeft_d0_s1 ((0, 0) :: L'), encLeft_d0_s0 L',
          encLeft_eq_zero_cons_tail L']
        iterate 14 step
        rw [← encLeft_eq_zero_cons_tail L']
        finish
      · cases t with
        | t0 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .F T' ((0, 0) :: L') (lt_F_t0 T' L')
          refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
          unfold cfg_br cfg_cl_A
          rw [encBRToks_t0, encLeft_d0_s1 ((0, 0) :: L'), encLeft_d0_s1 ((0, 0) :: (0, 0) :: L'),
            encLeft_d0_s0 ((0, 0) :: L'), encLeft_d0_s0 L', encLeft_eq_zero_cons_tail L']
          iterate 12 step
          rw [← encLeft_eq_zero_cons_tail L']
          finish
        | t1 =>
          obtain
            ⟨cfg', hsteps, hout⟩ := ih .F1 T' ((0, 1) :: (0, 0) :: (0, 0) :: L') (lt_F_t1 T' L')
          refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
          unfold cfg_br cfg_cl_A cfg_cl_A1
          rw [encBRToks_t1, encLeft_d0_s1 ((0, 0) :: L'), encLeft_d0_s1 ((0, 0) :: (0, 0) :: L'),
            encLeft_d0_s0 ((0, 0) :: L'), encLeft_d0_s0 L', encLeft_eq_zero_cons_tail L']
          iterate 12 step
          rw [← encLeft_eq_zero_cons_tail L']
          finish
        | t2 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .D T' ((0, 2) :: (0, 0) :: (0, 0) :: L') (lt_F_t2 T' L')
          refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
          unfold cfg_br cfg_cl_A cfg_cl_D
          rw [encBRToks_t2, encLeft_d0_s1 ((0, 0) :: L'), encLeft_d0_s2 ((0, 0) :: (0, 0) :: L'),
            encLeft_d0_s0 ((0, 0) :: L'), encLeft_d0_s0 L', encLeft_eq_zero_cons_tail L',
              listblank_append_cons, encBRToks_eq_zero_cons_tail T']
          iterate 15 step
          rw [← encBRToks_eq_zero_cons_tail T', ← encLeft_eq_zero_cons_tail L']
          finish
    | B =>
      rcases T with _ | ⟨t, T'⟩
      · refine
          ⟨cfg_BR_1_n ((0, 1) :: (0, 0) :: L') R, ?_, Or.inl
            ⟨.BR_1_n, (0, 1) :: (0, 0) :: L', R, rfl⟩⟩
        unfold cfg_br cfg_cl_C cfg_BR_1_n
        rw [encBRToks_nil, encLeft_d0_s1 ((0, 0) :: L'), encLeft_d0_s0 L',
          encLeft_eq_zero_cons_tail L']
        iterate 18 step
        rw [← encLeft_eq_zero_cons_tail L']
        finish
      · cases t with
        | t0 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .D T' ((0, 1) :: L') (lt_B_t0 T' L')
          refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
          unfold cfg_br cfg_cl_C cfg_cl_D
          rw [encBRToks_t0, encLeft_d0_s1 L']
          iterate 3 step
          finish
        | t1 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .B T' ((0, 1) :: L') (lt_B_t1 T' L')
          refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
          unfold cfg_br cfg_cl_C
          rw [encBRToks_t1, encLeft_d0_s1 L']
          iterate 5 step
          finish
        | t2 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .D (.t0 :: T') ((0, 1) :: L') (lt_B_t2 T' L')
          refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
          unfold cfg_br cfg_cl_C cfg_cl_D
          rw [encBRToks_t2, encBRToks_t0, encLeft_d0_s1 L']
          iterate 1 step
          finish
  obtain ⟨cfg', hsteps, hout⟩ := hbr .A [] L
  exact ⟨cfg', stepPlus_stepStar_stepPlus hstep (stepPlus_stepStar hsteps), hout⟩


private theorem mode_BL_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BL_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_DR_n_n [] (bumpHead R), ?_, Or.inl ⟨.DR_n_n, [], bumpHead R, rfl⟩⟩
    unfold cfg_BL_n_n cfg_DR_n_n
    rw [← encRight_cons_one R]
    iterate 4 step
    finish
  · rcases mod3_cases b2 with hb4_0 | hb4_1 | hb4_2
    · rcases a1 with _ | a8
      · refine ⟨cfg_CL_1_1 L3 R, ?_, Or.inl ⟨.CL_1_1, L3, R, rfl⟩⟩
        unfold cfg_BL_n_n cfg_CL_1_1
        rw [encLeft_mod3 0 b2 L3, hb4_0, encLeft_d0_s0 L3]
        iterate 1 step
        finish
      · refine
          ⟨cfg_DR_n_n ((a8, 0) :: L3) (bumpHead R), ?_, Or.inl
            ⟨.DR_n_n, (a8, 0) :: L3, bumpHead R, rfl⟩⟩
        unfold cfg_BL_n_n cfg_DR_n_n
        rw [encLeft_mod3 (a8 + 1) b2 L3, hb4_0, encLeft_succ a8 0 L3, encLeft_run_s0 a8 L3,
          ← encRight_cons_one R]
        iterate 4 step
        finish
    · rcases a1 with _ | a9
      · rcases L3 with _ | ⟨⟨a10, b11⟩, L12⟩
        · refine ⟨cfg_DR_n_n [] ((1, 0) :: R), ?_, Or.inl ⟨.DR_n_n, [], (1, 0) :: R, rfl⟩⟩
          unfold cfg_BL_n_n cfg_DR_n_n
          rw [encLeft_mod3 0 b2 [], hb4_1, encLeft_d0_s1 [], encRight_d1_s0 R]
          iterate 4 step
          finish
        · rcases mod3_cases b11 with hb13_0 | hb13_1 | hb13_2
          · refine
              ⟨cfg_DR_n_n ((a10, 0) :: L12) ((1, 0) :: R), ?_, Or.inl
                ⟨.DR_n_n, (a10, 0) :: L12, (1, 0) :: R, rfl⟩⟩
            unfold cfg_BL_n_n cfg_DR_n_n
            rw [encLeft_mod3 0 b2 ((a10, b11) :: L12), hb4_1, encLeft_d0_s1 ((a10, b11) :: L12),
              encLeft_mod3 a10 b11 L12, hb13_0, encLeft_run_s0 a10 L12, encRight_d1_s0 R]
            iterate 4 step
            finish
          · refine
              ⟨cfg_DR_n_n ((a10, 1) :: L12) ((1, 0) :: R), ?_, Or.inl
                ⟨.DR_n_n, (a10, 1) :: L12, (1, 0) :: R, rfl⟩⟩
            unfold cfg_BL_n_n cfg_DR_n_n
            rw [encLeft_mod3 0 b2 ((a10, b11) :: L12), hb4_1, encLeft_d0_s1 ((a10, b11) :: L12),
              encLeft_mod3 a10 b11 L12, hb13_1, encLeft_run_s1 a10 L12, encRight_d1_s0 R]
            iterate 4 step
            finish
          · refine
              ⟨cfg_DR_n_n ((a10, 2) :: L12) ((1, 0) :: R), ?_, Or.inl
                ⟨.DR_n_n, (a10, 2) :: L12, (1, 0) :: R, rfl⟩⟩
            unfold cfg_BL_n_n cfg_DR_n_n
            rw [encLeft_mod3 0 b2 ((a10, b11) :: L12), hb4_1, encLeft_d0_s1 ((a10, b11) :: L12),
              encLeft_mod3 a10 b11 L12, hb13_2, encLeft_run_s2 a10 L12, encRight_d1_s0 R]
            iterate 4 step
            finish
      · refine
          ⟨cfg_DR_n_n ((a9, 1) :: L3) (bumpHead R), ?_, Or.inl
            ⟨.DR_n_n, (a9, 1) :: L3, bumpHead R, rfl⟩⟩
        unfold cfg_BL_n_n cfg_DR_n_n
        rw [encLeft_mod3 (a9 + 1) b2 L3, hb4_1, encLeft_succ a9 1 L3, encLeft_run_s1 a9 L3,
          ← encRight_cons_one R]
        iterate 4 step
        finish
    · rcases a1 with _ | a17
      · rcases L3 with _ | ⟨⟨a18, b19⟩, L20⟩
        · refine ⟨cfg_BL_n_n [] ((2, 0) :: R), ?_, Or.inl ⟨.BL_n_n, [], (2, 0) :: R, rfl⟩⟩
          unfold cfg_BL_n_n
          rw [encLeft_mod3 0 b2 [], hb4_2, encLeft_d0_s2 [], encRight_d2_s0 R]
          iterate 4 step
          finish
        · rcases mod3_cases b19 with hb21_0 | hb21_1 | hb21_2
          · refine
              ⟨cfg_BL_n_n ((a18, 0) :: L20) ((2, 0) :: R), ?_, Or.inl
                ⟨.BL_n_n, (a18, 0) :: L20, (2, 0) :: R, rfl⟩⟩
            unfold cfg_BL_n_n
            rw [encLeft_mod3 0 b2 ((a18, b19) :: L20), hb4_2, encLeft_d0_s2 ((a18, b19) :: L20),
              encLeft_mod3 a18 b19 L20, hb21_0, encLeft_run_s0 a18 L20, encRight_d2_s0 R]
            iterate 4 step
            finish
          · refine
              ⟨cfg_BL_n_n ((a18, 1) :: L20) ((2, 0) :: R), ?_, Or.inl
                ⟨.BL_n_n, (a18, 1) :: L20, (2, 0) :: R, rfl⟩⟩
            unfold cfg_BL_n_n
            rw [encLeft_mod3 0 b2 ((a18, b19) :: L20), hb4_2, encLeft_d0_s2 ((a18, b19) :: L20),
              encLeft_mod3 a18 b19 L20, hb21_1, encLeft_run_s1 a18 L20, encRight_d2_s0 R]
            iterate 4 step
            finish
          · refine
              ⟨cfg_BL_n_n ((a18, 2) :: L20) ((2, 0) :: R), ?_, Or.inl
                ⟨.BL_n_n, (a18, 2) :: L20, (2, 0) :: R, rfl⟩⟩
            unfold cfg_BL_n_n
            rw [encLeft_mod3 0 b2 ((a18, b19) :: L20), hb4_2, encLeft_d0_s2 ((a18, b19) :: L20),
              encLeft_mod3 a18 b19 L20, hb21_2, encLeft_run_s2 a18 L20, encRight_d2_s0 R]
            iterate 4 step
            finish
      · refine
          ⟨cfg_DR_n_n ((a17, 2) :: L3) (bumpHead R), ?_, Or.inl
            ⟨.DR_n_n, (a17, 2) :: L3, bumpHead R, rfl⟩⟩
        unfold cfg_BL_n_n cfg_DR_n_n
        rw [encLeft_mod3 (a17 + 1) b2 L3, hb4_2, encLeft_succ a17 2 L3, encLeft_run_s2 a17 L3,
          ← encRight_cons_one R]
        iterate 4 step
        finish

private theorem mode_DR_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DR_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine
      ⟨cfg_BL_n_n ((0, 0) :: (0, 0) :: L) [], ?_, Or.inl ⟨.BL_n_n, (0, 0) :: (0, 0) :: L, [], rfl⟩⟩
    unfold cfg_DR_n_n cfg_BL_n_n
    rw [encLeft_d0_s0 ((0, 0) :: L), encLeft_d0_s0 L]
    iterate 3 step
    finish
  · rcases mod2_cases b2 with hb4_0 | hb4_1
    · rcases a1 with _ | a7
      · rcases R3 with _ | ⟨⟨a8, b9⟩, R10⟩
        · refine ⟨cfg_DR_n_n ((0, 1) :: L) [], ?_, Or.inl ⟨.DR_n_n, (0, 1) :: L, [], rfl⟩⟩
          unfold cfg_DR_n_n
          rw [encRight_mod2 0 b2 [], hb4_0, encRight_d0_s0 [], encLeft_d0_s1 L]
          iterate 3 step
          finish
        · rcases mod2_cases b9 with hb11_0 | hb11_1
          · rcases a8 with _ | a14
            · refine
                ⟨cfg_DR_n_n ((0, 1) :: L) (bumpHead R10), ?_, Or.inl
                  ⟨.DR_n_n, (0, 1) :: L, bumpHead R10, rfl⟩⟩
              unfold cfg_DR_n_n
              rw [encRight_mod2 0 b2 (((0), b9) :: R10), hb4_0, encRight_d0_s0 (((0), b9) :: R10),
                encRight_mod2 0 b9 R10, hb11_0, encRight_d0_s0 R10, encLeft_d0_s1 L,
                  ← encRight_cons_one R10]
              iterate 5 step
              finish
            · refine
                ⟨cfg_DR_n_n ((0, 1) :: L) ((a14, 0) :: R10), ?_, Or.inl
                  ⟨.DR_n_n, (0, 1) :: L, (a14, 0) :: R10, rfl⟩⟩
              unfold cfg_DR_n_n
              rw [encRight_mod2 0 b2 (((a14 + 1), b9) :: R10),
                hb4_0, encRight_d0_s0 (((a14 + 1), b9) :: R10), encRight_mod2 (a14 + 1) b9 R10,
                  hb11_0, encRight_succ a14 0 R10, encRight_run_s0 a14 R10, encLeft_d0_s1 L]
              iterate 3 step
              finish
          · rcases a8 with _ | a15
            · refine
                ⟨cfg_DR_n_n ((0, 1) :: L) ((0, 0) :: R10), ?_, Or.inl
                  ⟨.DR_n_n, (0, 1) :: L, (0, 0) :: R10, rfl⟩⟩
              unfold cfg_DR_n_n
              rw [encRight_mod2 0 b2 (((0), b9) :: R10), hb4_0, encRight_d0_s0 (((0), b9) :: R10),
                encRight_mod2 0 b9 R10, hb11_1, encRight_d0_s1 R10, encLeft_d0_s1 L,
                  encRight_d0_s0 R10]
              iterate 5 step
              finish
            · refine
                ⟨cfg_DR_n_n ((0, 1) :: L) ((a15, 1) :: R10), ?_, Or.inl
                  ⟨.DR_n_n, (0, 1) :: L, (a15, 1) :: R10, rfl⟩⟩
              unfold cfg_DR_n_n
              rw [encRight_mod2 0 b2 (((a15 + 1), b9) :: R10),
                hb4_0, encRight_d0_s0 (((a15 + 1), b9) :: R10), encRight_mod2 (a15 + 1) b9 R10,
                  hb11_1, encRight_succ a15 1 R10, encRight_run_s1 a15 R10, encLeft_d0_s1 L]
              iterate 3 step
              finish
      · rcases a7 with _ | a16
        · refine ⟨cfg_AR_n_1 ((0, 0) :: L) R3, ?_, Or.inl ⟨.AR_n_1, (0, 0) :: L, R3, rfl⟩⟩
          unfold cfg_DR_n_n cfg_AR_n_1
          rw [encRight_mod2 ((0) + 1) b2 R3, hb4_0, encRight_d1_s0 R3, encLeft_d0_s0 L]
          iterate 2 step
          finish
        · rcases a16 with _ | a17
          · refine
              ⟨cfg_BL_n_n ((0, 0) :: L) (bumpHead (bumpHead R3)), ?_, Or.inl
                ⟨.BL_n_n, (0, 0) :: L, bumpHead (bumpHead R3), rfl⟩⟩
            unfold cfg_DR_n_n cfg_BL_n_n
            rw [encRight_mod2 (((0) + 1) + 1) b2 R3, hb4_0, encRight_d2_s0 R3, encLeft_d0_s0 L,
              ← encRight_cons_one (bumpHead R3), ← encRight_cons_one R3]
            iterate 5 step
            finish
          · refine
              ⟨cfg_BR_1_n ((0, 0) :: L) ((a17, 0) :: R3), ?_, Or.inl
                ⟨.BR_1_n, (0, 0) :: L, (a17, 0) :: R3, rfl⟩⟩
            unfold cfg_DR_n_n cfg_BR_1_n
            rw [encRight_mod2 (((a17 + 1) + 1) + 1) b2 R3, hb4_0, encRight_succ (a17 + 1 + 1) 0 R3,
              encRight_succ (a17 + 1) 0 R3, encRight_succ a17 0 R3, encRight_run_s0 a17 R3,
                encLeft_d0_s0 L]
            iterate 3 step
            finish
    · rcases a1 with _ | a18
      · rcases L with _ | ⟨⟨a19, b20⟩, L21⟩
        · refine
            ⟨cfg_BL_n_n [] (bumpHead (bumpHead (bumpHead R3))), ?_, Or.inl
              ⟨.BL_n_n, [], bumpHead (bumpHead (bumpHead R3)), rfl⟩⟩
          unfold cfg_DR_n_n cfg_BL_n_n
          rw [encRight_mod2 0 b2 R3, hb4_1, encRight_d0_s1 R3,
            ← encRight_cons_one (bumpHead (bumpHead R3)), ← encRight_cons_one (bumpHead R3),
              ← encRight_cons_one R3]
          iterate 5 step
          finish
        · rcases mod3_cases b20 with hb22_0 | hb22_1 | hb22_2
          · refine
              ⟨cfg_BL_n_n ((a19, 0) :: L21) (bumpHead (bumpHead (bumpHead R3))), ?_, Or.inl
                ⟨.BL_n_n, (a19, 0) :: L21, bumpHead (bumpHead (bumpHead R3)), rfl⟩⟩
            unfold cfg_DR_n_n cfg_BL_n_n
            rw [encRight_mod2 0 b2 R3, hb4_1, encRight_d0_s1 R3, encLeft_mod3 a19 b20 L21, hb22_0,
              encLeft_run_s0 a19 L21, ← encRight_cons_one (bumpHead (bumpHead R3)),
                ← encRight_cons_one (bumpHead R3), ← encRight_cons_one R3]
            iterate 5 step
            finish
          · refine
              ⟨cfg_BL_n_n ((a19, 1) :: L21) (bumpHead (bumpHead (bumpHead R3))), ?_, Or.inl
                ⟨.BL_n_n, (a19, 1) :: L21, bumpHead (bumpHead (bumpHead R3)), rfl⟩⟩
            unfold cfg_DR_n_n cfg_BL_n_n
            rw [encRight_mod2 0 b2 R3, hb4_1, encRight_d0_s1 R3, encLeft_mod3 a19 b20 L21, hb22_1,
              encLeft_run_s1 a19 L21, ← encRight_cons_one (bumpHead (bumpHead R3)),
                ← encRight_cons_one (bumpHead R3), ← encRight_cons_one R3]
            iterate 5 step
            finish
          · refine
              ⟨cfg_BL_n_n ((a19, 2) :: L21) (bumpHead (bumpHead (bumpHead R3))), ?_, Or.inl
                ⟨.BL_n_n, (a19, 2) :: L21, bumpHead (bumpHead (bumpHead R3)), rfl⟩⟩
            unfold cfg_DR_n_n cfg_BL_n_n
            rw [encRight_mod2 0 b2 R3, hb4_1, encRight_d0_s1 R3, encLeft_mod3 a19 b20 L21, hb22_2,
              encLeft_run_s2 a19 L21, ← encRight_cons_one (bumpHead (bumpHead R3)),
                ← encRight_cons_one (bumpHead R3), ← encRight_cons_one R3]
            iterate 5 step
            finish
      · rcases a18 with _ | a26
        · refine
            ⟨⟨some E,
              ⟨1, (0 : Fin 2) >> (1 : Fin 2) >> encLeft L, (0 : Fin 2) >> encRight R3⟩⟩, ?_,
                Or.inr rfl⟩
          unfold cfg_DR_n_n
          rw [encRight_mod2 ((0) + 1) b2 R3, hb4_1, encRight_d1_s1 R3]
          iterate 4 step
          finish
        · rcases a26 with _ | a27
          · refine
              ⟨cfg_BL_n_n ((0, 0) :: L) ((1, 0) :: R3), ?_, Or.inl
                ⟨.BL_n_n, (0, 0) :: L, (1, 0) :: R3, rfl⟩⟩
            unfold cfg_DR_n_n cfg_BL_n_n
            rw [encRight_mod2 (((0) + 1) + 1) b2 R3, hb4_1, encRight_d2_s1 R3, encLeft_d0_s0 L,
              encRight_d1_s0 R3]
            iterate 5 step
            finish
          · refine
              ⟨cfg_BR_1_n ((0, 0) :: L) ((a27, 1) :: R3), ?_, Or.inl
                ⟨.BR_1_n, (0, 0) :: L, (a27, 1) :: R3, rfl⟩⟩
            unfold cfg_DR_n_n cfg_BR_1_n
            rw [encRight_mod2 (((a27 + 1) + 1) + 1) b2 R3, hb4_1, encRight_succ (a27 + 1 + 1) 1 R3,
              encRight_succ (a27 + 1) 1 R3, encRight_succ a27 1 R3, encRight_run_s1 a27 R3,
                encLeft_d0_s0 L]
            iterate 3 step
            finish

private theorem mode_AR_n_1_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AR_n_1 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine
      ⟨cfg_BL_n_n ((0, 0) :: (0, 1) :: L) [], ?_, Or.inl ⟨.BL_n_n, (0, 0) :: (0, 1) :: L, [], rfl⟩⟩
    unfold cfg_AR_n_1 cfg_BL_n_n
    rw [encLeft_d0_s0 ((0, 1) :: L), encLeft_d0_s1 L]
    iterate 4 step
    finish
  · rcases mod2_cases b2 with hb4_0 | hb4_1
    · rcases a1 with _ | a7
      · rcases R3 with _ | ⟨⟨a8, b9⟩, R10⟩
        · refine ⟨cfg_DR_n_n ((0, 2) :: L) [], ?_, Or.inl ⟨.DR_n_n, (0, 2) :: L, [], rfl⟩⟩
          unfold cfg_AR_n_1 cfg_DR_n_n
          rw [encRight_mod2 0 b2 [], hb4_0, encRight_d0_s0 [], encLeft_d0_s2 L]
          iterate 4 step
          finish
        · rcases mod2_cases b9 with hb11_0 | hb11_1
          · rcases a8 with _ | a14
            · refine
                ⟨cfg_DR_n_n ((0, 2) :: L) (bumpHead R10), ?_, Or.inl
                  ⟨.DR_n_n, (0, 2) :: L, bumpHead R10, rfl⟩⟩
              unfold cfg_AR_n_1 cfg_DR_n_n
              rw [encRight_mod2 0 b2 (((0), b9) :: R10), hb4_0, encRight_d0_s0 (((0), b9) :: R10),
                encRight_mod2 0 b9 R10, hb11_0, encRight_d0_s0 R10, encLeft_d0_s2 L,
                  ← encRight_cons_one R10]
              iterate 6 step
              finish
            · refine
                ⟨cfg_DR_n_n ((0, 2) :: L) ((a14, 0) :: R10), ?_, Or.inl
                  ⟨.DR_n_n, (0, 2) :: L, (a14, 0) :: R10, rfl⟩⟩
              unfold cfg_AR_n_1 cfg_DR_n_n
              rw [encRight_mod2 0 b2 (((a14 + 1), b9) :: R10),
                hb4_0, encRight_d0_s0 (((a14 + 1), b9) :: R10), encRight_mod2 (a14 + 1) b9 R10,
                  hb11_0, encRight_succ a14 0 R10, encRight_run_s0 a14 R10, encLeft_d0_s2 L]
              iterate 4 step
              finish
          · rcases a8 with _ | a15
            · refine
                ⟨cfg_DR_n_n ((0, 2) :: L) ((0, 0) :: R10), ?_, Or.inl
                  ⟨.DR_n_n, (0, 2) :: L, (0, 0) :: R10, rfl⟩⟩
              unfold cfg_AR_n_1 cfg_DR_n_n
              rw [encRight_mod2 0 b2 (((0), b9) :: R10), hb4_0, encRight_d0_s0 (((0), b9) :: R10),
                encRight_mod2 0 b9 R10, hb11_1, encRight_d0_s1 R10, encLeft_d0_s2 L,
                  encRight_d0_s0 R10]
              iterate 6 step
              finish
            · refine
                ⟨cfg_DR_n_n ((0, 2) :: L) ((a15, 1) :: R10), ?_, Or.inl
                  ⟨.DR_n_n, (0, 2) :: L, (a15, 1) :: R10, rfl⟩⟩
              unfold cfg_AR_n_1 cfg_DR_n_n
              rw [encRight_mod2 0 b2 (((a15 + 1), b9) :: R10),
                hb4_0, encRight_d0_s0 (((a15 + 1), b9) :: R10), encRight_mod2 (a15 + 1) b9 R10,
                  hb11_1, encRight_succ a15 1 R10, encRight_run_s1 a15 R10, encLeft_d0_s2 L]
              iterate 4 step
              finish
      · rcases a7 with _ | a16
        · refine ⟨cfg_AR_n_1 ((0, 1) :: L) R3, ?_, Or.inl ⟨.AR_n_1, (0, 1) :: L, R3, rfl⟩⟩
          unfold cfg_AR_n_1
          rw [encRight_mod2 ((0) + 1) b2 R3, hb4_0, encRight_d1_s0 R3, encLeft_d0_s1 L]
          iterate 3 step
          finish
        · rcases a16 with _ | a17
          · refine
              ⟨cfg_BL_n_n ((0, 1) :: L) (bumpHead (bumpHead R3)), ?_, Or.inl
                ⟨.BL_n_n, (0, 1) :: L, bumpHead (bumpHead R3), rfl⟩⟩
            unfold cfg_AR_n_1 cfg_BL_n_n
            rw [encRight_mod2 (((0) + 1) + 1) b2 R3, hb4_0, encRight_d2_s0 R3, encLeft_d0_s1 L,
              ← encRight_cons_one (bumpHead R3), ← encRight_cons_one R3]
            iterate 6 step
            finish
          · refine
              ⟨cfg_BR_1_n ((0, 1) :: L) ((a17, 0) :: R3), ?_, Or.inl
                ⟨.BR_1_n, (0, 1) :: L, (a17, 0) :: R3, rfl⟩⟩
            unfold cfg_AR_n_1 cfg_BR_1_n
            rw [encRight_mod2 (((a17 + 1) + 1) + 1) b2 R3, hb4_0, encRight_succ (a17 + 1 + 1) 0 R3,
              encRight_succ (a17 + 1) 0 R3, encRight_succ a17 0 R3, encRight_run_s0 a17 R3,
                encLeft_d0_s1 L]
            iterate 4 step
            finish
    · rcases a1 with _ | a18
      · rcases L with _ | ⟨⟨a19, b20⟩, L21⟩
        · refine
            ⟨cfg_DR_n_n [] (bumpHead (bumpHead (bumpHead (bumpHead R3)))), ?_, Or.inl
              ⟨.DR_n_n, [], bumpHead (bumpHead (bumpHead (bumpHead R3))), rfl⟩⟩
          unfold cfg_AR_n_1 cfg_DR_n_n
          rw [encRight_mod2 0 b2 R3, hb4_1, encRight_d0_s1 R3,
            ← encRight_cons_one (bumpHead (bumpHead (bumpHead R3))),
              ← encRight_cons_one (bumpHead (bumpHead R3)), ← encRight_cons_one (bumpHead R3),
                ← encRight_cons_one R3]
          iterate 8 step
          finish
        · rcases mod3_cases b20 with hb22_0 | hb22_1 | hb22_2
          · refine
              ⟨cfg_DR_n_n ((a19, 0) :: L21) (bumpHead (bumpHead (bumpHead (bumpHead R3)))),
                ?_, Or.inl
                  ⟨.DR_n_n, (a19, 0) :: L21, bumpHead (bumpHead (bumpHead (bumpHead R3))), rfl⟩⟩
            unfold cfg_AR_n_1 cfg_DR_n_n
            rw [encRight_mod2 0 b2 R3, hb4_1, encRight_d0_s1 R3, encLeft_mod3 a19 b20 L21, hb22_0,
              encLeft_run_s0 a19 L21, ← encRight_cons_one (bumpHead (bumpHead (bumpHead R3))),
                ← encRight_cons_one (bumpHead (bumpHead R3)), ← encRight_cons_one (bumpHead R3),
                  ← encRight_cons_one R3]
            iterate 8 step
            finish
          · refine
              ⟨cfg_DR_n_n ((a19, 1) :: L21) (bumpHead (bumpHead (bumpHead (bumpHead R3)))),
                ?_, Or.inl
                  ⟨.DR_n_n, (a19, 1) :: L21, bumpHead (bumpHead (bumpHead (bumpHead R3))), rfl⟩⟩
            unfold cfg_AR_n_1 cfg_DR_n_n
            rw [encRight_mod2 0 b2 R3, hb4_1, encRight_d0_s1 R3, encLeft_mod3 a19 b20 L21, hb22_1,
              encLeft_run_s1 a19 L21, ← encRight_cons_one (bumpHead (bumpHead (bumpHead R3))),
                ← encRight_cons_one (bumpHead (bumpHead R3)), ← encRight_cons_one (bumpHead R3),
                  ← encRight_cons_one R3]
            iterate 8 step
            finish
          · refine
              ⟨cfg_DR_n_n ((a19, 2) :: L21) (bumpHead (bumpHead (bumpHead (bumpHead R3)))),
                ?_, Or.inl
                  ⟨.DR_n_n, (a19, 2) :: L21, bumpHead (bumpHead (bumpHead (bumpHead R3))), rfl⟩⟩
            unfold cfg_AR_n_1 cfg_DR_n_n
            rw [encRight_mod2 0 b2 R3, hb4_1, encRight_d0_s1 R3, encLeft_mod3 a19 b20 L21, hb22_2,
              encLeft_run_s2 a19 L21, ← encRight_cons_one (bumpHead (bumpHead (bumpHead R3))),
                ← encRight_cons_one (bumpHead (bumpHead R3)), ← encRight_cons_one (bumpHead R3),
                  ← encRight_cons_one R3]
            iterate 8 step
            finish
      · rcases a18 with _ | a26
        · refine
            ⟨⟨some E,
              ⟨1, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L,
                (0 : Fin 2) >> encRight R3⟩⟩, ?_, Or.inr rfl⟩
          unfold cfg_AR_n_1
          rw [encRight_mod2 ((0) + 1) b2 R3, hb4_1, encRight_d1_s1 R3]
          iterate 5 step
          finish
        · rcases a26 with _ | a27
          · refine
              ⟨cfg_BL_n_n ((0, 1) :: L) ((1, 0) :: R3), ?_, Or.inl
                ⟨.BL_n_n, (0, 1) :: L, (1, 0) :: R3, rfl⟩⟩
            unfold cfg_AR_n_1 cfg_BL_n_n
            rw [encRight_mod2 (((0) + 1) + 1) b2 R3, hb4_1, encRight_d2_s1 R3, encLeft_d0_s1 L,
              encRight_d1_s0 R3]
            iterate 6 step
            finish
          · refine
              ⟨cfg_BR_1_n ((0, 1) :: L) ((a27, 1) :: R3), ?_, Or.inl
                ⟨.BR_1_n, (0, 1) :: L, (a27, 1) :: R3, rfl⟩⟩
            unfold cfg_AR_n_1 cfg_BR_1_n
            rw [encRight_mod2 (((a27 + 1) + 1) + 1) b2 R3, hb4_1, encRight_succ (a27 + 1 + 1) 1 R3,
              encRight_succ (a27 + 1) 1 R3, encRight_succ a27 1 R3, encRight_run_s1 a27 R3,
                encLeft_d0_s1 L]
            iterate 4 step
            finish

private theorem mode_BR_1_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR_1_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_CL_1_1 L [], ?_, Or.inl ⟨.CL_1_1, L, [], rfl⟩⟩
    unfold cfg_BR_1_n cfg_CL_1_1
    iterate 1 step
    finish
  · rcases mod2_cases b2 with hb4_0 | hb4_1
    · rcases a1 with _ | a7
      · refine ⟨cfg_CL_1_11 L R3, ?_, Or.inl ⟨.CL_1_11, L, R3, rfl⟩⟩
        unfold cfg_BR_1_n cfg_CL_1_11
        rw [encRight_mod2 0 b2 R3, hb4_0, encRight_d0_s0 R3]
        iterate 1 step
        finish
      · refine ⟨cfg_CL_1_1 L ((a7, 0) :: R3), ?_, Or.inl ⟨.CL_1_1, L, (a7, 0) :: R3, rfl⟩⟩
        unfold cfg_BR_1_n cfg_CL_1_1
        rw [encRight_mod2 (a7 + 1) b2 R3, hb4_0, encRight_succ a7 0 R3, encRight_run_s0 a7 R3]
        iterate 1 step
        finish
    · rcases a1 with _ | a8
      · rcases mode_CL_1_111_closed L R3 with ⟨cfg', hstep, hmem⟩
        refine ⟨cfg', stepStar_stepPlus_stepPlus ?_ hstep, hmem⟩
        unfold cfg_BR_1_n cfg_CL_1_111
        rw [encRight_mod2 0 b2 R3, hb4_1, encRight_d0_s1 R3]
        iterate 1 step
        finish
      · refine ⟨cfg_CL_1_1 L ((a8, 1) :: R3), ?_, Or.inl ⟨.CL_1_1, L, (a8, 1) :: R3, rfl⟩⟩
        unfold cfg_BR_1_n cfg_CL_1_1
        rw [encRight_mod2 (a8 + 1) b2 R3, hb4_1, encRight_succ a8 1 R3, encRight_run_s1 a8 R3]
        iterate 1 step
        finish

private theorem mode_CL_1_1_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CL_1_1 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_BL_n_n [] ((0, 0) :: R), ?_, Or.inl ⟨.BL_n_n, [], (0, 0) :: R, rfl⟩⟩
    unfold cfg_CL_1_1 cfg_BL_n_n
    rw [encRight_d0_s0 R]
    iterate 1 step
    finish
  · rcases mod3_cases b2 with hb4_0 | hb4_1 | hb4_2
    · refine
        ⟨cfg_BL_n_n ((a1, 0) :: L3) ((0, 0) :: R), ?_, Or.inl
          ⟨.BL_n_n, (a1, 0) :: L3, (0, 0) :: R, rfl⟩⟩
      unfold cfg_CL_1_1 cfg_BL_n_n
      rw [encLeft_mod3 a1 b2 L3, hb4_0, encLeft_run_s0 a1 L3, encRight_d0_s0 R]
      iterate 1 step
      finish
    · refine
        ⟨cfg_BL_n_n ((a1, 1) :: L3) ((0, 0) :: R), ?_, Or.inl
          ⟨.BL_n_n, (a1, 1) :: L3, (0, 0) :: R, rfl⟩⟩
      unfold cfg_CL_1_1 cfg_BL_n_n
      rw [encLeft_mod3 a1 b2 L3, hb4_1, encLeft_run_s1 a1 L3, encRight_d0_s0 R]
      iterate 1 step
      finish
    · refine
        ⟨cfg_BL_n_n ((a1, 2) :: L3) ((0, 0) :: R), ?_, Or.inl
          ⟨.BL_n_n, (a1, 2) :: L3, (0, 0) :: R, rfl⟩⟩
      unfold cfg_CL_1_1 cfg_BL_n_n
      rw [encLeft_mod3 a1 b2 L3, hb4_2, encLeft_run_s2 a1 L3, encRight_d0_s0 R]
      iterate 1 step
      finish

private theorem mode_CL_1_11_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CL_1_11 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_BL_n_n [] ((0, 1) :: R), ?_, Or.inl ⟨.BL_n_n, [], (0, 1) :: R, rfl⟩⟩
    unfold cfg_CL_1_11 cfg_BL_n_n
    rw [encRight_d0_s1 R]
    iterate 1 step
    finish
  · rcases mod3_cases b2 with hb4_0 | hb4_1 | hb4_2
    · refine
        ⟨cfg_BL_n_n ((a1, 0) :: L3) ((0, 1) :: R), ?_, Or.inl
          ⟨.BL_n_n, (a1, 0) :: L3, (0, 1) :: R, rfl⟩⟩
      unfold cfg_CL_1_11 cfg_BL_n_n
      rw [encLeft_mod3 a1 b2 L3, hb4_0, encLeft_run_s0 a1 L3, encRight_d0_s1 R]
      iterate 1 step
      finish
    · refine
        ⟨cfg_BL_n_n ((a1, 1) :: L3) ((0, 1) :: R), ?_, Or.inl
          ⟨.BL_n_n, (a1, 1) :: L3, (0, 1) :: R, rfl⟩⟩
      unfold cfg_CL_1_11 cfg_BL_n_n
      rw [encLeft_mod3 a1 b2 L3, hb4_1, encLeft_run_s1 a1 L3, encRight_d0_s1 R]
      iterate 1 step
      finish
    · refine
        ⟨cfg_BL_n_n ((a1, 2) :: L3) ((0, 1) :: R), ?_, Or.inl
          ⟨.BL_n_n, (a1, 2) :: L3, (0, 1) :: R, rfl⟩⟩
      unfold cfg_CL_1_11 cfg_BL_n_n
      rw [encLeft_mod3 a1 b2 L3, hb4_2, encLeft_run_s2 a1 L3, encRight_d0_s1 R]
      iterate 1 step
      finish

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | BL_n_n => exact mode_BL_n_n_closed L R
  | DR_n_n => exact mode_DR_n_n_closed L R
  | AR_n_1 => exact mode_AR_n_1_closed L R
  | BR_1_n => exact mode_BR_1_n_closed L R
  | CL_1_1 => exact mode_CL_1_1_closed L R
  | CL_1_11 => exact mode_CL_1_11_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.DR_n_n, [(0, 0)], [(1, 0), (0, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_DR_n_n
  rw [encLeft_d0_s0 [], encLeft_nil, encRight_succ 0 0 [(0, 0)], encRight_d0_s0 [(0, 0)],
    encRight_d0_s0 [], encRight_nil]
  execute 19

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
  refine Or.inl ⟨.BL_n_n, .CL_1_1, (0, 0), id, id, fun _ => le_rfl, ?_⟩
  intro z L R
  dsimp only [evalStackCfg]
  unfold cfg_BL_n_n cfg_CL_1_1
  rw [encLeft_d0_s0 (z :: L)]
  execute 1

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 0 := by
  rw [encLeft_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 0 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine
    ⟨(0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.tail.head) h
    simp at h1
  · rw [encLeft_mod3] at h
    rcases mod3_cases b with hb0 | hb1 | hb2
    · rw [hb0, encLeft_run_s0] at h
      rcases a with _ | a'
      · rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
        · have h2 := congrArg (fun s => s.tail.tail.head) h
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
        · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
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
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
          normalize_at h1
          rw [audit_encLeft_head a' b' L''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction

private theorem audit_encRight_head (a b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((a, b) :: R)).head = 0 := by
  rw [encRight_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 0 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine ⟨(0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.tail.head) h
    simp at h1
  · rw [encRight_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encRight_run_s0] at h
      rcases a with _ | a'
      · rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
        · have h2 := congrArg (fun s => s.tail.tail.head) h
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
        · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
          normalize_at h1
          rw [audit_encRight_head a' b' R''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | BL_n_n => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | DR_n_n => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | AR_n_1 => exact ⟨A, .id [], .id [1], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | BR_1_n => exact ⟨B, .id [1], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | CL_1_1 => exact ⟨C, .id [1], .id [1], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | CL_1_11 =>
    exact ⟨C, .id [1], .id [1, 1], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

private theorem audit_block_encoding :
    ∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ a b L, encLeft ((a, b) :: L) =
        (encLeft L <+ (([(1 : Fin 2)] : List (Fin 2)) ^ (sepL + b % maxSepL))) <+
          (([(0 : Fin 2)] : List (Fin 2)) ^ (strideL * a + offsetL))) ∧
      (∀ d b R, encRight ((d, b) :: R) =
        (([(0 : Fin 2)] : List (Fin 2)) ^ (strideR * d + offsetR)) +>
          ((([(1 : Fin 2)] : List (Fin 2)) ^ (sepR + b % maxSepR)) +> encRight R)) :=
  ⟨1, 1, 1, 3, 1, 1, 1, 2, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.BL_n_n, .DR_n_n, .AR_n_1, .BR_1_n, .CL_1_1, .CL_1_11], by decide, fun m => by
    cases m <;> decide⟩

-- ============================================================================
-- Multi-Step Contractions, Return-Mode Non-Halting Closures & ValidStack769
-- ============================================================================

private def push00_769 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | k + 1, L => (0, 0) :: push00_769 k L

private def push01_769 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | k + 1, L => (0, 1) :: push01_769 k L

private def push10_769 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, R => R
  | k + 1, R => (1, 0) :: push10_769 k R

private def pushTok1_769 : ℕ → List BRTok → List BRTok
  | 0, T => T
  | k + 1, T => .t1 :: pushTok1_769 k T

private theorem push00_769_succ_right (k : ℕ) (L : List (ℕ × ℕ)) :
    push00_769 k ((0, 0) :: L) = (0, 0) :: push00_769 k L := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [push00_769, ih]

private theorem push01_769_succ_right (k : ℕ) (L : List (ℕ × ℕ)) :
    push01_769 k ((0, 1) :: L) = (0, 1) :: push01_769 k L := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [push01_769, ih]

private theorem step_BL_empty (R : List (ℕ × ℕ)) :
    (cfg_BL_n_n [] R) [target_tm]⊢⁺ cfg_DR_n_n [] (bumpHead R) := by
  unfold cfg_BL_n_n cfg_DR_n_n
  rw [← encRight_cons_one R]
  iterate 4 step
  finish

private theorem step_BL_zero_s0 (b : ℕ) (L R : List (ℕ × ℕ)) (hb : b % 3 = 0) :
    (cfg_BL_n_n ((0, b) :: L) R) [target_tm]⊢⁺ cfg_CL_1_1 L R := by
  unfold cfg_BL_n_n cfg_CL_1_1
  rw [encLeft_mod3 0 b L, hb, encLeft_d0_s0 L]
  iterate 1 step
  finish

private theorem step_CL_1_1_empty (R : List (ℕ × ℕ)) :
    (cfg_CL_1_1 [] R) [target_tm]⊢⁺ cfg_BL_n_n [] ((0, 0) :: R) := by
  unfold cfg_CL_1_1 cfg_BL_n_n
  rw [encRight_d0_s0 R]
  iterate 1 step
  finish

private theorem step_CL_1_1_cons (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_CL_1_1 ((a, b) :: L) R) [target_tm]⊢⁺ cfg_BL_n_n ((a, b % 3) :: L) ((0, 0) :: R) := by
  rcases mod3_cases b with hb0 | hb1 | hb2
  · rw [hb0]
    unfold cfg_CL_1_1 cfg_BL_n_n
    rw [encLeft_mod3 a b L, hb0, encLeft_run_s0 a L, encRight_d0_s0 R]
    iterate 1 step
    finish
  · rw [hb1]
    unfold cfg_CL_1_1 cfg_BL_n_n
    rw [encLeft_mod3 a b L, hb1, encLeft_run_s1 a L, encRight_d0_s0 R]
    iterate 1 step
    finish
  · rw [hb2]
    unfold cfg_CL_1_1 cfg_BL_n_n
    rw [encLeft_mod3 a b L, hb2, encLeft_run_s2 a L, encRight_d0_s0 R]
    iterate 1 step
    finish

private theorem step_CL_1_11_empty (R : List (ℕ × ℕ)) :
    (cfg_CL_1_11 [] R) [target_tm]⊢⁺ cfg_BL_n_n [] ((0, 1) :: R) := by
  unfold cfg_CL_1_11 cfg_BL_n_n
  rw [encRight_d0_s1 R]
  iterate 1 step
  finish

private theorem step_CL_1_11_cons (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_CL_1_11 ((a, b) :: L) R) [target_tm]⊢⁺ cfg_BL_n_n ((a, b % 3) :: L) ((0, 1) :: R) := by
  rcases mod3_cases b with hb0 | hb1 | hb2
  · rw [hb0]
    unfold cfg_CL_1_11 cfg_BL_n_n
    rw [encLeft_mod3 a b L, hb0, encLeft_run_s0 a L, encRight_d0_s1 R]
    iterate 1 step
    finish
  · rw [hb1]
    unfold cfg_CL_1_11 cfg_BL_n_n
    rw [encLeft_mod3 a b L, hb1, encLeft_run_s1 a L, encRight_d0_s1 R]
    iterate 1 step
    finish
  · rw [hb2]
    unfold cfg_CL_1_11 cfg_BL_n_n
    rw [encLeft_mod3 a b L, hb2, encLeft_run_s2 a L, encRight_d0_s1 R]
    iterate 1 step
    finish

private theorem drain_BL_zero_s0 (k : ℕ) : ∀ (R : List (ℕ × ℕ)),
    (cfg_BL_n_n (push00_769 (k + 1) []) R) [target_tm]⊢⁺
    cfg_BL_n_n [] (push00_769 (k + 1) R) := by
  induction k with
  | zero =>
    intro R
    simp only [push00_769]
    exact stepPlus_trans (step_BL_zero_s0 0 [] R rfl) (step_CL_1_1_empty R)
  | succ k ih =>
    intro R
    have h1 : push00_769 (k + 1 + 1) [] = (0, 0) :: (0, 0) :: push00_769 k [] := rfl
    rw [h1]
    have hstep1 := step_BL_zero_s0 0 ((0, 0) :: push00_769 k []) R rfl
    have hstep2 := step_CL_1_1_cons 0 0 (push00_769 k []) R
    simp only [Nat.zero_mod] at hstep2
    have hstep3 := ih ((0, 0) :: R)
    rw [push00_769_succ_right (k + 1) R] at hstep3
    exact stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3

private theorem step_AR1_one_s0 (L R : List (ℕ × ℕ)) :
    (cfg_AR_n_1 L ((1, 0) :: R)) [target_tm]⊢⁺ cfg_AR_n_1 ((0, 1) :: L) R := by
  unfold cfg_AR_n_1
  rw [encRight_d1_s0 R, encLeft_d0_s1 L]
  iterate 3 step
  finish

private theorem drain_AR1_ones (k : ℕ) : ∀ (L R : List (ℕ × ℕ)),
    (cfg_AR_n_1 L (push10_769 (k + 1) R)) [target_tm]⊢⁺
    cfg_AR_n_1 (push01_769 (k + 1) L) R := by
  induction k with
  | zero =>
    intro L R
    simp only [push10_769, push01_769]
    exact step_AR1_one_s0 L R
  | succ k ih =>
    intro L R
    simp only [push10_769]
    have h1 := step_AR1_one_s0 L (push10_769 (k + 1) R)
    have h2 := ih ((0, 1) :: L) R
    rw [push01_769_succ_right (k + 1) L] at h2
    exact stepPlus_trans h1 h2

private theorem step_cl_C_t1 (T : List BRTok) (L R : List (ℕ × ℕ)) :
    (cfg_cl_C (.t1 :: T) L R) [target_tm]⊢⁺ cfg_cl_C T ((0, 1) :: L) R := by
  unfold cfg_cl_C
  rw [encBRToks_t1, encLeft_d0_s1 L]
  iterate 5 step
  finish

private theorem drain_cl_C_t1 (k : ℕ) : ∀ (T : List BRTok) (L R : List (ℕ × ℕ)),
    (cfg_cl_C (pushTok1_769 (k + 1) T) L R) [target_tm]⊢⁺
    cfg_cl_C T (push01_769 (k + 1) L) R := by
  induction k with
  | zero =>
    intro T L R
    simp only [pushTok1_769, push01_769]
    exact step_cl_C_t1 T L R
  | succ k ih =>
    intro T L R
    simp only [pushTok1_769]
    have h1 := step_cl_C_t1 (pushTok1_769 (k + 1) T) L R
    have h2 := ih T ((0, 1) :: L) R
    rw [push01_769_succ_right (k + 1) L] at h2
    exact stepPlus_trans h1 h2

private theorem mode_CL_1_1_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CL_1_1 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact ⟨cfg_BL_n_n [] ((0, 0) :: R), step_CL_1_1_empty R, ⟨.BL_n_n, [], (0, 0) :: R, rfl⟩⟩
  · exact ⟨cfg_BL_n_n ((a, b % 3) :: L') ((0, 0) :: R), step_CL_1_1_cons a b L' R,
      ⟨.BL_n_n, (a, b % 3) :: L', (0, 0) :: R, rfl⟩⟩

private theorem mode_CL_1_11_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CL_1_11 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact ⟨cfg_BL_n_n [] ((0, 1) :: R), step_CL_1_11_empty R, ⟨.BL_n_n, [], (0, 1) :: R, rfl⟩⟩
  · exact ⟨cfg_BL_n_n ((a, b % 3) :: L') ((0, 1) :: R), step_CL_1_11_cons a b L' R,
      ⟨.BL_n_n, (a, b % 3) :: L', (0, 1) :: R, rfl⟩⟩

private theorem step_BL_succ (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_BL_n_n ((a + 1, b) :: L) R) [target_tm]⊢⁺
    cfg_DR_n_n ((a, b % 3) :: L) (bumpHead R) := by
  rcases mod3_cases b with hb0 | hb1 | hb2
  · rw [hb0]
    unfold cfg_BL_n_n cfg_DR_n_n
    rw [encLeft_mod3 (a + 1) b L, hb0, encLeft_succ a 0 L, encLeft_run_s0 a L,
      ← encRight_cons_one R]
    iterate 4 step
    finish
  · rw [hb1]
    unfold cfg_BL_n_n cfg_DR_n_n
    rw [encLeft_mod3 (a + 1) b L, hb1, encLeft_succ a 1 L, encLeft_run_s1 a L,
      ← encRight_cons_one R]
    iterate 4 step
    finish
  · rw [hb2]
    unfold cfg_BL_n_n cfg_DR_n_n
    rw [encLeft_mod3 (a + 1) b L, hb2, encLeft_succ a 2 L, encLeft_run_s2 a L,
      ← encRight_cons_one R]
    iterate 4 step
    finish

private def normHead3_769 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: L => (a, b % 3) :: L

private theorem step_BL_zero_s1 (b : ℕ) (L R : List (ℕ × ℕ)) (hb : b % 3 = 1) :
    (cfg_BL_n_n ((0, b) :: L) R) [target_tm]⊢⁺ cfg_DR_n_n (normHead3_769 L) ((1, 0) :: R) := by
  rcases L with _ | ⟨⟨a10, b11⟩, L12⟩
  · simp only [normHead3_769]
    unfold cfg_BL_n_n cfg_DR_n_n
    rw [encLeft_mod3 0 b [], hb, encLeft_d0_s1 [], encRight_d1_s0 R]
    iterate 4 step
    finish
  · rcases mod3_cases b11 with hb0 | hb1 | hb2
    · simp only [normHead3_769, hb0]
      unfold cfg_BL_n_n cfg_DR_n_n
      rw [encLeft_mod3 0 b ((a10, b11) :: L12), hb, encLeft_d0_s1 ((a10, b11) :: L12),
          encLeft_mod3 a10 b11 L12, hb0, encLeft_run_s0 a10 L12, encRight_d1_s0 R]
      iterate 4 step
      finish
    · simp only [normHead3_769, hb1]
      unfold cfg_BL_n_n cfg_DR_n_n
      rw [encLeft_mod3 0 b ((a10, b11) :: L12), hb, encLeft_d0_s1 ((a10, b11) :: L12),
          encLeft_mod3 a10 b11 L12, hb1, encLeft_run_s1 a10 L12, encRight_d1_s0 R]
      iterate 4 step
      finish
    · simp only [normHead3_769, hb2]
      unfold cfg_BL_n_n cfg_DR_n_n
      rw [encLeft_mod3 0 b ((a10, b11) :: L12), hb, encLeft_d0_s1 ((a10, b11) :: L12),
          encLeft_mod3 a10 b11 L12, hb2, encLeft_run_s2 a10 L12, encRight_d1_s0 R]
      iterate 4 step
      finish

private theorem step_BL_zero_s2 (b : ℕ) (L R : List (ℕ × ℕ)) (hb : b % 3 = 2) :
    (cfg_BL_n_n ((0, b) :: L) R) [target_tm]⊢⁺ cfg_BL_n_n (normHead3_769 L) ((2, 0) :: R) := by
  rcases L with _ | ⟨⟨a18, b19⟩, L20⟩
  · simp only [normHead3_769]
    unfold cfg_BL_n_n
    rw [encLeft_mod3 0 b [], hb, encLeft_d0_s2 [], encRight_d2_s0 R]
    iterate 4 step
    finish
  · rcases mod3_cases b19 with hb0 | hb1 | hb2
    · simp only [normHead3_769, hb0]
      unfold cfg_BL_n_n
      rw [encLeft_mod3 0 b ((a18, b19) :: L20), hb, encLeft_d0_s2 ((a18, b19) :: L20),
          encLeft_mod3 a18 b19 L20, hb0, encLeft_run_s0 a18 L20, encRight_d2_s0 R]
      iterate 4 step
      finish
    · simp only [normHead3_769, hb1]
      unfold cfg_BL_n_n
      rw [encLeft_mod3 0 b ((a18, b19) :: L20), hb, encLeft_d0_s2 ((a18, b19) :: L20),
          encLeft_mod3 a18 b19 L20, hb1, encLeft_run_s1 a18 L20, encRight_d2_s0 R]
      iterate 4 step
      finish
    · simp only [normHead3_769, hb2]
      unfold cfg_BL_n_n
      rw [encLeft_mod3 0 b ((a18, b19) :: L20), hb, encLeft_d0_s2 ((a18, b19) :: L20),
          encLeft_mod3 a18 b19 L20, hb2, encLeft_run_s2 a18 L20, encRight_d2_s0 R]
      iterate 4 step
      finish

private theorem mode_BL_n_n_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BL_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨_ | a, b⟩, L3⟩
  · exact ⟨cfg_DR_n_n [] (bumpHead R), step_BL_empty R, ⟨.DR_n_n, [], bumpHead R, rfl⟩⟩
  · rcases mod3_cases b with hb0 | hb1 | hb2
    · exact ⟨cfg_CL_1_1 L3 R, step_BL_zero_s0 b L3 R hb0, ⟨.CL_1_1, L3, R, rfl⟩⟩
    · exact ⟨cfg_DR_n_n (normHead3_769 L3) ((1, 0) :: R), step_BL_zero_s1 b L3 R hb1,
        ⟨.DR_n_n, normHead3_769 L3, (1, 0) :: R, rfl⟩⟩
    · exact ⟨cfg_BL_n_n (normHead3_769 L3) ((2, 0) :: R), step_BL_zero_s2 b L3 R hb2,
        ⟨.BL_n_n, normHead3_769 L3, (2, 0) :: R, rfl⟩⟩
  · exact ⟨cfg_DR_n_n ((a, b % 3) :: L3) (bumpHead R), step_BL_succ a b L3 R,
      ⟨.DR_n_n, (a, b % 3) :: L3, bumpHead R, rfl⟩⟩

private def SafeBR1_769 : List (ℕ × ℕ) → Prop
  | [] => True
  | (a, b) :: _ => b % 2 = 0 ∨ a ≥ 1

private theorem mode_BR_1_n_safe_nonhalting (L R : List (ℕ × ℕ)) (hR : SafeBR1_769 R) :
    ∃ cfg', ((cfg_BR_1_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨_ | a, b⟩, R3⟩
  · refine ⟨cfg_CL_1_1 L [], ?_, ⟨.CL_1_1, L, [], rfl⟩⟩
    unfold cfg_BR_1_n cfg_CL_1_1
    iterate 1 step
    finish
  · rcases hR with hb0 | ha
    · refine ⟨cfg_CL_1_11 L R3, ?_, ⟨.CL_1_11, L, R3, rfl⟩⟩
      unfold cfg_BR_1_n cfg_CL_1_11
      rw [encRight_mod2 0 b R3, hb0, encRight_d0_s0 R3]
      iterate 1 step
      finish
    · omega
  · rcases mod2_cases b with hb0 | hb1
    · refine ⟨cfg_CL_1_1 L ((a, 0) :: R3), ?_, ⟨.CL_1_1, L, (a, 0) :: R3, rfl⟩⟩
      unfold cfg_BR_1_n cfg_CL_1_1
      rw [encRight_mod2 (a + 1) b R3, hb0, encRight_succ a 0 R3, encRight_run_s0 a R3]
      iterate 1 step
      finish
    · refine ⟨cfg_CL_1_1 L ((a, 1) :: R3), ?_, ⟨.CL_1_1, L, (a, 1) :: R3, rfl⟩⟩
      unfold cfg_BR_1_n cfg_CL_1_1
      rw [encRight_mod2 (a + 1) b R3, hb1, encRight_succ a 1 R3, encRight_run_s1 a R3]
      iterate 1 step
      finish

private def AllSep3_769 (L : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ L, p.2 < 3

private def AllSep2_769 (R : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ R, p.2 < 2

private def normL769 : List (ℕ × ℕ) → List (ℕ × ℕ) :=
  List.map (fun p => (p.1, p.2 % 3))

private def normR769 : List (ℕ × ℕ) → List (ℕ × ℕ) :=
  List.map (fun p => (p.1, p.2 % 2))

private theorem encLeft_normL769 (L : List (ℕ × ℕ)) : encLeft (normL769 L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    change encLeft ((a, b % 3) :: normL769 L') = encLeft ((a, b) :: L')
    simp only [encLeft_cons, Nat.mod_mod, ih]

private theorem encRight_normR769 (R : List (ℕ × ℕ)) : encRight (normR769 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨a, b⟩
    change encRight ((a, b % 2) :: normR769 R') = encRight ((a, b) :: R')
    simp only [encRight_cons, Nat.mod_mod, ih]

private theorem evalStackCfg_norm769 (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m (normL769 L) (normR769 R) = evalStackCfg m L R := by
  cases m <;> simp [evalStackCfg, cfg_BL_n_n, cfg_DR_n_n, cfg_AR_n_1,
    cfg_BR_1_n, cfg_CL_1_1, cfg_CL_1_11, encLeft_normL769, encRight_normR769]

private theorem allSep3_normL769 (L : List (ℕ × ℕ)) : AllSep3_769 (normL769 L) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  exact Nat.mod_lt q.2 (by decide)

private theorem allSep2_normR769 (R : List (ℕ × ℕ)) : AllSep2_769 (normR769 R) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  exact Nat.mod_lt q.2 (by decide)

private theorem allSep3_bumpHead {L : List (ℕ × ℕ)} (h : AllSep3_769 L) :
    AllSep3_769 (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact h
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h (a, b) (List.Mem.head _)
    · exact h p (List.Mem.tail _ hp')

private theorem allSep2_bumpHead {R : List (ℕ × ℕ)} (h : AllSep2_769 R) :
    AllSep2_769 (bumpHead R) := by
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · exact h
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h (a, b) (List.Mem.head _)
    · exact h p (List.Mem.tail _ hp')

private def ValidStack769 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R ∧ AllSep3_769 L ∧ AllSep2_769 R

private theorem validStack769_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack769 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_to_validStack769 (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem
  cfg) :
    ValidStack769 cfg := by
  rcases h with ⟨m, L, R, rfl⟩
  exact ⟨m, normL769 L, normR769 R, (evalStackCfg_norm769 m L R).symm,
    allSep3_normL769 L, allSep2_normR769 R⟩

private theorem init_reaches_validStack769 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack769 cfg₀ := by
  obtain ⟨m_g, L_g, R_g, hstep, _, _⟩ := init_reaches_stack_system
  exact ⟨evalStackCfg m_g L_g R_g, hstep,
    isInStackSystem_to_validStack769 (evalStackCfg m_g L_g R_g) ⟨m_g, L_g, R_g, rfl⟩⟩

private theorem validStack769_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack769 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack769 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hstep, hmem | hhalt⟩ := stack_system_closed cfg (validStack769_subset cfg h)
  · exact ⟨cfg', hstep, Or.inl (isInStackSystem_to_validStack769 cfg' hmem)⟩
  · exact ⟨cfg', hstep, Or.inr hhalt⟩

private def SafeAR1_769 : List (ℕ × ℕ) → Prop
  | [] => True
  | (a, b) :: _ => b % 2 = 0 ∨ a ≠ 1

private theorem mode_AR_n_1_safe_nonhalting (L R : List (ℕ × ℕ)) (hR : SafeAR1_769 R) :
    ∃ cfg', ((cfg_AR_n_1 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_BL_n_n ((0, 0) :: (0, 1) :: L) [], ?_, ⟨.BL_n_n, (0, 0) :: (0, 1) :: L, [], rfl⟩⟩
    unfold cfg_AR_n_1 cfg_BL_n_n
    rw [encLeft_d0_s0 ((0, 1) :: L), encLeft_d0_s1 L]
    iterate 4 step
    finish
  · rcases mod2_cases b2 with hb4_0 | hb4_1
    · rcases a1 with _ | a7
      · rcases R3 with _ | ⟨⟨a8, b9⟩, R10⟩
        · refine ⟨cfg_DR_n_n ((0, 2) :: L) [], ?_, ⟨.DR_n_n, (0, 2) :: L, [], rfl⟩⟩
          unfold cfg_AR_n_1 cfg_DR_n_n
          rw [encRight_mod2 0 b2 [], hb4_0, encRight_d0_s0 [], encLeft_d0_s2 L]
          iterate 4 step
          finish
        · rcases mod2_cases b9 with hb11_0 | hb11_1
          · rcases a8 with _ | a14
            · refine
                ⟨cfg_DR_n_n ((0, 2) :: L) (bumpHead R10), ?_,
                  ⟨.DR_n_n, (0, 2) :: L, bumpHead R10, rfl⟩⟩
              unfold cfg_AR_n_1 cfg_DR_n_n
              rw [encRight_mod2 0 b2 (((0), b9) :: R10), hb4_0, encRight_d0_s0 (((0), b9) :: R10),
                encRight_mod2 0 b9 R10, hb11_0, encRight_d0_s0 R10, encLeft_d0_s2 L,
                  ← encRight_cons_one R10]
              iterate 6 step
              finish
            · refine
                ⟨cfg_DR_n_n ((0, 2) :: L) ((a14, 0) :: R10), ?_,
                  ⟨.DR_n_n, (0, 2) :: L, (a14, 0) :: R10, rfl⟩⟩
              unfold cfg_AR_n_1 cfg_DR_n_n
              rw [encRight_mod2 0 b2 (((a14 + 1), b9) :: R10),
                hb4_0, encRight_d0_s0 (((a14 + 1), b9) :: R10), encRight_mod2 (a14 + 1) b9 R10,
                  hb11_0, encRight_succ a14 0 R10, encRight_run_s0 a14 R10, encLeft_d0_s2 L]
              iterate 4 step
              finish
          · rcases a8 with _ | a15
            · refine
                ⟨cfg_DR_n_n ((0, 2) :: L) ((0, 0) :: R10), ?_,
                  ⟨.DR_n_n, (0, 2) :: L, (0, 0) :: R10, rfl⟩⟩
              unfold cfg_AR_n_1 cfg_DR_n_n
              rw [encRight_mod2 0 b2 (((0), b9) :: R10), hb4_0, encRight_d0_s0 (((0), b9) :: R10),
                encRight_mod2 0 b9 R10, hb11_1, encRight_d0_s1 R10, encLeft_d0_s2 L,
                  encRight_d0_s0 R10]
              iterate 6 step
              finish
            · refine
                ⟨cfg_DR_n_n ((0, 2) :: L) ((a15, 1) :: R10), ?_,
                  ⟨.DR_n_n, (0, 2) :: L, (a15, 1) :: R10, rfl⟩⟩
              unfold cfg_AR_n_1 cfg_DR_n_n
              rw [encRight_mod2 0 b2 (((a15 + 1), b9) :: R10),
                hb4_0, encRight_d0_s0 (((a15 + 1), b9) :: R10), encRight_mod2 (a15 + 1) b9 R10,
                  hb11_1, encRight_succ a15 1 R10, encRight_run_s1 a15 R10, encLeft_d0_s2 L]
              iterate 4 step
              finish
      · rcases a7 with _ | a16
        · refine ⟨cfg_AR_n_1 ((0, 1) :: L) R3, ?_, ⟨.AR_n_1, (0, 1) :: L, R3, rfl⟩⟩
          unfold cfg_AR_n_1
          rw [encRight_mod2 ((0) + 1) b2 R3, hb4_0, encRight_d1_s0 R3, encLeft_d0_s1 L]
          iterate 3 step
          finish
        · rcases a16 with _ | a17
          · refine
              ⟨cfg_BL_n_n ((0, 1) :: L) (bumpHead (bumpHead R3)), ?_,
                ⟨.BL_n_n, (0, 1) :: L, bumpHead (bumpHead R3), rfl⟩⟩
            unfold cfg_AR_n_1 cfg_BL_n_n
            rw [encRight_mod2 (((0) + 1) + 1) b2 R3, hb4_0, encRight_d2_s0 R3, encLeft_d0_s1 L,
              ← encRight_cons_one (bumpHead R3), ← encRight_cons_one R3]
            iterate 6 step
            finish
          · refine
              ⟨cfg_BR_1_n ((0, 1) :: L) ((a17, 0) :: R3), ?_,
                ⟨.BR_1_n, (0, 1) :: L, (a17, 0) :: R3, rfl⟩⟩
            unfold cfg_AR_n_1 cfg_BR_1_n
            rw [encRight_mod2 (((a17 + 1) + 1) + 1) b2 R3, hb4_0, encRight_succ (a17 + 1 + 1) 0 R3,
              encRight_succ (a17 + 1) 0 R3, encRight_succ a17 0 R3, encRight_run_s0 a17 R3,
                encLeft_d0_s1 L]
            iterate 4 step
            finish
    · rcases a1 with _ | a18
      · rcases L with _ | ⟨⟨a19, b20⟩, L21⟩
        · refine
            ⟨cfg_DR_n_n [] (bumpHead (bumpHead (bumpHead (bumpHead R3)))), ?_,
              ⟨.DR_n_n, [], bumpHead (bumpHead (bumpHead (bumpHead R3))), rfl⟩⟩
          unfold cfg_AR_n_1 cfg_DR_n_n
          rw [encRight_mod2 0 b2 R3, hb4_1, encRight_d0_s1 R3,
            ← encRight_cons_one (bumpHead (bumpHead (bumpHead R3))),
              ← encRight_cons_one (bumpHead (bumpHead R3)), ← encRight_cons_one (bumpHead R3),
                ← encRight_cons_one R3]
          iterate 8 step
          finish
        · rcases mod3_cases b20 with hb22_0 | hb22_1 | hb22_2
          · refine
              ⟨cfg_DR_n_n ((a19, 0) :: L21) (bumpHead (bumpHead (bumpHead (bumpHead R3)))), ?_,
                ⟨.DR_n_n, (a19, 0) :: L21, bumpHead (bumpHead (bumpHead (bumpHead R3))), rfl⟩⟩
            unfold cfg_AR_n_1 cfg_DR_n_n
            rw [encRight_mod2 0 b2 R3, hb4_1, encRight_d0_s1 R3, encLeft_mod3 a19 b20 L21, hb22_0,
              encLeft_run_s0 a19 L21, ← encRight_cons_one (bumpHead (bumpHead (bumpHead R3))),
                ← encRight_cons_one (bumpHead (bumpHead R3)), ← encRight_cons_one (bumpHead R3),
                  ← encRight_cons_one R3]
            iterate 8 step
            finish
          · refine
              ⟨cfg_DR_n_n ((a19, 1) :: L21) (bumpHead (bumpHead (bumpHead (bumpHead R3)))), ?_,
                ⟨.DR_n_n, (a19, 1) :: L21, bumpHead (bumpHead (bumpHead (bumpHead R3))), rfl⟩⟩
            unfold cfg_AR_n_1 cfg_DR_n_n
            rw [encRight_mod2 0 b2 R3, hb4_1, encRight_d0_s1 R3, encLeft_mod3 a19 b20 L21, hb22_1,
              encLeft_run_s1 a19 L21, ← encRight_cons_one (bumpHead (bumpHead (bumpHead R3))),
                ← encRight_cons_one (bumpHead (bumpHead R3)), ← encRight_cons_one (bumpHead R3),
                  ← encRight_cons_one R3]
            iterate 8 step
            finish
          · refine
              ⟨cfg_DR_n_n ((a19, 2) :: L21) (bumpHead (bumpHead (bumpHead (bumpHead R3)))), ?_,
                ⟨.DR_n_n, (a19, 2) :: L21, bumpHead (bumpHead (bumpHead (bumpHead R3))), rfl⟩⟩
            unfold cfg_AR_n_1 cfg_DR_n_n
            rw [encRight_mod2 0 b2 R3, hb4_1, encRight_d0_s1 R3, encLeft_mod3 a19 b20 L21, hb22_2,
              encLeft_run_s2 a19 L21, ← encRight_cons_one (bumpHead (bumpHead (bumpHead R3))),
                ← encRight_cons_one (bumpHead (bumpHead R3)), ← encRight_cons_one (bumpHead R3),
                  ← encRight_cons_one R3]
            iterate 8 step
            finish
      · rcases a18 with _ | a26
        · rcases hR with h0 | hne
          · omega
          · exact False.elim (hne rfl)
        · rcases a26 with _ | a27
          · refine
              ⟨cfg_BL_n_n ((0, 1) :: L) ((1, 0) :: R3), ?_,
                ⟨.BL_n_n, (0, 1) :: L, (1, 0) :: R3, rfl⟩⟩
            unfold cfg_AR_n_1 cfg_BL_n_n
            rw [encRight_mod2 (((0) + 1) + 1) b2 R3, hb4_1, encRight_d2_s1 R3, encLeft_d0_s1 L,
              encRight_d1_s0 R3]
            iterate 6 step
            finish
          · refine
              ⟨cfg_BR_1_n ((0, 1) :: L) ((a27, 1) :: R3), ?_,
                ⟨.BR_1_n, (0, 1) :: L, (a27, 1) :: R3, rfl⟩⟩
            unfold cfg_AR_n_1 cfg_BR_1_n
            rw [encRight_mod2 (((a27 + 1) + 1) + 1) b2 R3, hb4_1, encRight_succ (a27 + 1 + 1) 1 R3,
              encRight_succ (a27 + 1) 1 R3, encRight_succ a27 1 R3, encRight_run_s1 a27 R3,
                encLeft_d0_s1 L]
            iterate 4 step
            finish

private theorem mode_AR_n_1_empty_turnaround (L : List (ℕ × ℕ)) :
    (cfg_AR_n_1 L []) [target_tm]⊢⁺ cfg_BL_n_n ((0, 0) :: (0, 1) :: L) [] := by
  unfold cfg_AR_n_1 cfg_BL_n_n
  rw [encLeft_d0_s0 ((0, 1) :: L), encLeft_d0_s1 L]
  iterate 4 step
  finish

private theorem mode_BR_1_n_empty_turnaround (L : List (ℕ × ℕ)) :
    (cfg_BR_1_n L []) [target_tm]⊢⁺ cfg_BL_n_n (normHead3_769 L) [(0, 0)] := by
  have h1 : (cfg_BR_1_n L []) [target_tm]⊢⁺ cfg_CL_1_1 L [] := by
    unfold cfg_BR_1_n cfg_CL_1_1
    iterate 1 step
    finish
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact stepPlus_trans h1 (step_CL_1_1_empty [])
  · exact stepPlus_trans h1 (step_CL_1_1_cons a b L' [])

private theorem mode_AR_n_1_halt (b2 : ℕ) (L R3 : List (ℕ × ℕ)) (hb : b2 % 2 = 1) :
    ∃ cfg', ((cfg_AR_n_1 L ((1, b2) :: R3)) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  refine ⟨⟨some E, ⟨1, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L,
    (0 : Fin 2) >> encRight R3⟩⟩, ?_, rfl⟩
  unfold cfg_AR_n_1
  rw [encRight_mod2 ((0) + 1) b2 R3, hb, encRight_d1_s1 R3]
  iterate 5 step
  finish

private theorem mode_DR_n_n_halt (b2 : ℕ) (L R3 : List (ℕ × ℕ)) (hb : b2 % 2 = 1) :
    ∃ cfg', ((cfg_DR_n_n L ((1, b2) :: R3)) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  refine ⟨⟨some E, ⟨1, (0 : Fin 2) >> (1 : Fin 2) >> encLeft L,
    (0 : Fin 2) >> encRight R3⟩⟩, ?_, rfl⟩
  unfold cfg_DR_n_n
  rw [encRight_mod2 ((0) + 1) b2 R3, hb, encRight_d1_s1 R3]
  iterate 4 step
  finish

private theorem mode_BL_empty_preimage_halt (b : ℕ) (R' : List (ℕ × ℕ)) (hb : b % 2 = 1) :
    ∃ cfg', ((cfg_BL_n_n [] ((0, b) :: R')) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  have h1 := step_BL_empty ((0, b) :: R')
  simp only [bumpHead] at h1
  obtain ⟨cfg', h2, hhalt⟩ := mode_DR_n_n_halt b [] R' hb
  exact ⟨cfg', stepPlus_trans h1 h2, hhalt⟩
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  ⟨StackMode, (0 : Fin 2), (1 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inr ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RDHHH_0RA1RC
