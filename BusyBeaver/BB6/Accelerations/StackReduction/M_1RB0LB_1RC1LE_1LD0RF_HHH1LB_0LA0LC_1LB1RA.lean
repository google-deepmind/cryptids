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
# Busy Beaver Holdout `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA`

Formal `HasStackReduction` proof for `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA`,
a 5-mode asymmetric `(1, 2)`-separator pair-stack (`dSym = 1, sSym = 0`) featuring an
inductive buried-`000` walk automaton handling the `V6` turnaround.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LB_1RC1LE_1LD0RF_HHH1LB_0LA0LC_1LB1RA

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 3, 0 => none
  | 3, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 0, Stmt.write 1 Dir.right)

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
-- 2nd-Order Digit-Stack Encodings (left: stride 1, offset 1, maxSep 1;
-- right: stride 1, offset 1, maxSep 2)
-- ============================================================================

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R) := rfl

private theorem encLeft_mod1 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, 0) :: L) := by
  simp only [encLeft_cons, Nat.mod_one]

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

private theorem encLeft_d3_s0 (L : List (ℕ × ℕ)) :
    encLeft ((3,
      0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft
        L := rfl

private theorem encLeft_run_s0 (a : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      0) :: L) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encLeft L) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encLeft_succ, ih]; normalize

private theorem encRight_mod2 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = encRight ((d, b % 2) :: R) := by
  simp only [encRight_cons, Nat.mod_mod]


private theorem encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (1 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons]
  rw [show 1 * (d + 1) + 1 = 1 + (1 * d + 1) by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_d0_s0 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d0_s1 (R : List (ℕ × ℕ)) :
    encRight ((0, 1) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d1_s0 (R : List (ℕ × ℕ)) :
    encRight ((1, 0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d1_s1 (R : List (ℕ × ℕ)) :
    encRight ((1,
      1) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d2_s0 (R : List (ℕ × ℕ)) :
    encRight ((2,
      0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d2_s1 (R : List (ℕ × ℕ)) :
    encRight ((2,
      1) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
        encRight R := rfl

private theorem encRight_d3_s0 (R : List (ℕ × ℕ)) :
    encRight ((3,
      0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        encRight R := rfl

private theorem encRight_d3_s1 (R : List (ℕ × ℕ)) :
    encRight ((3,
      1) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 :
        Fin 2) >> encRight R := rfl

private theorem encRight_singleton_d0 (b : ℕ) :
    encRight [(0, b)] = (1 : Fin 2) >> default := by
  rcases mod2_cases b with hb | hb <;> (
    rw [encRight_mod2, hb]; simp only [encRight_cons, encRight_nil]; normalize)

private theorem encRight_singleton_d1 (b : ℕ) :
    encRight [(1, b)] = (1 : Fin 2) >> (1 : Fin 2) >> default := by
  rcases mod2_cases b with hb | hb <;> (
    rw [encRight_mod2, hb]; simp only [encRight_cons, encRight_nil]; normalize)

private theorem encRight_singleton_d2 (b : ℕ) :
    encRight [(2, b)] = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default := by
  rcases mod2_cases b with hb | hb <;> (
    rw [encRight_mod2, hb]; simp only [encRight_cons, encRight_nil]; normalize)

private theorem encRight_singleton_d3 (b : ℕ) :
    encRight [(3, b)] = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default := by
  rcases mod2_cases b with hb | hb <;> (
    rw [encRight_mod2, hb]; simp only [encRight_cons, encRight_nil]; normalize)

private theorem encRight_run_s0 (d : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      0) :: R) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> encRight R) := by
  induction d with
  | zero => rfl
  | succ k ih => rw [encRight_succ, ih]; normalize

private theorem encRight_run_s1 (d : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      1) :: R) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ d) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> encRight R) := by
  induction d with
  | zero => rfl
  | succ k ih => rw [encRight_succ, ih]; normalize

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 := by
  rw [encLeft_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((d, b) :: R)).head = 1 := by
  rw [encRight_cons, show 1 * d + 1 = (1 * d + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem encRight_ensureNonEmpty_head (R : List (ℕ × ℕ)) :
    (encRight (ensureNonEmpty R)).head = 1 := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · exact audit_encRight_head 0 0 []
  · exact audit_encRight_head d b R'

@[simp] private theorem encLeft_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead, encLeft]
  · exact (encLeft_succ a b L').symm

private theorem encLeft_bumpN (n : ℕ) (L : List (ℕ × ℕ)) :
    (([1] : List (Fin 2)) ^ n) +> encLeft L = encLeft (bumpN n L) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons, ih,
      bumpN, encLeft_cons_one]

@[simp] private theorem encRight_cons_one (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bumpHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [bumpHead, encRight]
  · exact (encRight_succ d b R').symm

private theorem encRight_bumpN (n : ℕ) (R : List (ℕ × ℕ)) :
    (([1] : List (Fin 2)) ^ n) +> encRight R = encRight (bumpN n R) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons, ih,
      bumpN, encRight_cons_one]

private theorem applyView_tail_one (R : List (ℕ × ℕ)) :
    applyView (.tail [1]) (encRight R) = encRight (ensureNonEmpty R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp only [applyView, encRight_nil, ensureNonEmpty, encRight_d0_s0]
    normalize
  · simp only [applyView, listblank_append_cons, listblank_append_nil, ensureNonEmpty]
    exact (listblank_eq_one_cons_tail (audit_encRight_head d b R')).symm

private theorem applyView_tail_zero_one (R : List (ℕ × ℕ)) :
    applyView (.tail [0, 1]) (encRight R) = (0 : Fin 2) >> encRight (ensureNonEmpty R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp only [applyView, encRight_nil, ensureNonEmpty, encRight_d0_s0]
    normalize
  · simp only [applyView, listblank_append_cons, listblank_append_nil, ensureNonEmpty]
    exact congrArg (ListBlank.cons 0) (listblank_eq_one_cons_tail (audit_encRight_head d b R')).symm

private theorem applyView_tail_one_one (R : List (ℕ × ℕ)) :
    applyView (.tail [1, 1]) (encRight R) = (1 : Fin 2) >> encRight (ensureNonEmpty R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp only [applyView, encRight_nil, ensureNonEmpty, encRight_d0_s0]
    normalize
  · simp only [applyView, listblank_append_cons, listblank_append_nil, ensureNonEmpty]
    exact congrArg (ListBlank.cons 1) (listblank_eq_one_cons_tail (audit_encRight_head d b R')).symm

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

-- ============================================================================
-- 5-Mode Canonical Stack System
-- ============================================================================

private def cfg_M2 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, applyView (.id [1, 1]) (encLeft L), applyView (.tail []) (encRight R)⟩⟩

private def cfg_M_C0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, applyView (.id []) (encLeft L), applyView (.tail [0, 1]) (encRight R)⟩⟩

private def cfg_M_E0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, applyView (.id []) (encLeft L), applyView (.tail [1]) (encRight R)⟩⟩

private def cfg_M_Bf (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, applyView (.id [1]) (encLeft L), applyView (.tail [1]) (encRight R)⟩⟩

private def cfg_M_B01 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, applyView (.id [0]) (encLeft L), applyView (.tail [1, 1]) (encRight R)⟩⟩

private inductive StackMode
  | M2
  | M_C0
  | M_E0
  | M_Bf
  | M_B01
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .M2, L, R => cfg_M2 L R
  | .M_C0, L, R => cfg_M_C0 L R
  | .M_E0, L, R => cfg_M_E0 L R
  | .M_Bf, L, R => cfg_M_Bf L R
  | .M_B01, L, R => cfg_M_B01 L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- Buried-000 Walk Automaton & Inductive Multi-Block Sweep Lemmas
-- ============================================================================

private inductive CETag
  | C0
  | E0
deriving DecidableEq

private inductive BTag
  | B_full
  | B_01
  | B_1
deriving DecidableEq

private def encRightWith : List (ℕ × ℕ) → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], Z => Z
  | (d, b) :: P, Z =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
      ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRightWith P Z)

@[simp] private theorem encRightWith_nil (Z : ListBlank (Fin 2)) : encRightWith [] Z = Z := rfl
@[simp] private theorem encRightWith_cons (d b : ℕ) (P : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    encRightWith ((d,
      b) :: P) Z = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRightWith P Z) := rfl

private theorem encRightWith_head (P : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) (hZ : Z.head = 1) :
    (encRightWith P Z).head = 1 := by
  rcases P with _ | ⟨⟨d, b⟩, P'⟩
  · exact hZ
  · rw [encRightWith_cons, show 1 * d + 1 = (1 * d + 0) + 1 by omega, pow_succ_list,
      cons_append_list]
    simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem encRightWith_eq_encRight (P R : List (ℕ × ℕ)) :
    encRightWith P (encRight R) = encRight (P ++ R) := by
  induction P with
  | nil => rfl
  | cons p P' ih =>
    rcases p with ⟨d, b⟩
    simp only [encRightWith_cons, List.cons_append, encRight_cons, ih]

private theorem encRightWith_replicate_snoc (k : ℕ) (p : ℕ × ℕ) (Z : ListBlank (Fin 2)) :
    encRightWith (List.replicate k p) (encRightWith [p] Z) =
      encRightWith (List.replicate (k + 1) p) Z := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rcases p with ⟨d, b⟩
    change [1] ^ (1 * d + 1) +> ([0] ^ (1 + b % 2) +> encRightWith (List.replicate m (d,
      b)) (encRightWith [(d, b)] Z)) =
      [1] ^ (1 * d + 1) +> ([0] ^ (1 + b % 2) +> encRightWith (List.replicate (m + 1) (d, b)) Z)
    rw [ih]

private theorem replicate_snoc_append (k : ℕ) (p : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    List.replicate k p ++ (p :: L) = List.replicate (k + 1) p ++ L := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, ih]

private def Z_000 (R_tail : List (ℕ × ℕ)) : ListBlank (Fin 2) :=
  (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R_tail

private theorem Z_000_head (R_tail : List (ℕ × ℕ)) : (Z_000 R_tail).head = 1 := by
  simp only [Z_000, Turing.ListBlank.head_cons]

private def cfg_CE (tag : CETag) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  match tag with
  | .C0 => ⟨some C, ⟨0, encLeft L, (0 : Fin 2) >> Z⟩⟩
  | .E0 => ⟨some E, ⟨0, encLeft L, Z⟩⟩

private def cfg_B (tag : BTag) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  match tag with
  | .B_full => ⟨some B, ⟨0, (1 : Fin 2) >> encLeft L, Z⟩⟩
  | .B_01 => ⟨some B, ⟨0, (0 : Fin 2) >> encLeft L, (1 : Fin 2) >> Z⟩⟩
  | .B_1 => ⟨some B, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> encLeft L, (1 : Fin 2) >> Z⟩⟩

-- O(k)-step inductive block sweeps (load-bearing in the turnaround closure)

private theorem walk_C0_twos_plus (k : ℕ) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (cfg_CE .C0 (List.replicate (k + 1) (2, 0) ++ L) Z) [target_tm]⊢⁺
      (cfg_CE .C0 L (encRightWith (List.replicate (k + 1) (2, 0)) Z)) := by
  induction k generalizing L Z with
  | zero =>
    unfold cfg_CE
    simp only [List.replicate, List.cons_append, List.nil_append, encLeft_d2_s0, encRightWith_cons,
      encRightWith_nil]
    execute 4
  | succ k ih =>
    have h_first : (cfg_CE .C0 ((2, 0) :: (List.replicate (k + 1) (2, 0) ++ L)) Z) [target_tm]⊢⁺
        (cfg_CE .C0 (List.replicate (k + 1) (2, 0) ++ L) (encRightWith [(2, 0)] Z)) := by
      unfold cfg_CE
      simp only [encLeft_d2_s0, encRightWith_cons, encRightWith_nil]
      execute 4
    have h_rest := ih L (encRightWith [(2, 0)] Z)
    have h_eqL : List.replicate (k + 1 + 1) (2, 0) ++ L = (2,
      0) :: (List.replicate (k + 1) (2, 0) ++ L) := rfl
    have h_eqZ := encRightWith_replicate_snoc (k + 1) (2, 0) Z
    rw [h_eqL, ← h_eqZ]
    exact stepPlus_trans h_first h_rest

private theorem walk_E0_ones_plus (k : ℕ) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) (hZ : Z.head =
  1) :
    (cfg_CE .E0 (List.replicate (k + 1) (1, 0) ++ L) Z) [target_tm]⊢⁺
      (cfg_CE .E0 L (encRightWith (List.replicate (k + 1) (0, 1)) Z)) := by
  induction k generalizing L Z with
  | zero =>
    unfold cfg_CE
    rw [listblank_eq_one_cons_tail hZ]
    simp only [List.replicate, List.cons_append, List.nil_append, encLeft_d1_s0, encRightWith_cons,
      encRightWith_nil]
    execute 3
  | succ k ih =>
    have h_first : (cfg_CE .E0 ((1, 0) :: (List.replicate (k + 1) (1, 0) ++ L)) Z) [target_tm]⊢⁺
        (cfg_CE .E0 (List.replicate (k + 1) (1, 0) ++ L) (encRightWith [(0, 1)] Z)) := by
      unfold cfg_CE
      rw [listblank_eq_one_cons_tail hZ]
      simp only [encLeft_d1_s0, encRightWith_cons, encRightWith_nil]
      execute 3
    have h_rest := ih L (encRightWith [(0, 1)] Z) (encRightWith_head [(0, 1)] Z hZ)
    have h_eqL : List.replicate (k + 1 + 1) (1, 0) ++ L = (1,
      0) :: (List.replicate (k + 1) (1, 0) ++ L) := rfl
    have h_eqZ := encRightWith_replicate_snoc (k + 1) (0, 1) Z
    rw [h_eqL, ← h_eqZ]
    exact stepPlus_trans h_first h_rest

private theorem walk_B01_zeros_plus (k : ℕ) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) (hZ : Z.head
  = 1) :
    (cfg_B .B_01 L (encRightWith (List.replicate (k + 1) (0, 0)) Z)) [target_tm]⊢⁺
      (cfg_B .B_01 (List.replicate (k + 1) (0, 0) ++ L) Z) := by
  induction k generalizing L Z with
  | zero =>
    unfold cfg_B
    rw [listblank_eq_one_cons_tail hZ]
    simp only [List.replicate, List.cons_append, List.nil_append, encLeft_d0_s0, encRightWith_cons,
      encRightWith_nil]
    execute 8
  | succ k ih =>
    have hZ_sub : (encRightWith (List.replicate (k + 1) (0, 0)) Z).head = 1 :=
      encRightWith_head (List.replicate (k + 1) (0, 0)) Z hZ
    have h_first : (cfg_B .B_01 L (encRightWith ((0, 0) :: List.replicate (k + 1) (0,
      0)) Z)) [target_tm]⊢⁺
        (cfg_B .B_01 ((0, 0) :: L) (encRightWith (List.replicate (k + 1) (0, 0)) Z)) := by
      unfold cfg_B
      rw [encRightWith_cons, listblank_eq_one_cons_tail hZ_sub, encLeft_d0_s0]
      execute 8
    have h_rest := ih ((0, 0) :: L) Z hZ
    have h_eqL := replicate_snoc_append (k + 1) (0, 0) L
    rw [h_eqL] at h_rest
    exact stepPlus_trans h_first h_rest

-- Local CE and B transition rules

private theorem rule_C0_nil (Z : ListBlank (Fin 2)) :
    ∃ cfg_h, ((cfg_CE .C0 [] Z) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone := by
  refine ⟨⟨some D, ⟨0, default, (1 : Fin 2) >> (0 : Fin 2) >> Z⟩⟩, ?_, rfl⟩
  unfold cfg_CE
  execute 1

private theorem rule_C0_zero (b : ℕ) (Lt : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) (hZ : Z.head = 1) :
    (cfg_CE .C0 ((0, b) :: Lt) Z) [target_tm]⊢⁺ (cfg_B .B_01 (bumpHead Lt) Z) := by
  unfold cfg_CE cfg_B
  rw [encLeft_mod1 0 b Lt, encLeft_d0_s0 Lt, ← encLeft_cons_one Lt, listblank_eq_one_cons_tail hZ]
  execute 10

private theorem rule_C0_one (b : ℕ) (Lt : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (cfg_CE .C0 ((1, b) :: Lt) Z) [target_tm]⊢⁺ (cfg_CE .E0 Lt (encRightWith [(2, 0)] Z)) := by
  unfold cfg_CE
  rw [encLeft_mod1 1 b Lt, encLeft_d1_s0 Lt]
  simp only [encRightWith_cons, encRightWith_nil]
  execute 3

private theorem rule_C0_two (b : ℕ) (Lt : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (cfg_CE .C0 ((2, b) :: Lt) Z) [target_tm]⊢⁺ (cfg_CE .C0 Lt (encRightWith [(2, 0)] Z)) := by
  have h := walk_C0_twos_plus 0 Lt Z
  simp only [List.replicate, List.cons_append, List.nil_append] at h
  unfold cfg_CE at h ⊢
  rw [encLeft_mod1 2 b Lt]
  exact h

private theorem rule_C0_add_three (a b : ℕ) (Lt : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (cfg_CE .C0 ((a + 3, b) :: Lt) Z) [target_tm]⊢⁺
      (cfg_CE .E0 ((a, 0) :: Lt) (encRightWith [(0, 0), (0, 0)] Z)) := by
  unfold cfg_CE
  rw [encLeft_mod1 (a + 3) b Lt, encLeft_succ (a + 2) 0 Lt, encLeft_succ (a + 1) 0 Lt,
    encLeft_succ a 0 Lt, encLeft_run_s0 a Lt]
  simp only [encRightWith_cons, encRightWith_nil]
  execute 11

private theorem rule_E0_nil (Z : ListBlank (Fin 2)) (hZ : Z.head = 1) :
    (cfg_CE .E0 [] Z) [target_tm]⊢⁺ (cfg_B .B_full [] Z) := by
  unfold cfg_CE cfg_B
  rw [listblank_eq_one_cons_tail hZ]
  execute 2

private theorem rule_E0_zero_nil (b : ℕ) (Z : ListBlank (Fin 2)) (hZ : Z.head = 1) :
    (cfg_CE .E0 [(0, b)] Z) [target_tm]⊢⁺ (cfg_B .B_01 [(0, 0)] Z) := by
  unfold cfg_CE cfg_B
  rw [encLeft_mod1 0 b [], encLeft_d0_s0 [], listblank_eq_one_cons_tail hZ]
  execute 13

private theorem rule_E0_zero_cons (b a2 b2 : ℕ) (Lt : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) (hZ :
  Z.head = 1) :
    (cfg_CE .E0 ((0, b) :: (a2, b2) :: Lt) Z) [target_tm]⊢⁺ (cfg_CE .C0 ((a2 + 1,
      b2) :: Lt) Z) := by
  unfold cfg_CE
  rw [encLeft_mod1 0 b ((a2, b2) :: Lt), encLeft_d0_s0 ((a2, b2) :: Lt), encLeft_succ a2 b2 Lt,
    listblank_eq_one_cons_tail hZ]
  execute 3

private theorem rule_E0_one (b : ℕ) (Lt : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) (hZ : Z.head = 1) :
    (cfg_CE .E0 ((1, b) :: Lt) Z) [target_tm]⊢⁺ (cfg_CE .E0 Lt (encRightWith [(0, 1)] Z)) := by
  have h := walk_E0_ones_plus 0 Lt Z hZ
  simp only [List.replicate, List.cons_append, List.nil_append] at h
  unfold cfg_CE at h ⊢
  rw [encLeft_mod1 1 b Lt]
  exact h

private theorem rule_E0_two (b : ℕ) (Lt : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) (hZ : Z.head = 1) :
    (cfg_CE .E0 ((2, b) :: Lt) Z) [target_tm]⊢⁺ (cfg_CE .C0 Lt (encRightWith [(0, 1)] Z)) := by
  unfold cfg_CE
  rw [encLeft_mod1 2 b Lt, encLeft_d2_s0 Lt, listblank_eq_one_cons_tail hZ]
  simp only [encRightWith_cons, encRightWith_nil]
  execute 4

private theorem rule_E0_add_three (a b : ℕ) (Lt : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) (hZ :
  Z.head = 1) :
    (cfg_CE .E0 ((a + 3, b) :: Lt) Z) [target_tm]⊢⁺ (cfg_B .B_full ((0, 0) :: (a, 0) :: Lt) Z) := by
  unfold cfg_CE cfg_B
  rw [encLeft_mod1 (a + 3) b Lt, encLeft_succ (a + 2) 0 Lt, encLeft_succ (a + 1) 0 Lt,
    encLeft_succ a 0 Lt,
      encLeft_d0_s0 ((a, 0) :: Lt), encLeft_run_s0 a Lt, listblank_eq_one_cons_tail hZ]
  execute 10

private def step_00_once (b : BTag) (M : List (ℕ × ℕ)) : BTag × List (ℕ × ℕ) :=
  match b with
  | .B_full => (.B_1, M)
  | .B_01 => (.B_01, (0, 0) :: M)
  | .B_1 => (.B_01, bumpN 3 M)

private def step_00_twice (b : BTag) (M : List (ℕ × ℕ)) : BTag × List (ℕ × ℕ) :=
  let p := step_00_once b M
  step_00_once p.1 p.2

private def step_01_once (b : BTag) (M : List (ℕ × ℕ)) : BTag × List (ℕ × ℕ) :=
  match b with
  | .B_full => (.B_1, bumpHead M)
  | .B_01 => (.B_full, (0, 0) :: (0, 0) :: M)
  | .B_1 => (.B_full, (0, 0) :: bumpN 3 M)

private def step_01_twice (b : BTag) (M : List (ℕ × ℕ)) : BTag × List (ℕ × ℕ) :=
  let p := step_01_once b M
  step_01_once p.1 p.2

private theorem step_00_once_reaches (b : BTag) (M : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) (hZ :
  Z.head = 1) :
    (cfg_B b M (encRightWith [(0, 0)] Z)) [target_tm]⊢⁺
      (cfg_B (step_00_once b M).1 (step_00_once b M).2 Z) := by
  cases b with
  | B_full =>
    unfold cfg_B step_00_once
    rw [encRightWith_cons, encRightWith_nil, listblank_eq_one_cons_tail hZ]
    execute 3
  | B_01 =>
    have h := walk_B01_zeros_plus 0 M Z hZ
    simp only [List.replicate, List.cons_append, List.nil_append] at h
    exact h
  | B_1 =>
    unfold cfg_B step_00_once
    rw [encRightWith_cons, encRightWith_nil, listblank_eq_one_cons_tail hZ,
        bumpN_succ, bumpN_succ, bumpN_succ, bumpN_zero,
        ← encLeft_cons_one (bumpHead (bumpHead M)),
        ← encLeft_cons_one (bumpHead M), ← encLeft_cons_one M]
    execute 8

private theorem step_00_twice_reaches (b : BTag) (M : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) (hZ :
  Z.head = 1) :
    (cfg_B b M (encRightWith [(0, 0), (0, 0)] Z)) [target_tm]⊢⁺
      (cfg_B (step_00_twice b M).1 (step_00_twice b M).2 Z) := by
  have h1 := step_00_once_reaches b M (encRightWith [(0, 0)] Z) (encRightWith_head [(0, 0)] Z hZ)
  have h2 := step_00_once_reaches (step_00_once b M).1 (step_00_once b M).2 Z hZ
  have h_eq : encRightWith [(0, 0)] (encRightWith [(0, 0)] Z) = encRightWith [(0, 0),
    (0, 0)] Z := rfl
  rw [h_eq] at h1
  exact stepPlus_trans h1 h2

private theorem step_01_once_reaches (b : BTag) (M : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) (hZ :
  Z.head = 1) :
    (cfg_B b M (encRightWith [(0, 1)] Z)) [target_tm]⊢⁺
      (cfg_B (step_01_once b M).1 (step_01_once b M).2 Z) := by
  cases b with
  | B_full =>
    unfold cfg_B step_01_once
    rw [encRightWith_cons, encRightWith_nil, listblank_eq_one_cons_tail hZ, ← encLeft_cons_one M]
    execute 6
  | B_01 =>
    unfold cfg_B step_01_once
    rw [encRightWith_cons, encRightWith_nil, listblank_eq_one_cons_tail hZ,
      encLeft_d0_s0 ((0, 0) :: M), encLeft_d0_s0 M]
    execute 4
  | B_1 =>
    unfold cfg_B step_01_once
    rw [encRightWith_cons, encRightWith_nil, listblank_eq_one_cons_tail hZ,
        encLeft_d0_s0 (bumpN 3 M), bumpN_succ, bumpN_succ, bumpN_succ, bumpN_zero,
        ← encLeft_cons_one (bumpHead (bumpHead M)), ← encLeft_cons_one (bumpHead M),
          ← encLeft_cons_one M]
    execute 4

private theorem step_01_twice_reaches (b : BTag) (M : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) (hZ :
  Z.head = 1) :
    (cfg_B b M (encRightWith [(0, 1), (0, 1)] Z)) [target_tm]⊢⁺
      (cfg_B (step_01_twice b M).1 (step_01_twice b M).2 Z) := by
  have h1 := step_01_once_reaches b M (encRightWith [(0, 1)] Z) (encRightWith_head [(0, 1)] Z hZ)
  have h2 := step_01_once_reaches (step_01_once b M).1 (step_01_once b M).2 Z hZ
  have h_eq : encRightWith [(0, 1)] (encRightWith [(0, 1)] Z) = encRightWith [(0, 1),
    (0, 1)] Z := rfl
  rw [h_eq] at h1
  exact stepPlus_trans h1 h2

private theorem rule_B20_full_nil (Z : ListBlank (Fin 2)) (hZ : Z.head = 1) :
    (cfg_B .B_full [] (encRightWith [(2, 0)] Z)) [target_tm]⊢⁺ (cfg_B .B_full [(0, 0),
      (3, 0)] Z) := by
  unfold cfg_B
  rw [encRightWith_cons, encRightWith_nil, encLeft_d0_s0 [(3, 0)], encLeft_d3_s0 [],
    listblank_eq_one_cons_tail hZ]
  execute 20

private theorem rule_B20_full_zero (b0 : ℕ) (m_lt : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) (hZ :
  Z.head = 1) :
    (cfg_B .B_full ((0, b0) :: m_lt) (encRightWith [(2, 0)] Z)) [target_tm]⊢⁺
      (cfg_CE .C0 m_lt (encRightWith [(0, 1), (0, 1)] Z)) := by
  unfold cfg_B cfg_CE
  rw [encLeft_mod1 0 b0 m_lt, encLeft_d0_s0 m_lt, encRightWith_cons, encRightWith_nil,
    listblank_eq_one_cons_tail hZ]
  simp only [encRightWith_cons, encRightWith_nil]
  execute 9

private theorem rule_B20_01_cons (a_m b_m : ℕ) (M_tl : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) (hZ :
  Z.head = 1) :
    (cfg_B .B_01 ((a_m, b_m) :: M_tl) (encRightWith [(2, 0)] Z)) [target_tm]⊢⁺
      (cfg_CE .C0 ((a_m + 1, b_m) :: M_tl) (encRightWith [(0, 0), (0, 0)] Z)) := by
  unfold cfg_B cfg_CE
  rw [encLeft_succ a_m b_m M_tl, encLeft_mod1 a_m b_m M_tl, encLeft_run_s0 a_m M_tl,
    encRightWith_cons, encRightWith_nil, listblank_eq_one_cons_tail hZ]
  simp only [encRightWith_cons, encRightWith_nil]
  execute 8

private theorem rule_B20_1_cons (a_m b_m : ℕ) (M_tl : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) (hZ :
  Z.head = 1) :
    (cfg_B .B_1 ((a_m, b_m) :: M_tl) (encRightWith [(2, 0)] Z)) [target_tm]⊢⁺
      (cfg_B .B_01 ((3, 0) :: (a_m, b_m) :: M_tl) Z) := by
  unfold cfg_B
  rw [encLeft_d3_s0 ((a_m, b_m) :: M_tl), encLeft_mod1 a_m b_m M_tl, encLeft_run_s0 a_m M_tl,
      encRightWith_cons, encRightWith_nil, listblank_eq_one_cons_tail hZ]
  execute 26

-- ============================================================================
-- 6-Coordinate Lyapunov Measure v6 & Turnaround Proof (ce_reaches)
-- ============================================================================

private structure V6 where
  cb0 : ℕ
  cb1 : ℕ
  cb2 : ℕ
  eb0 : ℕ
  eb1 : ℕ
  eb2 : ℕ

private def mBump (v : V6) : V6 :=
  ⟨v.cb1, v.cb2 + 1, 2 * v.eb0, v.eb1, v.eb2, v.eb0⟩

private def mBumpN : ℕ → V6 → V6
  | 0, v => v
  | n + 1, v => mBump (mBumpN n v)

private def mZero (v : V6) : V6 :=
  ⟨v.cb2 + 1, 2 * v.eb0 + 1, 2 * v.cb0, v.cb1, v.eb0, v.cb0⟩

private def v6 : List (ℕ × ℕ) → V6
  | [] => ⟨0, 0, 0, 0, 0, 0⟩
  | [(a, _)] => mBumpN a ⟨0, 0, 0, 0, 0, 0⟩
  | (a, _) :: p :: L => mBumpN a (mZero (v6 (p :: L)))

@[simp] private theorem v6_nil : v6 [] = ⟨0, 0, 0, 0, 0, 0⟩ := rfl
@[simp] private theorem v6_zero_nil (b : ℕ) : v6 [(0, b)] = ⟨0, 0, 0, 0, 0, 0⟩ := rfl
@[simp] private theorem v6_one_nil (b : ℕ) : v6 [(1, b)] = ⟨0, 1, 0, 0, 0, 0⟩ := rfl
@[simp] private theorem v6_two_nil (b : ℕ) : v6 [(2, b)] = ⟨1, 1, 0, 0, 0, 0⟩ := rfl
@[simp] private theorem v6_three_nil (b : ℕ) : v6 [(3, b)] = ⟨1, 1, 0, 0, 0, 0⟩ := rfl
@[simp] private theorem v6_zero_cons (b : ℕ) (p : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    v6 ((0, b) :: p :: L) = mZero (v6 (p :: L)) := rfl

private theorem v6_cons_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    v6 ((a + 1, b) :: L) = mBump (v6 ((a, b) :: L)) := by
  rcases L with _ | ⟨p, L'⟩ <;> rfl

private theorem v6_cons_snd_irrel (a b₁ b₂ : ℕ) (L : List (ℕ × ℕ)) :
    v6 ((a, b₁) :: L) = v6 ((a, b₂) :: L) := by
  rcases L with _ | ⟨p, L'⟩ <;> rfl

private theorem v6_bumpHead_cons (p : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    v6 (bumpHead (p :: L)) = mBump (v6 (p :: L)) := by
  rcases p with ⟨a, b⟩
  exact v6_cons_succ a b L

private theorem v6_bumpN_cons (n : ℕ) (p : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    v6 (bumpN n (p :: L)) = mBumpN n (v6 (p :: L)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rcases hp : bumpN k (p :: L) with _ | ⟨q, L'⟩
    · cases k with
      | zero => cases hp
      | succ m => exact absurd hp (bumpN_succ_ne_nil m (p :: L))
    · simp only [bumpN_succ, hp, v6_bumpHead_cons, mBumpN, ← ih]

private theorem v6_one_cons (b : ℕ) (p : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    v6 ((1, b) :: p :: L) = mBump (mZero (v6 (p :: L))) := rfl

private theorem v6_two_cons (b : ℕ) (p : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    v6 ((2, b) :: p :: L) = mBump (mBump (mZero (v6 (p :: L)))) := rfl

private theorem v6_three_cons (b : ℕ) (p : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    v6 ((3, b) :: p :: L) = mBump (mBump (mBump (mZero (v6 (p :: L))))) := rfl

private theorem v6_add_three_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    v6 ((a + 3, b) :: L) = mBump (mBump (mBump (v6 ((a, b) :: L)))) := by
  rw [show a + 3 = (a + 2) + 1 by omega, v6_cons_succ,
      show a + 2 = (a + 1) + 1 by omega, v6_cons_succ, v6_cons_succ]

private def IsInCone (v : V6) : Prop :=
  v.cb0 ≤ 2 * v.eb0 + 1 ∧
  v.cb1 ≤ 2 * v.cb0 + 1 ∧
  v.cb2 ≤ 2 * v.cb1 ∧
  v.eb0 ≤ v.cb2 + 1 ∧
  v.eb1 ≤ 2 * v.eb0 + 1 ∧
  v.eb2 ≤ 2 * v.eb1 + 1 ∧
  v.cb1 ≤ 2 * v.eb1 + 1 ∧
  v.cb2 = 2 * v.eb2

private theorem isInCone_zero : IsInCone ⟨0, 0, 0, 0, 0, 0⟩ := by
  unfold IsInCone
  dsimp
  omega

private theorem isInCone_mBump {v : V6} (hv : IsInCone v) : IsInCone (mBump v) := by
  unfold IsInCone at hv
  unfold IsInCone mBump
  dsimp
  omega

private theorem isInCone_mBumpN (n : ℕ) {v : V6} (hv : IsInCone v) : IsInCone (mBumpN n v) := by
  induction n with
  | zero => exact hv
  | succ k ih => exact isInCone_mBump ih

private theorem isInCone_mZero {v : V6} (hv : IsInCone v) : IsInCone (mZero v) := by
  unfold IsInCone at hv
  unfold IsInCone mZero
  dsimp
  omega

private theorem v6_cone (L : List (ℕ × ℕ)) : IsInCone (v6 L) := by
  induction L with
  | nil => exact isInCone_zero
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    rcases L' with _ | ⟨q, L''⟩
    · exact isInCone_mBumpN a isInCone_zero
    · exact isInCone_mBumpN a (isInCone_mZero ih)

private def bd (tag : CETag) (L : List (ℕ × ℕ)) : ℕ :=
  match tag with
  | .C0 => (v6 L).cb0
  | .E0 => (v6 L).eb0

private def t3_cost (b : BTag) (M : List (ℕ × ℕ)) : ℕ :=
  match b with
  | .B_full => (v6 M).eb1
  | .B_01 => (v6 M).cb1
  | .B_1 => (v6 M).eb0

private theorem t3_cost_step_00_twice (b : BTag) (M : List (ℕ × ℕ)) :
    t3_cost (step_00_twice b M).1 (step_00_twice b M).2 = 2 * t3_cost b M + 1 := by
  rcases M with _ | ⟨⟨a_m, b_m⟩, M'⟩
  · cases b <;> rfl
  · cases b with
    | B_full =>
      simp only [step_00_twice, step_00_once, t3_cost, bumpN_succ, bumpN_zero,
                 bumpHead, v6_cons_succ, mBump]
    | B_01 =>
      simp only [step_00_twice, step_00_once, t3_cost, v6_zero_cons, mZero]
    | B_1 =>
      simp only [step_00_twice, step_00_once, t3_cost, bumpN_succ, bumpN_zero, bumpHead,
                 v6_zero_cons, v6_cons_succ, mZero, mBump]

private theorem t3_cost_step_01_once (b : BTag) (M : List (ℕ × ℕ)) :
    t3_cost (step_01_once b M).1 (step_01_once b M).2 = t3_cost b M := by
  rcases M with _ | ⟨⟨a_m, b_m⟩, M'⟩
  · cases b <;> rfl
  · cases b with
    | B_full =>
      simp only [step_01_once, t3_cost, bumpHead, v6_cons_succ, mBump]
    | B_01 =>
      simp only [step_01_once, t3_cost, v6_zero_cons, mZero]
    | B_1 =>
      simp only [step_01_once, t3_cost, bumpN_succ, bumpN_zero, bumpHead, v6_zero_cons,
        v6_cons_succ, mZero, mBump]

private theorem t3_cost_step_01_twice (b : BTag) (M : List (ℕ × ℕ)) :
    t3_cost (step_01_twice b M).1 (step_01_twice b M).2 = t3_cost b M := by
  unfold step_01_twice
  rw [t3_cost_step_01_once, t3_cost_step_01_once]

private structure CEPost (tag : CETag) (L : List (ℕ × ℕ)) (b_out : BTag) (M_out : List (ℕ × ℕ)) :
  Prop where
  cost_le : t3_cost b_out M_out ≤ bd tag L
  nil_imp : L = [] → tag = .E0 ∧ b_out = .B_full ∧ M_out = []
  b01_ne : b_out = .B_01 → M_out ≠ []
  b1_ne : b_out = .B_1 → M_out ≠ []
  bfull_inv : b_out = .B_full →
    (M_out = [] ∧ tag = .E0 ∧ L = []) ∨
    (∃ b0 m_lt, M_out = (0, b0) :: m_lt ∧
      (∀ a1 b1 lt', m_lt = (a1, b1) :: lt' → (a1 = 1 ∨ a1 = 2) →
        tag = .E0 ∧ ∃ b_hd, L = (a1 + 3, b_hd) :: lt'))

private def CEResult (tag : CETag) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) : Prop :=
  (∃ cfg_h, ((cfg_CE tag L Z) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone) ∨
  (∃ b_out M_out, ((cfg_CE tag L Z) [target_tm]⊢⁺ (cfg_B b_out M_out Z)) ∧
    CEPost tag L b_out M_out)

private theorem cePost_step_00_twice {tag : CETag} {L : List (ℕ × ℕ)} (hL : L ≠ [])
    (b : BTag) (M : List (ℕ × ℕ)) (h_cost : 2 * t3_cost b M + 1 ≤ bd tag L) :
    CEPost tag L (step_00_twice b M).1 (step_00_twice b M).2 := by
  refine ⟨by rw [t3_cost_step_00_twice]; exact h_cost, fun h => absurd h hL, ?_, ?_, ?_⟩
  · intro _
    cases b with
    | B_full => exact bumpN_succ_ne_nil 2 M
    | B_01 => simp [step_00_twice, step_00_once]
    | B_1 => simp [step_00_twice, step_00_once]
  · intro h; cases b <;> cases h
  · intro h; cases b <;> cases h

private theorem cePost_step_01_once {tag : CETag} {L : List (ℕ × ℕ)} (hL : L ≠ [])
    (b : BTag) (M : List (ℕ × ℕ)) (h_b1 : b = .B_1 → M ≠ []) (h_cost : t3_cost b M ≤ bd tag L) :
    CEPost tag L (step_01_once b M).1 (step_01_once b M).2 := by
  refine ⟨by rw [t3_cost_step_01_once]; exact h_cost, fun h => absurd h hL, ?_, ?_, ?_⟩
  · intro h; cases b <;> cases h
  · intro h
    cases b with
    | B_full => exact bumpHead_ne_nil M
    | B_01 => cases h
    | B_1 => cases h
  · intro h
    cases b with
    | B_full => cases h
    | B_01 =>
      right
      refine ⟨0, (0, 0) :: M, rfl, ?_⟩
      intro a1 b1 lt' hm ha1
      cases hm; omega
    | B_1 =>
      have hM := h_b1 rfl
      rcases M with _ | ⟨⟨a_m, b_m⟩, M_tl⟩
      · exact absurd rfl hM
      · right
        refine ⟨0, (a_m + 3, b_m) :: M_tl, rfl, ?_⟩
        intro a1 b1 lt' hm ha1
        cases hm; omega

private theorem cePost_step_01_twice {tag : CETag} {L : List (ℕ × ℕ)} (hL : L ≠ [])
    (b : BTag) (M : List (ℕ × ℕ)) (h_cost : t3_cost b M ≤ bd tag L) :
    CEPost tag L (step_01_twice b M).1 (step_01_twice b M).2 := by
  unfold step_01_twice
  apply cePost_step_01_once hL (step_01_once b M).1 (step_01_once b M).2
  · intro h
    cases b with
    | B_full => exact bumpHead_ne_nil M
    | B_01 => cases h
    | B_1 => cases h
  · rw [t3_cost_step_01_once]; exact h_cost

private theorem ce_reaches_aux (N : ℕ) :
    ∀ (len : ℕ) (tag : CETag) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)),
      bd tag L = N → L.length = len → Z.head = 1 → CEResult tag L Z := by
  induction N using Nat.strong_induction_on with
  | h N ihN =>
    intro len
    induction len using Nat.strong_induction_on with
    | h len ihLen =>
      intro tag L Z hN hLen hZ
      have call_ih : ∀ (tag' : CETag) (L' : List (ℕ × ℕ)) (Z' : ListBlank (Fin 2)),
          (bd tag' L' < bd tag L ∨ (bd tag' L' = bd tag L ∧ L'.length < L.length)) →
          Z'.head = 1 → CEResult tag' L' Z' := by
        intro tag' L' Z' h_meas hZ'
        rcases h_meas with h_lt | ⟨h_eq, h_len⟩
        · exact ihN (bd tag' L') (hN ▸ h_lt) L'.length tag' L' Z' rfl rfl hZ'
        · exact ihLen L'.length (hLen ▸ h_len) tag' L' Z' (h_eq.trans hN) rfl hZ'
      cases tag with
      | C0 =>
        rcases L with _ | ⟨⟨a, b⟩, Lt⟩
        · exact Or.inl (rule_C0_nil Z)
        · rcases a with _ | a1
          · right
            refine ⟨.B_01, bumpHead Lt, rule_C0_zero b Lt Z hZ, ?_⟩
            refine
              ⟨?_, (fun h => nomatch h), (fun _ => bumpHead_ne_nil Lt), (fun h => nomatch h),
                (fun h => nomatch h)⟩
            rcases Lt with _ | ⟨⟨a2, b2⟩, Lt'⟩
            · simp [t3_cost, bd, bumpHead]
            · simp [t3_cost, bd, bumpHead, v6_cons_succ, mBump, mZero]
          · rcases a1 with _ | a2
            · -- C0 on (1, b) :: Lt
              change CEResult .C0 ((1, b) :: Lt) Z
              have h_step1 := rule_C0_one b Lt Z
              have hZ1 : (encRightWith [(2, 0)] Z).head = 1 := encRightWith_head [(2, 0)] Z hZ
              have h_meas1 : bd .E0 Lt < bd .C0 ((1, b) :: Lt) ∨
                  (bd .E0 Lt = bd .C0 ((1, b) :: Lt) ∧ Lt.length < ((1, b) :: Lt).length) := by
                rcases Lt with _ | ⟨p, Lt'⟩
                · right; simp [bd]
                · left; simp [bd, v6_one_cons, mBump, mZero]; omega
              rcases call_ih .E0 Lt (encRightWith [(2, 0)] Z) h_meas1 hZ1 with
                ⟨cfg_h, h_rh, h_halt⟩ | ⟨b1, M1, h_r1, h_post1⟩
              · exact Or.inl ⟨cfg_h, stepPlus_trans h_step1 h_rh, h_halt⟩
              · rcases h_post1 with ⟨h_cost1, h_nil1, h_b01_1, h_b1_1, h_bfull_1⟩
                cases b1 with
                | B_1 =>
                  have hM1 := h_b1_1 rfl
                  rcases M1 with _ | ⟨⟨a_m, b_m⟩, M_tl⟩
                  · exact absurd rfl hM1
                  · have hLt_ne : Lt ≠ [] := by
                      intro h0; rcases h_nil1 h0 with ⟨_, h_bad, _⟩; cases h_bad
                    have h_bd_eq : bd .C0 ((1, b) :: Lt) = 2 * bd .E0 Lt + 1 := by
                      rcases Lt with _ | ⟨p, Lt'⟩
                      · exact absurd rfl hLt_ne
                      · simp [bd, v6_one_cons, mBump, mZero]
                    right
                    refine ⟨.B_01, (3, 0) :: (a_m, b_m) :: M_tl,
                      stepPlus_trans h_step1 (stepPlus_trans h_r1 (rule_B20_1_cons a_m b_m M_tl Z
                        hZ)), ?_⟩
                    refine
                      ⟨?_, (fun h => nomatch h), (fun _ => by
                        simp), (fun h => nomatch h), (fun h => nomatch h)⟩
                    rw [h_bd_eq]
                    simp only [t3_cost, v6_three_cons, mBump, mZero] at h_cost1 ⊢
                    omega
                | B_01 =>
                  have hM1 := h_b01_1 rfl
                  rcases M1 with _ | ⟨⟨a_m, b_m⟩, M_tl⟩
                  · exact absurd rfl hM1
                  · have hLt_ne : Lt ≠ [] := by
                      intro h0; rcases h_nil1 h0 with ⟨_, h_bad, _⟩; cases h_bad
                    have h_bd_eq : bd .C0 ((1, b) :: Lt) = 2 * bd .E0 Lt + 1 := by
                      rcases Lt with _ | ⟨p, Lt'⟩
                      · exact absurd rfl hLt_ne
                      · simp [bd, v6_one_cons, mBump, mZero]
                    have h_step2 := rule_B20_01_cons a_m b_m M_tl Z hZ
                    have hZ2 : (encRightWith [(0, 0), (0, 0)] Z).head = 1 := encRightWith_head [(0,
                      0), (0, 0)] Z hZ
                    have h_bd2 : bd .C0 ((a_m + 1, b_m) :: M_tl) = t3_cost .B_01 ((a_m,
                      b_m) :: M_tl) := by
                      simp [bd, t3_cost, v6_cons_succ, mBump]
                    have h_meas2 : bd .C0 ((a_m + 1, b_m) :: M_tl) < bd .C0 ((1, b) :: Lt) ∨
                        (bd .C0 ((a_m + 1, b_m) :: M_tl) = bd .C0 ((1, b) :: Lt) ∧
                          ((a_m + 1, b_m) :: M_tl).length < ((1, b) :: Lt).length) := by
                      left; rw [h_bd2, h_bd_eq]; omega
                    rcases call_ih .C0 ((a_m + 1, b_m) :: M_tl) (encRightWith [(0, 0),
                      (0, 0)] Z) h_meas2 hZ2
                      with ⟨cfg_h, h_rh, h_halt⟩ | ⟨b2, M2, h_r2, h_post2⟩
                    · exact Or.inl
                        ⟨cfg_h,
                          stepPlus_trans h_step1 (stepPlus_trans h_r1 (stepPlus_trans h_step2
                            h_rh)), h_halt⟩
                    · right
                      refine ⟨(step_00_twice b2 M2).1, (step_00_twice b2 M2).2,
                        stepPlus_trans h_step1 (stepPlus_trans h_r1 (stepPlus_trans h_step2
                          (stepPlus_trans h_r2 (step_00_twice_reaches b2 M2 Z hZ)))),
                        cePost_step_00_twice (by simp) b2 M2 ?_⟩
                      have hc2 := h_post2.cost_le
                      rw [h_bd_eq]
                      rw [h_bd2] at hc2
                      omega
                | B_full =>
                  rcases h_bfull_1 rfl with ⟨rfl, _, rfl⟩ | ⟨b0, m_lt, rfl, h_inv3⟩
                  · right
                    refine ⟨.B_full, [(0, 0), (3, 0)],
                      stepPlus_trans h_step1 (stepPlus_trans h_r1 (rule_B20_full_nil Z hZ)), ?_⟩
                    refine
                      ⟨(by simp [t3_cost, bd, mZero]), (fun h => nomatch h), (fun h => nomatch h),
                        (fun h => nomatch h), ?_⟩
                    intro _
                    right
                    refine ⟨0, [(3, 0)], rfl, ?_⟩
                    intro a1' b1' lt' hm ha1'
                    cases hm; omega
                  · have hLt_ne : Lt ≠ [] := by
                      intro h0; rcases h_nil1 h0 with ⟨_, _, h_bad⟩; cases h_bad
                    have h_bd_eq : bd .C0 ((1, b) :: Lt) = 2 * bd .E0 Lt + 1 := by
                      rcases Lt with _ | ⟨p, Lt'⟩
                      · exact absurd rfl hLt_ne
                      · simp [bd, v6_one_cons, mBump, mZero]
                    have h_step2 := rule_B20_full_zero b0 m_lt Z hZ
                    have hZ01 : (encRightWith [(0, 1), (0, 1)] Z).head = 1 := encRightWith_head [(0,
                      1), (0, 1)] Z hZ
                    rcases m_lt with _ | ⟨⟨a_m, b_m⟩, lt'⟩
                    · rcases rule_C0_nil (encRightWith [(0, 1), (0, 1)] Z) with
                        ⟨cfg_h, h_rh, h_halt⟩
                      exact Or.inl
                        ⟨cfg_h,
                          stepPlus_trans h_step1 (stepPlus_trans h_r1 (stepPlus_trans h_step2
                            h_rh)), h_halt⟩
                    · rcases a_m with _ | am1
                      · -- m_lt = (0, b_m) :: lt'
                        have h_step3 := rule_C0_zero b_m lt' (encRightWith [(0, 1), (0, 1)] Z) hZ01
                        have h_step4 := step_01_twice_reaches .B_01 (bumpHead lt') Z hZ
                        right
                        refine
                          ⟨(step_01_twice .B_01 (bumpHead lt')).1,
                            (step_01_twice .B_01 (bumpHead lt')).2,
                          stepPlus_trans h_step1 (stepPlus_trans h_r1 (stepPlus_trans h_step2
                            (stepPlus_trans h_step3 h_step4))),
                          cePost_step_01_twice (by simp) .B_01 (bumpHead lt') ?_⟩
                        rcases lt' with _ | ⟨p', lt''⟩
                        · simp [t3_cost, bumpHead]
                        · rw [h_bd_eq]
                          have h_cone := (v6_cone (p' :: lt'')).2.2.1
                          simp only [t3_cost, v6_zero_cons, mZero, v6_bumpHead_cons,
                            mBump] at h_cost1 ⊢
                          omega
                      · rcases am1 with _ | am2
                        · -- m_lt = (1, b_m) :: lt'
                          rcases h_inv3 (0 + 1) b_m lt' rfl (Or.inl rfl) with ⟨_, b_hd, rfl⟩
                          change CEResult .C0 ((1, b) :: (4, b_hd) :: lt') Z
                          change (cfg_B .B_full ((0, b0) :: (1,
                            b_m) :: lt') (encRightWith [(2, 0)] Z)) [target_tm]⊢⁺
                            (cfg_CE .C0 ((1, b_m) :: lt') (encRightWith [(0, 1),
                              (0, 1)] Z)) at h_step2
                          have h_meas2 : bd .C0 ((1, b_m) :: lt') < bd .C0 ((1, b) :: (4,
                            b_hd) :: lt') ∨
                              (bd .C0 ((1, b_m) :: lt') = bd .C0 ((1, b) :: (4, b_hd) :: lt') ∧
                                ((1, b_m) :: lt').length < ((1, b) :: (4,
                                  b_hd) :: lt').length) := by
                            rcases lt' with _ | ⟨p', lt''⟩
                            · left; simp [bd, v6, mBumpN, mBump, mZero]
                            · right; refine ⟨?_, by simp⟩
                              simp [bd, v6_one_cons, v6_add_three_cons 1 b_hd (p' :: lt''),
                                mBump, mZero]
                          rcases call_ih .C0 ((1, b_m) :: lt') (encRightWith [(0, 1),
                            (0, 1)] Z) h_meas2 hZ01
                            with ⟨cfg_h, h_rh, h_halt⟩ | ⟨b2, M2, h_r2, h_post2⟩
                          · exact Or.inl
                              ⟨cfg_h,
                                stepPlus_trans h_step1 (stepPlus_trans h_r1 (stepPlus_trans h_step2
                                  h_rh)), h_halt⟩
                          · right
                            refine ⟨(step_01_twice b2 M2).1, (step_01_twice b2 M2).2,
                              stepPlus_trans h_step1 (stepPlus_trans h_r1 (stepPlus_trans h_step2
                                (stepPlus_trans h_r2 (step_01_twice_reaches b2 M2 Z hZ)))),
                              cePost_step_01_twice (by simp) b2 M2 ?_⟩
                            have hc2 := h_post2.cost_le
                            rcases h_meas2 with h_lt | ⟨h_eq, _⟩ <;> omega
                        · rcases am2 with _ | am3
                          · -- m_lt = (2, b_m) :: lt'
                            rcases h_inv3 (0 + 1 + 1) b_m lt' rfl (Or.inr rfl) with ⟨_, b_hd, rfl⟩
                            change CEResult .C0 ((1, b) :: (5, b_hd) :: lt') Z
                            change (cfg_B .B_full ((0, b0) :: (2,
                              b_m) :: lt') (encRightWith [(2, 0)] Z)) [target_tm]⊢⁺
                              (cfg_CE .C0 ((2, b_m) :: lt') (encRightWith [(0, 1),
                                (0, 1)] Z)) at h_step2
                            have h_meas2 : bd .C0 ((2, b_m) :: lt') < bd .C0 ((1, b) :: (5,
                              b_hd) :: lt') ∨
                                (bd .C0 ((2, b_m) :: lt') = bd .C0 ((1, b) :: (5, b_hd) :: lt') ∧
                                  ((2, b_m) :: lt').length < ((1, b) :: (5,
                                    b_hd) :: lt').length) := by
                              right; refine ⟨?_, by simp⟩
                              rcases lt' with _ | ⟨p', lt''⟩
                              · simp [bd, v6, mBumpN, mBump, mZero]
                              · simp [bd, v6_one_cons, v6_two_cons,
                                  v6_add_three_cons 2 b_hd (p' :: lt''), mBump, mZero]
                            rcases call_ih .C0 ((2, b_m) :: lt') (encRightWith [(0, 1),
                              (0, 1)] Z) h_meas2 hZ01
                              with ⟨cfg_h, h_rh, h_halt⟩ | ⟨b2, M2, h_r2, h_post2⟩
                            · exact Or.inl
                                ⟨cfg_h,
                                  stepPlus_trans h_step1 (stepPlus_trans h_r1 (stepPlus_trans
                                    h_step2 h_rh)), h_halt⟩
                            · right
                              refine ⟨(step_01_twice b2 M2).1, (step_01_twice b2 M2).2,
                                stepPlus_trans h_step1 (stepPlus_trans h_r1 (stepPlus_trans h_step2
                                  (stepPlus_trans h_r2 (step_01_twice_reaches b2 M2 Z hZ)))),
                                cePost_step_01_twice (by simp) b2 M2 ?_⟩
                              have hc2 := h_post2.cost_le
                              rcases h_meas2 with h_lt | ⟨h_eq, _⟩ <;> omega
                          · -- m_lt = (am3 + 3, b_m) :: lt'
                            change (cfg_B .B_full ((0, b0) :: (am3 + 3,
                              b_m) :: lt') (encRightWith [(2, 0)] Z)) [target_tm]⊢⁺
                              (cfg_CE .C0 ((am3 + 3, b_m) :: lt') (encRightWith [(0, 1),
                                (0, 1)] Z)) at h_step2
                            change t3_cost .B_full ((0, b0) :: (am3 + 3,
                              b_m) :: lt') ≤ bd .E0 Lt at h_cost1
                            have h_step3 := rule_C0_add_three am3 b_m lt' (encRightWith [(0, 1),
                              (0, 1)] Z)
                            have hZ00 : (encRightWith [(0, 0),
                              (0, 0)] (encRightWith [(0, 1), (0, 1)] Z)).head = 1 :=
                              encRightWith_head [(0, 0), (0, 0)] _ hZ01
                            have h_eb_eq : bd .E0 ((am3, 0) :: lt') = t3_cost .B_full ((0,
                              b0) :: (am3 + 3, b_m) :: lt') := by
                              simp [bd, t3_cost, v6_zero_cons, v6_add_three_cons,
                                v6_cons_snd_irrel am3 b_m 0 lt', mZero, mBump]
                            have h_meas3 : bd .E0 ((am3, 0) :: lt') < bd .C0 ((1, b) :: Lt) ∨
                                (bd .E0 ((am3, 0) :: lt') = bd .C0 ((1, b) :: Lt) ∧
                                  ((am3, 0) :: lt').length < ((1, b) :: Lt).length) := by
                              left; rw [h_eb_eq, h_bd_eq]; omega
                            rcases call_ih .E0 ((am3, 0) :: lt') (encRightWith [(0, 0),
                              (0, 0)] (encRightWith [(0, 1), (0, 1)] Z)) h_meas3 hZ00
                              with ⟨cfg_h, h_rh, h_halt⟩ | ⟨b3, M3, h_r3, h_post3⟩
                            · exact Or.inl
                                ⟨cfg_h,
                                  stepPlus_trans h_step1 (stepPlus_trans h_r1 (stepPlus_trans
                                    h_step2 (stepPlus_trans h_step3 h_rh))), h_halt⟩
                            · have h_s00 := step_00_twice_reaches b3 M3 (encRightWith [(0, 1),
                                (0, 1)] Z) hZ01
                              have h_s01 :=
                                step_01_twice_reaches (step_00_twice b3 M3).1 (step_00_twice b3
                                  M3).2 Z hZ
                              right
                              refine
                                ⟨(step_01_twice (step_00_twice b3 M3).1 (step_00_twice b3 M3).2).1,
                                (step_01_twice (step_00_twice b3 M3).1 (step_00_twice b3 M3).2).2,
                                stepPlus_trans h_step1 (stepPlus_trans h_r1 (stepPlus_trans h_step2
                                  (stepPlus_trans h_step3 (stepPlus_trans h_r3 (stepPlus_trans
                                    h_s00 h_s01))))),
                                cePost_step_01_twice
                                  (by simp) (step_00_twice b3 M3).1 (step_00_twice b3 M3).2 ?_⟩
                              rw [t3_cost_step_00_twice, h_bd_eq]
                              have hc3 := h_post3.cost_le
                              rw [h_eb_eq] at hc3
                              omega
            · rcases a2 with _ | a3
              · -- C0 on (2, b) :: Lt
                change CEResult .C0 ((2, b) :: Lt) Z
                have h_step1 := rule_C0_two b Lt Z
                have hZ1 : (encRightWith [(2, 0)] Z).head = 1 := encRightWith_head [(2, 0)] Z hZ
                have h_meas1 : bd .C0 Lt < bd .C0 ((2, b) :: Lt) ∨
                    (bd .C0 Lt = bd .C0 ((2, b) :: Lt) ∧ Lt.length < ((2, b) :: Lt).length) := by
                  left
                  rcases Lt with _ | ⟨p, Lt'⟩
                  · simp [bd]
                  · simp [bd, v6_two_cons, mBump, mZero]; omega
                rcases call_ih .C0 Lt (encRightWith [(2, 0)] Z) h_meas1 hZ1 with
                  ⟨cfg_h, h_rh, h_halt⟩ | ⟨b1, M1, h_r1, h_post1⟩
                · exact Or.inl ⟨cfg_h, stepPlus_trans h_step1 h_rh, h_halt⟩
                · rcases h_post1 with ⟨h_cost1, h_nil1, h_b01_1, h_b1_1, h_bfull_1⟩
                  have hLt_ne : Lt ≠ [] := by
                    intro h0; rcases h_nil1 h0 with ⟨h_bad, _, _⟩; cases h_bad
                  have h_bd_eq : bd .C0 ((2, b) :: Lt) = 2 * bd .C0 Lt + 1 := by
                    rcases Lt with _ | ⟨p, Lt'⟩
                    · exact absurd rfl hLt_ne
                    · simp [bd, v6_two_cons, mBump, mZero]
                  cases b1 with
                  | B_1 =>
                    have hM1 := h_b1_1 rfl
                    rcases M1 with _ | ⟨⟨a_m, b_m⟩, M_tl⟩
                    · exact absurd rfl hM1
                    · right
                      refine ⟨.B_01, (3, 0) :: (a_m, b_m) :: M_tl,
                        stepPlus_trans h_step1 (stepPlus_trans h_r1 (rule_B20_1_cons a_m b_m M_tl Z
                          hZ)), ?_⟩
                      refine
                        ⟨?_, (fun h => nomatch h), (fun _ => by
                          simp), (fun h => nomatch h), (fun h => nomatch h)⟩
                      rw [h_bd_eq]
                      simp only [t3_cost, v6_three_cons, mBump, mZero] at h_cost1 ⊢
                      omega
                  | B_01 =>
                    have hM1 := h_b01_1 rfl
                    rcases M1 with _ | ⟨⟨a_m, b_m⟩, M_tl⟩
                    · exact absurd rfl hM1
                    · have h_step2 := rule_B20_01_cons a_m b_m M_tl Z hZ
                      have hZ2 : (encRightWith [(0, 0),
                        (0, 0)] Z).head = 1 := encRightWith_head [(0, 0), (0, 0)] Z hZ
                      have h_bd2 : bd .C0 ((a_m + 1, b_m) :: M_tl) = t3_cost .B_01 ((a_m,
                        b_m) :: M_tl) := by
                        simp [bd, t3_cost, v6_cons_succ, mBump]
                      have h_meas2 : bd .C0 ((a_m + 1, b_m) :: M_tl) < bd .C0 ((2, b) :: Lt) ∨
                          (bd .C0 ((a_m + 1, b_m) :: M_tl) = bd .C0 ((2, b) :: Lt) ∧
                            ((a_m + 1, b_m) :: M_tl).length < ((2, b) :: Lt).length) := by
                        left; rw [h_bd2, h_bd_eq]; omega
                      rcases call_ih .C0 ((a_m + 1, b_m) :: M_tl) (encRightWith [(0, 0),
                        (0, 0)] Z) h_meas2 hZ2
                        with ⟨cfg_h, h_rh, h_halt⟩ | ⟨b2, M2, h_r2, h_post2⟩
                      · exact Or.inl
                          ⟨cfg_h,
                            stepPlus_trans h_step1 (stepPlus_trans h_r1 (stepPlus_trans h_step2
                              h_rh)), h_halt⟩
                      · right
                        refine ⟨(step_00_twice b2 M2).1, (step_00_twice b2 M2).2,
                          stepPlus_trans h_step1 (stepPlus_trans h_r1 (stepPlus_trans h_step2
                            (stepPlus_trans h_r2 (step_00_twice_reaches b2 M2 Z hZ)))),
                          cePost_step_00_twice (by simp) b2 M2 ?_⟩
                        have hc2 := h_post2.cost_le
                        rw [h_bd_eq]
                        rw [h_bd2] at hc2
                        omega
                  | B_full =>
                    rcases h_bfull_1 rfl with ⟨rfl, h_bad, _⟩ | ⟨b0, m_lt, rfl, h_inv3⟩
                    · cases h_bad
                    · have h_step2 := rule_B20_full_zero b0 m_lt Z hZ
                      have hZ01 : (encRightWith [(0, 1),
                        (0, 1)] Z).head = 1 := encRightWith_head [(0, 1), (0, 1)] Z hZ
                      rcases m_lt with _ | ⟨⟨a_m, b_m⟩, lt'⟩
                      · rcases rule_C0_nil (encRightWith [(0, 1), (0, 1)] Z) with
                          ⟨cfg_h, h_rh, h_halt⟩
                        exact Or.inl
                          ⟨cfg_h,
                            stepPlus_trans h_step1 (stepPlus_trans h_r1 (stepPlus_trans h_step2
                              h_rh)), h_halt⟩
                      · rcases a_m with _ | am1
                        · -- m_lt = (0, b_m) :: lt'
                          have h_step3 := rule_C0_zero b_m lt' (encRightWith [(0, 1),
                            (0, 1)] Z) hZ01
                          have h_step4 := step_01_twice_reaches .B_01 (bumpHead lt') Z hZ
                          right
                          refine
                            ⟨(step_01_twice .B_01 (bumpHead lt')).1,
                              (step_01_twice .B_01 (bumpHead lt')).2,
                            stepPlus_trans h_step1 (stepPlus_trans h_r1 (stepPlus_trans h_step2
                              (stepPlus_trans h_step3 h_step4))),
                            cePost_step_01_twice (by simp) .B_01 (bumpHead lt') ?_⟩
                          rcases lt' with _ | ⟨p', lt''⟩
                          · simp [t3_cost, bumpHead]
                          · rw [h_bd_eq]
                            have h_cone := (v6_cone (p' :: lt'')).2.2.1
                            simp only [t3_cost, v6_zero_cons, mZero, v6_bumpHead_cons,
                              mBump] at h_cost1 ⊢
                            omega
                        · rcases am1 with _ | am2
                          · rcases h_inv3 (0 + 1) b_m lt' rfl (Or.inl rfl) with
                              ⟨h_bad, _⟩; cases h_bad
                          · rcases am2 with _ | am3
                            · rcases h_inv3 (0 + 1 + 1) b_m lt' rfl (Or.inr rfl) with
                                ⟨h_bad, _⟩; cases h_bad
                            · -- m_lt = (am3 + 3, b_m) :: lt'
                              change (cfg_B .B_full ((0, b0) :: (am3 + 3,
                                b_m) :: lt') (encRightWith [(2, 0)] Z)) [target_tm]⊢⁺
                                (cfg_CE .C0 ((am3 + 3, b_m) :: lt') (encRightWith [(0, 1),
                                  (0, 1)] Z)) at h_step2
                              change t3_cost .B_full ((0, b0) :: (am3 + 3,
                                b_m) :: lt') ≤ bd .C0 Lt at h_cost1
                              have h_step3 := rule_C0_add_three am3 b_m lt' (encRightWith [(0, 1),
                                (0, 1)] Z)
                              have hZ00 : (encRightWith [(0, 0),
                                (0, 0)] (encRightWith [(0, 1), (0, 1)] Z)).head = 1 :=
                                encRightWith_head [(0, 0), (0, 0)] _ hZ01
                              have h_eb_eq : bd .E0 ((am3, 0) :: lt') = t3_cost .B_full ((0,
                                b0) :: (am3 + 3, b_m) :: lt') := by
                                simp [bd, t3_cost, v6_zero_cons, v6_add_three_cons,
                                  v6_cons_snd_irrel am3 b_m 0 lt', mZero, mBump]
                              have h_meas3 : bd .E0 ((am3, 0) :: lt') < bd .C0 ((2, b) :: Lt) ∨
                                  (bd .E0 ((am3, 0) :: lt') = bd .C0 ((2, b) :: Lt) ∧
                                    ((am3, 0) :: lt').length < ((2, b) :: Lt).length) := by
                                left; rw [h_eb_eq, h_bd_eq]; omega
                              rcases call_ih .E0 ((am3, 0) :: lt') (encRightWith [(0, 0),
                                (0, 0)] (encRightWith [(0, 1), (0, 1)] Z)) h_meas3 hZ00
                                with ⟨cfg_h, h_rh, h_halt⟩ | ⟨b3, M3, h_r3, h_post3⟩
                              · exact Or.inl
                                  ⟨cfg_h,
                                    stepPlus_trans h_step1 (stepPlus_trans h_r1 (stepPlus_trans
                                      h_step2 (stepPlus_trans h_step3 h_rh))), h_halt⟩
                              · have h_s00 := step_00_twice_reaches b3 M3 (encRightWith [(0, 1),
                                  (0, 1)] Z) hZ01
                                have h_s01 :=
                                  step_01_twice_reaches (step_00_twice b3 M3).1 (step_00_twice b3
                                    M3).2 Z hZ
                                right
                                refine
                                  ⟨(step_01_twice (step_00_twice b3 M3).1 (step_00_twice b3
                                    M3).2).1,
                                  (step_01_twice (step_00_twice b3 M3).1 (step_00_twice b3 M3).2).2,
                                  stepPlus_trans h_step1 (stepPlus_trans h_r1 (stepPlus_trans
                                    h_step2 (stepPlus_trans h_step3 (stepPlus_trans h_r3
                                      (stepPlus_trans h_s00 h_s01))))),
                                  cePost_step_01_twice
                                    (by simp) (step_00_twice b3 M3).1 (step_00_twice b3 M3).2 ?_⟩
                                rw [t3_cost_step_00_twice, h_bd_eq]
                                have hc3 := h_post3.cost_le
                                rw [h_eb_eq] at hc3
                                omega
              · -- C0 on (a3 + 3, b) :: Lt
                change CEResult .C0 ((a3 + 3, b) :: Lt) Z
                have h_step1 := rule_C0_add_three a3 b Lt Z
                have hZ1 : (encRightWith [(0, 0), (0, 0)] Z).head = 1 := encRightWith_head [(0, 0),
                  (0, 0)] Z hZ
                have h_bd_eq : bd .C0 ((a3 + 3, b) :: Lt) = 2 * bd .E0 ((a3, 0) :: Lt) + 1 := by
                  simp [bd, v6_add_three_cons, v6_cons_snd_irrel a3 b 0 Lt, mBump]
                have h_meas1 : bd .E0 ((a3, 0) :: Lt) < bd .C0 ((a3 + 3, b) :: Lt) ∨
                    (bd .E0 ((a3, 0) :: Lt) = bd .C0 ((a3 + 3, b) :: Lt) ∧
                      ((a3, 0) :: Lt).length < ((a3 + 3, b) :: Lt).length) := by
                  left; rw [h_bd_eq]; omega
                rcases call_ih .E0 ((a3, 0) :: Lt) (encRightWith [(0, 0), (0, 0)] Z) h_meas1 hZ1
                  with ⟨cfg_h, h_rh, h_halt⟩ | ⟨b1, M1, h_r1, h_post1⟩
                · exact Or.inl ⟨cfg_h, stepPlus_trans h_step1 h_rh, h_halt⟩
                · right
                  refine ⟨(step_00_twice b1 M1).1, (step_00_twice b1 M1).2,
                    stepPlus_trans h_step1 (stepPlus_trans h_r1 (step_00_twice_reaches b1 M1 Z hZ)),
                    cePost_step_00_twice (by simp) b1 M1 ?_⟩
                  rw [h_bd_eq]
                  have hc1 := h_post1.cost_le
                  omega
      | E0 =>
        rcases L with _ | ⟨⟨a, b⟩, Lt⟩
        · right
          refine ⟨.B_full, [], rule_E0_nil Z hZ, ?_⟩
          refine
            ⟨(by simp [t3_cost, bd]), (fun _ =>
              ⟨rfl, rfl, rfl⟩), (fun h => nomatch h), (fun h => nomatch h), ?_⟩
          intro _; exact Or.inl ⟨rfl, rfl, rfl⟩
        · rcases a with _ | a1
          · rcases Lt with _ | ⟨⟨a2, b2⟩, Lt'⟩
            · right
              refine ⟨.B_01, [(0, 0)], rule_E0_zero_nil b Z hZ, ?_⟩
              refine
                ⟨(by simp [t3_cost, bd]), (fun h => nomatch h), (fun _ => by
                  simp), (fun h => nomatch h), (fun h => nomatch h)⟩
            · have h_step1 := rule_E0_zero_cons b a2 b2 Lt' Z hZ
              have h_bd_eq : bd .C0 ((a2 + 1, b2) :: Lt') = bd .E0 ((0, b) :: (a2, b2) :: Lt') := by
                simp [bd, v6_zero_cons, v6_cons_succ, mZero, mBump]
              have h_meas1 : bd .C0 ((a2 + 1, b2) :: Lt') < bd .E0 ((0, b) :: (a2, b2) :: Lt') ∨
                  (bd .C0 ((a2 + 1, b2) :: Lt') = bd .E0 ((0, b) :: (a2, b2) :: Lt') ∧
                    ((a2 + 1, b2) :: Lt').length < ((0, b) :: (a2, b2) :: Lt').length) := by
                right; exact ⟨h_bd_eq, by simp⟩
              rcases call_ih .C0 ((a2 + 1, b2) :: Lt') Z h_meas1 hZ
                with ⟨cfg_h, h_rh, h_halt⟩ | ⟨b1, M1, h_r1, h_post1⟩
              · exact Or.inl ⟨cfg_h, stepPlus_trans h_step1 h_rh, h_halt⟩
              · right
                refine ⟨b1, M1, stepPlus_trans h_step1 h_r1, ?_⟩
                rcases h_post1 with ⟨hc1, _, hb01, hb1, hbfull⟩
                refine ⟨by rw [← h_bd_eq]; exact hc1, by simp, hb01, hb1, ?_⟩
                intro hbf
                rcases hbfull hbf with ⟨_, h_bad, _⟩ | ⟨b0, m_lt, rfl, h_inv3⟩
                · cases h_bad
                · right
                  refine ⟨b0, m_lt, rfl, ?_⟩
                  intro a1' b1' lt'' hm ha1'
                  rcases h_inv3 a1' b1' lt'' hm ha1' with ⟨h_bad, _⟩
                  cases h_bad
          · rcases a1 with _ | a2
            · -- E0 on (1, b) :: Lt
              change CEResult .E0 ((1, b) :: Lt) Z
              have h_step1 := rule_E0_one b Lt Z hZ
              have hZ1 : (encRightWith [(0, 1)] Z).head = 1 := encRightWith_head [(0, 1)] Z hZ
              have h_bd_eq : bd .E0 Lt = bd .E0 ((1, b) :: Lt) := by
                rcases Lt with _ | ⟨p, Lt'⟩
                · rfl
                · simp [bd, v6_one_cons, mBump, mZero]
              have h_meas1 : bd .E0 Lt < bd .E0 ((1, b) :: Lt) ∨
                  (bd .E0 Lt = bd .E0 ((1, b) :: Lt) ∧ Lt.length < ((1, b) :: Lt).length) := by
                right; exact ⟨h_bd_eq, by simp⟩
              rcases call_ih .E0 Lt (encRightWith [(0, 1)] Z) h_meas1 hZ1
                with ⟨cfg_h, h_rh, h_halt⟩ | ⟨b1, M1, h_r1, h_post1⟩
              · exact Or.inl ⟨cfg_h, stepPlus_trans h_step1 h_rh, h_halt⟩
              · right
                refine ⟨(step_01_once b1 M1).1, (step_01_once b1 M1).2,
                  stepPlus_trans h_step1 (stepPlus_trans h_r1 (step_01_once_reaches b1 M1 Z hZ)),
                  cePost_step_01_once (by simp) b1 M1 h_post1.b1_ne ?_⟩
                rw [← h_bd_eq]
                exact h_post1.cost_le
            · rcases a2 with _ | a3
              · -- E0 on (2, b) :: Lt
                change CEResult .E0 ((2, b) :: Lt) Z
                have h_step1 := rule_E0_two b Lt Z hZ
                have hZ1 : (encRightWith [(0, 1)] Z).head = 1 := encRightWith_head [(0, 1)] Z hZ
                have h_bd_eq : bd .C0 Lt = bd .E0 ((2, b) :: Lt) := by
                  rcases Lt with _ | ⟨p, Lt'⟩
                  · rfl
                  · simp [bd, v6_two_cons, mBump, mZero]
                have h_meas1 : bd .C0 Lt < bd .E0 ((2, b) :: Lt) ∨
                    (bd .C0 Lt = bd .E0 ((2, b) :: Lt) ∧ Lt.length < ((2, b) :: Lt).length) := by
                  right; exact ⟨h_bd_eq, by simp⟩
                rcases call_ih .C0 Lt (encRightWith [(0, 1)] Z) h_meas1 hZ1
                  with ⟨cfg_h, h_rh, h_halt⟩ | ⟨b1, M1, h_r1, h_post1⟩
                · exact Or.inl ⟨cfg_h, stepPlus_trans h_step1 h_rh, h_halt⟩
                · right
                  refine ⟨(step_01_once b1 M1).1, (step_01_once b1 M1).2,
                    stepPlus_trans h_step1 (stepPlus_trans h_r1 (step_01_once_reaches b1 M1 Z hZ)),
                    cePost_step_01_once (by simp) b1 M1 h_post1.b1_ne ?_⟩
                  rw [← h_bd_eq]
                  exact h_post1.cost_le
              · -- E0 on (a3 + 3, b) :: Lt
                change CEResult .E0 ((a3 + 3, b) :: Lt) Z
                right
                refine ⟨.B_full, (0, 0) :: (a3, 0) :: Lt, rule_E0_add_three a3 b Lt Z hZ, ?_⟩
                refine ⟨?_, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), ?_⟩
                · simp [t3_cost, bd, v6_zero_cons, v6_add_three_cons, v6_cons_snd_irrel a3 b 0 Lt,
                    mZero, mBump]
                · intro _
                  right
                  refine ⟨0, (a3, 0) :: Lt, rfl, ?_⟩
                  intro a1' b1' lt' hm _
                  cases hm
                  exact ⟨rfl, b, rfl⟩

private theorem ce_reaches (tag : CETag) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) (hZ : Z.head =
  1) :
    CEResult tag L Z :=
  ce_reaches_aux (bd tag L) L.length tag L Z rfl rfl hZ

-- ============================================================================
-- Z_000 Exit Rules & Turnaround Theorem
-- ============================================================================

private theorem z000_exit_full (M R_tail : List (ℕ × ℕ)) :
    (cfg_B .B_full M (Z_000 R_tail)) [target_tm]⊢⁺ (cfg_M2 M ((1, 1) :: R_tail)) := by
  unfold cfg_B Z_000 cfg_M2
  simp only [applyView, encRight_d1_s1]
  execute 3

private theorem z000_exit_01 (M R_tail : List (ℕ × ℕ)) :
    (cfg_B .B_01 M (Z_000 R_tail)) [target_tm]⊢⁺ (cfg_M_C0 ((0, 0) :: M) (bumpN 3 R_tail)) := by
  unfold cfg_B Z_000 cfg_M_C0
  rw [applyView_tail_zero_one (bumpN 3 R_tail)]
  have h_ne : ensureNonEmpty (bumpN 3 R_tail) = bumpN 3 R_tail := by
    rcases h : bumpN 3 R_tail with _ | ⟨p, R'⟩
    · exact absurd h (bumpN_succ_ne_nil 2 R_tail)
    · rfl
  rw [h_ne, ← encRight_bumpN 3 R_tail, encLeft_d0_s0 M]
  simp only [applyView]
  execute 9

private theorem z000_exit_1 (M R_tail : List (ℕ × ℕ)) :
    (cfg_B .B_1 M (Z_000 R_tail)) [target_tm]⊢⁺ (cfg_M_C0 (bumpN 3 M) (bumpN 3 R_tail)) := by
  unfold cfg_B Z_000 cfg_M_C0
  rw [applyView_tail_zero_one (bumpN 3 R_tail)]
  have h_ne : ensureNonEmpty (bumpN 3 R_tail) = bumpN 3 R_tail := by
    rcases h : bumpN 3 R_tail with _ | ⟨p, R'⟩
    · exact absurd h (bumpN_succ_ne_nil 2 R_tail)
    · rfl
  rw [h_ne, ← encLeft_bumpN 3 M, ← encRight_bumpN 3 R_tail]
  simp only [applyView]
  execute 9

private theorem z000_turnaround (M R_tail : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CE .E0 M (Z_000 R_tail)) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases ce_reaches .E0 M (Z_000 R_tail) (Z_000_head R_tail) with ⟨cfg_h, h_rh, h_halt⟩ |
    ⟨b_out, M_out, h_rb, _⟩
  · exact ⟨cfg_h, h_rh, Or.inr h_halt⟩
  · cases b_out with
    | B_full =>
      exact ⟨cfg_M2 M_out ((1, 1) :: R_tail), stepPlus_trans h_rb (z000_exit_full M_out R_tail),
        Or.inl ⟨.M2, M_out, (1, 1) :: R_tail, rfl⟩⟩
    | B_01 =>
      exact
        ⟨cfg_M_C0 ((0, 0) :: M_out) (bumpN 3 R_tail),
          stepPlus_trans h_rb (z000_exit_01 M_out R_tail),
        Or.inl ⟨.M_C0, (0, 0) :: M_out, bumpN 3 R_tail, rfl⟩⟩
    | B_1 =>
      exact
        ⟨cfg_M_C0 (bumpN 3 M_out) (bumpN 3 R_tail), stepPlus_trans h_rb (z000_exit_1 M_out R_tail),
        Or.inl ⟨.M_C0, bumpN 3 M_out, bumpN 3 R_tail, rfl⟩⟩

-- ============================================================================
-- Mode Closure Lemmas
-- ============================================================================

private theorem mode_M_C0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_M_C0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  have h_cfg : cfg_M_C0 L R = cfg_CE .C0 L (encRight (ensureNonEmpty R)) := by
    unfold cfg_M_C0 cfg_CE
    rw [applyView_tail_zero_one R]
    rfl
  rw [h_cfg]
  have hZ : (encRight (ensureNonEmpty R)).head = 1 := encRight_ensureNonEmpty_head R
  rcases L with _ | ⟨⟨a, b⟩, Lt⟩
  · rcases rule_C0_nil (encRight (ensureNonEmpty R)) with ⟨cfg_h, h_rh, h_halt⟩
    exact ⟨cfg_h, h_rh, Or.inr h_halt⟩
  · rcases a with _ | a1
    · refine ⟨cfg_M_B01 (bumpHead Lt) R, ?_, Or.inl ⟨.M_B01, bumpHead Lt, R, rfl⟩⟩
      have h_out : cfg_M_B01 (bumpHead Lt) R = cfg_B .B_01 (bumpHead Lt) (encRight (ensureNonEmpty
        R)) := by
        unfold cfg_M_B01 cfg_B
        rw [applyView_tail_one_one R]
        rfl
      rw [h_out]
      exact rule_C0_zero b Lt (encRight (ensureNonEmpty R)) hZ
    · rcases a1 with _ | a2
      · refine
          ⟨cfg_M_E0 Lt ((2, 0) :: ensureNonEmpty R), ?_, Or.inl
            ⟨.M_E0, Lt, (2, 0) :: ensureNonEmpty R, rfl⟩⟩
        have h_out : cfg_M_E0 Lt ((2, 0) :: ensureNonEmpty R) =
            cfg_CE .E0 Lt (encRightWith [(2, 0)] (encRight (ensureNonEmpty R))) := by
          unfold cfg_M_E0 cfg_CE
          rw [applyView_tail_one ((2, 0) :: ensureNonEmpty R), ensureNonEmpty,
            encRightWith_eq_encRight]
          rfl
        rw [h_out]
        exact rule_C0_one b Lt (encRight (ensureNonEmpty R))
      · rcases a2 with _ | a3
        · refine
            ⟨cfg_M_C0 Lt ((2, 0) :: ensureNonEmpty R), ?_, Or.inl
              ⟨.M_C0, Lt, (2, 0) :: ensureNonEmpty R, rfl⟩⟩
          have h_out : cfg_M_C0 Lt ((2, 0) :: ensureNonEmpty R) =
              cfg_CE .C0 Lt (encRightWith [(2, 0)] (encRight (ensureNonEmpty R))) := by
            unfold cfg_M_C0 cfg_CE
            rw [applyView_tail_zero_one ((2, 0) :: ensureNonEmpty R), ensureNonEmpty,
              encRightWith_eq_encRight]
            rfl
          rw [h_out]
          exact rule_C0_two b Lt (encRight (ensureNonEmpty R))
        · refine ⟨cfg_M_E0 ((a3, 0) :: Lt) ((0, 0) :: (0, 0) :: ensureNonEmpty R), ?_,
            Or.inl ⟨.M_E0, (a3, 0) :: Lt, (0, 0) :: (0, 0) :: ensureNonEmpty R, rfl⟩⟩
          have h_out : cfg_M_E0 ((a3, 0) :: Lt) ((0, 0) :: (0, 0) :: ensureNonEmpty R) =
              cfg_CE .E0 ((a3, 0) :: Lt) (encRightWith [(0, 0),
                (0, 0)] (encRight (ensureNonEmpty R))) := by
            unfold cfg_M_E0 cfg_CE
            rw [applyView_tail_one ((0, 0) :: (0, 0) :: ensureNonEmpty R), ensureNonEmpty,
              encRightWith_eq_encRight]
            rfl
          rw [h_out]
          exact rule_C0_add_three a3 b Lt (encRight (ensureNonEmpty R))

private theorem mode_M_E0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_M_E0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  have h_cfg : cfg_M_E0 L R = cfg_CE .E0 L (encRight (ensureNonEmpty R)) := by
    unfold cfg_M_E0 cfg_CE
    rw [applyView_tail_one R]
    rfl
  rw [h_cfg]
  have hZ : (encRight (ensureNonEmpty R)).head = 1 := encRight_ensureNonEmpty_head R
  rcases L with _ | ⟨⟨a, b⟩, Lt⟩
  · refine ⟨cfg_M_Bf [] R, ?_, Or.inl ⟨.M_Bf, [], R, rfl⟩⟩
    have h_out : cfg_M_Bf [] R = cfg_B .B_full [] (encRight (ensureNonEmpty R)) := by
      unfold cfg_M_Bf cfg_B
      rw [applyView_tail_one R]
      rfl
    rw [h_out]
    exact rule_E0_nil (encRight (ensureNonEmpty R)) hZ
  · rcases a with _ | a1
    · rcases Lt with _ | ⟨⟨a2, b2⟩, Lt'⟩
      · refine ⟨cfg_M_B01 [(0, 0)] R, ?_, Or.inl ⟨.M_B01, [(0, 0)], R, rfl⟩⟩
        have h_out : cfg_M_B01 [(0, 0)] R = cfg_B .B_01 [(0, 0)] (encRight (ensureNonEmpty R)) := by
          unfold cfg_M_B01 cfg_B
          rw [applyView_tail_one_one R]
          rfl
        rw [h_out]
        exact rule_E0_zero_nil b (encRight (ensureNonEmpty R)) hZ
      · refine ⟨cfg_M_C0 ((a2 + 1, b2) :: Lt') R, ?_, Or.inl ⟨.M_C0, (a2 + 1, b2) :: Lt', R, rfl⟩⟩
        have h_out : cfg_M_C0 ((a2 + 1, b2) :: Lt') R = cfg_CE .C0 ((a2 + 1,
          b2) :: Lt') (encRight (ensureNonEmpty R)) := by
          unfold cfg_M_C0 cfg_CE
          rw [applyView_tail_zero_one R]
          rfl
        rw [h_out]
        exact rule_E0_zero_cons b a2 b2 Lt' (encRight (ensureNonEmpty R)) hZ
    · rcases a1 with _ | a2
      · refine
          ⟨cfg_M_E0 Lt ((0, 1) :: ensureNonEmpty R), ?_, Or.inl
            ⟨.M_E0, Lt, (0, 1) :: ensureNonEmpty R, rfl⟩⟩
        have h_out : cfg_M_E0 Lt ((0, 1) :: ensureNonEmpty R) =
            cfg_CE .E0 Lt (encRightWith [(0, 1)] (encRight (ensureNonEmpty R))) := by
          unfold cfg_M_E0 cfg_CE
          rw [applyView_tail_one ((0, 1) :: ensureNonEmpty R), ensureNonEmpty,
            encRightWith_eq_encRight]
          rfl
        rw [h_out]
        exact rule_E0_one b Lt (encRight (ensureNonEmpty R)) hZ
      · rcases a2 with _ | a3
        · refine
            ⟨cfg_M_C0 Lt ((0, 1) :: ensureNonEmpty R), ?_, Or.inl
              ⟨.M_C0, Lt, (0, 1) :: ensureNonEmpty R, rfl⟩⟩
          have h_out : cfg_M_C0 Lt ((0, 1) :: ensureNonEmpty R) =
              cfg_CE .C0 Lt (encRightWith [(0, 1)] (encRight (ensureNonEmpty R))) := by
            unfold cfg_M_C0 cfg_CE
            rw [applyView_tail_zero_one ((0, 1) :: ensureNonEmpty R), ensureNonEmpty,
              encRightWith_eq_encRight]
            rfl
          rw [h_out]
          exact rule_E0_two b Lt (encRight (ensureNonEmpty R)) hZ
        · refine
            ⟨cfg_M_Bf ((0, 0) :: (a3, 0) :: Lt) R, ?_, Or.inl
              ⟨.M_Bf, (0, 0) :: (a3, 0) :: Lt, R, rfl⟩⟩
          have h_out : cfg_M_Bf ((0, 0) :: (a3, 0) :: Lt) R =
              cfg_B .B_full ((0, 0) :: (a3, 0) :: Lt) (encRight (ensureNonEmpty R)) := by
            unfold cfg_M_Bf cfg_B
            rw [applyView_tail_one R]
            rfl
          rw [h_out]
          exact rule_E0_add_three a3 b Lt (encRight (ensureNonEmpty R)) hZ

private theorem mode_M_Bf_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_M_Bf L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨d, b⟩, R_tail⟩
  · refine ⟨cfg_M2 L [(1, 0)], ?_, Or.inl ⟨.M2, L, [(1, 0)], rfl⟩⟩
    unfold cfg_M_Bf cfg_M2
    simp only [applyView, encRight_nil, encRight_singleton_d1]
    execute 3
  · rcases d with _ | d1
    · rcases R_tail with _ | ⟨p, R2⟩
      · refine ⟨cfg_M2 L [(1, 0)], ?_, Or.inl ⟨.M2, L, [(1, 0)], rfl⟩⟩
        unfold cfg_M_Bf cfg_M2
        rw [encRight_singleton_d0 b, encRight_singleton_d1 0]
        simp only [applyView]
        execute 3
      · rcases mod2_cases b with hb | hb
        · refine ⟨cfg_M2 L (bumpN 2 (p :: R2)), ?_, Or.inl ⟨.M2, L, bumpN 2 (p :: R2), rfl⟩⟩
          unfold cfg_M_Bf cfg_M2
          rw [encRight_mod2 0 b (p :: R2), hb, encRight_d0_s0 (p :: R2),
              bumpN_succ, bumpN_succ, bumpN_zero, ← encRight_cons_one (bumpHead (p :: R2)),
                ← encRight_cons_one (p :: R2)]
          have h_hd := listblank_eq_one_cons_tail (audit_encRight_head p.1 p.2 R2)
          rw [h_hd]
          simp only [applyView]
          execute 3
        · refine ⟨cfg_M2 L ((1, 0) :: p :: R2), ?_, Or.inl ⟨.M2, L, (1, 0) :: p :: R2, rfl⟩⟩
          unfold cfg_M_Bf cfg_M2
          rw [encRight_mod2 0 b (p :: R2), hb, encRight_d0_s1 (p :: R2), encRight_d1_s0 (p :: R2)]
          have h_hd := listblank_eq_one_cons_tail (audit_encRight_head p.1 p.2 R2)
          rw [h_hd]
          simp only [applyView]
          execute 3
    · rcases d1 with _ | d2
      · rcases R_tail with _ | ⟨p, R2⟩
        · refine ⟨cfg_M_C0 (bumpN 2 L) [(2, 0)], ?_, Or.inl ⟨.M_C0, bumpN 2 L, [(2, 0)], rfl⟩⟩
          unfold cfg_M_Bf cfg_M_C0
          rw [encRight_singleton_d1 b, encRight_singleton_d2 0, bumpN_succ, bumpN_succ, bumpN_zero,
              ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
          simp only [applyView]
          execute 9
        · rcases mod2_cases b with hb | hb
          · refine ⟨cfg_M_B01 (bumpN 2 L) (p :: R2), ?_, Or.inl ⟨.M_B01, bumpN 2 L, p :: R2, rfl⟩⟩
            unfold cfg_M_Bf cfg_M_B01
            rw [encRight_mod2 1 b (p :: R2), hb, encRight_d1_s0 (p :: R2),
              applyView_tail_one_one (p :: R2), ensureNonEmpty,
                bumpN_succ, bumpN_succ, bumpN_zero, ← encLeft_cons_one (bumpHead L),
                  ← encLeft_cons_one L]
            have h_hd := listblank_eq_one_cons_tail (audit_encRight_head p.1 p.2 R2)
            rw [h_hd]
            simp only [applyView]
            execute 8
          · refine
              ⟨cfg_M_Bf ((0, 0) :: bumpN 2 L) (p :: R2), ?_, Or.inl
                ⟨.M_Bf, (0, 0) :: bumpN 2 L, p :: R2, rfl⟩⟩
            unfold cfg_M_Bf
            rw [encRight_mod2 1 b (p :: R2), hb, encRight_d1_s1 (p :: R2),
              applyView_tail_one (p :: R2), ensureNonEmpty,
                encLeft_d0_s0 (bumpN 2 L), bumpN_succ, bumpN_succ, bumpN_zero,
                  ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
            have h_hd := listblank_eq_one_cons_tail (audit_encRight_head p.1 p.2 R2)
            rw [h_hd]
            simp only [applyView]
            execute 4
      · rcases d2 with _ | d3
        · rcases R_tail with _ | ⟨p, R2⟩
          · refine ⟨cfg_M_E0 (bumpN 2 L) [], ?_, Or.inl ⟨.M_E0, bumpN 2 L, [], rfl⟩⟩
            unfold cfg_M_Bf cfg_M_E0
            rw [encRight_singleton_d2 b, bumpN_succ, bumpN_succ, bumpN_zero,
                ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
            simp only [applyView, encRight_nil]
            execute 5
          · rcases mod2_cases b with hb | hb
            · refine
                ⟨cfg_M_E0 (bumpN 2 L) ((0, 1) :: p :: R2), ?_, Or.inl
                  ⟨.M_E0, bumpN 2 L, (0, 1) :: p :: R2, rfl⟩⟩
              unfold cfg_M_Bf cfg_M_E0
              rw [encRight_mod2 2 b (p :: R2), hb, encRight_d2_s0 (p :: R2),
                encRight_d0_s1 (p :: R2),
                  bumpN_succ, bumpN_succ, bumpN_zero, ← encLeft_cons_one (bumpHead L),
                    ← encLeft_cons_one L]
              simp only [applyView]
              execute 5
            · have h_enter : (cfg_M_Bf L ((2,
                b) :: p :: R2)) [target_tm]⊢⁺ (cfg_CE .E0 (bumpN 2 L) (Z_000 (p :: R2))) := by
                unfold cfg_M_Bf cfg_CE Z_000
                rw [encRight_mod2 2 b (p :: R2), hb, encRight_d2_s1 (p :: R2),
                    bumpN_succ, bumpN_succ, bumpN_zero, ← encLeft_cons_one (bumpHead L),
                      ← encLeft_cons_one L]
                simp only [applyView]
                execute 5
              rcases z000_turnaround (bumpN 2 L) (p :: R2) with ⟨cfg', h_turn, h_res⟩
              exact ⟨cfg', stepPlus_trans h_enter h_turn, h_res⟩
        · refine ⟨cfg_M_E0 (bumpN 2 L) ((0, 0) :: (d3, b) :: R_tail), ?_,
            Or.inl ⟨.M_E0, bumpN 2 L, (0, 0) :: (d3, b) :: R_tail, rfl⟩⟩
          unfold cfg_M_Bf cfg_M_E0
          rw [encRight_succ (d3 + 2) b R_tail, encRight_succ (d3 + 1) b R_tail,
            encRight_succ d3 b R_tail,
              encRight_d0_s0 ((d3, b) :: R_tail),
              bumpN_succ, bumpN_succ, bumpN_zero, ← encLeft_cons_one (bumpHead L),
                ← encLeft_cons_one L]
          have h_hd := listblank_eq_one_cons_tail (audit_encRight_head d3 b R_tail)
          rw [h_hd]
          simp only [applyView]
          execute 5

private theorem mode_M_B01_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_M_B01 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨d, b⟩, R_tail⟩
  · refine ⟨cfg_M_C0 ((0, 0) :: L) [(2, 0)], ?_, Or.inl ⟨.M_C0, (0, 0) :: L, [(2, 0)], rfl⟩⟩
    unfold cfg_M_B01 cfg_M_C0
    rw [encLeft_d0_s0 L, encRight_singleton_d2 0]
    simp only [applyView, encRight_nil]
    execute 9
  · rcases d with _ | d1
    · rcases R_tail with _ | ⟨p, R2⟩
      · refine ⟨cfg_M_C0 ((0, 0) :: L) [(2, 0)], ?_, Or.inl ⟨.M_C0, (0, 0) :: L, [(2, 0)], rfl⟩⟩
        unfold cfg_M_B01 cfg_M_C0
        rw [encRight_singleton_d0 b, encRight_singleton_d2 0, encLeft_d0_s0 L]
        simp only [applyView]
        execute 9
      · rcases mod2_cases b with hb | hb
        · refine ⟨cfg_M_B01 ((0, 0) :: L) (p :: R2), ?_, Or.inl ⟨.M_B01, (0, 0) :: L, p :: R2, rfl⟩⟩
          unfold cfg_M_B01
          rw [encRight_mod2 0 b (p :: R2), hb, encRight_d0_s0 (p :: R2),
            applyView_tail_one_one (p :: R2), ensureNonEmpty, encLeft_d0_s0 L]
          have h_hd := listblank_eq_one_cons_tail (audit_encRight_head p.1 p.2 R2)
          rw [h_hd]
          simp only [applyView]
          execute 8
        · refine
            ⟨cfg_M_Bf ((0, 0) :: (0, 0) :: L) (p :: R2), ?_, Or.inl
              ⟨.M_Bf, (0, 0) :: (0, 0) :: L, p :: R2, rfl⟩⟩
          unfold cfg_M_B01 cfg_M_Bf
          rw [encRight_mod2 0 b (p :: R2), hb, encRight_d0_s1 (p :: R2),
            applyView_tail_one (p :: R2), ensureNonEmpty,
              encLeft_d0_s0 ((0, 0) :: L), encLeft_d0_s0 L]
          have h_hd := listblank_eq_one_cons_tail (audit_encRight_head p.1 p.2 R2)
          rw [h_hd]
          simp only [applyView]
          execute 4
    · rcases d1 with _ | d2
      · rcases R_tail with _ | ⟨p, R2⟩
        · refine ⟨cfg_M_E0 ((0, 0) :: L) [], ?_, Or.inl ⟨.M_E0, (0, 0) :: L, [], rfl⟩⟩
          unfold cfg_M_B01 cfg_M_E0
          rw [encRight_singleton_d1 b, encLeft_d0_s0 L]
          simp only [applyView, encRight_nil]
          execute 5
        · rcases mod2_cases b with hb | hb
          · refine
              ⟨cfg_M_E0 ((0, 0) :: L) ((0, 1) :: p :: R2), ?_, Or.inl
                ⟨.M_E0, (0, 0) :: L, (0, 1) :: p :: R2, rfl⟩⟩
            unfold cfg_M_B01 cfg_M_E0
            rw [encRight_mod2 1 b (p :: R2), hb, encRight_d1_s0 (p :: R2), encRight_d0_s1 (p :: R2),
              encLeft_d0_s0 L]
            simp only [applyView]
            execute 5
          · have h_enter : (cfg_M_B01 L ((1, b) :: p :: R2)) [target_tm]⊢⁺ (cfg_CE .E0 ((0,
              0) :: L) (Z_000 (p :: R2))) := by
              unfold cfg_M_B01 cfg_CE Z_000
              rw [encRight_mod2 1 b (p :: R2), hb, encRight_d1_s1 (p :: R2), encLeft_d0_s0 L]
              simp only [applyView]
              execute 5
            rcases z000_turnaround ((0, 0) :: L) (p :: R2) with ⟨cfg', h_turn, h_res⟩
            exact ⟨cfg', stepPlus_trans h_enter h_turn, h_res⟩
      · refine ⟨cfg_M_E0 ((0, 0) :: L) ((0, 0) :: (d2, b) :: R_tail), ?_,
          Or.inl ⟨.M_E0, (0, 0) :: L, (0, 0) :: (d2, b) :: R_tail, rfl⟩⟩
        unfold cfg_M_B01 cfg_M_E0
        rw [encRight_succ (d2 + 1) b R_tail, encRight_succ d2 b R_tail,
          encRight_d0_s0 ((d2, b) :: R_tail), encLeft_d0_s0 L]
        have h_hd := listblank_eq_one_cons_tail (audit_encRight_head d2 b R_tail)
        rw [h_hd]
        simp only [applyView]
        execute 5

private def cfg_M2_zero (L R_sub : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> encLeft L, (0 : Fin 2) >> encRight R_sub⟩⟩

private theorem m2_zero_sep_closed (L R_sub : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_M2_zero L R_sub) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  unfold cfg_M2_zero
  rcases L with _ | ⟨⟨a, b⟩, Lt⟩
  · refine ⟨cfg_M_C0 [] (bumpN 3 R_sub), ?_, Or.inl ⟨.M_C0, [], bumpN 3 R_sub, rfl⟩⟩
    unfold cfg_M_C0
    rw [applyView_tail_zero_one (bumpN 3 R_sub)]
    have h_ne : ensureNonEmpty (bumpN 3 R_sub) = bumpN 3 R_sub := by
      rcases h : bumpN 3 R_sub with _ | ⟨p, R'⟩
      · exact absurd h (bumpN_succ_ne_nil 2 R_sub)
      · rfl
    rw [h_ne, ← encRight_bumpN 3 R_sub]
    simp only [applyView]
    execute 5
  · rcases a with _ | a1
    · refine ⟨cfg_M_B01 Lt (bumpN 3 R_sub), ?_, Or.inl ⟨.M_B01, Lt, bumpN 3 R_sub, rfl⟩⟩
      unfold cfg_M_B01
      rw [encLeft_mod1 0 b Lt, encLeft_d0_s0 Lt, applyView_tail_one_one (bumpN 3 R_sub)]
      have h_ne : ensureNonEmpty (bumpN 3 R_sub) = bumpN 3 R_sub := by
        rcases h : bumpN 3 R_sub with _ | ⟨p, R'⟩
        · exact absurd h (bumpN_succ_ne_nil 2 R_sub)
        · rfl
      rw [h_ne, ← encRight_bumpN 3 R_sub]
      simp only [applyView]
      execute 7
    · rcases a1 with _ | a2
      · refine ⟨cfg_M_E0 ((1, 0) :: Lt) ((0, 0) :: bumpHead R_sub), ?_,
          Or.inl ⟨.M_E0, (1, 0) :: Lt, (0, 0) :: bumpHead R_sub, rfl⟩⟩
        unfold cfg_M_E0
        rw [encLeft_mod1 1 b Lt, encLeft_d1_s0 Lt, applyView_tail_one ((0, 0) :: bumpHead R_sub),
            ensureNonEmpty, encRight_d0_s0 (bumpHead R_sub), ← encRight_cons_one R_sub]
        simp only [applyView]
        execute 12
      · rcases a2 with _ | a3
        · refine
            ⟨cfg_M_Bf ((0, 0) :: Lt) (bumpN 4 R_sub), ?_, Or.inl
              ⟨.M_Bf, (0, 0) :: Lt, bumpN 4 R_sub, rfl⟩⟩
          unfold cfg_M_Bf
          rw [encLeft_mod1 2 b Lt, encLeft_d2_s0 Lt, encLeft_d0_s0 Lt,
            applyView_tail_one (bumpN 4 R_sub)]
          have h_ne : ensureNonEmpty (bumpN 4 R_sub) = bumpN 4 R_sub := by
            rcases h : bumpN 4 R_sub with _ | ⟨p, R'⟩
            · exact absurd h (bumpN_succ_ne_nil 3 R_sub)
            · rfl
          rw [h_ne, ← encRight_bumpN 4 R_sub]
          simp only [applyView]
          execute 7
        · refine
            ⟨cfg_M2 ((a3, 0) :: Lt) (bumpN 5 R_sub), ?_, Or.inl
              ⟨.M2, (a3, 0) :: Lt, bumpN 5 R_sub, rfl⟩⟩
          unfold cfg_M2
          rw [encLeft_mod1 (a3 + 3) b Lt, encLeft_succ (a3 + 2) 0 Lt, encLeft_succ (a3 + 1) 0 Lt,
            encLeft_succ a3 0 Lt, encLeft_run_s0 a3 Lt]
          have h_r : (encRight (bumpN 5 R_sub)).tail =
              (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R_sub := by
            rw [← encRight_bumpN 5 R_sub]
            normalize
          simp only [applyView, listblank_append_nil]
          rw [h_r]
          execute 7

private theorem mode_M2_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_M2 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨d, b⟩, R_tail⟩
  · have h_eq : cfg_M2 L [] = cfg_M2_zero L [] := by
      unfold cfg_M2 cfg_M2_zero
      simp only [applyView, encRight_nil, listblank_append_cons, listblank_append_nil, default_tail,
        zero_cons_default]
    rw [h_eq]; exact m2_zero_sep_closed L []
  · rcases d with _ | d1
    · rcases R_tail with _ | ⟨p, R2⟩
      · have h_eq : cfg_M2 L [(0, b)] = cfg_M2_zero L [] := by
          unfold cfg_M2 cfg_M2_zero
          rw [encRight_singleton_d0 b]
          simp only [applyView, encRight_nil, listblank_append_cons, listblank_append_nil,
            Turing.ListBlank.tail_cons, zero_cons_default]
        rw [h_eq]; exact m2_zero_sep_closed L []
      · rcases mod2_cases b with hb | hb
        · have h_eq : cfg_M2 L ((0, b) :: p :: R2) = cfg_M2_zero L (p :: R2) := by
            unfold cfg_M2 cfg_M2_zero
            rw [encRight_mod2 0 b (p :: R2), hb, encRight_d0_s0 (p :: R2)]
            simp only [applyView, listblank_append_cons, listblank_append_nil,
              Turing.ListBlank.tail_cons]
          rw [h_eq]; exact m2_zero_sep_closed L (p :: R2)
        · refine ⟨cfg_M_C0 (bumpN 3 L) (p :: R2), ?_, Or.inl ⟨.M_C0, bumpN 3 L, p :: R2, rfl⟩⟩
          unfold cfg_M2 cfg_M_C0
          rw [encRight_mod2 0 b (p :: R2), hb, encRight_d0_s1 (p :: R2),
            applyView_tail_zero_one (p :: R2), ensureNonEmpty,
              ← encLeft_bumpN 3 L]
          simp only [applyView]
          execute 1
    · have h_eq : cfg_M2 L ((d1 + 1, b) :: R_tail) = cfg_M_Bf (bumpHead L) ((d1, b) :: R_tail) := by
        unfold cfg_M2 cfg_M_Bf
        rw [encRight_succ d1 b R_tail, applyView_tail_one ((d1, b) :: R_tail), ensureNonEmpty,
          ← encLeft_cons_one L]
        simp only [applyView, listblank_append_cons, listblank_append_nil,
          Turing.ListBlank.tail_cons]
      rw [h_eq]
      exact mode_M_Bf_closed (bumpHead L) ((d1, b) :: R_tail)

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | M2 => exact mode_M2_closed L R
  | M_C0 => exact mode_M_C0_closed L R
  | M_E0 => exact mode_M_E0_closed L R
  | M_Bf => exact mode_M_Bf_closed L R
  | M_B01 => exact mode_M_B01_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.M_E0, [(0, 0)], [(0, 0), (0, 0), (2, 0)], ?_, by decide, ⟨(2, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg, id]
  rw [init_nil]
  unfold cfg_M_E0
  rw [encLeft_d0_s0 [], encLeft_nil, encRight_d0_s0 [(0, 0), (2, 0)], encRight_d0_s0 [(2, 0)],
    encRight_singleton_d2 0]
  simp only [applyView]
  execute 43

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
  refine Or.inl ⟨.M_E0, .M_C0, (0, 0), fun p => (p.1 + 1, p.2), id, fun _ => le_rfl, ?_⟩
  intro z L R
  rcases z with ⟨a, b⟩
  dsimp only [evalStackCfg, id]
  have h_in : cfg_M_E0 ((0, 0) :: (a, b) :: L) R =
      cfg_CE .E0 ((0, 0) :: (a, b) :: L) (encRight (ensureNonEmpty R)) := by
    unfold cfg_M_E0 cfg_CE
    rw [applyView_tail_one R]
    rfl
  have h_out : cfg_M_C0 ((a + 1, b) :: L) R =
      cfg_CE .C0 ((a + 1, b) :: L) (encRight (ensureNonEmpty R)) := by
    unfold cfg_M_C0 cfg_CE
    rw [applyView_tail_zero_one R]
    rfl
  rw [h_in, h_out]
  exact rule_E0_zero_cons 0 a b L (encRight (ensureNonEmpty R)) (encRight_ensureNonEmpty_head R)

-- ============================================================================
-- Non-Surjectivity & Valid Stack Modes Audits
-- ============================================================================

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod1, encLeft_run_s0] at h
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

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encRight_run_s0] at h
      rcases d with _ | d'
      · rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.head) h
          normalize_at h1
          rw [audit_encRight_head d' b' R''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction
    · rw [hb1, encRight_run_s1] at h
      rcases d with _ | d'
      · rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
          normalize_at h1
          rw [audit_encRight_head d' b' R''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction

private theorem valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | M2 => exact ⟨B, .id [1, 1], .tail [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | M_C0 => exact ⟨C, .id [], .tail [0, 1], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | M_E0 => exact ⟨E, .id [], .tail [1], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | M_Bf => exact ⟨B, .id [1], .tail [1], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | M_B01 => exact ⟨B, .id [0], .tail [1, 1], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

-- ============================================================================
-- Multi-Step Contractions, Return-Mode Non-Halting Closures & ValidStack705
-- ============================================================================

private def push20_705 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | k + 1, L => (2, 0) :: push20_705 k L

private def push10_705 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | k + 1, L => (1, 0) :: push10_705 k L

private def push01_705 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, R => R
  | k + 1, R => (0, 1) :: push01_705 k R

private def push00_705 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, S => S
  | k + 1, S => (0, 0) :: push00_705 k S

private theorem push20_705_succ_right (k : ℕ) (R : List (ℕ × ℕ)) :
    push20_705 k ((2, 0) :: R) = (2, 0) :: push20_705 k R := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [push20_705, ih]

private theorem push01_705_succ_right (k : ℕ) (R : List (ℕ × ℕ)) :
    push01_705 k ((0, 1) :: R) = (0, 1) :: push01_705 k R := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [push01_705, ih]

private theorem push00_705_succ_right (k : ℕ) (S : List (ℕ × ℕ)) :
    push00_705 k ((0, 0) :: S) = (0, 0) :: push00_705 k S := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [push00_705, ih]

private theorem step_M_C0_two (b : ℕ) (Lt R : List (ℕ × ℕ)) :
    (cfg_M_C0 ((2, b) :: Lt) R) [target_tm]⊢⁺ cfg_M_C0 Lt ((2, 0) :: ensureNonEmpty R) := by
  have h_in : cfg_M_C0 ((2, b) :: Lt) R = cfg_CE .C0 ((2,
    b) :: Lt) (encRight (ensureNonEmpty R)) := by
    unfold cfg_M_C0 cfg_CE
    rw [applyView_tail_zero_one R]
    rfl
  have h_out : cfg_M_C0 Lt ((2, 0) :: ensureNonEmpty R) =
      cfg_CE .C0 Lt (encRightWith [(2, 0)] (encRight (ensureNonEmpty R))) := by
    unfold cfg_M_C0 cfg_CE
    rw [applyView_tail_zero_one ((2, 0) :: ensureNonEmpty R), ensureNonEmpty,
      encRightWith_eq_encRight]
    rfl
  rw [h_in, h_out]
  exact rule_C0_two b Lt (encRight (ensureNonEmpty R))

private theorem ensureNonEmpty_cons (p : ℕ × ℕ) (R : List (ℕ × ℕ)) :
    ensureNonEmpty (p :: R) = p :: R := rfl

private theorem drain_M_C0_twos (k : ℕ) : ∀ (L R : List (ℕ × ℕ)),
    (cfg_M_C0 (push20_705 (k + 1) L) R) [target_tm]⊢⁺
    cfg_M_C0 L (push20_705 (k + 1) (ensureNonEmpty R)) := by
  induction k with
  | zero =>
    intro L R
    simp only [push20_705]
    exact step_M_C0_two 0 L R
  | succ k ih =>
    intro L R
    simp only [push20_705]
    have h1 := step_M_C0_two 0 (push20_705 (k + 1) L) R
    have h2 := ih L ((2, 0) :: ensureNonEmpty R)
    rw [ensureNonEmpty_cons, push20_705_succ_right (k + 1) (ensureNonEmpty R)] at h2
    exact stepPlus_trans h1 h2

private theorem step_M_E0_one (b : ℕ) (Lt R : List (ℕ × ℕ)) :
    (cfg_M_E0 ((1, b) :: Lt) R) [target_tm]⊢⁺ cfg_M_E0 Lt ((0, 1) :: ensureNonEmpty R) := by
  have h_in : cfg_M_E0 ((1, b) :: Lt) R = cfg_CE .E0 ((1,
    b) :: Lt) (encRight (ensureNonEmpty R)) := by
    unfold cfg_M_E0 cfg_CE
    rw [applyView_tail_one R]
    rfl
  have h_out : cfg_M_E0 Lt ((0, 1) :: ensureNonEmpty R) =
      cfg_CE .E0 Lt (encRightWith [(0, 1)] (encRight (ensureNonEmpty R))) := by
    unfold cfg_M_E0 cfg_CE
    rw [applyView_tail_one ((0, 1) :: ensureNonEmpty R), ensureNonEmpty, encRightWith_eq_encRight]
    rfl
  rw [h_in, h_out]
  exact rule_E0_one b Lt (encRight (ensureNonEmpty R)) (encRight_ensureNonEmpty_head R)

private theorem drain_M_E0_ones (k : ℕ) : ∀ (L R : List (ℕ × ℕ)),
    (cfg_M_E0 (push10_705 (k + 1) L) R) [target_tm]⊢⁺
    cfg_M_E0 L (push01_705 (k + 1) (ensureNonEmpty R)) := by
  induction k with
  | zero =>
    intro L R
    simp only [push10_705, push01_705]
    exact step_M_E0_one 0 L R
  | succ k ih =>
    intro L R
    simp only [push10_705]
    have h1 := step_M_E0_one 0 (push10_705 (k + 1) L) R
    have h2 := ih L ((0, 1) :: ensureNonEmpty R)
    rw [ensureNonEmpty_cons, push01_705_succ_right (k + 1) (ensureNonEmpty R)] at h2
    exact stepPlus_trans h1 h2

private theorem step_M_B01_zero_s0 (L : List (ℕ × ℕ)) (p : ℕ × ℕ) (R2 : List (ℕ × ℕ)) :
    (cfg_M_B01 L ((0, 0) :: p :: R2)) [target_tm]⊢⁺ cfg_M_B01 ((0, 0) :: L) (p :: R2) := by
  unfold cfg_M_B01
  rw [encRight_d0_s0 (p :: R2), applyView_tail_one_one (p :: R2), ensureNonEmpty, encLeft_d0_s0 L]
  have h_hd := listblank_eq_one_cons_tail (audit_encRight_head p.1 p.2 R2)
  rw [h_hd]
  simp only [applyView]
  execute 8

private theorem drain_M_B01_zeros (k : ℕ) : ∀ (L : List (ℕ × ℕ)) (p : ℕ × ℕ) (R2 : List (ℕ × ℕ)),
    (cfg_M_B01 L (push00_705 (k + 1) (p :: R2))) [target_tm]⊢⁺
    cfg_M_B01 (push00_705 (k + 1) L) (p :: R2) := by
  induction k with
  | zero =>
    intro L p R2
    simp only [push00_705]
    exact step_M_B01_zero_s0 L p R2
  | succ k ih =>
    intro L p R2
    have h1 : push00_705 (k + 1 + 1) (p :: R2) = (0, 0) :: (0, 0) :: push00_705 k (p :: R2) := rfl
    rw [h1]
    have hstep1 := step_M_B01_zero_s0 L (0, 0) (push00_705 k (p :: R2))
    have hstep2 := ih ((0, 0) :: L) p R2
    rw [push00_705_succ_right (k + 1) L] at hstep2
    exact stepPlus_trans hstep1 hstep2

private theorem mode_M_E0_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_M_E0 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  have h_cfg : cfg_M_E0 L R = cfg_CE .E0 L (encRight (ensureNonEmpty R)) := by
    unfold cfg_M_E0 cfg_CE
    rw [applyView_tail_one R]
    rfl
  rw [h_cfg]
  have hZ : (encRight (ensureNonEmpty R)).head = 1 := encRight_ensureNonEmpty_head R
  rcases L with _ | ⟨⟨_ | _ | _ | a3, b⟩, Lt⟩
  · refine ⟨cfg_M_Bf [] R, ?_, ⟨.M_Bf, [], R, rfl⟩⟩
    have h_out : cfg_M_Bf [] R = cfg_B .B_full [] (encRight (ensureNonEmpty R)) := by
      unfold cfg_M_Bf cfg_B
      rw [applyView_tail_one R]
      rfl
    rw [h_out]
    exact rule_E0_nil (encRight (ensureNonEmpty R)) hZ
  · rcases Lt with _ | ⟨⟨a2, b2⟩, Lt'⟩
    · refine ⟨cfg_M_B01 [(0, 0)] R, ?_, ⟨.M_B01, [(0, 0)], R, rfl⟩⟩
      have h_out : cfg_M_B01 [(0, 0)] R = cfg_B .B_01 [(0, 0)] (encRight (ensureNonEmpty R)) := by
        unfold cfg_M_B01 cfg_B
        rw [applyView_tail_one_one R]
        rfl
      rw [h_out]
      exact rule_E0_zero_nil b (encRight (ensureNonEmpty R)) hZ
    · refine ⟨cfg_M_C0 ((a2 + 1, b2) :: Lt') R, ?_, ⟨.M_C0, (a2 + 1, b2) :: Lt', R, rfl⟩⟩
      have h_out : cfg_M_C0 ((a2 + 1, b2) :: Lt') R =
          cfg_CE .C0 ((a2 + 1, b2) :: Lt') (encRight (ensureNonEmpty R)) := by
        unfold cfg_M_C0 cfg_CE
        rw [applyView_tail_zero_one R]
        rfl
      rw [h_out]
      exact rule_E0_zero_cons b a2 b2 Lt' (encRight (ensureNonEmpty R)) hZ
  · refine
      ⟨cfg_M_E0 Lt ((0, 1) :: ensureNonEmpty R), ?_, ⟨.M_E0, Lt, (0, 1) :: ensureNonEmpty R, rfl⟩⟩
    have h_out : cfg_M_E0 Lt ((0, 1) :: ensureNonEmpty R) =
        cfg_CE .E0 Lt (encRightWith [(0, 1)] (encRight (ensureNonEmpty R))) := by
      unfold cfg_M_E0 cfg_CE
      rw [applyView_tail_one ((0, 1) :: ensureNonEmpty R), ensureNonEmpty, encRightWith_eq_encRight]
      rfl
    rw [h_out]
    exact rule_E0_one b Lt (encRight (ensureNonEmpty R)) hZ
  · refine
      ⟨cfg_M_C0 Lt ((0, 1) :: ensureNonEmpty R), ?_, ⟨.M_C0, Lt, (0, 1) :: ensureNonEmpty R, rfl⟩⟩
    have h_out : cfg_M_C0 Lt ((0, 1) :: ensureNonEmpty R) =
        cfg_CE .C0 Lt (encRightWith [(0, 1)] (encRight (ensureNonEmpty R))) := by
      unfold cfg_M_C0 cfg_CE
      rw [applyView_tail_zero_one ((0, 1) :: ensureNonEmpty R), ensureNonEmpty,
        encRightWith_eq_encRight]
      rfl
    rw [h_out]
    exact rule_E0_two b Lt (encRight (ensureNonEmpty R)) hZ
  · refine ⟨cfg_M_Bf ((0, 0) :: (a3, 0) :: Lt) R, ?_, ⟨.M_Bf, (0, 0) :: (a3, 0) :: Lt, R, rfl⟩⟩
    have h_out : cfg_M_Bf ((0, 0) :: (a3, 0) :: Lt) R =
        cfg_B .B_full ((0, 0) :: (a3, 0) :: Lt) (encRight (ensureNonEmpty R)) := by
      unfold cfg_M_Bf cfg_B
      rw [applyView_tail_one R]
      rfl
    rw [h_out]
    exact rule_E0_add_three a3 b Lt (encRight (ensureNonEmpty R)) hZ

private theorem mode_M_C0_safe_nonhalting (L R : List (ℕ × ℕ)) (hL : L ≠ []) :
    ∃ cfg', ((cfg_M_C0 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  have h_cfg : cfg_M_C0 L R = cfg_CE .C0 L (encRight (ensureNonEmpty R)) := by
    unfold cfg_M_C0 cfg_CE
    rw [applyView_tail_zero_one R]
    rfl
  rw [h_cfg]
  have hZ : (encRight (ensureNonEmpty R)).head = 1 := encRight_ensureNonEmpty_head R
  rcases L with _ | ⟨⟨_ | _ | _ | a3, b⟩, Lt⟩
  · exact False.elim (hL rfl)
  · refine ⟨cfg_M_B01 (bumpHead Lt) R, ?_, ⟨.M_B01, bumpHead Lt, R, rfl⟩⟩
    have h_out : cfg_M_B01 (bumpHead Lt) R = cfg_B .B_01 (bumpHead Lt) (encRight (ensureNonEmpty
      R)) := by
      unfold cfg_M_B01 cfg_B
      rw [applyView_tail_one_one R]
      rfl
    rw [h_out]
    exact rule_C0_zero b Lt (encRight (ensureNonEmpty R)) hZ
  · refine
      ⟨cfg_M_E0 Lt ((2, 0) :: ensureNonEmpty R), ?_, ⟨.M_E0, Lt, (2, 0) :: ensureNonEmpty R, rfl⟩⟩
    have h_out : cfg_M_E0 Lt ((2, 0) :: ensureNonEmpty R) =
        cfg_CE .E0 Lt (encRightWith [(2, 0)] (encRight (ensureNonEmpty R))) := by
      unfold cfg_M_E0 cfg_CE
      rw [applyView_tail_one ((2, 0) :: ensureNonEmpty R), ensureNonEmpty, encRightWith_eq_encRight]
      rfl
    rw [h_out]
    exact rule_C0_one b Lt (encRight (ensureNonEmpty R))
  · refine
      ⟨cfg_M_C0 Lt ((2, 0) :: ensureNonEmpty R), ?_, ⟨.M_C0, Lt, (2, 0) :: ensureNonEmpty R, rfl⟩⟩
    have h_out : cfg_M_C0 Lt ((2, 0) :: ensureNonEmpty R) =
        cfg_CE .C0 Lt (encRightWith [(2, 0)] (encRight (ensureNonEmpty R))) := by
      unfold cfg_M_C0 cfg_CE
      rw [applyView_tail_zero_one ((2, 0) :: ensureNonEmpty R), ensureNonEmpty,
        encRightWith_eq_encRight]
      rfl
    rw [h_out]
    exact rule_C0_two b Lt (encRight (ensureNonEmpty R))
  · refine ⟨cfg_M_E0 ((a3, 0) :: Lt) ((0, 0) :: (0, 0) :: ensureNonEmpty R), ?_,
      ⟨.M_E0, (a3, 0) :: Lt, (0, 0) :: (0, 0) :: ensureNonEmpty R, rfl⟩⟩
    have h_out : cfg_M_E0 ((a3, 0) :: Lt) ((0, 0) :: (0, 0) :: ensureNonEmpty R) =
        cfg_CE .E0 ((a3, 0) :: Lt) (encRightWith [(0, 0),
          (0, 0)] (encRight (ensureNonEmpty R))) := by
      unfold cfg_M_E0 cfg_CE
      rw [applyView_tail_one ((0, 0) :: (0, 0) :: ensureNonEmpty R), ensureNonEmpty,
        encRightWith_eq_encRight]
      rfl
    rw [h_out]
    exact rule_C0_add_three a3 b Lt (encRight (ensureNonEmpty R))

private theorem m2_zero_sep_nonhalting (L R_sub : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_M2_zero L R_sub) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  unfold cfg_M2_zero
  rcases L with _ | ⟨⟨_ | _ | _ | a3, b⟩, Lt⟩
  · refine ⟨cfg_M_C0 [] (bumpN 3 R_sub), ?_, ⟨.M_C0, [], bumpN 3 R_sub, rfl⟩⟩
    unfold cfg_M_C0
    rw [applyView_tail_zero_one (bumpN 3 R_sub)]
    have h_ne : ensureNonEmpty (bumpN 3 R_sub) = bumpN 3 R_sub := by
      rcases h : bumpN 3 R_sub with _ | ⟨p, R'⟩
      · exact absurd h (bumpN_succ_ne_nil 2 R_sub)
      · rfl
    rw [h_ne, ← encRight_bumpN 3 R_sub]
    simp only [applyView]
    execute 5
  · refine ⟨cfg_M_B01 Lt (bumpN 3 R_sub), ?_, ⟨.M_B01, Lt, bumpN 3 R_sub, rfl⟩⟩
    unfold cfg_M_B01
    rw [encLeft_mod1 0 b Lt, encLeft_d0_s0 Lt, applyView_tail_one_one (bumpN 3 R_sub)]
    have h_ne : ensureNonEmpty (bumpN 3 R_sub) = bumpN 3 R_sub := by
      rcases h : bumpN 3 R_sub with _ | ⟨p, R'⟩
      · exact absurd h (bumpN_succ_ne_nil 2 R_sub)
      · rfl
    rw [h_ne, ← encRight_bumpN 3 R_sub]
    simp only [applyView]
    execute 7
  · refine ⟨cfg_M_E0 ((1, 0) :: Lt) ((0, 0) :: bumpHead R_sub), ?_,
      ⟨.M_E0, (1, 0) :: Lt, (0, 0) :: bumpHead R_sub, rfl⟩⟩
    unfold cfg_M_E0
    rw [encLeft_mod1 1 b Lt, encLeft_d1_s0 Lt, applyView_tail_one ((0, 0) :: bumpHead R_sub),
        ensureNonEmpty, encRight_d0_s0 (bumpHead R_sub), ← encRight_cons_one R_sub]
    simp only [applyView]
    execute 12
  · refine ⟨cfg_M_Bf ((0, 0) :: Lt) (bumpN 4 R_sub), ?_, ⟨.M_Bf, (0, 0) :: Lt, bumpN 4 R_sub, rfl⟩⟩
    unfold cfg_M_Bf
    rw [encLeft_mod1 2 b Lt, encLeft_d2_s0 Lt, encLeft_d0_s0 Lt, applyView_tail_one (bumpN 4 R_sub)]
    have h_ne : ensureNonEmpty (bumpN 4 R_sub) = bumpN 4 R_sub := by
      rcases h : bumpN 4 R_sub with _ | ⟨p, R'⟩
      · exact absurd h (bumpN_succ_ne_nil 3 R_sub)
      · rfl
    rw [h_ne, ← encRight_bumpN 4 R_sub]
    simp only [applyView]
    execute 7
  · refine ⟨cfg_M2 ((a3, 0) :: Lt) (bumpN 5 R_sub), ?_, ⟨.M2, (a3, 0) :: Lt, bumpN 5 R_sub, rfl⟩⟩
    unfold cfg_M2
    rw [encLeft_mod1 (a3 + 3) b Lt, encLeft_succ (a3 + 2) 0 Lt, encLeft_succ (a3 + 1) 0 Lt,
      encLeft_succ a3 0 Lt, encLeft_run_s0 a3 Lt]
    have h_r : (encRight (bumpN 5 R_sub)).tail =
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R_sub := by
      rw [← encRight_bumpN 5 R_sub]
      normalize
    simp only [applyView, listblank_append_nil]
    rw [h_r]
    execute 7

private def AllSep1_705 (L : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ L, p.2 < 1

private def AllSep2_705 (R : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ R, p.2 < 2

private def normL705 : List (ℕ × ℕ) → List (ℕ × ℕ) :=
  List.map (fun p => (p.1, p.2 % 1))

private def normR705 : List (ℕ × ℕ) → List (ℕ × ℕ) :=
  List.map (fun p => (p.1, p.2 % 2))

private theorem encLeft_normL705 (L : List (ℕ × ℕ)) : encLeft (normL705 L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    change encLeft ((a, b % 1) :: normL705 L') = encLeft ((a, b) :: L')
    simp only [encLeft_cons, Nat.mod_mod, ih]

private theorem encRight_normR705 (R : List (ℕ × ℕ)) : encRight (normR705 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    change encRight ((d, b % 2) :: normR705 R') = encRight ((d, b) :: R')
    simp only [encRight_cons, Nat.mod_mod, ih]

private theorem evalStackCfg_norm705 (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m (normL705 L) (normR705 R) = evalStackCfg m L R := by
  cases m <;> simp [evalStackCfg, cfg_M2, cfg_M_C0, cfg_M_E0, cfg_M_Bf, cfg_M_B01,
    encLeft_normL705, encRight_normR705]

private theorem allSep1_normL705 (L : List (ℕ × ℕ)) : AllSep1_705 (normL705 L) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  exact Nat.mod_lt q.2 (by decide)

private theorem allSep2_normR705 (R : List (ℕ × ℕ)) : AllSep2_705 (normR705 R) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  exact Nat.mod_lt q.2 (by decide)

private def ValidStack705 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R ∧ AllSep1_705 L ∧ AllSep2_705 R

private theorem validStack705_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack705 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_to_validStack705 (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem
  cfg) :
    ValidStack705 cfg := by
  rcases h with ⟨m, L, R, rfl⟩
  exact ⟨m, normL705 L, normR705 R, (evalStackCfg_norm705 m L R).symm,
    allSep1_normL705 L, allSep2_normR705 R⟩

private theorem init_reaches_validStack705 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack705 cfg₀ := by
  obtain ⟨m_g, L_g, R_g, hstep, _, _⟩ := init_reaches_stack_system
  exact ⟨evalStackCfg m_g L_g R_g, hstep,
    isInStackSystem_to_validStack705 (evalStackCfg m_g L_g R_g) ⟨m_g, L_g, R_g, rfl⟩⟩

private theorem validStack705_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack705 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack705 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hstep, hmem | hhalt⟩ := stack_system_closed cfg (validStack705_subset cfg h)
  · exact ⟨cfg', hstep, Or.inl (isInStackSystem_to_validStack705 cfg' hmem)⟩
  · exact ⟨cfg', hstep, Or.inr hhalt⟩

/-- Safe right-stack guard for `M_Bf`: any `R` whose head is not `(2, b)` with `b % 2 = 1` followed
  by a non-empty tail. -/
private def SafeMBf705 (R : List (ℕ × ℕ)) : Prop :=
  ∀ b p R2, R = (2, b) :: p :: R2 → b % 2 = 0

/-- Under `SafeMBf705 R`, mode `M_Bf` is 100% halt-free and steps into `ValidStack705`. -/
private theorem mode_M_Bf_safe_nonhalting (L R : List (ℕ × ℕ)) (hsafe : SafeMBf705 R) :
    ∃ cfg', ((cfg_M_Bf L R) [target_tm]⊢⁺ cfg') ∧ ValidStack705 cfg' := by
  have hsys : ∃ cfg', ((cfg_M_Bf L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
    rcases R with _ | ⟨⟨d, b⟩, R_tail⟩
    · refine ⟨cfg_M2 L [(1, 0)], ?_, ⟨.M2, L, [(1, 0)], rfl⟩⟩
      unfold cfg_M_Bf cfg_M2
      simp only [applyView, encRight_nil, encRight_singleton_d1]
      execute 3
    · rcases d with _ | d1
      · rcases R_tail with _ | ⟨p, R2⟩
        · refine ⟨cfg_M2 L [(1, 0)], ?_, ⟨.M2, L, [(1, 0)], rfl⟩⟩
          unfold cfg_M_Bf cfg_M2
          rw [encRight_singleton_d0 b, encRight_singleton_d1 0]
          simp only [applyView]
          execute 3
        · rcases mod2_cases b with hb | hb
          · refine ⟨cfg_M2 L (bumpN 2 (p :: R2)), ?_, ⟨.M2, L, bumpN 2 (p :: R2), rfl⟩⟩
            unfold cfg_M_Bf cfg_M2
            rw [encRight_mod2 0 b (p :: R2), hb, encRight_d0_s0 (p :: R2),
                bumpN_succ, bumpN_succ, bumpN_zero, ← encRight_cons_one (bumpHead (p :: R2)),
                  ← encRight_cons_one (p :: R2)]
            have h_hd := listblank_eq_one_cons_tail (audit_encRight_head p.1 p.2 R2)
            rw [h_hd]
            simp only [applyView]
            execute 3
          · refine ⟨cfg_M2 L ((1, 0) :: p :: R2), ?_, ⟨.M2, L, (1, 0) :: p :: R2, rfl⟩⟩
            unfold cfg_M_Bf cfg_M2
            rw [encRight_mod2 0 b (p :: R2), hb, encRight_d0_s1 (p :: R2), encRight_d1_s0 (p :: R2)]
            have h_hd := listblank_eq_one_cons_tail (audit_encRight_head p.1 p.2 R2)
            rw [h_hd]
            simp only [applyView]
            execute 3
      · rcases d1 with _ | d2
        · rcases R_tail with _ | ⟨p, R2⟩
          · refine ⟨cfg_M_C0 (bumpN 2 L) [(2, 0)], ?_, ⟨.M_C0, bumpN 2 L, [(2, 0)], rfl⟩⟩
            unfold cfg_M_Bf cfg_M_C0
            rw [encRight_singleton_d1 b, encRight_singleton_d2 0, bumpN_succ, bumpN_succ,
              bumpN_zero,
                ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
            simp only [applyView]
            execute 9
          · rcases mod2_cases b with hb | hb
            · refine ⟨cfg_M_B01 (bumpN 2 L) (p :: R2), ?_, ⟨.M_B01, bumpN 2 L, p :: R2, rfl⟩⟩
              unfold cfg_M_Bf cfg_M_B01
              rw [encRight_mod2 1 b (p :: R2), hb, encRight_d1_s0 (p :: R2),
                applyView_tail_one_one (p :: R2), ensureNonEmpty,
                  bumpN_succ, bumpN_succ, bumpN_zero, ← encLeft_cons_one (bumpHead L),
                    ← encLeft_cons_one L]
              have h_hd := listblank_eq_one_cons_tail (audit_encRight_head p.1 p.2 R2)
              rw [h_hd]
              simp only [applyView]
              execute 8
            · refine
                ⟨cfg_M_Bf ((0, 0) :: bumpN 2 L) (p :: R2), ?_,
                  ⟨.M_Bf, (0, 0) :: bumpN 2 L, p :: R2, rfl⟩⟩
              unfold cfg_M_Bf
              rw [encRight_mod2 1 b (p :: R2), hb, encRight_d1_s1 (p :: R2),
                applyView_tail_one (p :: R2), ensureNonEmpty,
                  encLeft_d0_s0 (bumpN 2 L), bumpN_succ, bumpN_succ, bumpN_zero,
                    ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
              have h_hd := listblank_eq_one_cons_tail (audit_encRight_head p.1 p.2 R2)
              rw [h_hd]
              simp only [applyView]
              execute 4
        · rcases d2 with _ | d3
          · rcases R_tail with _ | ⟨p, R2⟩
            · refine ⟨cfg_M_E0 (bumpN 2 L) [], ?_, ⟨.M_E0, bumpN 2 L, [], rfl⟩⟩
              unfold cfg_M_Bf cfg_M_E0
              rw [encRight_singleton_d2 b, bumpN_succ, bumpN_succ, bumpN_zero,
                  ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
              simp only [applyView, encRight_nil]
              execute 5
            · have hb0 := hsafe b p R2 rfl
              refine
                ⟨cfg_M_E0 (bumpN 2 L) ((0, 1) :: p :: R2), ?_,
                  ⟨.M_E0, bumpN 2 L, (0, 1) :: p :: R2, rfl⟩⟩
              unfold cfg_M_Bf cfg_M_E0
              rw [encRight_mod2 2 b (p :: R2), hb0, encRight_d2_s0 (p :: R2),
                encRight_d0_s1 (p :: R2),
                  bumpN_succ, bumpN_succ, bumpN_zero, ← encLeft_cons_one (bumpHead L),
                    ← encLeft_cons_one L]
              simp only [applyView]
              execute 5
          · refine ⟨cfg_M_E0 (bumpN 2 L) ((0, 0) :: (d3, b) :: R_tail), ?_,
              ⟨.M_E0, bumpN 2 L, (0, 0) :: (d3, b) :: R_tail, rfl⟩⟩
            unfold cfg_M_Bf cfg_M_E0
            rw [encRight_succ (d3 + 2) b R_tail, encRight_succ (d3 + 1) b R_tail,
              encRight_succ d3 b R_tail,
                encRight_d0_s0 ((d3, b) :: R_tail),
                bumpN_succ, bumpN_succ, bumpN_zero, ← encLeft_cons_one (bumpHead L),
                  ← encLeft_cons_one L]
            have h_hd := listblank_eq_one_cons_tail (audit_encRight_head d3 b R_tail)
            rw [h_hd]
            simp only [applyView]
            execute 5
  rcases hsys with ⟨cfg', hstep, hmem⟩
  exact ⟨cfg', hstep, isInStackSystem_to_validStack705 cfg' hmem⟩

/-- Safe right-stack guard for `M_B01`: any `R` whose head is not `(1, b)` with `b % 2 = 1` followed
  by a non-empty tail. -/
private def SafeMB01_705 (R : List (ℕ × ℕ)) : Prop :=
  ∀ b p R2, R = (1, b) :: p :: R2 → b % 2 = 0

/-- Under `SafeMB01_705 R`, mode `M_B01` is 100% halt-free and steps into `ValidStack705`. -/
private theorem mode_M_B01_safe_nonhalting (L R : List (ℕ × ℕ)) (hsafe : SafeMB01_705 R) :
    ∃ cfg', ((cfg_M_B01 L R) [target_tm]⊢⁺ cfg') ∧ ValidStack705 cfg' := by
  have hsys : ∃ cfg', ((cfg_M_B01 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
    rcases R with _ | ⟨⟨d, b⟩, R_tail⟩
    · refine ⟨cfg_M_C0 ((0, 0) :: L) [(2, 0)], ?_, ⟨.M_C0, (0, 0) :: L, [(2, 0)], rfl⟩⟩
      unfold cfg_M_B01 cfg_M_C0
      rw [encLeft_d0_s0 L, encRight_singleton_d2 0]
      simp only [applyView, encRight_nil]
      execute 9
    · rcases d with _ | d1
      · rcases R_tail with _ | ⟨p, R2⟩
        · refine ⟨cfg_M_C0 ((0, 0) :: L) [(2, 0)], ?_, ⟨.M_C0, (0, 0) :: L, [(2, 0)], rfl⟩⟩
          unfold cfg_M_B01 cfg_M_C0
          rw [encRight_singleton_d0 b, encRight_singleton_d2 0, encLeft_d0_s0 L]
          simp only [applyView]
          execute 9
        · rcases mod2_cases b with hb | hb
          · refine ⟨cfg_M_B01 ((0, 0) :: L) (p :: R2), ?_, ⟨.M_B01, (0, 0) :: L, p :: R2, rfl⟩⟩
            unfold cfg_M_B01
            rw [encRight_mod2 0 b (p :: R2), hb, encRight_d0_s0 (p :: R2),
              applyView_tail_one_one (p :: R2), ensureNonEmpty, encLeft_d0_s0 L]
            have h_hd := listblank_eq_one_cons_tail (audit_encRight_head p.1 p.2 R2)
            rw [h_hd]
            simp only [applyView]
            execute 8
          · refine
              ⟨cfg_M_Bf ((0, 0) :: (0, 0) :: L) (p :: R2), ?_,
                ⟨.M_Bf, (0, 0) :: (0, 0) :: L, p :: R2, rfl⟩⟩
            unfold cfg_M_B01 cfg_M_Bf
            rw [encRight_mod2 0 b (p :: R2), hb, encRight_d0_s1 (p :: R2),
              applyView_tail_one (p :: R2), ensureNonEmpty,
                encLeft_d0_s0 ((0, 0) :: L), encLeft_d0_s0 L]
            have h_hd := listblank_eq_one_cons_tail (audit_encRight_head p.1 p.2 R2)
            rw [h_hd]
            simp only [applyView]
            execute 4
      · rcases d1 with _ | d2
        · rcases R_tail with _ | ⟨p, R2⟩
          · refine ⟨cfg_M_E0 ((0, 0) :: L) [], ?_, ⟨.M_E0, (0, 0) :: L, [], rfl⟩⟩
            unfold cfg_M_B01 cfg_M_E0
            rw [encRight_singleton_d1 b, encLeft_d0_s0 L]
            simp only [applyView, encRight_nil]
            execute 5
          · have hb0 := hsafe b p R2 rfl
            refine
              ⟨cfg_M_E0 ((0, 0) :: L) ((0, 1) :: p :: R2), ?_,
                ⟨.M_E0, (0, 0) :: L, (0, 1) :: p :: R2, rfl⟩⟩
            unfold cfg_M_B01 cfg_M_E0
            rw [encRight_mod2 1 b (p :: R2), hb0, encRight_d1_s0 (p :: R2),
              encRight_d0_s1 (p :: R2), encLeft_d0_s0 L]
            simp only [applyView]
            execute 5
        · refine ⟨cfg_M_E0 ((0, 0) :: L) ((0, 0) :: (d2, b) :: R_tail), ?_,
            ⟨.M_E0, (0, 0) :: L, (0, 0) :: (d2, b) :: R_tail, rfl⟩⟩
          unfold cfg_M_B01 cfg_M_E0
          rw [encRight_succ (d2 + 1) b R_tail, encRight_succ d2 b R_tail,
            encRight_d0_s0 ((d2, b) :: R_tail), encLeft_d0_s0 L]
          have h_hd := listblank_eq_one_cons_tail (audit_encRight_head d2 b R_tail)
          rw [h_hd]
          simp only [applyView]
          execute 5
  rcases hsys with ⟨cfg', hstep, hmem⟩
  exact ⟨cfg', hstep, isInStackSystem_to_validStack705 cfg' hmem⟩

/-- Safe right-stack guard for `M2`: any `R` whose head is not `(3, b)` with `b % 2 = 1` followed by
  a non-empty tail. -/
private def SafeM2_705 (R : List (ℕ × ℕ)) : Prop :=
  ∀ b p R2, R = (3, b) :: p :: R2 → b % 2 = 0

/-- Under `SafeM2_705 R`, mode `M2` is 100% halt-free and steps into `ValidStack705`. -/
private theorem mode_M2_safe_nonhalting (L R : List (ℕ × ℕ)) (hsafe : SafeM2_705 R) :
    ∃ cfg', ((cfg_M2 L R) [target_tm]⊢⁺ cfg') ∧ ValidStack705 cfg' := by
  rcases R with _ | ⟨⟨d, b⟩, R_tail⟩
  · have h_eq : cfg_M2 L [] = cfg_M2_zero L [] := by
      unfold cfg_M2 cfg_M2_zero
      simp only [applyView, encRight_nil, listblank_append_cons, listblank_append_nil, default_tail,
        zero_cons_default]
    rw [h_eq]
    obtain ⟨cfg', hstep, hmem⟩ := m2_zero_sep_nonhalting L []
    exact ⟨cfg', hstep, isInStackSystem_to_validStack705 cfg' hmem⟩
  · rcases d with _ | d1
    · rcases R_tail with _ | ⟨p, R2⟩
      · have h_eq : cfg_M2 L [(0, b)] = cfg_M2_zero L [] := by
          unfold cfg_M2 cfg_M2_zero
          rw [encRight_singleton_d0 b]
          simp only [applyView, encRight_nil, listblank_append_cons, listblank_append_nil,
            Turing.ListBlank.tail_cons, zero_cons_default]
        rw [h_eq]
        obtain ⟨cfg', hstep, hmem⟩ := m2_zero_sep_nonhalting L []
        exact ⟨cfg', hstep, isInStackSystem_to_validStack705 cfg' hmem⟩
      · rcases mod2_cases b with hb | hb
        · have h_eq : cfg_M2 L ((0, b) :: p :: R2) = cfg_M2_zero L (p :: R2) := by
            unfold cfg_M2 cfg_M2_zero
            rw [encRight_mod2 0 b (p :: R2), hb, encRight_d0_s0 (p :: R2)]
            simp only [applyView, listblank_append_cons, listblank_append_nil,
              Turing.ListBlank.tail_cons]
          rw [h_eq]
          obtain ⟨cfg', hstep, hmem⟩ := m2_zero_sep_nonhalting L (p :: R2)
          exact ⟨cfg', hstep, isInStackSystem_to_validStack705 cfg' hmem⟩
        · refine ⟨cfg_M_C0 (bumpN 3 L) (p :: R2), ?_,
            isInStackSystem_to_validStack705 _ ⟨.M_C0, bumpN 3 L, p :: R2, rfl⟩⟩
          unfold cfg_M2 cfg_M_C0
          rw [encRight_mod2 0 b (p :: R2), hb, encRight_d0_s1 (p :: R2),
            applyView_tail_zero_one (p :: R2), ensureNonEmpty,
              ← encLeft_bumpN 3 L]
          simp only [applyView]
          execute 1
    · have h_eq : cfg_M2 L ((d1 + 1, b) :: R_tail) = cfg_M_Bf (bumpHead L) ((d1, b) :: R_tail) := by
        unfold cfg_M2 cfg_M_Bf
        rw [encRight_succ d1 b R_tail, applyView_tail_one ((d1, b) :: R_tail), ensureNonEmpty,
          ← encLeft_cons_one L]
        simp only [applyView, listblank_append_cons, listblank_append_nil,
          Turing.ListBlank.tail_cons]
      rw [h_eq]
      apply mode_M_Bf_safe_nonhalting (bumpHead L) ((d1, b) :: R_tail)
      intro b' p R2 hcons
      injection hcons with hp htl
      injection hp with hd1 hb'
      subst hd1 hb' htl
      exact hsafe b p R2 rfl

/-- Constructive halting from `cfg_M_C0 [] R`. -/
private theorem mode_M_C0_nil_halts (R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_M_C0 [] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have h_cfg : cfg_M_C0 [] R = cfg_CE .C0 [] (encRight (ensureNonEmpty R)) := by
    unfold cfg_M_C0 cfg_CE
    rw [applyView_tail_zero_one R]
    rfl
  rw [h_cfg]
  exact rule_C0_nil (encRight (ensureNonEmpty R))

/-- Constructive halting from `cfg_M_C0 (push20_705 (k + 1) []) R` via `drain_M_C0_twos`. -/
private theorem mode_M_C0_twos_nil_halts (k : ℕ) (R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_M_C0 (push20_705 (k + 1) []) R) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  have h1 := drain_M_C0_twos k [] R
  obtain ⟨cfg', h2, hhalt⟩ := mode_M_C0_nil_halts (push20_705 (k + 1) (ensureNonEmpty R))
  exact ⟨cfg', stepPlus_trans h1 h2, hhalt⟩

/-- Preimage counterexample: `cfg_M_E0 [(0, 0), (1, 0)] R` satisfies `ValidStack705` (when
`AllSep2_705 R`),
 starts in the 100% 1-step halt-free mode `M_E0`, steps to `cfg_M_C0 [(2, 0)] R`, and halts. -/
private theorem counterexample_validStack_M_E0_zero_one_halts :
    ValidStack705 (cfg_M_E0 [(0, 0), (1, 0)] []) ∧
    ∃ cfg', ((cfg_M_E0 [(0, 0), (1, 0)] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨isInStackSystem_to_validStack705 _ ⟨.M_E0, [(0, 0), (1, 0)], [], rfl⟩, ?_⟩
  have h1 : (cfg_M_E0 [(0, 0), (1, 0)] []) [target_tm]⊢⁺ cfg_M_C0 [(2, 0)] [] := by
    have h_in : cfg_M_E0 [(0, 0), (1, 0)] [] = cfg_CE .E0 [(0, 0),
      (1, 0)] (encRight (ensureNonEmpty [])) := by
      unfold cfg_M_E0 cfg_CE; rw [applyView_tail_one []]; rfl
    have h_out : cfg_M_C0 [(2, 0)] [] = cfg_CE .C0 [(2, 0)] (encRight (ensureNonEmpty [])) := by
      unfold cfg_M_C0 cfg_CE; rw [applyView_tail_zero_one []]; rfl
    rw [h_in, h_out]
    exact rule_E0_zero_cons 0 1 0 [] (encRight (ensureNonEmpty [])) (encRight_ensureNonEmpty_head
      [])
  obtain ⟨cfg', h2, hhalt⟩ := mode_M_C0_twos_nil_halts 0 []
  exact ⟨cfg', stepPlus_trans h1 h2, hhalt⟩
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩,
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    ⟨1, 1, 1, 1, 1, 1, 1, 2, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.M2, .M_C0, .M_E0, .M_Bf, .M_B01], by decide, ?_⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer,
    stack_system_closed⟩
  intro m; cases m <;> decide

end BusyBeaver.M_1RB0LB_1RC1LE_1LD0RF_HHH1LB_0LA0LC_1LB1RA
