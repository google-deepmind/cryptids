/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Bridge
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack

/-!
# Busy Beaver Machine `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` — `has_stack_reduction` (`HasStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LFHHH_1LD1LF

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 1, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => none
  | 5, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 5, Stmt.write 1 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

def A : Fin 6 := 0
def B : Fin 6 := 1
def C : Fin 6 := 2
def D : Fin 6 := 3
def E : Fin 6 := 4
def F : Fin 6 := 5

@[simp] lemma multiStep_zero (M : Machine Γ Λ) (c : Cfg Γ Λ) : multiStep M c 0 = some c := rfl
@[simp] lemma multiStep_one (M : Machine Γ Λ) (c : Cfg Γ Λ) : multiStep M c 1 = step M c := rfl

lemma multiStep_succ (M : Machine Γ Λ) (c : Cfg Γ Λ) (n : ℕ) :
    multiStep M c (n + 1) = (multiStep M c n).bind (step M) := by
  simp only [multiStep, Function.iterate_succ_apply']

lemma multiStep_add (M : Machine Γ Λ) (c₁ : Cfg Γ Λ) (n m : ℕ) :
    multiStep M c₁ (n + m) = (multiStep M c₁ n).bind (fun c₂ => multiStep M c₂ m) := by
  induction m with
  | zero => simp
  | succ m' ih =>
    rw [Nat.add_succ, multiStep_succ, ih, Option.bind_assoc]
    simp_rw [multiStep_succ]

lemma multiStep_trans (M : Machine Γ Λ) (c₁ c₂ c₃ : Cfg Γ Λ) (n m : ℕ)
    (h₁ : (c₁) [M]⊢^{n} c₂) (h₂ : (c₂) [M]⊢^{m} c₃) :
    (c₁) [M]⊢^{n+m} c₃ := by
  rw [multiStep_add, h₁]; simp [h₂]

@[simp] lemma pow_zero_list (u : List (Fin 2)) : u ^ (0 : Nat) = [] := rfl
@[simp] lemma pow_succ_list (u : List (Fin 2)) (n : Nat) : u ^ (n + 1) = u ++ u ^ n := rfl
@[simp] lemma nil_append_list (l : List (Fin 2)) : ([] : List (Fin 2)) ++ l = l := rfl
@[simp] lemma cons_append_list (x : Fin 2) (xs ys : List (Fin 2)) : (x :: xs) ++ ys = x :: (xs ++ ys) := rfl
@[simp] lemma append_nil_list (l : List (Fin 2)) : l ++ [] = l := List.append_nil l
@[simp] lemma listblank_append_nil (b : ListBlank (Fin 2)) : ([] : List (Fin 2)) +> b = b := rfl
@[simp] lemma listblank_append_cons (x : Fin 2) (xs : List (Fin 2)) (b : ListBlank (Fin 2)) :
    (x :: xs) +> b = x >> (xs +> b) := rfl
@[simp] lemma zero_cons_default : (0 : Fin 2) >> default = default := by
  apply Turing.ListBlank.ext; intro i; cases i <;> rfl
@[simp] lemma default_head : (default : ListBlank (Fin 2)).head = 0 := rfl
@[simp] lemma default_tail : (default : ListBlank (Fin 2)).tail = default := rfl
@[simp] lemma init_nil : (init ([] : List (Fin 2)) : Cfg (Fin 2) (Fin 6)) = ⟨some A, ⟨0, default, default⟩⟩ := rfl


def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L => (encLeft L <+ (([1] : List (Fin 2)) ^ (1 + b % 1))) <+ (([0] : List (Fin 2)) ^ (1 * a + 1))

def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R => (([0] : List (Fin 2)) ^ (1 * d + 1)) +> ((([1] : List (Fin 2)) ^ (1 + b % 4)) +> encRight R)

@[simp] lemma encLeft_nil : encLeft [] = default := rfl
@[simp] lemma encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = (encLeft L <+ (([1] : List (Fin 2)) ^ (1 + b % 1))) <+ (([0] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] lemma encRight_nil : encRight [] = default := rfl
@[simp] lemma encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = (([0] : List (Fin 2)) ^ (1 * d + 1)) +> ((([1] : List (Fin 2)) ^ (1 + b % 4)) +> encRight R) := rfl

lemma encLeft_00 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

lemma encLeft_10 (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

lemma encLeft_20 (L : List (ℕ × ℕ)) :
    encLeft ((2, 0) :: L) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

lemma encLeft_30 (L : List (ℕ × ℕ)) :
    encLeft ((3, 0) :: L) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

lemma encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (0 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

lemma encLeft_mod1 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, 0) :: L) := by
  have h : b % 1 = 0 := Nat.mod_one b
  simp [encLeft_cons, h]

lemma encRight_00 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

lemma encRight_01 (R : List (ℕ × ℕ)) :
    encRight ((0, 1) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

lemma encRight_02 (R : List (ℕ × ℕ)) :
    encRight ((0, 2) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

lemma encRight_03 (R : List (ℕ × ℕ)) :
    encRight ((0, 3) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

lemma encRight_10 (R : List (ℕ × ℕ)) :
    encRight ((1, 0) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

lemma encRight_11 (R : List (ℕ × ℕ)) :
    encRight ((1, 1) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

lemma encRight_12 (R : List (ℕ × ℕ)) :
    encRight ((1, 2) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

lemma encRight_13 (R : List (ℕ × ℕ)) :
    encRight ((1, 3) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

lemma encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (0 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

lemma encRight_mod4 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = encRight ((d, b % 4) :: R) := by
  simp [encRight_cons]

theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) : (encLeft ((a, b) :: L)).head = 0 := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [list_pow_succ]; simp

theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) : (encRight ((d, b) :: R)).head = 0 := by
  simp only [encRight_cons, Nat.one_mul]
  rw [list_pow_succ]; simp

@[simp] lemma encLeft_head_all (L : List (ℕ × ℕ)) : (encLeft L).head = 0 := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · rfl
  · exact audit_encLeft_head a b L'

@[simp] lemma encRight_head_all (R : List (ℕ × ℕ)) : (encRight R).head = 0 := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · rfl
  · exact audit_encRight_head d b R'

@[simp] lemma zero_cons_encLeft_tail (L : List (ℕ × ℕ)) :
    (0 : Fin 2) >> (encLeft L).tail = encLeft L := by
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · exact zero_cons_default
  · rw [encLeft_mod1, encLeft_00]; simp only [Turing.ListBlank.tail_cons]
  · rw [encLeft_succ]; simp only [Turing.ListBlank.tail_cons]

@[simp] lemma zero_cons_encRight_tail (R : List (ℕ × ℕ)) :
    (0 : Fin 2) >> (encRight R).tail = encRight R := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · exact zero_cons_default
  · rw [encRight_mod4]
    have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · rw [hb0, encRight_00]; simp only [Turing.ListBlank.tail_cons]
    · rw [hb1, encRight_01]; simp only [Turing.ListBlank.tail_cons]
    · rw [hb2, encRight_02]; simp only [Turing.ListBlank.tail_cons]
    · rw [hb3, encRight_03]; simp only [Turing.ListBlank.tail_cons]
  · rw [encRight_succ]; simp only [Turing.ListBlank.tail_cons]

theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 0 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine ⟨(0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.tail.head) h
    simp at h1
  · rw [encLeft_mod1, encLeft_00] at h
    have h1 := congrArg (fun s => s.tail.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, encLeft_head_all] at h1
    contradiction
  · rw [encLeft_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, encLeft_head_all] at h1
    contradiction

theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 0 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine ⟨(0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.tail.head) h
    simp at h1
  · rw [encRight_mod4] at h
    have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · rw [hb0, encRight_00] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, encRight_head_all] at h1
      contradiction
    · rw [hb1, encRight_01] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, encRight_head_all] at h1
      contradiction
    · rw [hb2, encRight_02] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, encRight_head_all] at h1
      contradiction
    · rw [hb3, encRight_03] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, encRight_head_all] at h1
      contradiction
  · rw [encRight_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, encRight_head_all] at h1
    contradiction

def addZerosL (k : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: L => (a + k, b) :: L

def addZerosR (k : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (d, b) :: R => (d + k, b) :: R

lemma encLeft_addZerosL_1 (L : List (ℕ × ℕ)) :
    (0 : Fin 2) >> encLeft L = encLeft (addZerosL 1 L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [addZerosL]
  · simp only [addZerosL, encLeft_succ]

lemma encLeft_addZerosL_2 (L : List (ℕ × ℕ)) :
    (0 : Fin 2) >> (0 : Fin 2) >> encLeft L = encLeft (addZerosL 2 L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [addZerosL]
  · simp only [addZerosL, show a + 2 = (a + 1) + 1 by omega, encLeft_succ]

lemma encRight_addZerosR_1 (R : List (ℕ × ℕ)) :
    (0 : Fin 2) >> encRight R = encRight (addZerosR 1 R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [addZerosR]
  · simp only [addZerosR, encRight_succ]

inductive UTok where
  | T0
  | T1
  | T2
  deriving DecidableEq

def encU (L_tail : List (ℕ × ℕ)) : List UTok → ListBlank (Fin 2)
  | [] => encLeft L_tail
  | .T0 :: U => (0 : Fin 2) >> (1 : Fin 2) >> encU L_tail U
  | .T1 :: U => (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encU L_tail U
  | .T2 :: U => (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encU L_tail U

lemma encU_nil (L_tail : List (ℕ × ℕ)) : encU L_tail [] = encLeft L_tail := rfl
lemma encU_T0 (L_tail : List (ℕ × ℕ)) (U : List UTok) :
    encU L_tail (.T0 :: U) = (0 : Fin 2) >> (1 : Fin 2) >> encU L_tail U := rfl
lemma encU_T1 (L_tail : List (ℕ × ℕ)) (U : List UTok) :
    encU L_tail (.T1 :: U) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encU L_tail U := rfl
lemma encU_T2 (L_tail : List (ℕ × ℕ)) (U : List UTok) :
    encU L_tail (.T2 :: U) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encU L_tail U := rfl

@[simp] lemma encU_head_all (L_tail : List (ℕ × ℕ)) (U : List UTok) :
    (encU L_tail U).head = 0 := by
  rcases U with _ | ⟨t, U'⟩
  · exact encLeft_head_all L_tail
  · cases t <;> simp [encU]

@[simp] lemma zero_cons_encU_tail (L_tail : List (ℕ × ℕ)) (U : List UTok) :
    (0 : Fin 2) >> (encU L_tail U).tail = encU L_tail U := by
  rcases U with _ | ⟨t, U'⟩
  · exact zero_cons_encLeft_tail L_tail
  · cases t <;> simp [encU]

macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil,
    encLeft_head_all, encRight_head_all, encU_head_all,
    zero_cons_encLeft_tail, zero_cons_encRight_tail, zero_cons_encU_tail,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail, multiStep_zero]
  try rfl))

macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [encLeft_head_all, encRight_head_all, encU_head_all,
    zero_cons_encLeft_tail, zero_cons_encRight_tail, zero_cons_encU_tail,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail, zero_cons_default]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, Tape.write,
    encLeft_head_all, encRight_head_all, encU_head_all,
    zero_cons_encLeft_tail, zero_cons_encRight_tail, zero_cons_encU_tail,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]))

macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

inductive StackMode where
  | AR_n_n
  | BR_n_n
  | BR_1_n
  | CR_n_n
  | EL_n_n
  deriving DecidableEq

def cfg_AR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{A}}> (encRight R)

def cfg_BR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{B}}> (encRight R)

def cfg_BR_1_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> encLeft L) {{B}}> (encRight R)

def cfg_CR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{C}}> (encRight R)

def cfg_EL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{E}} (encRight R)

def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .AR_n_n, L, R => cfg_AR_n_n L R
  | .BR_n_n, L, R => cfg_BR_n_n L R
  | .BR_1_n, L, R => cfg_BR_1_n L R
  | .CR_n_n, L, R => cfg_CR_n_n L R
  | .EL_n_n, L, R => cfg_EL_n_n L R

def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

def Closes (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', ((cfg) [target_tm]⊢⁺ cfg') ∧
    (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)

lemma in_AR_n_n (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_AR_n_n L R) := ⟨.AR_n_n, L, R, rfl⟩
lemma in_BR_n_n (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_BR_n_n L R) := ⟨.BR_n_n, L, R, rfl⟩
lemma in_BR_1_n (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_BR_1_n L R) := ⟨.BR_1_n, L, R, rfl⟩
lemma in_CR_n_n (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_CR_n_n L R) := ⟨.CR_n_n, L, R, rfl⟩
lemma in_EL_n_n (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_EL_n_n L R) := ⟨.EL_n_n, L, R, rfl⟩

lemma closes_of_plus_in {c1 c2 : Cfg (Fin 2) (Fin 6)} (h : (c1) [target_tm]⊢⁺ c2) (hin : IsInStackSystem c2) :
    Closes c1 := ⟨c2, h, Or.inl hin⟩

lemma closes_of_plus_closes {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : (c1) [target_tm]⊢⁺ c2) (h2 : Closes c2) :
    Closes c1 := by
  rcases h2 with ⟨c3, h23, h3⟩
  exact ⟨c3, stepPlus_trans h1 h23, h3⟩

-- 1. Closure of AR_n_n
lemma close_AR_n_n (L R : List (ℕ × ℕ)) : Closes (cfg_AR_n_n L R) := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h : (cfg_AR_n_n L []) [target_tm]⊢⁺ cfg_BR_1_n L [] := by
      unfold cfg_AR_n_n cfg_BR_1_n; execute 1
    exact closes_of_plus_in h (in_BR_1_n L [])
  · have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · have h : (cfg_AR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_AR_n_n ((0, 0) :: L) R' := by
        unfold cfg_AR_n_n; rw [encRight_mod4, hb0, encRight_00, encLeft_00]; execute 2
      exact closes_of_plus_in h (in_AR_n_n ((0, 0) :: L) R')
    · have h : (cfg_AR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_EL_n_n ((0, 0) :: L) (addZerosR 1 R') := by
        unfold cfg_AR_n_n cfg_EL_n_n; rw [encRight_mod4, hb1, encRight_01, encLeft_00, ← encRight_addZerosR_1]; execute 3
      exact closes_of_plus_in h (in_EL_n_n ((0, 0) :: L) (addZerosR 1 R'))
    · have h : (cfg_AR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_EL_n_n ((0, 0) :: L) ((0, 0) :: R') := by
        unfold cfg_AR_n_n cfg_EL_n_n; rw [encRight_mod4, hb2, encRight_02, encLeft_00, encRight_00]; execute 3
      exact closes_of_plus_in h (in_EL_n_n ((0, 0) :: L) ((0, 0) :: R'))
    · have h : (cfg_AR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_EL_n_n ((0, 0) :: L) ((0, 1) :: R') := by
        unfold cfg_AR_n_n cfg_EL_n_n; rw [encRight_mod4, hb3, encRight_03, encLeft_00, encRight_01]; execute 3
      exact closes_of_plus_in h (in_EL_n_n ((0, 0) :: L) ((0, 1) :: R'))
  · have h : (cfg_AR_n_n L ((d + 1, b) :: R')) [target_tm]⊢⁺ cfg_BR_1_n L ((d, b) :: R') := by
      unfold cfg_AR_n_n cfg_BR_1_n; rw [encRight_succ]; execute 1
    exact closes_of_plus_in h (in_BR_1_n L ((d, b) :: R'))

-- 2. Closure of BR_n_n
lemma close_BR_n_n (L R : List (ℕ × ℕ)) : Closes (cfg_BR_n_n L R) := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h : (cfg_BR_n_n L []) [target_tm]⊢⁺ cfg_CR_n_n (addZerosL 1 L) [] := by
      unfold cfg_BR_n_n cfg_CR_n_n; rw [← encLeft_addZerosL_1]; execute 1
    exact closes_of_plus_in h (in_CR_n_n (addZerosL 1 L) [])
  · have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · have h : (cfg_BR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_BR_1_n (addZerosL 1 L) R' := by
        unfold cfg_BR_n_n cfg_BR_1_n; rw [encRight_mod4, hb0, encRight_00, ← encLeft_addZerosL_1]; execute 2
      exact closes_of_plus_in h (in_BR_1_n (addZerosL 1 L) R')
    · have h : (cfg_BR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_AR_n_n ((0, 0) :: addZerosL 1 L) R' := by
        unfold cfg_BR_n_n cfg_AR_n_n; rw [encRight_mod4, hb1, encRight_01, encLeft_00, ← encLeft_addZerosL_1]; execute 3
      exact closes_of_plus_in h (in_AR_n_n ((0, 0) :: addZerosL 1 L) R')
    · have h : (cfg_BR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_EL_n_n ((0, 0) :: addZerosL 1 L) (addZerosR 1 R') := by
        unfold cfg_BR_n_n cfg_EL_n_n; rw [encRight_mod4, hb2, encRight_02, encLeft_00, ← encLeft_addZerosL_1, ← encRight_addZerosR_1]; execute 4
      exact closes_of_plus_in h (in_EL_n_n ((0, 0) :: addZerosL 1 L) (addZerosR 1 R'))
    · have h : (cfg_BR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_EL_n_n ((0, 0) :: addZerosL 1 L) ((0, 0) :: R') := by
        unfold cfg_BR_n_n cfg_EL_n_n; rw [encRight_mod4, hb3, encRight_03, encLeft_00, ← encLeft_addZerosL_1, encRight_00]; execute 4
      exact closes_of_plus_in h (in_EL_n_n ((0, 0) :: addZerosL 1 L) ((0, 0) :: R'))
  · have h : (cfg_BR_n_n L ((d + 1, b) :: R')) [target_tm]⊢⁺ cfg_CR_n_n (addZerosL 1 L) ((d, b) :: R') := by
      unfold cfg_BR_n_n cfg_CR_n_n; rw [encRight_succ, ← encLeft_addZerosL_1]; execute 1
    exact closes_of_plus_in h (in_CR_n_n (addZerosL 1 L) ((d, b) :: R'))

-- 3. Closure of BR_1_n
lemma close_BR_1_n (L R : List (ℕ × ℕ)) : Closes (cfg_BR_1_n L R) := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h : (cfg_BR_1_n L []) [target_tm]⊢⁺ cfg_CR_n_n ((0, 0) :: L) [] := by
      unfold cfg_BR_1_n cfg_CR_n_n; rw [encLeft_00]; execute 1
    exact closes_of_plus_in h (in_CR_n_n ((0, 0) :: L) [])
  · have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · have h : (cfg_BR_1_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_BR_1_n ((0, 0) :: L) R' := by
        unfold cfg_BR_1_n; rw [encRight_mod4, hb0, encRight_00, encLeft_00]; execute 2
      exact closes_of_plus_in h (in_BR_1_n ((0, 0) :: L) R')
    · have h : (cfg_BR_1_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_AR_n_n ((0, 0) :: (0, 0) :: L) R' := by
        unfold cfg_BR_1_n cfg_AR_n_n; rw [encRight_mod4, hb1, encRight_01, encLeft_00, encLeft_00]; execute 3
      exact closes_of_plus_in h (in_AR_n_n ((0, 0) :: (0, 0) :: L) R')
    · have h : (cfg_BR_1_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_EL_n_n ((0, 0) :: (0, 0) :: L) (addZerosR 1 R') := by
        unfold cfg_BR_1_n cfg_EL_n_n; rw [encRight_mod4, hb2, encRight_02, encLeft_00, encLeft_00, ← encRight_addZerosR_1]; execute 4
      exact closes_of_plus_in h (in_EL_n_n ((0, 0) :: (0, 0) :: L) (addZerosR 1 R'))
    · have h : (cfg_BR_1_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_EL_n_n ((0, 0) :: (0, 0) :: L) ((0, 0) :: R') := by
        unfold cfg_BR_1_n cfg_EL_n_n; rw [encRight_mod4, hb3, encRight_03, encLeft_00, encLeft_00, encRight_00]; execute 4
      exact closes_of_plus_in h (in_EL_n_n ((0, 0) :: (0, 0) :: L) ((0, 0) :: R'))
  · have h : (cfg_BR_1_n L ((d + 1, b) :: R')) [target_tm]⊢⁺ cfg_CR_n_n ((0, 0) :: L) ((d, b) :: R') := by
      unfold cfg_BR_1_n cfg_CR_n_n; rw [encRight_succ, encLeft_00]; execute 1
    exact closes_of_plus_in h (in_CR_n_n ((0, 0) :: L) ((d, b) :: R'))

-- 4. Closure of CR_n_n
lemma close_CR_n_n (L R : List (ℕ × ℕ)) : Closes (cfg_CR_n_n L R) := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h : (cfg_CR_n_n L []) [target_tm]⊢⁺ cfg_EL_n_n L (addZerosR 1 []) := by
      unfold cfg_CR_n_n cfg_EL_n_n; rw [← encRight_addZerosR_1]; execute 3
    exact closes_of_plus_in h (in_EL_n_n L (addZerosR 1 []))
  · have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · have h : (cfg_CR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_BR_n_n ((0, 0) :: L) R' := by
        unfold cfg_CR_n_n cfg_BR_n_n; rw [encRight_mod4, hb0, encRight_00, encLeft_00]; execute 2
      exact closes_of_plus_in h (in_BR_n_n ((0, 0) :: L) R')
    · have h : (cfg_CR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_AR_n_n ((1, 0) :: L) R' := by
        unfold cfg_CR_n_n cfg_AR_n_n; rw [encRight_mod4, hb1, encRight_01, encLeft_10]; execute 3
      exact closes_of_plus_in h (in_AR_n_n ((1, 0) :: L) R')
    · have h : (cfg_CR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_EL_n_n ((1, 0) :: L) (addZerosR 1 R') := by
        unfold cfg_CR_n_n cfg_EL_n_n; rw [encRight_mod4, hb2, encRight_02, encLeft_10, ← encRight_addZerosR_1]; execute 4
      exact closes_of_plus_in h (in_EL_n_n ((1, 0) :: L) (addZerosR 1 R'))
    · have h : (cfg_CR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_EL_n_n ((1, 0) :: L) ((0, 0) :: R') := by
        unfold cfg_CR_n_n cfg_EL_n_n; rw [encRight_mod4, hb3, encRight_03, encLeft_10, encRight_00]; execute 4
      exact closes_of_plus_in h (in_EL_n_n ((1, 0) :: L) ((0, 0) :: R'))
  · have h : (cfg_CR_n_n L ((d + 1, b) :: R')) [target_tm]⊢⁺ cfg_EL_n_n L (addZerosR 1 ((d, b) :: R')) := by
      unfold cfg_CR_n_n cfg_EL_n_n; rw [encRight_succ, ← encRight_addZerosR_1]; execute 3
    exact closes_of_plus_in h (in_EL_n_n L (addZerosR 1 ((d, b) :: R')))

-- Inner Loop System for #365
inductive InnerMode where
  | EL
  | AR
  | BR1
  | BR
  deriving DecidableEq

def cfg_InnerEL (L_tail : List (ℕ × ℕ)) (U : List UTok) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encU L_tail U) <{{E}} (encRight R)

def cfg_InnerAR (L_tail : List (ℕ × ℕ)) (U : List UTok) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encU L_tail U) {{A}}> (encRight R)

def cfg_InnerBR1 (L_tail : List (ℕ × ℕ)) (U : List UTok) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> encU L_tail U) {{B}}> (encRight R)

def cfg_InnerBR (L_tail : List (ℕ × ℕ)) (U : List UTok) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((0 : Fin 2) >> (1 : Fin 2) >> encU L_tail U) {{B}}> (encRight R)

def cfg_EL_00 (L_tail : List (ℕ × ℕ)) (U : List UTok) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((0 : Fin 2) >> (0 : Fin 2) >> encU L_tail U) <{{E}} (encRight R)

@[simp] def evalInner (m : InnerMode) (L_tail : List (ℕ × ℕ)) (U : List UTok) (R : List (ℕ × ℕ)) :
    Cfg (Fin 2) (Fin 6) :=
  match m with
  | .EL  => cfg_InnerEL L_tail U R
  | .AR  => cfg_InnerAR L_tail U R
  | .BR1 => cfg_InnerBR1 L_tail U R
  | .BR  => cfg_InnerBR L_tail U R

def InStackOrCloses (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  IsInStackSystem cfg ∨ Closes cfg

lemma closes_of_plus_inStackOrCloses {c1 c2 : Cfg (Fin 2) (Fin 6)}
    (h1 : (c1) [target_tm]⊢⁺ c2) (h2 : InStackOrCloses c2) : Closes c1 := by
  rcases h2 with hin | hcl
  · exact closes_of_plus_in h1 hin
  · exact closes_of_plus_closes h1 hcl

@[simp] def modeB : InnerMode → ℕ
  | .EL  => 0
  | .AR  => 0
  | .BR1 => 1
  | .BR  => 2

@[simp] def tokB : UTok → ℕ
  | .T0 => 0
  | .T1 => 1
  | .T2 => 1

@[simp] def uWeightB : List UTok → ℕ
  | [] => 0
  | t :: U => tokB t + uWeightB U

@[simp] def rModWeightB : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | 0, _ + 1 => 1
  | d' + 1, 0 => d' + 1
  | d' + 1, 1 => d'
  | d' + 1, 2 => d' + 1
  | d' + 1, _ + 3 => d'

@[simp] lemma mod4_0 : 0 % 4 = 0 := rfl
@[simp] lemma mod4_1 : 1 % 4 = 1 := rfl
@[simp] lemma mod4_2 : 2 % 4 = 2 := rfl
@[simp] lemma mod4_3 : 3 % 4 = 3 := rfl

@[simp] def rElemB (p : ℕ × ℕ) : ℕ :=
  rModWeightB p.1 (p.2 % 4)

@[simp] def rWeightB : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: R => rElemB p + rWeightB R

@[simp] def phiB (m : InnerMode) (U : List UTok) (R : List (ℕ × ℕ)) : ℕ :=
  modeB m + uWeightB U + rWeightB R

@[simp] def uBin : List UTok → ℕ
  | [] => 0
  | .T0 :: U => uBin U
  | .T1 :: U => 2 * uBin U + 1
  | .T2 :: U => 2 * uBin U

@[simp] def pow2 : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * pow2 k

@[simp] lemma pow2_add (a b : ℕ) : pow2 (a + b) = pow2 a * pow2 b := by
  induction a with
  | zero => simp [pow2]
  | succ a ih => simp [pow2, Nat.succ_add, ih, Nat.mul_assoc]

lemma pow2_pos (k : ℕ) : 1 ≤ pow2 k := by
  induction k with
  | zero => decide
  | succ k ih => simp [pow2]; omega

@[simp] lemma mul_two_mul (a b : ℕ) : a * (2 * b) = 2 * (a * b) := by
  rw [← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]

@[simp] lemma mul_four_mul (a b : ℕ) : a * (4 * b) = 4 * (a * b) := by
  rw [← Nat.mul_assoc, Nat.mul_comm a 4, Nat.mul_assoc]

@[simp] lemma length_addZerosR (k : ℕ) (R : List (ℕ × ℕ)) :
    (addZerosR k R).length = R.length := by
  rcases R with _ | ⟨⟨d, b⟩, Rt⟩ <;> rfl

@[simp] lemma rModWeightB_succ_succ (d r : ℕ) :
    rModWeightB (d + 1 + 1) r = rModWeightB (d + 1) r + 1 := by
  rcases r with _ | _ | _ | r <;> rfl

@[simp] lemma rElemB_succ_succ (d b : ℕ) :
    rElemB (d + 1 + 1, b) = rElemB (d + 1, b) + 1 := by
  simp only [rElemB, rModWeightB_succ_succ]

lemma rWeightB_addZerosR_1 (R : List (ℕ × ℕ)) :
    rWeightB (addZerosR 1 R) ≤ rWeightB R ∨
    rWeightB (addZerosR 1 R) = 1 + rWeightB R := by
  rcases R with _ | ⟨⟨_ | d, b⟩, Rt⟩
  · left; rfl
  · have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · simp only [addZerosR, rWeightB, rElemB, hb0, rModWeightB]; omega
    · simp only [addZerosR, rWeightB, rElemB, hb1, rModWeightB]; omega
    · simp only [addZerosR, rWeightB, rElemB, hb2, rModWeightB]; omega
    · simp only [addZerosR, rWeightB, rElemB, hb3, rModWeightB]; omega
  · right
    simp only [addZerosR, rWeightB, rElemB_succ_succ]
    omega

@[simp] def PhiBin : InnerMode → List UTok → List (ℕ × ℕ) → ℕ
  | .EL,  U, R => uBin U * pow2 (rWeightB R)
  | .AR,  U, R => (uBin U + 1) * pow2 (rWeightB R) - 1
  | .BR1, U, R => (2 * uBin U + 2) * pow2 (rWeightB R) - 1
  | .BR,  U, R => (4 * uBin U + 4) * pow2 (rWeightB R) - 1

@[simp] def stepMeasure : InnerMode → List UTok → List (ℕ × ℕ) → ℕ
  | .EL,  U, _ => U.length
  | .AR,  U, R => U.length + 3 * R.length + 2
  | .BR1, U, R => U.length + 3 * R.length + 2
  | .BR,  U, R => U.length + 3 * R.length + 2

def LexLt (m' : InnerMode) (U' : List UTok) (R' : List (ℕ × ℕ))
    (m : InnerMode) (U : List UTok) (R : List (ℕ × ℕ)) : Prop :=
  phiB m' U' R' < phiB m U R ∨
  (phiB m' U' R' = phiB m U R ∧ PhiBin m' U' R' < PhiBin m U R) ∨
  (phiB m' U' R' = phiB m U R ∧ PhiBin m' U' R' = PhiBin m U R ∧
    stepMeasure m' U' R' < stepMeasure m U R)

lemma close_via_inner {L_tail : List (ℕ × ℕ)} {m m' : InnerMode} {U U' : List UTok} {R R' : List (ℕ × ℕ)}
    (ih : ∀ m'' U'' R'', LexLt m'' U'' R'' m U R → InStackOrCloses (evalInner m'' L_tail U'' R''))
    (hstep : (evalInner m L_tail U R) [target_tm]⊢⁺ evalInner m' L_tail U' R')
    (hlex : LexLt m' U' R' m U R) :
    InStackOrCloses (evalInner m L_tail U R) :=
  Or.inr (closes_of_plus_inStackOrCloses hstep (ih m' U' R' hlex))

set_option linter.unusedSimpArgs false

lemma close_via_EL_00 {L_tail : List (ℕ × ℕ)} {U U2 : List UTok} {R R_new : List (ℕ × ℕ)}
    (ih : ∀ m' U' R', LexLt m' U' R' .EL U R → InStackOrCloses (evalInner m' L_tail U' R'))
    (hstep : (cfg_InnerEL L_tail U R) [target_tm]⊢⁺ cfg_EL_00 L_tail U2 R_new)
    (h_le : phiB .EL U2 R_new < phiB .EL U R ∨
      (phiB .EL U2 R_new = phiB .EL U R ∧
       PhiBin .EL U2 R_new ≤ PhiBin .EL U R ∧
       U2.length ≤ U.length)) :
    InStackOrCloses (cfg_InnerEL L_tail U R) := by
  right
  rcases U2 with _ | ⟨_ | _ | _, U3⟩
  · have heq : cfg_EL_00 L_tail [] R_new = cfg_EL_n_n (addZerosL 2 L_tail) R_new := by
      unfold cfg_EL_00 cfg_EL_n_n; rw [encU_nil, encLeft_addZerosL_2]
    rw [heq] at hstep
    exact closes_of_plus_in hstep (in_EL_n_n (addZerosL 2 L_tail) R_new)
  · have h2 : (cfg_EL_00 L_tail (.T0 :: U3) R_new) [target_tm]⊢⁺
        cfg_InnerEL L_tail U3 ((1, 1) :: R_new) := by
      unfold cfg_EL_00 cfg_InnerEL; rw [encU_T0, encRight_11]; execute 4
    apply closes_of_plus_inStackOrCloses (stepPlus_trans hstep h2)
    apply ih .EL U3 ((1, 1) :: R_new)
    simp only [LexLt, phiB, modeB, uWeightB, tokB, rWeightB, rElemB, mod4_0, mod4_1, mod4_2, mod4_3, rModWeightB,
      PhiBin, uBin, pow2_add, pow2, stepMeasure, List.length_cons,
      Nat.add_mul, Nat.mul_add, Nat.mul_assoc, mul_two_mul,
      Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
      true_and, and_true, true_or, or_true] at h_le ⊢
    omega
  · have h2 : (cfg_EL_00 L_tail (.T1 :: U3) R_new) [target_tm]⊢⁺
        cfg_InnerAR L_tail (.T0 :: .T2 :: U3) R_new := by
      unfold cfg_EL_00 cfg_InnerAR; rw [encU_T1, encU_T0, encU_T2]; execute 7
    apply closes_of_plus_inStackOrCloses (stepPlus_trans hstep h2)
    apply ih .AR (.T0 :: .T2 :: U3) R_new
    have hp := pow2_pos (rWeightB R_new)
    simp only [LexLt, phiB, modeB, uWeightB, tokB, rWeightB, rElemB, mod4_0, mod4_1, mod4_2, mod4_3, rModWeightB,
      PhiBin, uBin, pow2_add, pow2, stepMeasure, List.length_cons,
      Nat.add_mul, Nat.mul_add, Nat.mul_assoc, mul_two_mul,
      Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
      true_and, and_true, true_or, or_true] at h_le ⊢
    omega
  · have h2 : (cfg_EL_00 L_tail (.T2 :: U3) R_new) [target_tm]⊢⁺
        (((1 : Fin 2) >> encU L_tail U3) <{{E}}
          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R_new)) := by
      unfold cfg_EL_00; rw [encU_T2]; execute 4
    exact ⟨_, stepPlus_trans hstep h2, Or.inr (by simp [step, target_tm, E])⟩

macro "prove_lex_hb" hb:term "," rt:term : tactic => `(tactic| (
  have hp := pow2_pos (rWeightB $rt)
  simp only [LexLt, phiB, modeB, uWeightB, tokB, rWeightB, rElemB, $hb:term, mod4_0, mod4_1, mod4_2, mod4_3, rModWeightB,
    PhiBin, uBin, pow2_add, pow2, stepMeasure, List.length_cons, length_addZerosR,
    Nat.add_mul, Nat.mul_add, Nat.mul_assoc, mul_two_mul,
    Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
    true_and, and_true, true_or, or_true]
  try trivial
  try omega))

macro "prove_lex_add1" hb:term "," rt:term : tactic => `(tactic| (
  have hp := pow2_pos (rWeightB $rt)
  rcases rWeightB_addZerosR_1 $rt with h_add_le | h_add_eq
  · left
    simp only [phiB, modeB, uWeightB, tokB, rWeightB, rElemB, $hb:term, mod4_0, mod4_1, mod4_2, mod4_3, rModWeightB]
    omega
  · simp only [LexLt, phiB, modeB, uWeightB, tokB, rWeightB, rElemB, $hb:term, mod4_0, mod4_1, mod4_2, mod4_3, rModWeightB,
      PhiBin, uBin, h_add_eq, pow2_add, pow2, stepMeasure, List.length_cons, length_addZerosR,
      Nat.add_mul, Nat.mul_add, Nat.mul_assoc, mul_two_mul,
      Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
      true_and, and_true, true_or, or_true]
    try trivial
    try omega))

lemma inner_step_EL (L_tail : List (ℕ × ℕ)) (U : List UTok) (R : List (ℕ × ℕ))
    (ih : ∀ m' U' R', LexLt m' U' R' .EL U R → InStackOrCloses (evalInner m' L_tail U' R')) :
    InStackOrCloses (evalInner .EL L_tail U R) := by
  rcases U with _ | ⟨_ | _ | _, _ | ⟨_ | _ | _, U2⟩⟩
  · left
    simpa [evalInner, cfg_InnerEL, encU_nil, cfg_EL_n_n] using in_EL_n_n L_tail R
  · left
    have heq : evalInner .EL L_tail [.T0] R = cfg_EL_n_n ((0, 0) :: L_tail) R := by
      unfold evalInner cfg_InnerEL cfg_EL_n_n; rw [encU_T0, encU_nil, encLeft_00]
    rw [heq]; exact in_EL_n_n ((0, 0) :: L_tail) R
  · have hstep : (cfg_InnerEL L_tail (.T0 :: .T0 :: U2) R) [target_tm]⊢⁺ cfg_EL_00 L_tail U2 ((0, 0) :: R) := by
      unfold cfg_InnerEL cfg_EL_00; rw [encU_T0, encU_T0, encRight_00]; execute 6
    apply close_via_EL_00 ih hstep
    right
    simp only [phiB, modeB, uWeightB, tokB, rWeightB, rElemB, mod4_0, mod4_1, mod4_2, mod4_3, rModWeightB,
      PhiBin, uBin, pow2_add, pow2, List.length_cons,
      Nat.add_mul, Nat.mul_add, Nat.mul_assoc, mul_two_mul,
      Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
      true_and, and_true]
    omega
  · have hstep : (evalInner .EL L_tail (.T0 :: .T1 :: U2) R) [target_tm]⊢⁺
        evalInner .EL L_tail U2 ((1, 2) :: R) := by
      unfold evalInner cfg_InnerEL; rw [encU_T0, encU_T1, encRight_12]; execute 5
    apply close_via_inner ih hstep
    have hp := pow2_pos (rWeightB R)
    simp only [LexLt, phiB, modeB, uWeightB, tokB, rWeightB, rElemB, mod4_0, mod4_1, mod4_2, mod4_3, rModWeightB,
      PhiBin, uBin, pow2_add, pow2, stepMeasure, List.length_cons,
      Nat.add_mul, Nat.mul_add, Nat.mul_assoc, mul_two_mul,
      Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
      true_and, and_true, true_or, or_true]
    omega
  · have hstep : (cfg_InnerEL L_tail (.T0 :: .T2 :: U2) R) [target_tm]⊢⁺ cfg_EL_00 L_tail U2 ((1, 0) :: R) := by
      unfold cfg_InnerEL cfg_EL_00; rw [encU_T0, encU_T2, encRight_10]; execute 11
    apply close_via_EL_00 ih hstep
    right
    simp only [phiB, modeB, uWeightB, tokB, rWeightB, rElemB, mod4_0, mod4_1, mod4_2, mod4_3, rModWeightB,
      PhiBin, uBin, pow2_add, pow2, List.length_cons,
      Nat.add_mul, Nat.mul_add, Nat.mul_assoc, mul_two_mul,
      Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
      true_and, and_true]
    omega
  · have hstep : (cfg_InnerEL L_tail [.T1] R) [target_tm]⊢⁺ cfg_EL_00 L_tail [] (addZerosR 1 R) := by
      unfold cfg_InnerEL cfg_EL_00; rw [encU_T1, ← encRight_addZerosR_1]; execute 5
    apply close_via_EL_00 ih hstep
    have hp := pow2_pos (rWeightB R)
    rcases rWeightB_addZerosR_1 R with h_le | h_eq
    · left; simp only [phiB, modeB, uWeightB, tokB]; omega
    · right
      simp only [phiB, modeB, uWeightB, tokB, PhiBin, uBin, h_eq, pow2_add, pow2,
        List.length_cons, List.length_nil, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero,
        Nat.zero_add, Nat.add_zero, true_and, and_true]
      omega
  · have hstep : (cfg_InnerEL L_tail (.T1 :: .T0 :: U2) R) [target_tm]⊢⁺
        cfg_EL_00 L_tail (.T0 :: U2) (addZerosR 1 R) := by
      unfold cfg_InnerEL cfg_EL_00; rw [encU_T1, ← encRight_addZerosR_1]; execute 5
    apply close_via_EL_00 ih hstep
    have hp := pow2_pos (rWeightB R)
    rcases rWeightB_addZerosR_1 R with h_le | h_eq
    · left; simp only [phiB, modeB, uWeightB, tokB]; omega
    · right
      simp only [phiB, modeB, uWeightB, tokB, PhiBin, uBin, h_eq, pow2_add, pow2,
        List.length_cons, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, mul_two_mul,
        Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
        true_and, and_true]
      omega
  · have hstep : (cfg_InnerEL L_tail (.T1 :: .T1 :: U2) R) [target_tm]⊢⁺
        cfg_EL_00 L_tail (.T1 :: U2) (addZerosR 1 R) := by
      unfold cfg_InnerEL cfg_EL_00; rw [encU_T1, ← encRight_addZerosR_1]; execute 5
    apply close_via_EL_00 ih hstep
    have hp := pow2_pos (rWeightB R)
    rcases rWeightB_addZerosR_1 R with h_le | h_eq
    · left; simp only [phiB, modeB, uWeightB, tokB]; omega
    · right
      simp only [phiB, modeB, uWeightB, tokB, PhiBin, uBin, h_eq, pow2_add, pow2,
        List.length_cons, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, mul_two_mul,
        Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
        true_and, and_true]
      omega
  · have hstep : (cfg_InnerEL L_tail (.T1 :: .T2 :: U2) R) [target_tm]⊢⁺
        cfg_EL_00 L_tail (.T2 :: U2) (addZerosR 1 R) := by
      unfold cfg_InnerEL cfg_EL_00; rw [encU_T1, ← encRight_addZerosR_1]; execute 5
    apply close_via_EL_00 ih hstep
    have hp := pow2_pos (rWeightB R)
    rcases rWeightB_addZerosR_1 R with h_le | h_eq
    · left; simp only [phiB, modeB, uWeightB, tokB]; omega
    · right
      simp only [phiB, modeB, uWeightB, tokB, PhiBin, uBin, h_eq, pow2_add, pow2,
        List.length_cons, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, mul_two_mul,
        Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
        true_and, and_true]
      omega
  · right
    rcases L_tail with _ | ⟨⟨_ | _ | _ | a2, b2⟩, L''⟩
    · have h : (evalInner .EL [] [.T2] R) [target_tm]⊢⁺ cfg_BR_1_n [] ((0, 3) :: R) := by
        unfold evalInner cfg_InnerEL cfg_BR_1_n; rw [encU_T2, encU_nil, encRight_03]; execute 6
      exact closes_of_plus_in h (in_BR_1_n [] ((0, 3) :: R))
    · have h : (evalInner .EL ((0, b2) :: L'') [.T2] R) [target_tm]⊢⁺ cfg_EL_n_n (addZerosL 2 L'') ((0, 1) :: R) := by
        unfold evalInner cfg_InnerEL cfg_EL_n_n
        rw [encU_T2, encU_nil, encLeft_mod1 0 b2, encLeft_00, ← encLeft_addZerosL_2, encRight_01]; execute 7
      exact closes_of_plus_in h (in_EL_n_n (addZerosL 2 L'') ((0, 1) :: R))
    · have h : (evalInner .EL ((1, b2) :: L'') [.T2] R) [target_tm]⊢⁺ cfg_EL_n_n L'' ((1, 3) :: R) := by
        unfold evalInner cfg_InnerEL cfg_EL_n_n
        rw [encU_T2, encU_nil, encLeft_mod1 1 b2, encLeft_10, encRight_13]; execute 6
      exact closes_of_plus_in h (in_EL_n_n L'' ((1, 3) :: R))
    · have h : (evalInner .EL ((2, b2) :: L'') [.T2] R) [target_tm]⊢⁺ cfg_EL_n_n ((1, 0) :: L'') ((0, 0) :: (0, 0) :: R) := by
        unfold evalInner cfg_InnerEL cfg_EL_n_n
        rw [encU_T2, encU_nil, encLeft_mod1 2 b2, encLeft_20, encLeft_10, encRight_00, encRight_00]; execute 16
      exact closes_of_plus_in h (in_EL_n_n ((1, 0) :: L'') ((0, 0) :: (0, 0) :: R))
    · have h : (evalInner .EL ((a2 + 3, b2) :: L'') [.T2] R) [target_tm]⊢⁺ cfg_BR_1_n ((a2, b2) :: L'') ((0, 3) :: R) := by
        unfold evalInner cfg_InnerEL cfg_BR_1_n
        rw [encU_T2, encU_nil, encLeft_succ (a2 + 2), encLeft_succ (a2 + 1), encLeft_succ a2, encRight_03]; execute 6
      exact closes_of_plus_in h (in_BR_1_n ((a2, b2) :: L'') ((0, 3) :: R))
  · have hstep : (cfg_InnerEL L_tail (.T2 :: .T0 :: U2) R) [target_tm]⊢⁺ cfg_EL_00 L_tail U2 ((0, 1) :: R) := by
      unfold cfg_InnerEL cfg_EL_00; rw [encU_T2, encU_T0, encRight_01]; execute 7
    apply close_via_EL_00 ih hstep
    right
    simp only [phiB, modeB, uWeightB, tokB, rWeightB, rElemB, mod4_0, mod4_1, mod4_2, mod4_3, rModWeightB,
      PhiBin, uBin, pow2_add, pow2, List.length_cons,
      Nat.add_mul, Nat.mul_add, Nat.mul_assoc, mul_two_mul,
      Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
      true_and, and_true]
    omega
  · have hstep : (evalInner .EL L_tail (.T2 :: .T1 :: U2) R) [target_tm]⊢⁺
        evalInner .EL L_tail U2 ((1, 3) :: R) := by
      unfold evalInner cfg_InnerEL; rw [encU_T2, encU_T1, encRight_13]; execute 6
    apply close_via_inner ih hstep
    left
    simp only [phiB, modeB, uWeightB, tokB, rWeightB, rElemB, mod4_0, mod4_1, mod4_2, mod4_3, rModWeightB]
    omega
  · have hstep : (cfg_InnerEL L_tail (.T2 :: .T2 :: U2) R) [target_tm]⊢⁺ cfg_EL_00 L_tail U2 ((1, 1) :: R) := by
      unfold cfg_InnerEL cfg_EL_00; rw [encU_T2, encU_T2, encRight_11]; execute 12
    apply close_via_EL_00 ih hstep
    left
    simp only [phiB, modeB, uWeightB, tokB, rWeightB, rElemB, mod4_0, mod4_1, mod4_2, mod4_3, rModWeightB]
    omega

lemma inner_step_AR (L_tail : List (ℕ × ℕ)) (U : List UTok) (R : List (ℕ × ℕ))
    (ih : ∀ m' U' R', LexLt m' U' R' .AR U R → InStackOrCloses (evalInner m' L_tail U' R')) :
    InStackOrCloses (evalInner .AR L_tail U R) := by
  rcases R with _ | ⟨⟨_ | _ | _ | d, b⟩, Rt⟩
  · have hstep : (evalInner .AR L_tail U []) [target_tm]⊢⁺ evalInner .EL L_tail (.T0 :: U) [] := by
      unfold evalInner cfg_InnerAR cfg_InnerEL; rw [encU_T0]; execute 5
    apply close_via_inner ih hstep
    simp only [LexLt, phiB, modeB, uWeightB, tokB, rWeightB, PhiBin, uBin, pow2, stepMeasure,
      List.length_cons, List.length_nil, Nat.mul_one, Nat.zero_add, Nat.add_zero,
      true_and, and_true, true_or, or_true]
    omega
  · have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · have hstep : (evalInner .AR L_tail U ((0, b) :: Rt)) [target_tm]⊢⁺ evalInner .AR L_tail (.T0 :: U) Rt := by
        unfold evalInner cfg_InnerAR; rw [encRight_mod4, hb0, encRight_00, encU_T0]; execute 2
      apply close_via_inner ih hstep; prove_lex_hb hb0, Rt
    · have hstep : (evalInner .AR L_tail U ((0, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T0 :: U) (addZerosR 1 Rt) := by
        unfold evalInner cfg_InnerAR cfg_InnerEL; rw [encRight_mod4, hb1, encRight_01, encU_T0, ← encRight_addZerosR_1]; execute 3
      apply close_via_inner ih hstep; prove_lex_add1 hb1, Rt
    · have hstep : (evalInner .AR L_tail U ((0, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T0 :: U) ((0, 0) :: Rt) := by
        unfold evalInner cfg_InnerAR cfg_InnerEL; rw [encRight_mod4, hb2, encRight_02, encU_T0, encRight_00]; execute 3
      apply close_via_inner ih hstep; prove_lex_hb hb2, Rt
    · have hstep : (evalInner .AR L_tail U ((0, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T0 :: U) ((0, 1) :: Rt) := by
        unfold evalInner cfg_InnerAR cfg_InnerEL; rw [encRight_mod4, hb3, encRight_03, encU_T0, encRight_01]; execute 3
      apply close_via_inner ih hstep; prove_lex_hb hb3, Rt
  · have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · have hstep : (evalInner .AR L_tail U ((1, b) :: Rt)) [target_tm]⊢⁺ evalInner .BR1 L_tail (.T0 :: U) Rt := by
        unfold evalInner cfg_InnerAR cfg_InnerBR1; rw [encRight_mod4, hb0, encRight_10, encU_T0]; execute 3
      apply close_via_inner ih hstep; prove_lex_hb hb0, Rt
    · have hstep : (evalInner .AR L_tail U ((1, b) :: Rt)) [target_tm]⊢⁺ evalInner .AR L_tail (.T0 :: .T0 :: U) Rt := by
        unfold evalInner cfg_InnerAR; rw [encRight_mod4, hb1, encRight_11, encU_T0, encU_T0]; execute 4
      apply close_via_inner ih hstep; prove_lex_hb hb1, Rt
    · have hstep : (evalInner .AR L_tail U ((1, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T0 :: .T0 :: U) (addZerosR 1 Rt) := by
        unfold evalInner cfg_InnerAR cfg_InnerEL; rw [encRight_mod4, hb2, encRight_12, encU_T0, encU_T0, ← encRight_addZerosR_1]; execute 5
      apply close_via_inner ih hstep; prove_lex_add1 hb2, Rt
    · have hstep : (evalInner .AR L_tail U ((1, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T0 :: .T0 :: U) ((0, 0) :: Rt) := by
        unfold evalInner cfg_InnerAR cfg_InnerEL; rw [encRight_mod4, hb3, encRight_13, encU_T0, encU_T0, encRight_00]; execute 5
      apply close_via_inner ih hstep; prove_lex_hb hb3, Rt
  · have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · have hstep : (evalInner .AR L_tail U ((2, b) :: Rt)) [target_tm]⊢⁺ evalInner .BR L_tail (.T0 :: U) Rt := by
        unfold evalInner cfg_InnerAR cfg_InnerBR; rw [encRight_succ 1 b, encRight_mod4 1 b, hb0, encRight_10, encU_T0]; execute 4
      apply close_via_inner ih hstep; prove_lex_hb hb0, Rt
    · have hstep : (evalInner .AR L_tail U ((2, b) :: Rt)) [target_tm]⊢⁺ evalInner .AR L_tail (.T1 :: .T0 :: U) Rt := by
        unfold evalInner cfg_InnerAR; rw [encRight_succ 1 b, encRight_mod4 1 b, hb1, encRight_11, encU_T1, encU_T0]; execute 5
      apply close_via_inner ih hstep; prove_lex_hb hb1, Rt
    · have hstep : (evalInner .AR L_tail U ((2, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T1 :: .T0 :: U) (addZerosR 1 Rt) := by
        unfold evalInner cfg_InnerAR cfg_InnerEL; rw [encRight_succ 1 b, encRight_mod4 1 b, hb2, encRight_12, encU_T1, encU_T0, ← encRight_addZerosR_1]; execute 6
      apply close_via_inner ih hstep; prove_lex_add1 hb2, Rt
    · have hstep : (evalInner .AR L_tail U ((2, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T1 :: .T0 :: U) ((0, 0) :: Rt) := by
        unfold evalInner cfg_InnerAR cfg_InnerEL; rw [encRight_succ 1 b, encRight_mod4 1 b, hb3, encRight_13, encU_T1, encU_T0, encRight_00]; execute 6
      apply close_via_inner ih hstep; prove_lex_hb hb3, Rt
  · have hstep : (evalInner .AR L_tail U ((d + 3, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T0 :: U) ((d + 1, b) :: Rt) := by
      unfold evalInner cfg_InnerAR cfg_InnerEL
      rw [encRight_succ (d + 2) b, encRight_succ (d + 1) b, encRight_succ d b, encU_T0]; execute 5
    apply close_via_inner ih hstep
    left
    simp only [phiB, modeB, uWeightB, tokB, rWeightB, rElemB_succ_succ]
    omega

lemma inner_step_BR1 (L_tail : List (ℕ × ℕ)) (U : List UTok) (R : List (ℕ × ℕ))
    (ih : ∀ m' U' R', LexLt m' U' R' .BR1 U R → InStackOrCloses (evalInner m' L_tail U' R')) :
    InStackOrCloses (evalInner .BR1 L_tail U R) := by
  rcases R with _ | ⟨⟨_ | _ | d, b⟩, Rt⟩
  · have hstep : (evalInner .BR1 L_tail U []) [target_tm]⊢⁺ evalInner .EL L_tail (.T0 :: U) [] := by
      unfold evalInner cfg_InnerBR1 cfg_InnerEL; rw [encU_T0]; execute 4
    apply close_via_inner ih hstep
    left; simp only [phiB, modeB, uWeightB, tokB, rWeightB]; omega
  · have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · have hstep : (evalInner .BR1 L_tail U ((0, b) :: Rt)) [target_tm]⊢⁺ evalInner .BR1 L_tail (.T0 :: U) Rt := by
        unfold evalInner cfg_InnerBR1; rw [encRight_mod4, hb0, encRight_00, encU_T0]; execute 2
      apply close_via_inner ih hstep; prove_lex_hb hb0, Rt
    · have hstep : (evalInner .BR1 L_tail U ((0, b) :: Rt)) [target_tm]⊢⁺ evalInner .AR L_tail (.T0 :: .T0 :: U) Rt := by
        unfold evalInner cfg_InnerBR1 cfg_InnerAR; rw [encRight_mod4, hb1, encRight_01, encU_T0, encU_T0]; execute 3
      apply close_via_inner ih hstep; prove_lex_hb hb1, Rt
    · have hstep : (evalInner .BR1 L_tail U ((0, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T0 :: .T0 :: U) (addZerosR 1 Rt) := by
        unfold evalInner cfg_InnerBR1 cfg_InnerEL; rw [encRight_mod4, hb2, encRight_02, encU_T0, encU_T0, ← encRight_addZerosR_1]; execute 4
      apply close_via_inner ih hstep; prove_lex_add1 hb2, Rt
    · have hstep : (evalInner .BR1 L_tail U ((0, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T0 :: .T0 :: U) ((0, 0) :: Rt) := by
        unfold evalInner cfg_InnerBR1 cfg_InnerEL; rw [encRight_mod4, hb3, encRight_03, encU_T0, encU_T0, encRight_00]; execute 4
      apply close_via_inner ih hstep; prove_lex_hb hb3, Rt
  · have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · have hstep : (evalInner .BR1 L_tail U ((1, b) :: Rt)) [target_tm]⊢⁺ evalInner .BR L_tail (.T0 :: U) Rt := by
        unfold evalInner cfg_InnerBR1 cfg_InnerBR; rw [encRight_mod4, hb0, encRight_10, encU_T0]; execute 3
      apply close_via_inner ih hstep; prove_lex_hb hb0, Rt
    · have hstep : (evalInner .BR1 L_tail U ((1, b) :: Rt)) [target_tm]⊢⁺ evalInner .AR L_tail (.T1 :: .T0 :: U) Rt := by
        unfold evalInner cfg_InnerBR1 cfg_InnerAR; rw [encRight_mod4, hb1, encRight_11, encU_T1, encU_T0]; execute 4
      apply close_via_inner ih hstep; prove_lex_hb hb1, Rt
    · have hstep : (evalInner .BR1 L_tail U ((1, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T1 :: .T0 :: U) (addZerosR 1 Rt) := by
        unfold evalInner cfg_InnerBR1 cfg_InnerEL; rw [encRight_mod4, hb2, encRight_12, encU_T1, encU_T0, ← encRight_addZerosR_1]; execute 5
      apply close_via_inner ih hstep; prove_lex_add1 hb2, Rt
    · have hstep : (evalInner .BR1 L_tail U ((1, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T1 :: .T0 :: U) ((0, 0) :: Rt) := by
        unfold evalInner cfg_InnerBR1 cfg_InnerEL; rw [encRight_mod4, hb3, encRight_13, encU_T1, encU_T0, encRight_00]; execute 5
      apply close_via_inner ih hstep; prove_lex_hb hb3, Rt
  · have hstep : (evalInner .BR1 L_tail U ((d + 2, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T0 :: U) ((d + 1, b) :: Rt) := by
      unfold evalInner cfg_InnerBR1 cfg_InnerEL
      rw [encRight_succ (d + 1) b, encRight_succ d b, encU_T0]; execute 4
    apply close_via_inner ih hstep
    left
    simp only [phiB, modeB, uWeightB, tokB, rWeightB, rElemB_succ_succ]
    omega

lemma inner_step_BR (L_tail : List (ℕ × ℕ)) (U : List UTok) (R : List (ℕ × ℕ))
    (ih : ∀ m' U' R', LexLt m' U' R' .BR U R → InStackOrCloses (evalInner m' L_tail U' R')) :
    InStackOrCloses (evalInner .BR L_tail U R) := by
  rcases R with _ | ⟨⟨_ | _ | d, b⟩, Rt⟩
  · have hstep : (evalInner .BR L_tail U []) [target_tm]⊢⁺ evalInner .EL L_tail (.T1 :: U) [] := by
      unfold evalInner cfg_InnerBR cfg_InnerEL; rw [encU_T1]; execute 4
    apply close_via_inner ih hstep
    left; simp only [phiB, modeB, uWeightB, tokB, rWeightB]; omega
  · have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · have hstep : (evalInner .BR L_tail U ((0, b) :: Rt)) [target_tm]⊢⁺ evalInner .BR1 L_tail (.T1 :: U) Rt := by
        unfold evalInner cfg_InnerBR cfg_InnerBR1; rw [encRight_mod4, hb0, encRight_00, encU_T1]; execute 2
      apply close_via_inner ih hstep; prove_lex_hb hb0, Rt
    · have hstep : (evalInner .BR L_tail U ((0, b) :: Rt)) [target_tm]⊢⁺ evalInner .AR L_tail (.T0 :: .T1 :: U) Rt := by
        unfold evalInner cfg_InnerBR cfg_InnerAR; rw [encRight_mod4, hb1, encRight_01, encU_T0, encU_T1]; execute 3
      apply close_via_inner ih hstep; prove_lex_hb hb1, Rt
    · have hstep : (evalInner .BR L_tail U ((0, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T0 :: .T1 :: U) (addZerosR 1 Rt) := by
        unfold evalInner cfg_InnerBR cfg_InnerEL; rw [encRight_mod4, hb2, encRight_02, encU_T0, encU_T1, ← encRight_addZerosR_1]; execute 4
      apply close_via_inner ih hstep; prove_lex_add1 hb2, Rt
    · have hstep : (evalInner .BR L_tail U ((0, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T0 :: .T1 :: U) ((0, 0) :: Rt) := by
        unfold evalInner cfg_InnerBR cfg_InnerEL; rw [encRight_mod4, hb3, encRight_03, encU_T0, encU_T1, encRight_00]; execute 4
      apply close_via_inner ih hstep; prove_lex_hb hb3, Rt
  · have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · have hstep : (evalInner .BR L_tail U ((1, b) :: Rt)) [target_tm]⊢⁺ evalInner .BR L_tail (.T1 :: U) Rt := by
        unfold evalInner cfg_InnerBR; rw [encRight_mod4, hb0, encRight_10, encU_T1]; execute 3
      apply close_via_inner ih hstep; prove_lex_hb hb0, Rt
    · have hstep : (evalInner .BR L_tail U ((1, b) :: Rt)) [target_tm]⊢⁺ evalInner .AR L_tail (.T1 :: .T1 :: U) Rt := by
        unfold evalInner cfg_InnerBR cfg_InnerAR; rw [encRight_mod4, hb1, encRight_11, encU_T1, encU_T1]; execute 4
      apply close_via_inner ih hstep; prove_lex_hb hb1, Rt
    · have hstep : (evalInner .BR L_tail U ((1, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T1 :: .T1 :: U) (addZerosR 1 Rt) := by
        unfold evalInner cfg_InnerBR cfg_InnerEL; rw [encRight_mod4, hb2, encRight_12, encU_T1, encU_T1, ← encRight_addZerosR_1]; execute 5
      apply close_via_inner ih hstep; prove_lex_add1 hb2, Rt
    · have hstep : (evalInner .BR L_tail U ((1, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T1 :: .T1 :: U) ((0, 0) :: Rt) := by
        unfold evalInner cfg_InnerBR cfg_InnerEL; rw [encRight_mod4, hb3, encRight_13, encU_T1, encU_T1, encRight_00]; execute 5
      apply close_via_inner ih hstep; prove_lex_hb hb3, Rt
  · have hstep : (evalInner .BR L_tail U ((d + 2, b) :: Rt)) [target_tm]⊢⁺ evalInner .EL L_tail (.T1 :: U) ((d + 1, b) :: Rt) := by
      unfold evalInner cfg_InnerBR cfg_InnerEL
      rw [encRight_succ (d + 1) b, encRight_succ d b, encU_T1]; execute 4
    apply close_via_inner ih hstep
    left
    simp only [phiB, modeB, uWeightB, tokB, rWeightB, rElemB_succ_succ]
    omega

lemma inner_step (L_tail : List (ℕ × ℕ)) (m : InnerMode) (U : List UTok) (R : List (ℕ × ℕ))
    (ih : ∀ m' U' R', LexLt m' U' R' m U R → InStackOrCloses (evalInner m' L_tail U' R')) :
    InStackOrCloses (evalInner m L_tail U R) := by
  cases m with
  | EL  => exact inner_step_EL L_tail U R ih
  | AR  => exact inner_step_AR L_tail U R ih
  | BR1 => exact inner_step_BR1 L_tail U R ih
  | BR  => exact inner_step_BR L_tail U R ih

theorem inner_terminates (L_tail : List (ℕ × ℕ)) :
    ∀ B Bin S m U R,
      phiB m U R = B → PhiBin m U R = Bin → stepMeasure m U R = S →
      InStackOrCloses (evalInner m L_tail U R) := by
  intro B
  induction B using Nat.strong_induction_on with
  | h B ihB =>
    intro Bin
    induction Bin using Nat.strong_induction_on with
    | h Bin ihBin =>
      intro S
      induction S using Nat.strong_induction_on with
      | h S ihS =>
        intro m U R hB hBin hS
        apply inner_step L_tail m U R
        intro m' U' R' hlex
        rcases hlex with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · exact ihB _ (hB ▸ h1) _ _ _ _ _ rfl rfl rfl
        · exact ihBin _ (hBin ▸ h2) _ _ _ _ (hB ▸ h1) rfl rfl
        · exact ihS _ (hS ▸ h3) _ _ _ (hB ▸ h1) (hBin ▸ h2) rfl

-- 5. Closure of EL_n_n
lemma close_EL_n_n (L R : List (ℕ × ℕ)) : Closes (cfg_EL_n_n L R) := by
  rcases L with _ | ⟨⟨_ | _ | _ | _ | a, b⟩, L'⟩
  · have h : (cfg_EL_n_n [] R) [target_tm]⊢⁺ cfg_AR_n_n [(0, 0), (0, 0)] R := by
      unfold cfg_EL_n_n cfg_AR_n_n; rw [encLeft_00, encLeft_00]; execute 7
    exact closes_of_plus_in h (in_AR_n_n [(0, 0), (0, 0)] R)
  · rcases L' with _ | ⟨⟨_ | _ | _ | a2, b2⟩, L''⟩
    · have h : (cfg_EL_n_n [(0, b)] R) [target_tm]⊢⁺ cfg_BR_1_n [] ((0, 2) :: R) := by
        unfold cfg_EL_n_n cfg_BR_1_n; rw [encLeft_mod1 0 b, encLeft_00, encRight_02]; execute 5
      exact closes_of_plus_in h (in_BR_1_n [] ((0, 2) :: R))
    · have h : (cfg_EL_n_n ((0, b) :: (0, b2) :: L'') R) [target_tm]⊢⁺ cfg_EL_n_n (addZerosL 2 L'') ((0, 0) :: R) := by
        unfold cfg_EL_n_n; rw [encLeft_mod1 0 b, encLeft_00, encLeft_mod1 0 b2, encLeft_00, ← encLeft_addZerosL_2, encRight_00]; execute 6
      exact closes_of_plus_in h (in_EL_n_n (addZerosL 2 L'') ((0, 0) :: R))
    · have h : (cfg_EL_n_n ((0, b) :: (1, b2) :: L'') R) [target_tm]⊢⁺ cfg_EL_n_n L'' ((1, 2) :: R) := by
        unfold cfg_EL_n_n; rw [encLeft_mod1 0 b, encLeft_00, encLeft_mod1 1 b2, encLeft_10, encRight_12]; execute 5
      exact closes_of_plus_in h (in_EL_n_n L'' ((1, 2) :: R))
    · have h : (cfg_EL_n_n ((0, b) :: (2, b2) :: L'') R) [target_tm]⊢⁺ cfg_EL_n_n ((1, 0) :: L'') ((0, 0) :: addZerosR 1 R) := by
        unfold cfg_EL_n_n; rw [encLeft_mod1 0 b, encLeft_00, encLeft_mod1 2 b2, encLeft_20, encLeft_10, encRight_00, ← encRight_addZerosR_1]; execute 15
      exact closes_of_plus_in h (in_EL_n_n ((1, 0) :: L'') ((0, 0) :: addZerosR 1 R))
    · have h : (cfg_EL_n_n ((0, b) :: (a2 + 3, b2) :: L'') R) [target_tm]⊢⁺ cfg_BR_1_n ((a2, b2) :: L'') ((0, 2) :: R) := by
        unfold cfg_EL_n_n cfg_BR_1_n; rw [encLeft_mod1 0 b, encLeft_00, encLeft_succ (a2 + 2), encLeft_succ (a2 + 1), encLeft_succ a2, encRight_02]; execute 5
      exact closes_of_plus_in h (in_BR_1_n ((a2, b2) :: L'') ((0, 2) :: R))
  · have h : (cfg_EL_n_n ((1, b) :: L') R) [target_tm]⊢⁺ cfg_EL_n_n (addZerosL 2 L') (addZerosR 1 R) := by
      unfold cfg_EL_n_n; rw [encLeft_mod1 1 b, encLeft_10, ← encLeft_addZerosL_2, ← encRight_addZerosR_1]; execute 5
    exact closes_of_plus_in h (in_EL_n_n (addZerosL 2 L') (addZerosR 1 R))
  · have h : (cfg_EL_n_n ((2, b) :: L') R) [target_tm]⊢⁺ cfg_EL_n_n L' ((1, 1) :: R) := by
      unfold cfg_EL_n_n; rw [encLeft_mod1 2 b, encLeft_20, encRight_11]; execute 4
    exact closes_of_plus_in h (in_EL_n_n L' ((1, 1) :: R))
  · have h : (cfg_EL_n_n ((3, b) :: L') R) [target_tm]⊢⁺ evalInner .AR L' [.T0, .T2] R := by
      unfold cfg_EL_n_n evalInner cfg_InnerAR
      rw [encLeft_mod1 3 b, encLeft_30, encU_T0, encU_T2, encU_nil]; execute 7
    exact closes_of_plus_inStackOrCloses h (inner_terminates L' _ _ _ .AR [.T0, .T2] R rfl rfl rfl)
  · have h : (cfg_EL_n_n ((a + 4, b) :: L') R) [target_tm]⊢⁺ cfg_AR_n_n ((0, 0) :: (0, 0) :: (a, b) :: L') R := by
      unfold cfg_EL_n_n cfg_AR_n_n
      rw [encLeft_succ (a + 3), encLeft_succ (a + 2), encLeft_succ (a + 1), encLeft_succ a, encLeft_00, encLeft_00]; execute 7
    exact closes_of_plus_in h (in_AR_n_n ((0, 0) :: (0, 0) :: (a, b) :: L') R)

theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    Closes cfg := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m
  · exact close_AR_n_n L R
  · exact close_BR_n_n L R
  · exact close_BR_1_n L R
  · exact close_CR_n_n L R
  · exact close_EL_n_n L R

lemma audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | AR_n_n => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | BR_n_n => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | BR_1_n => exact ⟨B, .id [1], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | CR_n_n => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | EL_n_n => exact ⟨E, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.EL_n_n, [(2, 0), (0, 0)], [(0, 0)], ?_, by decide,
    ⟨(2, 0), by decide, by decide⟩⟩
  rw [init_nil]
  dsimp only [evalStackCfg, cfg_EL_n_n]
  rw [encLeft_20, encLeft_00, encLeft_nil, encRight_00, encRight_nil]
  execute 40

theorem audit_block_encoding :
    ∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ a b L, encLeft ((a, b) :: L) =
        (encLeft L <+ (([(1 : Fin 2)] : List (Fin 2)) ^ (sepL + b % maxSepL))) <+
          (([(0 : Fin 2)] : List (Fin 2)) ^ (strideL * a + offsetL))) ∧
      (∀ d b R, encRight ((d, b) :: R) =
        (([(0 : Fin 2)] : List (Fin 2)) ^ (strideR * d + offsetR)) +>
          ((([(1 : Fin 2)] : List (Fin 2)) ^ (sepR + b % maxSepR)) +> encRight R)) :=
  ⟨1, 1, 1, 1, 1, 1, 1, 4, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.AR_n_n, .BR_n_n, .BR_1_n, .CR_n_n, .EL_n_n], by decide, fun m => by cases m <;> decide⟩

-- ============================================================================
-- Wave 17: Multi-Step Contractions, Non-Halting Closures, and Trajectory Shield
-- ============================================================================

private lemma stepStar_refl (c : Cfg (Fin 2) (Fin 6)) : c [target_tm]⊢* c :=
  ⟨0, rfl⟩

private lemma replicate_succ_snoc {α : Type*} (n : ℕ) (x : α) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (x :: ·) ih

lemma ar_step_00 (L R' : List (ℕ × ℕ)) :
    (cfg_AR_n_n L ((0, 0) :: R')) [target_tm]⊢⁺ cfg_AR_n_n ((0, 0) :: L) R' := by
  unfold cfg_AR_n_n; rw [encRight_00, encLeft_00]; execute 2

theorem ar_drain_00_steps (k : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_AR_n_n L (List.replicate k (0, 0) ++ R)) [target_tm]⊢*
      cfg_AR_n_n (List.replicate k (0, 0) ++ L) R := by
  induction k generalizing R with
  | zero => simpa using stepStar_refl _
  | succ k ih =>
    have hR : List.replicate (k + 1) (0, 0) ++ R = List.replicate k (0, 0) ++ ((0, 0) :: R) := by
      rw [replicate_succ_snoc k (0, 0), List.append_assoc]; rfl
    rw [hR, List.replicate_succ, List.cons_append]
    exact stepStar_trans (ih ((0, 0) :: R))
      (stepPlus_stepStar (ar_step_00 (List.replicate k (0, 0) ++ L) R))

lemma br1_step_00 (L R' : List (ℕ × ℕ)) :
    (cfg_BR_1_n L ((0, 0) :: R')) [target_tm]⊢⁺ cfg_BR_1_n ((0, 0) :: L) R' := by
  unfold cfg_BR_1_n; rw [encRight_00, encLeft_00]; execute 2

theorem br1_drain_00_steps (k : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_BR_1_n L (List.replicate k (0, 0) ++ R)) [target_tm]⊢*
      cfg_BR_1_n (List.replicate k (0, 0) ++ L) R := by
  induction k generalizing R with
  | zero => simpa using stepStar_refl _
  | succ k ih =>
    have hR : List.replicate (k + 1) (0, 0) ++ R = List.replicate k (0, 0) ++ ((0, 0) :: R) := by
      rw [replicate_succ_snoc k (0, 0), List.append_assoc]; rfl
    rw [hR, List.replicate_succ, List.cons_append]
    exact stepStar_trans (ih ((0, 0) :: R))
      (stepPlus_stepStar (br1_step_00 (List.replicate k (0, 0) ++ L) R))

lemma el_step_20 (L' R : List (ℕ × ℕ)) :
    (cfg_EL_n_n ((2, 0) :: L') R) [target_tm]⊢⁺ cfg_EL_n_n L' ((1, 1) :: R) := by
  unfold cfg_EL_n_n; rw [encLeft_20, encRight_11]; execute 4

theorem el_peel_20_steps (k : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_EL_n_n (List.replicate k (2, 0) ++ L) R) [target_tm]⊢*
      cfg_EL_n_n L (List.replicate k (1, 1) ++ R) := by
  induction k generalizing L with
  | zero => simpa using stepStar_refl _
  | succ k ih =>
    have hL : List.replicate (k + 1) (2, 0) ++ L = List.replicate k (2, 0) ++ ((2, 0) :: L) := by
      rw [replicate_succ_snoc k (2, 0), List.append_assoc]; rfl
    rw [hL, List.replicate_succ, List.cons_append]
    exact stepStar_trans (ih ((2, 0) :: L))
      (stepPlus_stepStar (el_step_20 L (List.replicate k (1, 1) ++ R)))

lemma inner_AR_step_00 (L_tail : List (ℕ × ℕ)) (U : List UTok) (Rt : List (ℕ × ℕ)) :
    (evalInner .AR L_tail U ((0, 0) :: Rt)) [target_tm]⊢⁺ evalInner .AR L_tail (.T0 :: U) Rt := by
  unfold evalInner cfg_InnerAR; rw [encRight_00, encU_T0]; execute 2

theorem inner_AR_drain_00_steps (k : ℕ) (L_tail : List (ℕ × ℕ)) (U : List UTok) (Rt : List (ℕ × ℕ)) :
    (evalInner .AR L_tail U (List.replicate k (0, 0) ++ Rt)) [target_tm]⊢*
      evalInner .AR L_tail (List.replicate k .T0 ++ U) Rt := by
  induction k generalizing Rt with
  | zero => simpa using stepStar_refl _
  | succ k ih =>
    have hR : List.replicate (k + 1) (0, 0) ++ Rt = List.replicate k (0, 0) ++ ((0, 0) :: Rt) := by
      rw [replicate_succ_snoc k (0, 0), List.append_assoc]; rfl
    rw [hR, List.replicate_succ, List.cons_append]
    exact stepStar_trans (ih ((0, 0) :: Rt))
      (stepPlus_stepStar (inner_AR_step_00 L_tail (List.replicate k .T0 ++ U) Rt))

lemma inner_BR1_step_00 (L_tail : List (ℕ × ℕ)) (U : List UTok) (Rt : List (ℕ × ℕ)) :
    (evalInner .BR1 L_tail U ((0, 0) :: Rt)) [target_tm]⊢⁺ evalInner .BR1 L_tail (.T0 :: U) Rt := by
  unfold evalInner cfg_InnerBR1; rw [encRight_00, encU_T0]; execute 2

theorem inner_BR1_drain_00_steps (k : ℕ) (L_tail : List (ℕ × ℕ)) (U : List UTok) (Rt : List (ℕ × ℕ)) :
    (evalInner .BR1 L_tail U (List.replicate k (0, 0) ++ Rt)) [target_tm]⊢*
      evalInner .BR1 L_tail (List.replicate k .T0 ++ U) Rt := by
  induction k generalizing Rt with
  | zero => simpa using stepStar_refl _
  | succ k ih =>
    have hR : List.replicate (k + 1) (0, 0) ++ Rt = List.replicate k (0, 0) ++ ((0, 0) :: Rt) := by
      rw [replicate_succ_snoc k (0, 0), List.append_assoc]; rfl
    rw [hR, List.replicate_succ, List.cons_append]
    exact stepStar_trans (ih ((0, 0) :: Rt))
      (stepPlus_stepStar (inner_BR1_step_00 L_tail (List.replicate k .T0 ++ U) Rt))

lemma inner_BR_step_10 (L_tail : List (ℕ × ℕ)) (U : List UTok) (Rt : List (ℕ × ℕ)) :
    (evalInner .BR L_tail U ((1, 0) :: Rt)) [target_tm]⊢⁺ evalInner .BR L_tail (.T1 :: U) Rt := by
  unfold evalInner cfg_InnerBR; rw [encRight_10, encU_T1]; execute 3

theorem inner_BR_drain_10_steps (k : ℕ) (L_tail : List (ℕ × ℕ)) (U : List UTok) (Rt : List (ℕ × ℕ)) :
    (evalInner .BR L_tail U (List.replicate k (1, 0) ++ Rt)) [target_tm]⊢*
      evalInner .BR L_tail (List.replicate k .T1 ++ U) Rt := by
  induction k generalizing Rt with
  | zero => simpa using stepStar_refl _
  | succ k ih =>
    have hR : List.replicate (k + 1) (1, 0) ++ Rt = List.replicate k (1, 0) ++ ((1, 0) :: Rt) := by
      rw [replicate_succ_snoc k (1, 0), List.append_assoc]; rfl
    rw [hR, List.replicate_succ, List.cons_append]
    exact stepStar_trans (ih ((1, 0) :: Rt))
      (stepPlus_stepStar (inner_BR_step_10 L_tail (List.replicate k .T1 ++ U) Rt))

theorem mode_AR_n_n_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · refine ⟨cfg_BR_1_n L [], ?_, in_BR_1_n L []⟩
    unfold cfg_AR_n_n cfg_BR_1_n; execute 1
  · have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · refine ⟨cfg_AR_n_n ((0, 0) :: L) R', ?_, in_AR_n_n ((0, 0) :: L) R'⟩
      unfold cfg_AR_n_n; rw [encRight_mod4, hb0, encRight_00, encLeft_00]; execute 2
    · refine ⟨cfg_EL_n_n ((0, 0) :: L) (addZerosR 1 R'), ?_, in_EL_n_n ((0, 0) :: L) (addZerosR 1 R')⟩
      unfold cfg_AR_n_n cfg_EL_n_n; rw [encRight_mod4, hb1, encRight_01, encLeft_00, ← encRight_addZerosR_1]; execute 3
    · refine ⟨cfg_EL_n_n ((0, 0) :: L) ((0, 0) :: R'), ?_, in_EL_n_n ((0, 0) :: L) ((0, 0) :: R')⟩
      unfold cfg_AR_n_n cfg_EL_n_n; rw [encRight_mod4, hb2, encRight_02, encLeft_00, encRight_00]; execute 3
    · refine ⟨cfg_EL_n_n ((0, 0) :: L) ((0, 1) :: R'), ?_, in_EL_n_n ((0, 0) :: L) ((0, 1) :: R')⟩
      unfold cfg_AR_n_n cfg_EL_n_n; rw [encRight_mod4, hb3, encRight_03, encLeft_00, encRight_01]; execute 3
  · refine ⟨cfg_BR_1_n L ((d, b) :: R'), ?_, in_BR_1_n L ((d, b) :: R')⟩
    unfold cfg_AR_n_n cfg_BR_1_n; rw [encRight_succ]; execute 1

theorem mode_BR_n_n_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · refine ⟨cfg_CR_n_n (addZerosL 1 L) [], ?_, in_CR_n_n (addZerosL 1 L) []⟩
    unfold cfg_BR_n_n cfg_CR_n_n; rw [← encLeft_addZerosL_1]; execute 1
  · have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · refine ⟨cfg_BR_1_n (addZerosL 1 L) R', ?_, in_BR_1_n (addZerosL 1 L) R'⟩
      unfold cfg_BR_n_n cfg_BR_1_n; rw [encRight_mod4, hb0, encRight_00, ← encLeft_addZerosL_1]; execute 2
    · refine ⟨cfg_AR_n_n ((0, 0) :: addZerosL 1 L) R', ?_, in_AR_n_n ((0, 0) :: addZerosL 1 L) R'⟩
      unfold cfg_BR_n_n cfg_AR_n_n; rw [encRight_mod4, hb1, encRight_01, encLeft_00, ← encLeft_addZerosL_1]; execute 3
    · refine ⟨cfg_EL_n_n ((0, 0) :: addZerosL 1 L) (addZerosR 1 R'), ?_, in_EL_n_n ((0, 0) :: addZerosL 1 L) (addZerosR 1 R')⟩
      unfold cfg_BR_n_n cfg_EL_n_n; rw [encRight_mod4, hb2, encRight_02, encLeft_00, ← encLeft_addZerosL_1, ← encRight_addZerosR_1]; execute 4
    · refine ⟨cfg_EL_n_n ((0, 0) :: addZerosL 1 L) ((0, 0) :: R'), ?_, in_EL_n_n ((0, 0) :: addZerosL 1 L) ((0, 0) :: R')⟩
      unfold cfg_BR_n_n cfg_EL_n_n; rw [encRight_mod4, hb3, encRight_03, encLeft_00, ← encLeft_addZerosL_1, encRight_00]; execute 4
  · refine ⟨cfg_CR_n_n (addZerosL 1 L) ((d, b) :: R'), ?_, in_CR_n_n (addZerosL 1 L) ((d, b) :: R')⟩
    unfold cfg_BR_n_n cfg_CR_n_n; rw [encRight_succ, ← encLeft_addZerosL_1]; execute 1

theorem mode_BR_1_n_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR_1_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · refine ⟨cfg_CR_n_n ((0, 0) :: L) [], ?_, in_CR_n_n ((0, 0) :: L) []⟩
    unfold cfg_BR_1_n cfg_CR_n_n; rw [encLeft_00]; execute 1
  · have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · refine ⟨cfg_BR_1_n ((0, 0) :: L) R', ?_, in_BR_1_n ((0, 0) :: L) R'⟩
      unfold cfg_BR_1_n; rw [encRight_mod4, hb0, encRight_00, encLeft_00]; execute 2
    · refine ⟨cfg_AR_n_n ((0, 0) :: (0, 0) :: L) R', ?_, in_AR_n_n ((0, 0) :: (0, 0) :: L) R'⟩
      unfold cfg_BR_1_n cfg_AR_n_n; rw [encRight_mod4, hb1, encRight_01, encLeft_00, encLeft_00]; execute 3
    · refine ⟨cfg_EL_n_n ((0, 0) :: (0, 0) :: L) (addZerosR 1 R'), ?_, in_EL_n_n ((0, 0) :: (0, 0) :: L) (addZerosR 1 R')⟩
      unfold cfg_BR_1_n cfg_EL_n_n; rw [encRight_mod4, hb2, encRight_02, encLeft_00, encLeft_00, ← encRight_addZerosR_1]; execute 4
    · refine ⟨cfg_EL_n_n ((0, 0) :: (0, 0) :: L) ((0, 0) :: R'), ?_, in_EL_n_n ((0, 0) :: (0, 0) :: L) ((0, 0) :: R')⟩
      unfold cfg_BR_1_n cfg_EL_n_n; rw [encRight_mod4, hb3, encRight_03, encLeft_00, encLeft_00, encRight_00]; execute 4
  · refine ⟨cfg_CR_n_n ((0, 0) :: L) ((d, b) :: R'), ?_, in_CR_n_n ((0, 0) :: L) ((d, b) :: R')⟩
    unfold cfg_BR_1_n cfg_CR_n_n; rw [encRight_succ, encLeft_00]; execute 1

theorem mode_CR_n_n_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · refine ⟨cfg_EL_n_n L (addZerosR 1 []), ?_, in_EL_n_n L (addZerosR 1 [])⟩
    unfold cfg_CR_n_n cfg_EL_n_n; rw [← encRight_addZerosR_1]; execute 3
  · have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · refine ⟨cfg_BR_n_n ((0, 0) :: L) R', ?_, in_BR_n_n ((0, 0) :: L) R'⟩
      unfold cfg_CR_n_n cfg_BR_n_n; rw [encRight_mod4, hb0, encRight_00, encLeft_00]; execute 2
    · refine ⟨cfg_AR_n_n ((1, 0) :: L) R', ?_, in_AR_n_n ((1, 0) :: L) R'⟩
      unfold cfg_CR_n_n cfg_AR_n_n; rw [encRight_mod4, hb1, encRight_01, encLeft_10]; execute 3
    · refine ⟨cfg_EL_n_n ((1, 0) :: L) (addZerosR 1 R'), ?_, in_EL_n_n ((1, 0) :: L) (addZerosR 1 R')⟩
      unfold cfg_CR_n_n cfg_EL_n_n; rw [encRight_mod4, hb2, encRight_02, encLeft_10, ← encRight_addZerosR_1]; execute 4
    · refine ⟨cfg_EL_n_n ((1, 0) :: L) ((0, 0) :: R'), ?_, in_EL_n_n ((1, 0) :: L) ((0, 0) :: R')⟩
      unfold cfg_CR_n_n cfg_EL_n_n; rw [encRight_mod4, hb3, encRight_03, encLeft_10, encRight_00]; execute 4
  · refine ⟨cfg_EL_n_n L (addZerosR 1 ((d, b) :: R')), ?_, in_EL_n_n L (addZerosR 1 ((d, b) :: R'))⟩
    unfold cfg_CR_n_n cfg_EL_n_n; rw [encRight_succ, ← encRight_addZerosR_1]; execute 3

theorem mode_EL_n_n_non_three_nonhalting (L R : List (ℕ × ℕ))
    (hL : ∀ b L', L ≠ (3, b) :: L') :
    ∃ cfg', ((cfg_EL_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨_ | _ | _ | _ | a, b⟩, L'⟩
  · refine ⟨cfg_AR_n_n [(0, 0), (0, 0)] R, ?_, in_AR_n_n [(0, 0), (0, 0)] R⟩
    unfold cfg_EL_n_n cfg_AR_n_n; rw [encLeft_00, encLeft_00]; execute 7
  · rcases L' with _ | ⟨⟨_ | _ | _ | a2, b2⟩, L''⟩
    · refine ⟨cfg_BR_1_n [] ((0, 2) :: R), ?_, in_BR_1_n [] ((0, 2) :: R)⟩
      unfold cfg_EL_n_n cfg_BR_1_n; rw [encLeft_mod1 0 b, encLeft_00, encRight_02]; execute 5
    · refine ⟨cfg_EL_n_n (addZerosL 2 L'') ((0, 0) :: R), ?_, in_EL_n_n (addZerosL 2 L'') ((0, 0) :: R)⟩
      unfold cfg_EL_n_n; rw [encLeft_mod1 0 b, encLeft_00, encLeft_mod1 0 b2, encLeft_00, ← encLeft_addZerosL_2, encRight_00]; execute 6
    · refine ⟨cfg_EL_n_n L'' ((1, 2) :: R), ?_, in_EL_n_n L'' ((1, 2) :: R)⟩
      unfold cfg_EL_n_n; rw [encLeft_mod1 0 b, encLeft_00, encLeft_mod1 1 b2, encLeft_10, encRight_12]; execute 5
    · refine ⟨cfg_EL_n_n ((1, 0) :: L'') ((0, 0) :: addZerosR 1 R), ?_, in_EL_n_n ((1, 0) :: L'') ((0, 0) :: addZerosR 1 R)⟩
      unfold cfg_EL_n_n; rw [encLeft_mod1 0 b, encLeft_00, encLeft_mod1 2 b2, encLeft_20, encLeft_10, encRight_00, ← encRight_addZerosR_1]; execute 15
    · refine ⟨cfg_BR_1_n ((a2, b2) :: L'') ((0, 2) :: R), ?_, in_BR_1_n ((a2, b2) :: L'') ((0, 2) :: R)⟩
      unfold cfg_EL_n_n cfg_BR_1_n; rw [encLeft_mod1 0 b, encLeft_00, encLeft_succ (a2 + 2), encLeft_succ (a2 + 1), encLeft_succ a2, encRight_02]; execute 5
  · refine ⟨cfg_EL_n_n (addZerosL 2 L') (addZerosR 1 R), ?_, in_EL_n_n (addZerosL 2 L') (addZerosR 1 R)⟩
    unfold cfg_EL_n_n; rw [encLeft_mod1 1 b, encLeft_10, ← encLeft_addZerosL_2, ← encRight_addZerosR_1]; execute 5
  · refine ⟨cfg_EL_n_n L' ((1, 1) :: R), ?_, in_EL_n_n L' ((1, 1) :: R)⟩
    unfold cfg_EL_n_n; rw [encLeft_mod1 2 b, encLeft_20, encRight_11]; execute 4
  · exact (hL b L' rfl).elim
  · refine ⟨cfg_AR_n_n ((0, 0) :: (0, 0) :: (a, b) :: L') R, ?_, in_AR_n_n ((0, 0) :: (0, 0) :: (a, b) :: L') R⟩
    unfold cfg_EL_n_n cfg_AR_n_n
    rw [encLeft_succ (a + 3), encLeft_succ (a + 2), encLeft_succ (a + 1), encLeft_succ a, encLeft_00, encLeft_00]; execute 7

def normStackL1 (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.map (fun p => (p.1, 0))

def normStackR4 (R : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  R.map (fun p => (p.1, p.2 % 4))

lemma encLeft_normStackL1 (L : List (ℕ × ℕ)) :
    encLeft (normStackL1 L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    change encLeft ((a, 0) :: normStackL1 L) = encLeft ((a, b) :: L)
    rw [encLeft_mod1 a b L, encLeft_cons, encLeft_cons, ih]

lemma encRight_normStackR4 (R : List (ℕ × ℕ)) :
    encRight (normStackR4 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons p R ih =>
    rcases p with ⟨d, b⟩
    change encRight ((d, b % 4) :: normStackR4 R) = encRight ((d, b) :: R)
    rw [encRight_mod4 d b R, encRight_cons, encRight_cons, ih]

lemma evalStackCfg_normStack365 (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m (normStackL1 L) (normStackR4 R) = evalStackCfg m L R := by
  cases m <;>
    simp only [evalStackCfg, cfg_AR_n_n, cfg_BR_n_n, cfg_BR_1_n, cfg_CR_n_n, cfg_EL_n_n,
      encLeft_normStackL1, encRight_normStackR4]

def AllSepL1 (L : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ L, p.2 = 0

def AllSepR4 (R : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ R, p.2 < 4

lemma allSepL1_normStackL1 (L : List (ℕ × ℕ)) : AllSepL1 (normStackL1 L) := by
  intro p hp
  rw [normStackL1, List.mem_map] at hp
  rcases hp with ⟨q, _, rfl⟩
  rfl

lemma allSepR4_normStackR4 (R : List (ℕ × ℕ)) : AllSepR4 (normStackR4 R) := by
  intro p hp
  rw [normStackR4, List.mem_map] at hp
  rcases hp with ⟨q, _, rfl⟩
  exact Nat.mod_lt q.2 (by decide)

def ValidStack365 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, AllSepL1 L ∧ AllSepR4 R ∧ cfg = evalStackCfg m L R

theorem validStack365_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack365 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, _, _, rfl⟩
  exact ⟨m, L, R, rfl⟩

theorem isInStackSystem_to_validStack365 (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ValidStack365 cfg := by
  rcases h with ⟨m, L, R, rfl⟩
  exact ⟨m, normStackL1 L, normStackR4 R, allSepL1_normStackL1 L, allSepR4_normStackR4 R,
    (evalStackCfg_normStack365 m L R).symm⟩

theorem validStack365_iff_isInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) :
    ValidStack365 cfg ↔ IsInStackSystem cfg :=
  ⟨validStack365_subset cfg, isInStackSystem_to_validStack365 cfg⟩

theorem init_reaches_validStack365 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack365 cfg₀ := by
  obtain ⟨m₀, L₀, R₀, hstep, _, _⟩ := init_reaches_stack_system
  exact ⟨evalStackCfg m₀ L₀ R₀, hstep,
    isInStackSystem_to_validStack365 _ ⟨m₀, L₀, R₀, rfl⟩⟩

theorem validStack365_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack365 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack365 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hstep, hnext⟩ := stack_system_closed cfg (validStack365_subset cfg h)
  refine ⟨cfg', hstep, ?_⟩
  rcases hnext with hin | hhalt
  · exact Or.inl (isInStackSystem_to_validStack365 cfg' hin)
  · exact Or.inr hhalt

/-- Entry step from `EL_n_n` on `(3, b) :: L'` into the inner transducer `.AR [.T0, .T2]` (7 TM steps). -/
theorem step_EL_three_to_innerAR (b : ℕ) (L' R : List (ℕ × ℕ)) :
    (cfg_EL_n_n ((3, b) :: L') R) [target_tm]⊢⁺ evalInner .AR L' [.T0, .T2] R := by
  unfold cfg_EL_n_n evalInner cfg_InnerAR
  rw [encLeft_mod1 3 b, encLeft_30, encU_T0, encU_T2, encU_nil]
  execute 7

/-- Exit from `evalInner .EL L_tail [.T2] R` is 100% halt-free and returns to `ValidStack365`. -/
theorem inner_EL_T2_nonhalting (L_tail R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalInner .EL L_tail [.T2] R) [target_tm]⊢⁺ cfg') ∧ ValidStack365 cfg' := by
  rcases L_tail with _ | ⟨⟨_ | _ | _ | a2, b2⟩, L''⟩
  · refine ⟨cfg_BR_1_n [] ((0, 3) :: R), ?_, isInStackSystem_to_validStack365 _ (in_BR_1_n [] ((0, 3) :: R))⟩
    unfold evalInner cfg_InnerEL cfg_BR_1_n; rw [encU_T2, encU_nil, encRight_03]; execute 6
  · refine ⟨cfg_EL_n_n (addZerosL 2 L'') ((0, 1) :: R), ?_,
      isInStackSystem_to_validStack365 _ (in_EL_n_n (addZerosL 2 L'') ((0, 1) :: R))⟩
    unfold evalInner cfg_InnerEL cfg_EL_n_n
    rw [encU_T2, encU_nil, encLeft_mod1 0 b2, encLeft_00, ← encLeft_addZerosL_2, encRight_01]; execute 7
  · refine ⟨cfg_EL_n_n L'' ((1, 3) :: R), ?_,
      isInStackSystem_to_validStack365 _ (in_EL_n_n L'' ((1, 3) :: R))⟩
    unfold evalInner cfg_InnerEL cfg_EL_n_n
    rw [encU_T2, encU_nil, encLeft_mod1 1 b2, encLeft_10, encRight_13]; execute 6
  · refine ⟨cfg_EL_n_n ((1, 0) :: L'') ((0, 0) :: (0, 0) :: R), ?_,
      isInStackSystem_to_validStack365 _ (in_EL_n_n ((1, 0) :: L'') ((0, 0) :: (0, 0) :: R))⟩
    unfold evalInner cfg_InnerEL cfg_EL_n_n
    rw [encU_T2, encU_nil, encLeft_mod1 2 b2, encLeft_20, encLeft_10, encRight_00, encRight_00]; execute 16
  · refine ⟨cfg_BR_1_n ((a2, b2) :: L'') ((0, 3) :: R), ?_,
      isInStackSystem_to_validStack365 _ (in_BR_1_n ((a2, b2) :: L'') ((0, 3) :: R))⟩
    unfold evalInner cfg_InnerEL cfg_BR_1_n
    rw [encU_T2, encU_nil, encLeft_succ (a2 + 2), encLeft_succ (a2 + 1), encLeft_succ a2, encRight_03]; execute 6

/--
Non-halting inner-transducer traversal for `EL_n_n` on `(3, b) :: L'` when `R = (1, 3) :: Rt`:
enters `.AR [.T0, .T2]`, pushes `.T0 :: .T0` so the buffer has even `.T0` parity, and exits
via `inner_EL_T2_nonhalting` back into `ValidStack365`.
-/
theorem mode_EL_three_13_nonhalting (b : ℕ) (L' Rt : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_EL_n_n ((3, b) :: L') ((1, 3) :: Rt)) [target_tm]⊢⁺ cfg') ∧ ValidStack365 cfg' := by
  have h1 := step_EL_three_to_innerAR b L' ((1, 3) :: Rt)
  have h2 : (evalInner .AR L' [.T0, .T2] ((1, 3) :: Rt)) [target_tm]⊢⁺
      cfg_InnerEL L' [.T0, .T0, .T0, .T2] ((0, 0) :: Rt) := by
    unfold evalInner cfg_InnerAR cfg_InnerEL
    rw [encRight_13, encU_T0, encU_T0, encRight_00]; execute 5
  have h3 : (cfg_InnerEL L' [.T0, .T0, .T0, .T2] ((0, 0) :: Rt)) [target_tm]⊢⁺
      cfg_EL_00 L' [.T0, .T2] ((0, 0) :: (0, 0) :: Rt) := by
    unfold cfg_InnerEL cfg_EL_00; rw [encU_T0, encU_T0, encRight_00]; execute 6
  have h4 : (cfg_EL_00 L' [.T0, .T2] ((0, 0) :: (0, 0) :: Rt)) [target_tm]⊢⁺
      evalInner .EL L' [.T2] ((1, 1) :: (0, 0) :: (0, 0) :: Rt) := by
    unfold cfg_EL_00 evalInner cfg_InnerEL; rw [encU_T0, encRight_11]; execute 4
  obtain ⟨cfg', h5, hvalid⟩ := inner_EL_T2_nonhalting L' ((1, 1) :: (0, 0) :: (0, 0) :: Rt)
  exact ⟨cfg', stepPlus_trans (stepPlus_trans (stepPlus_trans (stepPlus_trans h1 h2) h3) h4) h5, hvalid⟩

/--
Constructive halting counterexample inside `ValidStack365`:
`cfg_EL_n_n ((3, 0) :: normStackL1 L') []` enters the inner transducer `.AR [.T0, .T2]`,
bounces at `R = []` to `.EL [.T0, .T0, .T2] []`, and halts in 22 TM steps at `E1`.
-/
theorem counterexample_validStack365_EL_three_nil_halts (L' : List (ℕ × ℕ)) :
    ValidStack365 (cfg_EL_n_n ((3, 0) :: normStackL1 L') []) ∧
      ∃ cfg', ((cfg_EL_n_n ((3, 0) :: normStackL1 L') []) [target_tm]⊢⁺ cfg') ∧
        (step target_tm cfg').isNone := by
  refine ⟨isInStackSystem_to_validStack365 _ (in_EL_n_n _ _), ?_⟩
  have h1 := step_EL_three_to_innerAR 0 (normStackL1 L') []
  have h2 : (evalInner .AR (normStackL1 L') [.T0, .T2] []) [target_tm]⊢⁺
      cfg_InnerEL (normStackL1 L') [.T0, .T0, .T2] [] := by
    unfold evalInner cfg_InnerAR cfg_InnerEL
    rw [encU_T0 (normStackL1 L') [.T0, .T2]]; execute 5
  have h3 : (cfg_InnerEL (normStackL1 L') [.T0, .T0, .T2] []) [target_tm]⊢⁺
      cfg_EL_00 (normStackL1 L') [.T2] [(0, 0)] := by
    unfold cfg_InnerEL cfg_EL_00; rw [encU_T0, encU_T0, encRight_00]; execute 6
  have h4 : (cfg_EL_00 (normStackL1 L') [.T2] [(0, 0)]) [target_tm]⊢⁺
      (((1 : Fin 2) >> encU (normStackL1 L') []) <{{E}}
        ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight [(0, 0)])) := by
    unfold cfg_EL_00; rw [encU_T2]; execute 4
  exact ⟨_, stepPlus_trans (stepPlus_trans (stepPlus_trans h1 h2) h3) h4,
    by simp [step, target_tm, E]⟩

/--
Constructive halting counterexample inside `ValidStack365`:
`cfg_EL_n_n ((3, 0) :: normStackL1 L') ((0, 1) :: normStackR4 Rt)` halts in 20 TM steps at `E1`.
-/
theorem counterexample_validStack365_EL_three_01_halts (L' Rt : List (ℕ × ℕ)) :
    ValidStack365 (cfg_EL_n_n ((3, 0) :: normStackL1 L') ((0, 1) :: normStackR4 Rt)) ∧
      ∃ cfg', ((cfg_EL_n_n ((3, 0) :: normStackL1 L') ((0, 1) :: normStackR4 Rt)) [target_tm]⊢⁺ cfg') ∧
        (step target_tm cfg').isNone := by
  refine ⟨isInStackSystem_to_validStack365 _ (in_EL_n_n _ _), ?_⟩
  have h1 := step_EL_three_to_innerAR 0 (normStackL1 L') ((0, 1) :: normStackR4 Rt)
  have h2 : (evalInner .AR (normStackL1 L') [.T0, .T2] ((0, 1) :: normStackR4 Rt)) [target_tm]⊢⁺
      cfg_InnerEL (normStackL1 L') [.T0, .T0, .T2] (addZerosR 1 (normStackR4 Rt)) := by
    unfold evalInner cfg_InnerAR cfg_InnerEL
    rw [encRight_01, encU_T0 (normStackL1 L') [.T0, .T2], ← encRight_addZerosR_1]; execute 3
  have h3 : (cfg_InnerEL (normStackL1 L') [.T0, .T0, .T2] (addZerosR 1 (normStackR4 Rt))) [target_tm]⊢⁺
      cfg_EL_00 (normStackL1 L') [.T2] ((0, 0) :: addZerosR 1 (normStackR4 Rt)) := by
    unfold cfg_InnerEL cfg_EL_00; rw [encU_T0, encU_T0, encRight_00]; execute 6
  have h4 : (cfg_EL_00 (normStackL1 L') [.T2] ((0, 0) :: addZerosR 1 (normStackR4 Rt))) [target_tm]⊢⁺
      (((1 : Fin 2) >> encU (normStackL1 L') []) <{{E}}
        ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
          encRight ((0, 0) :: addZerosR 1 (normStackR4 Rt)))) := by
    unfold cfg_EL_00; rw [encU_T2]; execute 4
  exact ⟨_, stepPlus_trans (stepPlus_trans (stepPlus_trans h1 h2) h3) h4,
    by simp [step, target_tm, E]⟩

/--
Constructive preimage counterexample from the 100%-halt-free mode `CR_n_n`:
`cfg_CR_n_n ((3, 0) :: normStackL1 L') []` bounces at `R = []` in 3 TM steps into
`cfg_EL_n_n ((3, 0) :: normStackL1 L') []` and halts in 25 TM steps total.
-/
theorem counterexample_validStack365_CR_three_nil_halts (L' : List (ℕ × ℕ)) :
    ValidStack365 (cfg_CR_n_n ((3, 0) :: normStackL1 L') []) ∧
      ∃ cfg', ((cfg_CR_n_n ((3, 0) :: normStackL1 L') []) [target_tm]⊢⁺ cfg') ∧
        (step target_tm cfg').isNone := by
  refine ⟨isInStackSystem_to_validStack365 _ (in_CR_n_n _ _), ?_⟩
  have h1 : (cfg_CR_n_n ((3, 0) :: normStackL1 L') []) [target_tm]⊢⁺
      cfg_EL_n_n ((3, 0) :: normStackL1 L') [] := by
    change (cfg_CR_n_n ((3, 0) :: normStackL1 L') []) [target_tm]⊢⁺
      cfg_EL_n_n ((3, 0) :: normStackL1 L') (addZerosR 1 [])
    unfold cfg_CR_n_n cfg_EL_n_n; rw [← encRight_addZerosR_1]; execute 3
  obtain ⟨_, cfg', h2, hhalt⟩ := counterexample_validStack365_EL_three_nil_halts L'
  exact ⟨cfg', stepPlus_trans h1 h2, hhalt⟩

/--
Constructive preimage counterexample from the 100%-halt-free mode `BR_n_n` with no `3`s on `L`:
`cfg_BR_n_n ((2, 0) :: normStackL1 L') []` steps in 1 TM step into
`cfg_CR_n_n ((3, 0) :: normStackL1 L') []` and halts in 26 TM steps total.
-/
theorem counterexample_validStack365_BR_two_nil_halts (L' : List (ℕ × ℕ)) :
    ValidStack365 (cfg_BR_n_n ((2, 0) :: normStackL1 L') []) ∧
      ∃ cfg', ((cfg_BR_n_n ((2, 0) :: normStackL1 L') []) [target_tm]⊢⁺ cfg') ∧
        (step target_tm cfg').isNone := by
  refine ⟨isInStackSystem_to_validStack365 _ (in_BR_n_n _ _), ?_⟩
  have h1 : (cfg_BR_n_n ((2, 0) :: normStackL1 L') []) [target_tm]⊢⁺
      cfg_CR_n_n ((3, 0) :: normStackL1 L') [] := by
    change (cfg_BR_n_n ((2, 0) :: normStackL1 L') []) [target_tm]⊢⁺
      cfg_CR_n_n (addZerosL 1 ((2, 0) :: normStackL1 L')) []
    unfold cfg_BR_n_n cfg_CR_n_n; rw [← encLeft_addZerosL_1]; execute 1
  obtain ⟨_, cfg', h2, hhalt⟩ := counterexample_validStack365_CR_three_nil_halts L'
  exact ⟨cfg', stepPlus_trans h1 h2, hhalt⟩

/--
Constructive preimage counterexample inside the `mode_EL_n_n_non_three_nonhalting` domain:
`cfg_EL_n_n ((1, 0) :: (1, 0) :: normStackL1 L') []` has only `1`s on top of `L`, yet steps
in 5 TM steps into `cfg_EL_n_n ((3, 0) :: normStackL1 L') []` and halts in 27 TM steps total.
-/
theorem counterexample_validStack365_EL_one_one_nil_halts (L' : List (ℕ × ℕ)) :
    ValidStack365 (cfg_EL_n_n ((1, 0) :: (1, 0) :: normStackL1 L') []) ∧
      (∀ b L'', ((1, 0) :: (1, 0) :: normStackL1 L') ≠ (3, b) :: L'') ∧
      ∃ cfg', ((cfg_EL_n_n ((1, 0) :: (1, 0) :: normStackL1 L') []) [target_tm]⊢⁺ cfg') ∧
        (step target_tm cfg').isNone := by
  refine ⟨isInStackSystem_to_validStack365 _ (in_EL_n_n _ _),
    by intro b L'' h; injection h with h0 _; injection h0 with hd _; omega, ?_⟩
  have h1 : (cfg_EL_n_n ((1, 0) :: (1, 0) :: normStackL1 L') []) [target_tm]⊢⁺
      cfg_EL_n_n ((3, 0) :: normStackL1 L') [] := by
    change (cfg_EL_n_n ((1, 0) :: (1, 0) :: normStackL1 L') []) [target_tm]⊢⁺
      cfg_EL_n_n (addZerosL 2 ((1, 0) :: normStackL1 L')) (addZerosR 1 [])
    unfold cfg_EL_n_n; rw [encLeft_10, ← encLeft_addZerosL_2, ← encRight_addZerosR_1]; execute 5
  obtain ⟨_, cfg', h2, hhalt⟩ := counterexample_validStack365_EL_three_nil_halts L'
  exact ⟨cfg', stepPlus_trans h1 h2, hhalt⟩

theorem stack_transfer :
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R))) := by
  refine Or.inr ⟨.AR_n_n, .AR_n_n, (0, 0), id, (fun L => (0, 0) :: L), (fun s => by simp), ?_⟩
  intro z L R
  exact ar_step_00 L (z :: R)

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

private theorem has_stack_reduction_tm : HasStackReduction target_tm :=
  ⟨StackMode, (0 : Fin 2), (1 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inr ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩


/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` admits a verified `HasStackReduction`. -/
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ has_stack_reduction_tm

end BusyBeaver.M_1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LFHHH_1LD1LF
