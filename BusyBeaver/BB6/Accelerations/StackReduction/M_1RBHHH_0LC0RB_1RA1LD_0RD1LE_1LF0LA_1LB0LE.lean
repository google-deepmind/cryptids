/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE`

Formal `HasStackReduction` proof for `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE`,
a 5-mode (`CR_11_t`, `FL_n_11`, `FL_n_n`, `AL_n_1`, `AL_t_1`) `(3, 4)`-separator zero-digit
pair-stack (`dSym = 0, sSym = 1`) with coupled mod-3/mod-4 sweeps.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 4, Stmt.write 0 Dir.left)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack

private def A : Fin 6 := 3
private def B : Fin 6 := 5
private def C : Fin 6 := 1
private def D : Fin 6 := 2
private def E : Fin 6 := 0
private def F : Fin 6 := 4
@[simp] private theorem multiStep_zero (M : Machine Γ Λ) (c : Cfg Γ Λ) : multiStep M c 0 = some c :=
  rfl
@[simp] private theorem multiStep_one (M : Machine Γ Λ) (c : Cfg Γ Λ) : multiStep M c 1 = step M c
  := rfl

private theorem multiStep_succ (M : Machine Γ Λ) (c : Cfg Γ Λ) (n : ℕ) :
    multiStep M c (n + 1) = (multiStep M c n).bind (step M) := by
  simp only [multiStep, Function.iterate_succ_apply']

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
@[simp] private theorem init_nil : (init ([] : List (Fin 2)) : Cfg (Fin 2) (Fin 6)) =
  ⟨some 0, ⟨0, default, default⟩⟩ := rfl

omit [Inhabited Γ] in
@[simp]
private theorem list_pow_add (l : List Γ) (n m : Nat) : l^(n + m) = l^n ++ l^m :=
  BusyBeaver.list_pow_add l n m

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (([0] : List (Fin 2)) ^ (1 * a + 1)) +> ((([1] : List (Fin 2)) ^ (1 + b % 4)) +> encRight L)

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([0] : List (Fin 2)) ^ (1 * d + 1)) +> ((([1] : List (Fin 2)) ^ (1 + b % 3)) +> encLeft R)

@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a,
      b) :: L) = (([0] : List (Fin 2)) ^ (1 * a + 1)) +>
        ((([1] : List (Fin 2)) ^ (1 + b % 4)) +> encRight L) := rfl
@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((d,
      b) :: R) = (([0] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([1] : List (Fin 2)) ^ (1 + b % 3)) +> encLeft R) := rfl

private theorem encRight_00 (L : List (ℕ × ℕ)) :
    encRight ((0, 0) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> encRight L := rfl
private theorem encRight_01 (L : List (ℕ × ℕ)) :
    encRight ((0, 1) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight L := rfl
private theorem encRight_02 (L : List (ℕ × ℕ)) :
    encRight ((0,
      2) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight L := rfl
private theorem encRight_03 (L : List (ℕ × ℕ)) :
    encRight ((0,
      3) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encRight L := rfl

private theorem encRight_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a + 1, b) :: L) = (0 : Fin 2) >> encRight ((a, b) :: L) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_mod4 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a, b) :: L) = encRight ((a, b % 4) :: L) := by
  simp [encRight_cons]

private theorem encRight_10 (L : List (ℕ × ℕ)) :
    encRight ((1, 0) :: L) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight L := rfl
private theorem encRight_11 (L : List (ℕ × ℕ)) :
    encRight ((1,
      1) :: L) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight L := rfl
private theorem encRight_12 (L : List (ℕ × ℕ)) :
    encRight ((1,
      2) :: L) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encRight L := rfl

private theorem encLeft_00 (R : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> encLeft R := rfl
private theorem encLeft_01 (R : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft R := rfl
private theorem encLeft_02 (R : List (ℕ × ℕ)) :
    encLeft ((0,
      2) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft R := rfl

private theorem encLeft_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((d + 1, b) :: R) = (0 : Fin 2) >> encLeft ((d, b) :: R) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_mod3 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((d, b) :: R) = encLeft ((d, b % 3) :: R) := by
  simp [encLeft_cons]

private theorem encLeft_10 (R : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLeft R := rfl
private theorem encLeft_11 (R : List (ℕ × ℕ)) :
    encLeft ((1,
      1) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft R := rfl
private theorem encLeft_12 (R : List (ℕ × ℕ)) :
    encLeft ((1,
      2) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft
        R := rfl
private theorem encLeft_20 (R : List (ℕ × ℕ)) :
    encLeft ((2,
      0) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLeft R := rfl
private theorem encLeft_21 (R : List (ℕ × ℕ)) :
    encLeft ((2,
      1) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft
        R := rfl
private theorem encLeft_22 (R : List (ℕ × ℕ)) :
    encLeft ((2,
      2) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 :
        Fin 2) >> encLeft R := rfl
private theorem encLeft_30 (R : List (ℕ × ℕ)) :
    encLeft ((3,
      0) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLeft
        R := rfl
private theorem encLeft_31 (R : List (ℕ × ℕ)) :
    encLeft ((3,
      1) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 :
        Fin 2) >> encLeft R := rfl
private theorem encLeft_32 (R : List (ℕ × ℕ)) :
    encLeft ((3,
      2) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 :
        Fin 2) >> (1 : Fin 2) >> encLeft R := rfl

private theorem audit_encRight_head (a b : ℕ) (L : List (ℕ × ℕ)) : (encRight ((a,
  b) :: L)).head = 0 := by
  simp only [encRight_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encLeft_head (d b : ℕ) (R : List (ℕ × ℕ)) : (encLeft ((d,
  b) :: R)).head = 0 := by
  simp only [encLeft_cons, Nat.one_mul]
  simp [list_pow_succ]
@[simp] private theorem encRight_head_all (L : List (ℕ × ℕ)) : (encRight L).head = 0 := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · rfl
  · exact audit_encRight_head a b L'

@[simp] private theorem encLeft_head_all (R : List (ℕ × ℕ)) : (encLeft R).head = 0 := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · rfl
  · exact audit_encLeft_head d b R'

@[simp] private theorem zero_cons_encRight_tail (L : List (ℕ × ℕ)) :
    (0 : Fin 2) >> (encRight L).tail = encRight L := by
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · exact zero_cons_default
  · rw [encRight_mod4]
    have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · rw [hb0, encRight_00]; simp only [Turing.ListBlank.tail_cons]
    · rw [hb1, encRight_01]; simp only [Turing.ListBlank.tail_cons]
    · rw [hb2, encRight_02]; simp only [Turing.ListBlank.tail_cons]
    · rw [hb3, encRight_03]; simp only [Turing.ListBlank.tail_cons]
  · rw [encRight_succ]; simp only [Turing.ListBlank.tail_cons]

@[simp] private theorem zero_cons_encLeft_tail (R : List (ℕ × ℕ)) :
    (0 : Fin 2) >> (encLeft R).tail = encLeft R := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · exact zero_cons_default
  · rw [encLeft_mod3]
    have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases hb with hb0 | hb1 | hb2
    · rw [hb0, encLeft_00]; simp only [Turing.ListBlank.tail_cons]
    · rw [hb1, encLeft_01]; simp only [Turing.ListBlank.tail_cons]
    · rw [hb2, encLeft_02]; simp only [Turing.ListBlank.tail_cons]
  · rw [encLeft_succ]; simp only [Turing.ListBlank.tail_cons]

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 0 ∧ ∀ L : List (ℕ × ℕ), encRight L ≠ t := by
  refine
    ⟨(0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
      default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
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

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 0 ∧ ∀ R : List (ℕ × ℕ), encLeft R ≠ t := by
  refine
    ⟨(0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.tail.head) h
    simp at h1
  · rw [encLeft_mod3] at h
    have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases hb with hb0 | hb1 | hb2
    · rw [hb0, encLeft_00] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, encLeft_head_all] at h1
      contradiction
    · rw [hb1, encLeft_01] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, encLeft_head_all] at h1
      contradiction
    · rw [hb2, encLeft_02] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, encLeft_head_all] at h1
      contradiction
  · rw [encLeft_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, encLeft_head_all] at h1
    contradiction

private def addZerosL (k : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (d, b) :: R => (d + k, b) :: R

private theorem encLeft_addZerosL_2 (R : List (ℕ × ℕ)) :
    (0 : Fin 2) >> (0 : Fin 2) >> encLeft R = encLeft (addZerosL 2 R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [addZerosL]
  · simp only [addZerosL]
    rw [show d + 2 = (d + 1) + 1 by omega, encLeft_succ, encLeft_succ]

private theorem encLeft_addZerosL_3 (R : List (ℕ × ℕ)) :
    (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft R = encLeft (addZerosL 3 R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [addZerosL]
  · simp only [addZerosL]
    rw [show d + 3 = ((d + 1) + 1) + 1 by omega, encLeft_succ, encLeft_succ, encLeft_succ]

private theorem encLeft_addZerosL_4 (R : List (ℕ × ℕ)) :
    (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft R = encLeft (addZerosL 4 R)
      := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [addZerosL]
  · simp only [addZerosL]
    rw [show d + 4 = (((d + 1) + 1) + 1) + 1 by omega, encLeft_succ, encLeft_succ, encLeft_succ,
      encLeft_succ]

-- Inner Transducer encoding encU
private def encU (R_tail : List (ℕ × ℕ)) : List ℕ → ListBlank (Fin 2)
  | [] => encLeft R_tail
  | k :: U => (([0] : List (Fin 2)) ^ k) +> ([1] +> encU R_tail U)

@[simp] private theorem encU_nil (R_tail : List (ℕ × ℕ)) : encU R_tail [] = encLeft R_tail := rfl
@[simp] private theorem encU_zero (R_tail : List (ℕ × ℕ)) (U : List ℕ) :
    encU R_tail (0 :: U) = (1 : Fin 2) >> encU R_tail U := rfl
@[simp] private theorem encU_succ (R_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) :
    encU R_tail ((k + 1) :: U) = (0 : Fin 2) >> encU R_tail (k :: U) := by
  simp only [encU, pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]

private theorem encU_add2 (R_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) :
    (0 : Fin 2) >> (0 : Fin 2) >> encU R_tail (k :: U) = encU R_tail ((k + 2) :: U) := by
  rw [show k + 2 = (k + 1) + 1 by omega, encU_succ, encU_succ]

private theorem encU_add3 (R_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) :
    (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encU R_tail (k :: U) = encU R_tail ((k + 3) :: U)
      := by
  rw [show k + 3 = ((k + 1) + 1) + 1 by omega, encU_succ, encU_succ, encU_succ]

private theorem encU_add4 (R_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) :
    (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encU R_tail (k :: U) = encU R_tail
      ((k + 4) :: U) := by
  rw [show k + 4 = (((k + 1) + 1) + 1) + 1 by omega, encU_succ, encU_succ, encU_succ, encU_succ]

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil, encU_nil, encU_zero, encU_succ,
    encLeft_head_all, encRight_head_all, zero_cons_encLeft_tail, zero_cons_encRight_tail,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons,
    default_head, default_tail, multiStep_zero]
  try rfl))

local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [encU_nil, encU_zero, encU_succ, encLeft_head_all, encRight_head_all,
    zero_cons_encLeft_tail, zero_cons_encRight_tail,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons,
    default_head, default_tail, zero_cons_default]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, Tape.write, encU_nil, encU_zero, encU_succ,
    encLeft_head_all, encRight_head_all, zero_cons_encLeft_tail, zero_cons_encRight_tail,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]))

local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

private inductive StackMode where
  | CR_11_t
  | FL_n_11
  | FL_n_n
  | AL_n_1
  | AL_t_1
  deriving DecidableEq

private def cfg_CR_11_t (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> (1 : Fin 2) >> encLeft L) {{C}}> ((encRight R).tail)

private def cfg_FL_n_11 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{F}} ((1 : Fin 2) >> (1 : Fin 2) >> encRight R)

private def cfg_FL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{F}} (encRight R)

private def cfg_AL_n_1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{A}} ((1 : Fin 2) >> encRight R)

private def cfg_AL_t_1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((encLeft L).tail) <{{A}} ((1 : Fin 2) >> encRight R)

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .CR_11_t, L, R => cfg_CR_11_t L R
  | .FL_n_11, L, R => cfg_FL_n_11 L R
  | .FL_n_n, L, R => cfg_FL_n_n L R
  | .AL_n_1, L, R => cfg_AL_n_1 L R
  | .AL_t_1, L, R => cfg_AL_t_1 L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private def Closes (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', ((cfg) [target_tm]⊢⁺ cfg') ∧
    (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)

private def ClosesOrHalts (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  Closes cfg ∨ (step target_tm cfg).isNone

private def cfg_CL_t_11 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> (1 : Fin 2) >> encLeft R) {{C}}> ((encRight L).tail)

private def cfg_FR_11_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) <{{F}} ((1 : Fin 2) >> (1 : Fin 2) >> encRight L)

private def cfg_FR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) <{{F}} (encRight L)

private def cfg_AR_1_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) <{{A}} ((1 : Fin 2) >> encRight L)

private def cfg_AR_1_t (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((encLeft R).tail) <{{A}} ((1 : Fin 2) >> encRight L)

private theorem in_CL_t_11 (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_CL_t_11 L R) :=
  ⟨.CR_11_t, R, L, rfl⟩
private theorem in_FR_11_n (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_FR_11_n L R) :=
  ⟨.FL_n_11, R, L, rfl⟩
private theorem in_FR_n_n (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_FR_n_n L R) :=
  ⟨.FL_n_n, R, L, rfl⟩
private theorem in_AR_1_n (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_AR_1_n L R) :=
  ⟨.AL_n_1, R, L, rfl⟩
private theorem in_AR_1_t (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_AR_1_t L R) :=
  ⟨.AL_t_1, R, L, rfl⟩

private theorem closes_of_plus_in {c1 c2 : Cfg (Fin 2) (Fin 6)} (h : (c1) [target_tm]⊢⁺ c2) (hin :
  IsInStackSystem c2) :
    Closes c1 := ⟨c2, h, Or.inl hin⟩

private theorem closes_of_plus_closes {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : (c1) [target_tm]⊢⁺ c2)
  (h2 : Closes c2) :
    Closes c1 := by
  rcases h2 with ⟨c3, h23, h3⟩
  exact ⟨c3, stepPlus_trans h1 h23, h3⟩

private theorem closes_of_plus_closesOrHalts {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : (c1) [target_tm]⊢⁺
  c2) (h2 : ClosesOrHalts c2) :
    Closes c1 := by
  rcases h2 with hcl | hhalt
  · exact closes_of_plus_closes h1 hcl
  · exact ⟨c2, h1, Or.inr hhalt⟩

private theorem isNone_E_lt (l r : ListBlank (Fin 2)) :
    (step target_tm (((1 : Fin 2) >> l) <{{E}} r)).isNone := by
  simp [step, target_tm, E]

-- Inner Transducer Configurations and Measures
private def ModeCL (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> (1 : Fin 2) >> encU R U) {{C}}> ((encRight L).tail)

private def ModeFR (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encU R U) <{{F}} ((1 : Fin 2) >> (1 : Fin 2) >> encRight L)

private def ModeFRa (a c : ℕ) (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin
  6) :=
  (encU R U) <{{F}} (encRight ((a, c) :: L))

private def ModeAR (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encU R U) <{{A}} ((1 : Fin 2) >> encRight L)

private def ModeER (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encU R U) <{{E}} (encRight L)

private def weightU : List ℕ → ℕ
  | [] => 0
  | k :: U => (k + 1) + weightU U

@[simp] private theorem weightU_nil : weightU [] = 0 := rfl
@[simp] private theorem weightU_cons (k : ℕ) (U : List ℕ) : weightU (k :: U) = (k + 1) + weightU U
  := rfl

private def strip30 : List ℕ → List ℕ
  | 3 :: 0 :: U => strip30 U
  | U => U

@[simp] private theorem strip30_30 (U : List ℕ) : strip30 (3 :: 0 :: U) = strip30 U := rfl
@[simp] private theorem strip30_zero (U : List ℕ) : strip30 (0 :: U) = 0 :: U := rfl
@[simp] private theorem strip30_one (U : List ℕ) : strip30 (1 :: U) = 1 :: U := rfl
@[simp] private theorem strip30_two (U : List ℕ) : strip30 (2 :: U) = 2 :: U := rfl
@[simp] private theorem strip30_3_nil : strip30 [3] = [3] := rfl
@[simp] private theorem strip30_3_succ (k : ℕ) (U : List ℕ) : strip30 (3 :: (k + 1) :: U) = 3 :: (k
  + 1) :: U := rfl
@[simp] private theorem strip30_add4 (k : ℕ) (U : List ℕ) : strip30 ((k + 4) :: U) = (k + 4) :: U :=
  rfl

private theorem weightU_strip30_le : ∀ U : List ℕ, weightU (strip30 U) ≤ weightU U
  | 3 :: 0 :: U => by
    have ih := weightU_strip30_le U
    simp only [strip30_30, weightU_cons]
    omega
  | [] => by simp [strip30]
  | [3] => by simp
  | 3 :: (k + 1) :: U => by simp
  | 0 :: U => by simp
  | 1 :: U => by simp
  | 2 :: U => by simp
  | (k + 4) :: U => by simp

private def phase606 : List ℕ → ℕ
  | [] => 0
  | 0 :: _ => 51
  | 1 :: _ => 34
  | 2 :: _ => 17
  | _ => 0

@[simp] private theorem phase606_0 (U : List ℕ) : phase606 (0 :: U) = 51 := rfl
@[simp] private theorem phase606_1 (U : List ℕ) : phase606 (1 :: U) = 34 := rfl
@[simp] private theorem phase606_2 (U : List ℕ) : phase606 (2 :: U) = 17 := rfl
@[simp] private theorem phase606_3 (U : List ℕ) : phase606 (3 :: U) = 0 := rfl
@[simp] private theorem phase606_add4 (k : ℕ) (U : List ℕ) : phase606 ((k + 4) :: U) = 0 := rfl

private theorem phase606_le (U : List ℕ) : phase606 U ≤ 51 := by
  rcases U with _ | ⟨_ | _ | _ | k, U'⟩ <;> simp [phase606]

private def phi606 (U : List ℕ) : ℕ :=
  16 * weightU (strip30 U) + phase606 (strip30 U)

private theorem phi606_30 (U : List ℕ) : phi606 (3 :: 0 :: U) = phi606 U := by
  simp [phi606, strip30_30]

-- Micro-step lemmas for ModeCL
private theorem step_ModeCL_nil (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeCL [] U R) [target_tm]⊢⁺ ModeFR [] U R := by
  unfold ModeCL ModeFR; execute 3

private theorem step_ModeCL_succ (a b : ℕ) (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeCL ((a + 1, b) :: L) U R) [target_tm]⊢⁺ ModeFR ((a, b) :: L) U R := by
  unfold ModeCL ModeFR; rw [encRight_succ]; execute 3

private theorem step_ModeCL_00 (L : List (ℕ × ℕ)) (b : ℕ) (hb : b % 4 = 0) (U : List ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeCL ((0, b) :: L) U R) [target_tm]⊢⁺ ModeCL L (0 :: 0 :: U) R := by
  unfold ModeCL; rw [encRight_mod4, hb, encRight_00]; execute 4

private theorem step_ModeCL_01 (L : List (ℕ × ℕ)) (b : ℕ) (hb : b % 4 = 1) (U : List ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeCL ((0, b) :: L) U R) [target_tm]⊢⁺ ModeCL L (1 :: 0 :: U) R := by
  unfold ModeCL; rw [encRight_mod4, hb, encRight_01]; execute 5

private theorem step_ModeCL_02 (L : List (ℕ × ℕ)) (b : ℕ) (hb : b % 4 = 2) (U : List ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeCL ((0, b) :: L) U R) [target_tm]⊢⁺ ModeCL L (2 :: 0 :: U) R := by
  unfold ModeCL; rw [encRight_mod4, hb, encRight_02]; execute 6

private theorem step_ModeCL_03 (L : List (ℕ × ℕ)) (b : ℕ) (hb : b % 4 = 3) (U : List ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeCL ((0, b) :: L) U R) [target_tm]⊢⁺ ModeCL L (3 :: 0 :: U) R := by
  unfold ModeCL; rw [encRight_mod4, hb, encRight_03]; execute 7

-- Micro-step lemmas for ModeER
private theorem close_ModeER_nil (L R : List (ℕ × ℕ)) : Closes (ModeER L [] R) := by
  have h : (ModeER L [] R) [target_tm]⊢⁺ cfg_AR_1_t L R := by
    unfold ModeER cfg_AR_1_t; execute 3
  exact closes_of_plus_in h (in_AR_1_t L R)

private theorem halt_ModeER_zero (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (step target_tm (ModeER L (0 :: U) R)).isNone := by
  unfold ModeER; rw [encU_zero]; exact isNone_E_lt _ _

private theorem step_ModeER_succ (L : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeER L ((k + 1) :: U) R) [target_tm]⊢⁺ ModeAR L (k :: U) R := by
  unfold ModeER ModeAR; execute 3

-- Micro-step lemmas for ModeFRa
private theorem step_ModeFRa_0 (a c : ℕ) (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeFRa a c L (0 :: U) R) [target_tm]⊢⁺ ModeER ((a + 1, c) :: L) U R := by
  unfold ModeFRa ModeER; rw [encRight_succ]; execute 1

private theorem step_ModeFRa_1 (a c : ℕ) (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeFRa a c L (1 :: U) R) [target_tm]⊢⁺ ModeFRa 0 0 ((a, c) :: L) U R := by
  unfold ModeFRa; rw [encRight_00 ((a, c) :: L)]; execute 2

private theorem close_ModeFRa_2_nil (a c : ℕ) (L R : List (ℕ × ℕ)) : Closes (ModeFRa a c L [2] R) :=
  by
  have h : (ModeFRa a c L [2] R) [target_tm]⊢⁺ cfg_CL_t_11 ((a, c) :: L) (addZerosL 2 R) := by
    unfold ModeFRa cfg_CL_t_11; rw [← encLeft_addZerosL_2]; execute 8
  exact closes_of_plus_in h (in_CL_t_11 ((a, c) :: L) (addZerosL 2 R))

private theorem step_ModeFRa_2_cons (a c : ℕ) (L : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ
  × ℕ)) :
    (ModeFRa a c L (2 :: k :: U) R) [target_tm]⊢⁺ ModeCL ((a, c) :: L) ((k + 2) :: U) R := by
  unfold ModeFRa ModeCL; rw [← encU_add2]; execute 8

private theorem step_ModeFRa_3 (a c : ℕ) (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeFRa a c L (3 :: U) R) [target_tm]⊢⁺ ModeAR ((0, 1) :: (a, c) :: L) U R := by
  unfold ModeFRa ModeAR; rw [encRight_01 ((a, c) :: L)]; execute 4

private theorem step_ModeFRa_add4 (a c : ℕ) (L : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ ×
  ℕ)) :
    (ModeFRa a c L ((k + 4) :: U) R) [target_tm]⊢⁺ ModeCL ((a, c) :: L) (1 :: 0 :: k :: U) R := by
  have h1 : (ModeFRa a c L ((k + 4) :: U) R) [target_tm]⊢⁺ ModeCL ((0, 1) :: (a,
    c) :: L) (k :: U) R := by
    unfold ModeFRa ModeCL; rw [encRight_01 ((a, c) :: L)]; execute 5
  exact stepPlus_trans h1 (step_ModeCL_01 ((a, c) :: L) 1 rfl (k :: U) R)

-- Micro-step lemmas for ModeAR
private theorem step_ModeAR_0 (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeAR L (0 :: U) R) [target_tm]⊢⁺ ModeFR L U R := by
  unfold ModeAR ModeFR; execute 1

private theorem step_ModeAR_1 (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeAR L (1 :: U) R) [target_tm]⊢⁺ ModeFRa 0 1 L U R := by
  unfold ModeAR ModeFRa; rw [encRight_01 L]; execute 4

private theorem close_ModeAR_2_nil (L R : List (ℕ × ℕ)) : Closes (ModeAR L [2] R) := by
  have h : (ModeAR L [2] R) [target_tm]⊢⁺ cfg_CL_t_11 L (addZerosL 3 R) := by
    unfold ModeAR cfg_CL_t_11; rw [← encLeft_addZerosL_3]; execute 11
  exact closes_of_plus_in h (in_CL_t_11 L (addZerosL 3 R))

private theorem step_ModeAR_2_cons (L : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeAR L (2 :: k :: U) R) [target_tm]⊢⁺ ModeCL L ((k + 3) :: U) R := by
  unfold ModeAR ModeCL; rw [← encU_add3]; execute 11

private theorem step_ModeAR_3 (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeAR L (3 :: U) R) [target_tm]⊢⁺ ModeAR ((0, 2) :: L) U R := by
  unfold ModeAR; rw [encRight_02]; execute 6

private theorem step_ModeAR_add4 (L : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeAR L ((k + 4) :: U) R) [target_tm]⊢⁺ ModeCL L (2 :: 0 :: k :: U) R := by
  have h1 : (ModeAR L ((k + 4) :: U) R) [target_tm]⊢⁺ ModeCL ((0, 2) :: L) (k :: U) R := by
    unfold ModeAR ModeCL; rw [encRight_02]; execute 7
  exact stepPlus_trans h1 (step_ModeCL_02 L 2 rfl (k :: U) R)

-- Micro-step lemmas for ModeFR
private theorem step_ModeFR_0 (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeFR L (0 :: U) R) [target_tm]⊢⁺ ModeER ((0, 1) :: L) U R := by
  unfold ModeFR ModeER; rw [encRight_01]; execute 1

private theorem step_ModeFR_1 (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeFR L (1 :: U) R) [target_tm]⊢⁺ ModeFRa 0 2 L U R := by
  unfold ModeFR ModeFRa; rw [encRight_02 L]; execute 2

private theorem close_ModeFR_2_nil (L R : List (ℕ × ℕ)) : Closes (ModeFR L [2] R) := by
  have h : (ModeFR L [2] R) [target_tm]⊢⁺ cfg_CL_t_11 L (addZerosL 4 R) := by
    unfold ModeFR cfg_CL_t_11; rw [← encLeft_addZerosL_4]; execute 10
  exact closes_of_plus_in h (in_CL_t_11 L (addZerosL 4 R))

private theorem step_ModeFR_2_cons (L : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeFR L (2 :: k :: U) R) [target_tm]⊢⁺ ModeCL L ((k + 4) :: U) R := by
  unfold ModeFR ModeCL; rw [← encU_add4]; execute 10

private theorem step_ModeFR_3 (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeFR L (3 :: U) R) [target_tm]⊢⁺ ModeAR ((0, 3) :: L) U R := by
  unfold ModeFR ModeAR; rw [encRight_03]; execute 4

private theorem step_ModeFR_add4 (L : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeFR L ((k + 4) :: U) R) [target_tm]⊢⁺ ModeCL L (3 :: 0 :: k :: U) R := by
  have h1 : (ModeFR L ((k + 4) :: U) R) [target_tm]⊢⁺ ModeCL ((0, 3) :: L) (k :: U) R := by
    unfold ModeFR ModeCL; rw [encRight_03]; execute 5
  exact stepPlus_trans h1 (step_ModeCL_03 L 3 rfl (k :: U) R)

-- Inner Mutual Induction over weightU U
private def OutER (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Prop :=
  ClosesOrHalts (ModeER L U R) ∨
  ∃ U', ((ModeER L U R) [target_tm]⊢⁺ ModeCL L U' R) ∧
    weightU U' + 1 = weightU U

private def OutFRa (a c : ℕ) (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Prop :=
  Closes (ModeFRa a c L U R) ∨
  ∃ U', ((ModeFRa a c L U R) [target_tm]⊢⁺ ModeCL ((a, c) :: L) U' R) ∧
    weightU U' + 1 = weightU U

private def OutAR (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Prop :=
  Closes (ModeAR L U R) ∨
  ∃ U', ((ModeAR L U R) [target_tm]⊢⁺ ModeCL L U' R) ∧
    weightU U' = weightU U

private def OutFR (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Prop :=
  Closes (ModeFR L U R) ∨
  ∃ U', ((ModeFR L U R) [target_tm]⊢⁺ ModeCL L U' R) ∧
    weightU U' = weightU U + 1 ∧
    phi606 U' < phi606 U

private def InnerIH (R : List (ℕ × ℕ)) (n : ℕ) : Prop :=
  ∀ U : List ℕ, weightU U = n →
    (∀ L : List (ℕ × ℕ), OutER L U R) ∧
    (∀ a c : ℕ, ∀ L : List (ℕ × ℕ), OutFRa a c L U R) ∧
    (∀ L : List (ℕ × ℕ), OutAR L U R) ∧
    (∀ L : List (ℕ × ℕ), OutFR L U R)

private theorem step_inner_ER (R : List (ℕ × ℕ)) (n : ℕ) (ih : ∀ m < n, InnerIH R m)
    (U : List ℕ) (hU : weightU U = n) (L : List (ℕ × ℕ)) :
    OutER L U R := by
  rcases U with _ | ⟨_ | k, U'⟩
  · exact Or.inl (Or.inl (close_ModeER_nil L R))
  · exact Or.inl (Or.inr (halt_ModeER_zero L U' R))
  · have hs := step_ModeER_succ L k U' R
    have hm : weightU (k :: U') < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU (k :: U')) hm (k :: U') rfl).2.2.1 L with hcl | ⟨r1, hr1, hw1⟩
    · exact Or.inl (Or.inl (closes_of_plus_closes hs hcl))
    · exact Or.inr ⟨r1, stepPlus_trans hs hr1, by dsimp [weightU] at hw1 ⊢; omega⟩

private theorem step_inner_FRa (R : List (ℕ × ℕ)) (hR_FR0 : ∀ L, Closes (cfg_FR_n_n L R))
    (n : ℕ) (ih : ∀ m < n, InnerIH R m)
    (U : List ℕ) (hU : weightU U = n) (a c : ℕ) (L : List (ℕ × ℕ)) :
    OutFRa a c L U R := by
  rcases U with _ | ⟨_ | _ | _ | _ | k, U'⟩
  · exact Or.inl (hR_FR0 ((a, c) :: L))
  · have hs := step_ModeFRa_0 a c L U' R
    have hm1 : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm1 U' rfl).1 ((a + 1, c) :: L) with hch | ⟨r0, hr0, hw0⟩
    · exact Or.inl (closes_of_plus_closesOrHalts hs hch)
    · have hs2 := step_ModeCL_succ a c L r0 R
      have hm2 : weightU r0 < n := by rw [← hU]; dsimp [weightU] at hw0 ⊢; omega
      rcases (ih (weightU r0) hm2 r0 rfl).2.2.2 ((a, c) :: L) with hcl | ⟨r1, hr1, hw1, _⟩
      · exact Or.inl (closes_of_plus_closes (stepPlus_trans hs (stepPlus_trans hr0 hs2)) hcl)
      · exact Or.inr ⟨r1, stepPlus_trans hs (stepPlus_trans hr0 (stepPlus_trans hs2 hr1)),
          by dsimp [weightU] at hw0 hw1 ⊢; omega⟩
  · have hs := step_ModeFRa_1 a c L U' R
    have hm : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm U' rfl).2.1 0 0 ((a, c) :: L) with hcl | ⟨r0, hr0, hw0⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · have hs2 := step_ModeCL_00 ((a, c) :: L) 0 rfl r0 R
      exact Or.inr ⟨0 :: 0 :: r0, stepPlus_trans hs (stepPlus_trans hr0 hs2),
        by dsimp [weightU] at hw0 ⊢; omega⟩
  · rcases U' with _ | ⟨k, U2⟩
    · exact Or.inl (close_ModeFRa_2_nil a c L R)
    · exact Or.inr ⟨(k + 2) :: U2, step_ModeFRa_2_cons a c L k U2 R, by dsimp [weightU]; omega⟩
  · have hs := step_ModeFRa_3 a c L U' R
    have hm : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm U' rfl).2.2.1 ((0, 1) :: (a, c) :: L) with hcl | ⟨r0, hr0, hw0⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · have hs2 := step_ModeCL_01 ((a, c) :: L) 1 rfl r0 R
      exact Or.inr ⟨1 :: 0 :: r0, stepPlus_trans hs (stepPlus_trans hr0 hs2),
        by dsimp [weightU] at hw0 ⊢; omega⟩
  · exact Or.inr ⟨1 :: 0 :: k :: U', step_ModeFRa_add4 a c L k U' R, by dsimp [weightU]; omega⟩

private theorem step_inner_AR (R : List (ℕ × ℕ)) (hR_AR : ∀ L, Closes (cfg_AR_1_n L R))
    (n : ℕ) (ih : ∀ m < n, InnerIH R m)
    (U : List ℕ) (hU : weightU U = n) (L : List (ℕ × ℕ)) :
    OutAR L U R := by
  rcases U with _ | ⟨_ | _ | _ | _ | k, U'⟩
  · exact Or.inl (hR_AR L)
  · have hs := step_ModeAR_0 L U' R
    have hm : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm U' rfl).2.2.2 L with hcl | ⟨r1, hr1, hw1, _⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · exact Or.inr ⟨r1, stepPlus_trans hs hr1, by dsimp [weightU] at hw1 ⊢; omega⟩
  · have hs := step_ModeAR_1 L U' R
    have hm : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm U' rfl).2.1 0 1 L with hcl | ⟨r1, hr1, hw1⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · have hs2 := step_ModeCL_01 L 1 rfl r1 R
      exact Or.inr ⟨1 :: 0 :: r1, stepPlus_trans hs (stepPlus_trans hr1 hs2),
        by dsimp [weightU] at hw1 ⊢; omega⟩
  · rcases U' with _ | ⟨k, U2⟩
    · exact Or.inl (close_ModeAR_2_nil L R)
    · exact Or.inr ⟨(k + 3) :: U2, step_ModeAR_2_cons L k U2 R, by dsimp [weightU]; omega⟩
  · have hs := step_ModeAR_3 L U' R
    have hm : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm U' rfl).2.2.1 ((0, 2) :: L) with hcl | ⟨r1, hr1, hw1⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · have hs2 := step_ModeCL_02 L 2 rfl r1 R
      exact Or.inr ⟨2 :: 0 :: r1, stepPlus_trans hs (stepPlus_trans hr1 hs2),
        by dsimp [weightU] at hw1 ⊢; omega⟩
  · exact Or.inr ⟨2 :: 0 :: k :: U', step_ModeAR_add4 L k U' R, by dsimp [weightU]; omega⟩

private theorem step_inner_FR (R : List (ℕ × ℕ))
    (hR_FR : ∀ L, Closes (cfg_FR_11_n L R))
    (hR_AR : ∀ L, Closes (cfg_AR_1_n L R))
    (n : ℕ) (ih : ∀ m < n, InnerIH R m)
    (U : List ℕ) (hU : weightU U = n) (L : List (ℕ × ℕ)) :
    OutFR L U R := by
  rcases U with _ | ⟨_ | _ | _ | _ | k, U'⟩
  · exact Or.inl (hR_FR L)
  · have hs := step_ModeFR_0 L U' R
    have hm : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm U' rfl).1 ((0, 1) :: L) with hch | ⟨r1, hr1, hw1⟩
    · exact Or.inl (closes_of_plus_closesOrHalts hs hch)
    · have hs2 := step_ModeCL_01 L 1 rfl r1 R
      refine Or.inr ⟨1 :: 0 :: r1, stepPlus_trans hs (stepPlus_trans hr1 hs2), ?_, ?_⟩
      · dsimp [weightU] at hw1 ⊢; omega
      · simp only [phi606, strip30_zero, strip30_one, phase606_0, phase606_1,
          weightU_cons] at hw1 ⊢; omega
  · have hs := step_ModeFR_1 L U' R
    have hm : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm U' rfl).2.1 0 2 L with hcl | ⟨r1, hr1, hw1⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · have hs2 := step_ModeCL_02 L 2 rfl r1 R
      refine Or.inr ⟨2 :: 0 :: r1, stepPlus_trans hs (stepPlus_trans hr1 hs2), ?_, ?_⟩
      · dsimp [weightU] at hw1 ⊢; omega
      · change phi606 (2 :: 0 :: r1) < phi606 (1 :: U')
        simp only [phi606, strip30_one, strip30_two, phase606_1, phase606_2, weightU_cons] at hw1 ⊢;
          omega
  · rcases U' with _ | ⟨k, U2⟩
    · exact Or.inl (close_ModeFR_2_nil L R)
    · refine Or.inr ⟨(k + 4) :: U2, step_ModeFR_2_cons L k U2 R, ?_, ?_⟩
      · dsimp [weightU]; omega
      · change phi606 ((k + 4) :: U2) < phi606 (2 :: k :: U2)
        simp only [phi606, strip30_two, strip30_add4, phase606_2, phase606_add4, weightU_cons];
          omega
  · rcases U' with _ | ⟨_ | k, U2⟩
    · have hs := step_ModeFR_3 L [] R
      exact Or.inl (closes_of_plus_closes hs (hR_AR ((0, 3) :: L)))
    · have hs1 := step_ModeFR_3 L (0 :: U2) R
      have hs2 := step_ModeAR_0 ((0, 3) :: L) U2 R
      have hm : weightU U2 < n := by rw [← hU]; dsimp [weightU]; omega
      rcases (ih (weightU U2) hm U2 rfl).2.2.2 ((0, 3) :: L) with hcl | ⟨r1, hr1, hw1, hphi1⟩
      · exact Or.inl (closes_of_plus_closes (stepPlus_trans hs1 hs2) hcl)
      · have hs3 := step_ModeCL_03 L 3 rfl r1 R
        refine Or.inr ⟨3 :: 0 :: r1,
          stepPlus_trans hs1 (stepPlus_trans hs2 (stepPlus_trans hr1 hs3)), ?_, ?_⟩
        · dsimp [weightU] at hw1 ⊢; omega
        · change phi606 (3 :: 0 :: r1) < phi606 (3 :: 0 :: U2)
          rw [phi606_30, phi606_30]; exact hphi1
    · have hs := step_ModeFR_3 L ((k + 1) :: U2) R
      have hm : weightU ((k + 1) :: U2) < n := by rw [← hU]; dsimp [weightU]; omega
      rcases (ih (weightU ((k + 1) :: U2)) hm ((k + 1) :: U2) rfl).2.2.1 ((0, 3) :: L) with hcl |
        ⟨r1, hr1, hw1⟩
      · exact Or.inl (closes_of_plus_closes hs hcl)
      · have hs2 := step_ModeCL_03 L 3 rfl r1 R
        have hle := weightU_strip30_le r1
        have hph := phase606_le (strip30 r1)
        refine Or.inr ⟨3 :: 0 :: r1, stepPlus_trans hs (stepPlus_trans hr1 hs2), ?_, ?_⟩
        · dsimp [weightU] at hw1 ⊢; omega
        · change phi606 (3 :: 0 :: r1) < phi606 (3 :: (k + 1) :: U2)
          rw [phi606_30]
          simp only [phi606, strip30_3_succ, phase606_3, weightU_cons] at hw1 hle ⊢
          omega
  · have hs := step_ModeFR_add4 L k U' R
    have hle := weightU_strip30_le (k :: U')
    have hph := phase606_le (strip30 (k :: U'))
    refine Or.inr ⟨3 :: 0 :: k :: U', hs, ?_, ?_⟩
    · dsimp [weightU]; omega
    · change phi606 (3 :: 0 :: k :: U') < phi606 ((k + 4) :: U')
      rw [phi606_30]
      simp only [phi606, strip30_add4, phase606_add4, weightU_cons] at hle ⊢
      omega

private theorem run_inner (R : List (ℕ × ℕ))
    (hR_FR : ∀ L, Closes (cfg_FR_11_n L R))
    (hR_FR0 : ∀ L, Closes (cfg_FR_n_n L R))
    (hR_AR : ∀ L, Closes (cfg_AR_1_n L R)) (n : ℕ) : InnerIH R n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hU
    exact ⟨fun L => step_inner_ER R n ih U hU L,
           fun a c L => step_inner_FRa R hR_FR0 n ih U hU a c L,
           fun L => step_inner_AR R hR_AR n ih U hU L,
           fun L => step_inner_FR R hR_FR hR_AR n ih U hU L⟩

private theorem close_ModeCL_nil_aux (R : List (ℕ × ℕ))
    (hR_FR : ∀ L, Closes (cfg_FR_11_n L R))
    (hR_FR0 : ∀ L, Closes (cfg_FR_n_n L R))
    (hR_AR : ∀ L, Closes (cfg_AR_1_n L R)) (m : ℕ) :
    ∀ U : List ℕ, phi606 U = m → Closes (ModeCL [] U R) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro U hU
    have hs := step_ModeCL_nil U R
    rcases (run_inner R hR_FR hR_FR0 hR_AR (weightU U) U rfl).2.2.2 [] with hcl | ⟨U', hU', _, hphi⟩
    · exact closes_of_plus_closes hs hcl
    · have hm' : phi606 U' < m := by omega
      exact closes_of_plus_closes (stepPlus_trans hs hU') (ih (phi606 U') hm' U' rfl)

private def weightL : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, _) :: L => (a + 1) + weightL L

private theorem close_ModeCL_aux (R : List (ℕ × ℕ))
    (hR_FR : ∀ L, Closes (cfg_FR_11_n L R))
    (hR_FR0 : ∀ L, Closes (cfg_FR_n_n L R))
    (hR_AR : ∀ L, Closes (cfg_AR_1_n L R)) (w : ℕ) :
    ∀ L : List (ℕ × ℕ), weightL L = w → ∀ U : List ℕ, Closes (ModeCL L U R) := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro L hL U
    rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
    · exact close_ModeCL_nil_aux R hR_FR hR_FR0 hR_AR (phi606 U) U rfl
    · have hw' : weightL L' < w := by rw [← hL]; dsimp [weightL]; omega
      have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases hb with hb0 | hb1 | hb2 | hb3
      · exact closes_of_plus_closes (step_ModeCL_00 L' b hb0 U R) (ih (weightL L') hw' L' rfl (0 ::
          0 :: U))
      · exact closes_of_plus_closes (step_ModeCL_01 L' b hb1 U R) (ih (weightL L') hw' L' rfl (1 ::
          0 :: U))
      · exact closes_of_plus_closes (step_ModeCL_02 L' b hb2 U R) (ih (weightL L') hw' L' rfl (2 ::
          0 :: U))
      · exact closes_of_plus_closes (step_ModeCL_03 L' b hb3 U R) (ih (weightL L') hw' L' rfl (3 ::
          0 :: U))
    · have hw' : weightL ((a, b) :: L') < w := by rw [← hL]; dsimp [weightL]; omega
      have hs := step_ModeCL_succ a b L' U R
      rcases (run_inner R hR_FR hR_FR0 hR_AR (weightU U) U rfl).2.2.2 ((a, b) :: L') with hcl |
        ⟨U', hU', _, _⟩
      · exact closes_of_plus_closes hs hcl
      · exact closes_of_plus_closes (stepPlus_trans hs hU')
          (ih (weightL ((a, b) :: L')) hw' ((a, b) :: L') rfl U')

private theorem close_ModeCL (R : List (ℕ × ℕ))
    (hR_FR : ∀ L, Closes (cfg_FR_11_n L R))
    (hR_FR0 : ∀ L, Closes (cfg_FR_n_n L R))
    (hR_AR : ∀ L, Closes (cfg_AR_1_n L R))
    (L : List (ℕ × ℕ)) (U : List ℕ) : Closes (ModeCL L U R) :=
  close_ModeCL_aux R hR_FR hR_FR0 hR_AR (weightL L) L rfl U

-- Structural list induction on R for FR_11_n, FR_n_n, and AR_1_n
private theorem close_FR_step_R (L : List (ℕ × ℕ)) (d b : ℕ) (R' : List (ℕ × ℕ))
    (hMC : ∀ L U, Closes (ModeCL L U R')) :
    Closes (cfg_FR_11_n L ((d, b) :: R')) := by
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases d with _ | _ | _ | _ | d
  · rcases hb with hb0 | hb1 | hb2
    · have h : (cfg_FR_11_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_FR_n_n ((0, 2) :: L) R' := by
        unfold cfg_FR_11_n cfg_FR_n_n; rw [encLeft_mod3, hb0, encLeft_00, encRight_02]; execute 2
      exact closes_of_plus_in h (in_FR_n_n ((0, 2) :: L) R')
    · have h : (cfg_FR_11_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_AR_1_t ((1, 2) :: L) R' := by
        unfold cfg_FR_11_n cfg_AR_1_t; rw [encLeft_mod3, hb1, encLeft_01, encRight_12]; execute 6
      exact closes_of_plus_in h (in_AR_1_t ((1, 2) :: L) R')
    · refine
        ⟨((1 : Fin 2) >> encLeft R') <{{E}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin
          2) >> (1 : Fin 2) >> encRight L), ?_, Or.inr (isNone_E_lt _ _)⟩
      unfold cfg_FR_11_n; rw [encLeft_mod3, hb2, encLeft_02]; execute 3
  · rcases hb with hb0 | hb1 | hb2
    · have h : (cfg_FR_11_n L ((1, b) :: R')) [target_tm]⊢⁺ cfg_CL_t_11 L (addZerosL 4 R') := by
        unfold cfg_FR_11_n cfg_CL_t_11; rw [encLeft_mod3, hb0, encLeft_10, ← encLeft_addZerosL_4];
          execute 10
      exact closes_of_plus_in h (in_CL_t_11 L (addZerosL 4 R'))
    · have h : (cfg_FR_11_n L ((1, b) :: R')) [target_tm]⊢⁺ cfg_CL_t_11 L ((3, 0) :: R') := by
        unfold cfg_FR_11_n cfg_CL_t_11; rw [encLeft_mod3, hb1, encLeft_11, encLeft_30]; execute 10
      exact closes_of_plus_in h (in_CL_t_11 L ((3, 0) :: R'))
    · have h : (cfg_FR_11_n L ((1, b) :: R')) [target_tm]⊢⁺ cfg_CL_t_11 L ((3, 1) :: R') := by
        unfold cfg_FR_11_n cfg_CL_t_11; rw [encLeft_mod3, hb2, encLeft_12, encLeft_31]; execute 10
      exact closes_of_plus_in h (in_CL_t_11 L ((3, 1) :: R'))
  · rcases hb with hb0 | hb1 | hb2
    · have h : (cfg_FR_11_n L ((2, b) :: R')) [target_tm]⊢⁺ cfg_AR_1_n ((0, 3) :: L) R' := by
        unfold cfg_FR_11_n cfg_AR_1_n; rw [encLeft_mod3, hb0, encLeft_20, encRight_03]; execute 4
      exact closes_of_plus_in h (in_AR_1_n ((0, 3) :: L) R')
    · have h : (cfg_FR_11_n L ((2, b) :: R')) [target_tm]⊢⁺ cfg_FR_11_n ((0, 3) :: L) R' := by
        unfold cfg_FR_11_n; rw [encLeft_mod3, hb1, encLeft_21, encRight_03]; execute 5
      exact closes_of_plus_in h (in_FR_11_n ((0, 3) :: L) R')
    · have h : (cfg_FR_11_n L ((2, b) :: R')) [target_tm]⊢⁺ cfg_AR_1_t ((0, 1) :: (0,
        3) :: L) R' := by
        unfold cfg_FR_11_n cfg_AR_1_t; rw [encLeft_mod3, hb2, encLeft_22, encRight_01, encRight_03];
          execute 9
      exact closes_of_plus_in h (in_AR_1_t ((0, 1) :: (0, 3) :: L) R')
  · rcases hb with hb0 | hb1 | hb2
    · have h : (cfg_FR_11_n L ((3, b) :: R')) [target_tm]⊢⁺ ModeCL ((0, 3) :: L) [0] R' := by
        unfold cfg_FR_11_n ModeCL; rw [encLeft_mod3, hb0, encLeft_30, encRight_03]; execute 5
      exact closes_of_plus_closes h (hMC ((0, 3) :: L) [0])
    · have h : (cfg_FR_11_n L ((3, b) :: R')) [target_tm]⊢⁺ ModeCL ((0, 3) :: L) [0, 0] R' := by
        unfold cfg_FR_11_n ModeCL; rw [encLeft_mod3, hb1, encLeft_31, encRight_03]; execute 5
      exact closes_of_plus_closes h (hMC ((0, 3) :: L) [0, 0])
    · have h : (cfg_FR_11_n L ((3, b) :: R')) [target_tm]⊢⁺ ModeCL ((0, 3) :: L) [0, 0, 0] R' := by
        unfold cfg_FR_11_n ModeCL; rw [encLeft_mod3, hb2, encLeft_32, encRight_03]; execute 5
      exact closes_of_plus_closes h (hMC ((0, 3) :: L) [0, 0, 0])
  · have h : (cfg_FR_11_n L ((d + 4, b) :: R')) [target_tm]⊢⁺ cfg_CL_t_11 ((0, 3) :: L) ((d,
      b) :: R') := by
      unfold cfg_FR_11_n cfg_CL_t_11
      rw [show d + 4 = (((d + 1) + 1) + 1) + 1 by omega, encLeft_succ, encLeft_succ, encLeft_succ,
        encLeft_succ, encRight_03]
      execute 5
    exact closes_of_plus_in h (in_CL_t_11 ((0, 3) :: L) ((d, b) :: R'))

private theorem close_FR0_step_R (L : List (ℕ × ℕ)) (d b : ℕ) (R' : List (ℕ × ℕ))
    (hMC : ∀ L U, Closes (ModeCL L U R')) :
    Closes (cfg_FR_n_n L ((d, b) :: R')) := by
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases d with _ | _ | _ | _ | d
  · rcases hb with hb0 | hb1 | hb2
    · have h : (cfg_FR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_FR_n_n ((0, 0) :: L) R' := by
        unfold cfg_FR_n_n; rw [encLeft_mod3, hb0, encLeft_00, encRight_00]; execute 2
      exact closes_of_plus_in h (in_FR_n_n ((0, 0) :: L) R')
    · have h : (cfg_FR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_AR_1_t ((1, 0) :: L) R' := by
        unfold cfg_FR_n_n cfg_AR_1_t; rw [encLeft_mod3, hb1, encLeft_01, encRight_10]; execute 6
      exact closes_of_plus_in h (in_AR_1_t ((1, 0) :: L) R')
    · refine
        ⟨((1 : Fin 2) >> encLeft R') <{{E}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight
          L), ?_, Or.inr (isNone_E_lt _ _)⟩
      unfold cfg_FR_n_n; rw [encLeft_mod3, hb2, encLeft_02]; execute 3
  · rcases hb with hb0 | hb1 | hb2
    · have h : (cfg_FR_n_n L ((1, b) :: R')) [target_tm]⊢⁺ cfg_CL_t_11 L (addZerosL 2 R') := by
        unfold cfg_FR_n_n cfg_CL_t_11; rw [encLeft_mod3, hb0, encLeft_10, ← encLeft_addZerosL_2];
          execute 8
      exact closes_of_plus_in h (in_CL_t_11 L (addZerosL 2 R'))
    · have h : (cfg_FR_n_n L ((1, b) :: R')) [target_tm]⊢⁺ cfg_CL_t_11 L ((1, 0) :: R') := by
        unfold cfg_FR_n_n cfg_CL_t_11; rw [encLeft_mod3, hb1, encLeft_11, encLeft_10]; execute 8
      exact closes_of_plus_in h (in_CL_t_11 L ((1, 0) :: R'))
    · have h : (cfg_FR_n_n L ((1, b) :: R')) [target_tm]⊢⁺ cfg_CL_t_11 L ((1, 1) :: R') := by
        unfold cfg_FR_n_n cfg_CL_t_11; rw [encLeft_mod3, hb2, encLeft_12, encLeft_11]; execute 8
      exact closes_of_plus_in h (in_CL_t_11 L ((1, 1) :: R'))
  · rcases hb with hb0 | hb1 | hb2
    · have h : (cfg_FR_n_n L ((2, b) :: R')) [target_tm]⊢⁺ cfg_AR_1_n ((0, 1) :: L) R' := by
        unfold cfg_FR_n_n cfg_AR_1_n; rw [encLeft_mod3, hb0, encLeft_20, encRight_01]; execute 4
      exact closes_of_plus_in h (in_AR_1_n ((0, 1) :: L) R')
    · have h : (cfg_FR_n_n L ((2, b) :: R')) [target_tm]⊢⁺ cfg_FR_11_n ((0, 1) :: L) R' := by
        unfold cfg_FR_n_n cfg_FR_11_n; rw [encLeft_mod3, hb1, encLeft_21, encRight_01]; execute 5
      exact closes_of_plus_in h (in_FR_11_n ((0, 1) :: L) R')
    · have h : (cfg_FR_n_n L ((2, b) :: R')) [target_tm]⊢⁺ cfg_AR_1_t ((0, 1) :: (0,
        1) :: L) R' := by
        unfold cfg_FR_n_n cfg_AR_1_t; rw [encLeft_mod3, hb2, encLeft_22, encRight_01, encRight_01];
          execute 9
      exact closes_of_plus_in h (in_AR_1_t ((0, 1) :: (0, 1) :: L) R')
  · rcases hb with hb0 | hb1 | hb2
    · have h : (cfg_FR_n_n L ((3, b) :: R')) [target_tm]⊢⁺ ModeCL ((0, 1) :: L) [0] R' := by
        unfold cfg_FR_n_n ModeCL; rw [encLeft_mod3, hb0, encLeft_30, encRight_01]; execute 5
      exact closes_of_plus_closes h (hMC ((0, 1) :: L) [0])
    · have h : (cfg_FR_n_n L ((3, b) :: R')) [target_tm]⊢⁺ ModeCL ((0, 1) :: L) [0, 0] R' := by
        unfold cfg_FR_n_n ModeCL; rw [encLeft_mod3, hb1, encLeft_31, encRight_01]; execute 5
      exact closes_of_plus_closes h (hMC ((0, 1) :: L) [0, 0])
    · have h : (cfg_FR_n_n L ((3, b) :: R')) [target_tm]⊢⁺ ModeCL ((0, 1) :: L) [0, 0, 0] R' := by
        unfold cfg_FR_n_n ModeCL; rw [encLeft_mod3, hb2, encLeft_32, encRight_01]; execute 5
      exact closes_of_plus_closes h (hMC ((0, 1) :: L) [0, 0, 0])
  · have h : (cfg_FR_n_n L ((d + 4, b) :: R')) [target_tm]⊢⁺ cfg_CL_t_11 ((0, 1) :: L) ((d,
      b) :: R') := by
      unfold cfg_FR_n_n cfg_CL_t_11
      rw [show d + 4 = (((d + 1) + 1) + 1) + 1 by omega, encLeft_succ, encLeft_succ, encLeft_succ,
        encLeft_succ, encRight_01]
      execute 5
    exact closes_of_plus_in h (in_CL_t_11 ((0, 1) :: L) ((d, b) :: R'))

private theorem close_AR_step_R (L : List (ℕ × ℕ)) (d b : ℕ) (R' : List (ℕ × ℕ))
    (hMC : ∀ L U, Closes (ModeCL L U R')) :
    Closes (cfg_AR_1_n L ((d, b) :: R')) := by
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases d with _ | _ | _ | _ | d
  · rcases hb with hb0 | hb1 | hb2
    · have h : (cfg_AR_1_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_FR_n_n ((0, 1) :: L) R' := by
        unfold cfg_AR_1_n cfg_FR_n_n; rw [encLeft_mod3, hb0, encLeft_00, encRight_01]; execute 4
      exact closes_of_plus_in h (in_FR_n_n ((0, 1) :: L) R')
    · have h : (cfg_AR_1_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_AR_1_t ((1, 1) :: L) R' := by
        unfold cfg_AR_1_n cfg_AR_1_t; rw [encLeft_mod3, hb1, encLeft_01, encRight_11]; execute 8
      exact closes_of_plus_in h (in_AR_1_t ((1, 1) :: L) R')
    · refine
        ⟨((1 : Fin 2) >> encLeft R') <{{E}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin
          2) >> encRight L), ?_, Or.inr (isNone_E_lt _ _)⟩
      unfold cfg_AR_1_n; rw [encLeft_mod3, hb2, encLeft_02]; execute 5
  · rcases hb with hb0 | hb1 | hb2
    · have h : (cfg_AR_1_n L ((1, b) :: R')) [target_tm]⊢⁺ cfg_CL_t_11 L (addZerosL 3 R') := by
        unfold cfg_AR_1_n cfg_CL_t_11; rw [encLeft_mod3, hb0, encLeft_10, ← encLeft_addZerosL_3];
          execute 11
      exact closes_of_plus_in h (in_CL_t_11 L (addZerosL 3 R'))
    · have h : (cfg_AR_1_n L ((1, b) :: R')) [target_tm]⊢⁺ cfg_CL_t_11 L ((2, 0) :: R') := by
        unfold cfg_AR_1_n cfg_CL_t_11; rw [encLeft_mod3, hb1, encLeft_11, encLeft_20]; execute 11
      exact closes_of_plus_in h (in_CL_t_11 L ((2, 0) :: R'))
    · have h : (cfg_AR_1_n L ((1, b) :: R')) [target_tm]⊢⁺ cfg_CL_t_11 L ((2, 1) :: R') := by
        unfold cfg_AR_1_n cfg_CL_t_11; rw [encLeft_mod3, hb2, encLeft_12, encLeft_21]; execute 11
      exact closes_of_plus_in h (in_CL_t_11 L ((2, 1) :: R'))
  · rcases hb with hb0 | hb1 | hb2
    · have h : (cfg_AR_1_n L ((2, b) :: R')) [target_tm]⊢⁺ cfg_AR_1_n ((0, 2) :: L) R' := by
        unfold cfg_AR_1_n; rw [encLeft_mod3, hb0, encLeft_20, encRight_02]; execute 6
      exact closes_of_plus_in h (in_AR_1_n ((0, 2) :: L) R')
    · have h : (cfg_AR_1_n L ((2, b) :: R')) [target_tm]⊢⁺ cfg_FR_11_n ((0, 2) :: L) R' := by
        unfold cfg_AR_1_n cfg_FR_11_n; rw [encLeft_mod3, hb1, encLeft_21, encRight_02]; execute 7
      exact closes_of_plus_in h (in_FR_11_n ((0, 2) :: L) R')
    · have h : (cfg_AR_1_n L ((2, b) :: R')) [target_tm]⊢⁺ cfg_AR_1_t ((0, 1) :: (0,
        2) :: L) R' := by
        unfold cfg_AR_1_n cfg_AR_1_t; rw [encLeft_mod3, hb2, encLeft_22, encRight_01, encRight_02];
          execute 11
      exact closes_of_plus_in h (in_AR_1_t ((0, 1) :: (0, 2) :: L) R')
  · rcases hb with hb0 | hb1 | hb2
    · have h : (cfg_AR_1_n L ((3, b) :: R')) [target_tm]⊢⁺ ModeCL ((0, 2) :: L) [0] R' := by
        unfold cfg_AR_1_n ModeCL; rw [encLeft_mod3, hb0, encLeft_30, encRight_02]; execute 7
      exact closes_of_plus_closes h (hMC ((0, 2) :: L) [0])
    · have h : (cfg_AR_1_n L ((3, b) :: R')) [target_tm]⊢⁺ ModeCL ((0, 2) :: L) [0, 0] R' := by
        unfold cfg_AR_1_n ModeCL; rw [encLeft_mod3, hb1, encLeft_31, encRight_02]; execute 7
      exact closes_of_plus_closes h (hMC ((0, 2) :: L) [0, 0])
    · have h : (cfg_AR_1_n L ((3, b) :: R')) [target_tm]⊢⁺ ModeCL ((0, 2) :: L) [0, 0, 0] R' := by
        unfold cfg_AR_1_n ModeCL; rw [encLeft_mod3, hb2, encLeft_32, encRight_02]; execute 7
      exact closes_of_plus_closes h (hMC ((0, 2) :: L) [0, 0, 0])
  · have h : (cfg_AR_1_n L ((d + 4, b) :: R')) [target_tm]⊢⁺ cfg_CL_t_11 ((0, 2) :: L) ((d,
      b) :: R') := by
      unfold cfg_AR_1_n cfg_CL_t_11
      rw [show d + 4 = (((d + 1) + 1) + 1) + 1 by omega, encLeft_succ, encLeft_succ, encLeft_succ,
        encLeft_succ, encRight_02]
      execute 7
    exact closes_of_plus_in h (in_CL_t_11 ((0, 2) :: L) ((d, b) :: R'))

private theorem close_FR_AR_ind (R : List (ℕ × ℕ)) :
    (∀ L, Closes (cfg_FR_11_n L R)) ∧
    (∀ L, Closes (cfg_FR_n_n L R)) ∧
    (∀ L, Closes (cfg_AR_1_n L R)) := by
  induction R with
  | nil =>
    refine ⟨fun L => ?_, fun L => ?_, fun L => ?_⟩
    · have h : (cfg_FR_11_n L []) [target_tm]⊢⁺ cfg_CL_t_11 ((0, 3) :: L) [] := by
        unfold cfg_FR_11_n cfg_CL_t_11; rw [encRight_03]; execute 5
      exact closes_of_plus_in h (in_CL_t_11 ((0, 3) :: L) [])
    · have h : (cfg_FR_n_n L []) [target_tm]⊢⁺ cfg_CL_t_11 ((0, 1) :: L) [] := by
        unfold cfg_FR_n_n cfg_CL_t_11; rw [encRight_01]; execute 5
      exact closes_of_plus_in h (in_CL_t_11 ((0, 1) :: L) [])
    · have h : (cfg_AR_1_n L []) [target_tm]⊢⁺ cfg_CL_t_11 ((0, 2) :: L) [] := by
        unfold cfg_AR_1_n cfg_CL_t_11; rw [encRight_02]; execute 7
      exact closes_of_plus_in h (in_CL_t_11 ((0, 2) :: L) [])
  | cons hd R' ih =>
    rcases hd with ⟨d, b⟩
    have hMC := close_ModeCL R' ih.1 ih.2.1 ih.2.2
    exact ⟨fun L => close_FR_step_R L d b R' hMC,
           fun L => close_FR0_step_R L d b R' hMC,
           fun L => close_AR_step_R L d b R' hMC⟩

private theorem close_FR_11_n (L R : List (ℕ × ℕ)) : Closes (cfg_FR_11_n L R) :=
  (close_FR_AR_ind R).1 L

private theorem close_FR_n_n (L R : List (ℕ × ℕ)) : Closes (cfg_FR_n_n L R) :=
  (close_FR_AR_ind R).2.1 L

private theorem close_AR_1_n (L R : List (ℕ × ℕ)) : Closes (cfg_AR_1_n L R) :=
  (close_FR_AR_ind R).2.2 L

private theorem close_CL_t_11 (L R : List (ℕ × ℕ)) : Closes (cfg_CL_t_11 L R) := by
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h : (cfg_CL_t_11 [] R) [target_tm]⊢⁺ cfg_FR_11_n [] R := by
      unfold cfg_CL_t_11 cfg_FR_11_n; execute 3
    exact closes_of_plus_in h (in_FR_11_n [] R)
  · have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb with hb0 | hb1 | hb2 | hb3
    · have h : (cfg_CL_t_11 ((0, b) :: L') R) [target_tm]⊢⁺ ModeCL L' [0, 0] R := by
        unfold cfg_CL_t_11 ModeCL; rw [encRight_mod4, hb0, encRight_00]; execute 4
      have hi := close_FR_AR_ind R
      exact closes_of_plus_closes h (close_ModeCL R hi.1 hi.2.1 hi.2.2 L' [0, 0])
    · have h : (cfg_CL_t_11 ((0, b) :: L') R) [target_tm]⊢⁺ cfg_CL_t_11 L' ((0, 1) :: R) := by
        unfold cfg_CL_t_11; rw [encRight_mod4, hb1, encRight_01, encLeft_01]; execute 5
      exact closes_of_plus_in h (in_CL_t_11 L' ((0, 1) :: R))
    · have h : (cfg_CL_t_11 ((0, b) :: L') R) [target_tm]⊢⁺ cfg_CL_t_11 L' ((1, 1) :: R) := by
        unfold cfg_CL_t_11; rw [encRight_mod4, hb2, encRight_02, encLeft_11]; execute 6
      exact closes_of_plus_in h (in_CL_t_11 L' ((1, 1) :: R))
    · have h : (cfg_CL_t_11 ((0, b) :: L') R) [target_tm]⊢⁺ cfg_CL_t_11 L' ((2, 1) :: R) := by
        unfold cfg_CL_t_11; rw [encRight_mod4, hb3, encRight_03, encLeft_21]; execute 7
      exact closes_of_plus_in h (in_CL_t_11 L' ((2, 1) :: R))
  · have h : (cfg_CL_t_11 ((a + 1, b) :: L') R) [target_tm]⊢⁺ cfg_FR_11_n ((a, b) :: L') R := by
      unfold cfg_CL_t_11 cfg_FR_11_n; rw [encRight_succ]; execute 3
    exact closes_of_plus_in h (in_FR_11_n ((a, b) :: L') R)

private theorem close_AR_1_t (L R : List (ℕ × ℕ)) : Closes (cfg_AR_1_t L R) := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have heq : cfg_AR_1_t L [] = cfg_AR_1_n L [] := rfl
    rw [heq]; exact close_AR_1_n L []
  · have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases hb with hb0 | hb1 | hb2
    · have h : (cfg_AR_1_t L ((0, b) :: R')) [target_tm]⊢⁺ cfg_FR_11_n L R' := by
        unfold cfg_AR_1_t cfg_FR_11_n; rw [encLeft_mod3, hb0, encLeft_00]; execute 1
      exact closes_of_plus_in h (in_FR_11_n L R')
    · have h : (cfg_AR_1_t L ((0, b) :: R')) [target_tm]⊢⁺ cfg_AR_1_t ((0, 1) :: L) R' := by
        unfold cfg_AR_1_t; rw [encLeft_mod3, hb1, encLeft_01, encRight_01]; execute 5
      exact closes_of_plus_in h (in_AR_1_t ((0, 1) :: L) R')
    · refine
        ⟨((1 : Fin 2) >> encLeft R') <{{E}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight
          L), ?_, Or.inr (isNone_E_lt _ _)⟩
      unfold cfg_AR_1_t; rw [encLeft_mod3, hb2, encLeft_02]; execute 2
  · have heq : cfg_AR_1_t L ((d + 1, b) :: R') = cfg_AR_1_n L ((d, b) :: R') := by
      unfold cfg_AR_1_t cfg_AR_1_n; rw [encLeft_succ, Turing.ListBlank.tail_cons]
    rw [heq]; exact close_AR_1_n L ((d, b) :: R')


private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', ((cfg) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | CR_11_t => exact close_CL_t_11 R L
  | FL_n_11 => exact close_FR_11_n R L
  | FL_n_n => exact close_FR_n_n R L
  | AL_n_1 => exact close_AR_1_n R L
  | AL_t_1 => exact close_AR_1_t R L

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.CR_11_t, [(1, 1)], [(0, 1), (0, 3)], ?_, by decide, ⟨(1, 1), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_CR_11_t
  rw [encLeft_11 [], encLeft_nil, encRight_01 [(0, 3)], encRight_03 [], encRight_nil]
  execute 69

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
  refine Or.inr ⟨.CR_11_t, .CR_11_t, (0, 1), id, fun L => (0, 1) :: L, fun s => by simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg]
  unfold cfg_CR_11_t
  rw [encRight_01 (z :: R), encLeft_01 L]
  execute 5

private theorem audit_block_encoding :
    ∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ a b L, encLeft ((a, b) :: L) =
        ListBlank.append (([0] : List (Fin 2)) ^ (strideL * a + offsetL))
          (ListBlank.append (([1] : List (Fin 2)) ^ (sepL + b % maxSepL)) (encLeft L))) ∧
      (∀ d b R, encRight ((d, b) :: R) =
        ListBlank.append (([0] : List (Fin 2)) ^ (strideR * d + offsetR))
          (ListBlank.append (([1] : List (Fin 2)) ^ (sepR + b % maxSepR)) (encRight R))) := by
  refine ⟨1, 1, 1, 3, 1, 1, 1, 4,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun a b L => rfl, fun d b R => rfl⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.CR_11_t, .FL_n_11, .FL_n_n, .AL_n_1, .AL_t_1], by decide, ?_⟩
  intro m; cases m <;> decide

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | CR_11_t =>
    exact ⟨C, .id [1, 1], .tail [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | FL_n_11 => exact ⟨F, .id [], .id [1, 1], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | FL_n_n => exact ⟨F, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | AL_n_1 => exact ⟨A, .id [], .id [1], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | AL_t_1 => exact ⟨A, .tail [], .id [1], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
    ⟨StackMode, (0 : Fin 2), (1 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inr ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RBHHH_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE
