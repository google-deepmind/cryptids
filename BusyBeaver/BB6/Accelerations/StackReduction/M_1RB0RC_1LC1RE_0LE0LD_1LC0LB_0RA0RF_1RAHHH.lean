/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---`

Formal `HasStackReduction` proof for `1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---`,
a 5-mode (`MA`, `MAt`, `MFR`, `MD`, `MBL`) asymmetric `(3, 2)`-separator zero-digit
pair-stack (`dSym = 0, sSym = 1`) with mod-3 separator contractions. Paired twin of
`1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RAHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => none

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

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (([0] : List (Fin 2)) ^ (1 * a + 1)) +> ((([1] : List (Fin 2)) ^ (1 + b % 3)) +> encLeft L)

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([0] : List (Fin 2)) ^ (1 * d + 1)) +> ((([1] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (([0] : List (Fin 2)) ^ (1 * a + 1)) +>
        ((([1] : List (Fin 2)) ^ (1 + b % 3)) +> encLeft L) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([0] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([1] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R) := rfl

private theorem encLeft_00 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl
private theorem encLeft_01 (L : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl
private theorem encLeft_02 (L : List (ℕ × ℕ)) :
    encLeft ((0,
      2) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (0 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_mod3 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 3) :: L) := by
  simp [encLeft_cons]

private theorem encLeft_10 (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl
private theorem encLeft_11 (L : List (ℕ × ℕ)) :
    encLeft ((1,
      1) :: L) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl
private theorem encLeft_12 (L : List (ℕ × ℕ)) :
    encLeft ((1,
      2) :: L) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft
        L := rfl

private theorem encRight_00 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl
private theorem encRight_01 (R : List (ℕ × ℕ)) :
    encRight ((0, 1) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

private theorem encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (0 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_mod2 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = encRight ((d, b % 2) :: R) := by
  simp [encRight_cons]

private theorem encRight_10 (R : List (ℕ × ℕ)) :
    encRight ((1, 0) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl
private theorem encRight_11 (R : List (ℕ × ℕ)) :
    encRight ((1,
      1) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl
private theorem encRight_20 (R : List (ℕ × ℕ)) :
    encRight ((2,
      0) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl
private theorem encRight_21 (R : List (ℕ × ℕ)) :
    encRight ((2,
      1) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encRight R := rfl

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) : (encLeft ((a,
  b) :: L)).head = 0 := by
  simp only [encLeft_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) : (encRight ((d,
  b) :: R)).head = 0 := by
  simp only [encRight_cons, Nat.one_mul]
  simp [list_pow_succ]
@[simp] private theorem encLeft_head_all (L : List (ℕ × ℕ)) : (encLeft L).head = 0 := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · rfl
  · exact audit_encLeft_head a b L'

@[simp] private theorem encRight_head_all (R : List (ℕ × ℕ)) : (encRight R).head = 0 := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · rfl
  · exact audit_encRight_head d b R'

@[simp] private theorem zero_cons_encLeft_tail (L : List (ℕ × ℕ)) :
    (0 : Fin 2) >> (encLeft L).tail = encLeft L := by
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · exact zero_cons_default
  · rw [encLeft_mod3]
    have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases hb with hb0 | hb1 | hb2
    · rw [hb0, encLeft_00]; simp only [Turing.ListBlank.tail_cons]
    · rw [hb1, encLeft_01]; simp only [Turing.ListBlank.tail_cons]
    · rw [hb2, encLeft_02]; simp only [Turing.ListBlank.tail_cons]
  · rw [encLeft_succ]; simp only [Turing.ListBlank.tail_cons]

@[simp] private theorem zero_cons_encRight_tail (R : List (ℕ × ℕ)) :
    (0 : Fin 2) >> (encRight R).tail = encRight R := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · exact zero_cons_default
  · rw [encRight_mod2]
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hb with hb0 | hb1
    · rw [hb0, encRight_00]; simp only [Turing.ListBlank.tail_cons]
    · rw [hb1, encRight_01]; simp only [Turing.ListBlank.tail_cons]
  · rw [encRight_succ]; simp only [Turing.ListBlank.tail_cons]

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 0 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine
    ⟨(0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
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

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 0 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine ⟨(0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.tail.head) h
    simp at h1
  · rw [encRight_mod2] at h
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hb with hb0 | hb1
    · rw [hb0, encRight_00] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, encRight_head_all] at h1
      contradiction
    · rw [hb1, encRight_01] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, encRight_head_all] at h1
      contradiction
  · rw [encRight_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, encRight_head_all] at h1
    contradiction

private def incHead : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: S => (a + 1, b) :: S

private theorem encLeft_incHead (L : List (ℕ × ℕ)) :
    (0 : Fin 2) >> encLeft L = encLeft (incHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact zero_cons_default
  · exact (encLeft_succ a b L').symm

private theorem encRight_incHead (R : List (ℕ × ℕ)) :
    (0 : Fin 2) >> encRight R = encRight (incHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · exact zero_cons_default
  · exact (encRight_succ d b R').symm

-- Inner Transducer encoding encU
private def encU (R_tail : List (ℕ × ℕ)) : List ℕ → ListBlank (Fin 2)
  | [] => encRight R_tail
  | k :: U => (([0] : List (Fin 2)) ^ k) +> ([1] +> encU R_tail U)

@[simp] private theorem encU_nil (R_tail : List (ℕ × ℕ)) : encU R_tail [] = encRight R_tail := rfl
@[simp] private theorem encU_zero (R_tail : List (ℕ × ℕ)) (U : List ℕ) :
    encU R_tail (0 :: U) = (1 : Fin 2) >> encU R_tail U := rfl
@[simp] private theorem encU_succ (R_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) :
    encU R_tail ((k + 1) :: U) = (0 : Fin 2) >> encU R_tail (k :: U) := by
  simp only [encU, pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encRight_nil, encLeft_nil, encU_nil, encU_zero, encU_succ,
    encRight_head_all, encLeft_head_all, zero_cons_encRight_tail, zero_cons_encLeft_tail,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons,
    default_head, default_tail, multiStep_zero]
  try rfl))

local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [encU_nil, encU_zero, encU_succ, encRight_head_all, encLeft_head_all,
    zero_cons_encRight_tail, zero_cons_encLeft_tail,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons,
    default_head, default_tail, zero_cons_default]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, Tape.write, encU_nil, encU_zero, encU_succ,
    encRight_head_all, encLeft_head_all, zero_cons_encRight_tail, zero_cons_encLeft_tail,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]))

local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))
private inductive StackMode where
  | MA
  | MAt
  | MFR
  | MD
  | MBL
  deriving DecidableEq

private def cfg_MA (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{A}}> (encRight R)

private def cfg_MAt (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{A}}> ((encRight R).tail)

private def cfg_MFR (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{F}}> (encRight R)

private def cfg_MD (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{D}} (encRight R)

private def cfg_MBL (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{B}} (encRight R)

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .MA, L, R => cfg_MA L R
  | .MAt, L, R => cfg_MAt L R
  | .MFR, L, R => cfg_MFR L R
  | .MD, L, R => cfg_MD L R
  | .MBL, L, R => cfg_MBL L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private def Closes (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', ((cfg) [target_tm]⊢⁺ cfg') ∧
    (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)

private def ClosesOrHalts (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  Closes cfg ∨ (step target_tm cfg).isNone

private theorem in_MA (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_MA L R) := ⟨.MA, L, R, rfl⟩
private theorem in_MAt (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_MAt L R) := ⟨.MAt, L, R, rfl⟩
private theorem in_MFR (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_MFR L R) := ⟨.MFR, L, R, rfl⟩
private theorem in_MD (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_MD L R) := ⟨.MD, L, R, rfl⟩
private theorem in_MBL (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_MBL L R) := ⟨.MBL, L, R, rfl⟩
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

private theorem isNone_F_gt (l r : ListBlank (Fin 2)) :
    (step target_tm (l {{F}}> ((1 : Fin 2) >> r))).isNone := by
  simp [step, target_tm, F]

-- Inner Transducer Configurations
private def ModeDL (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{D}} (encU R U)

private def ModeBL (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{B}} (encU R U)

private def ModeER (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> (1 : Fin 2) >> encLeft L) {{E}}> (encU R U)

private def ModeFR (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{F}}> (encU R U)

private def ModeCR (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{C}}> (encU R U)

-- Measures for inner transducer and left stack
private def weightU : List ℕ → ℕ
  | [] => 0
  | k :: U => (k + 1) + weightU U

@[simp] private theorem weightU_nil : weightU [] = 0 := rfl
@[simp] private theorem weightU_cons (k : ℕ) (U : List ℕ) : weightU (k :: U) = (k + 1) + weightU U
  := rfl

private def potElem : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | k + 2 => k + 1

@[simp] private theorem potElem_0 : potElem 0 = 1 := rfl
@[simp] private theorem potElem_1 : potElem 1 = 0 := rfl
@[simp] private theorem potElem_add2 (k : ℕ) : potElem (k + 2) = k + 1 := rfl

private def potU : List ℕ → ℕ
  | [] => 0
  | x :: U => potElem x + potU U

@[simp] private theorem potU_nil : potU [] = 0 := rfl
@[simp] private theorem potU_cons (x : ℕ) (U : List ℕ) : potU (x :: U) = potElem x + potU U := rfl

private def strip2 : List ℕ → List ℕ
  | 2 :: U => strip2 U
  | U => U

@[simp] private theorem strip2_nil : strip2 [] = [] := rfl
@[simp] private theorem strip2_0 (U : List ℕ) : strip2 (0 :: U) = 0 :: U := rfl
@[simp] private theorem strip2_1 (U : List ℕ) : strip2 (1 :: U) = 1 :: U := rfl
@[simp] private theorem strip2_2 (U : List ℕ) : strip2 (2 :: U) = strip2 U := rfl
@[simp] private theorem strip2_add3 (k : ℕ) (U : List ℕ) : strip2 ((k + 3) :: U) = (k + 3) :: U :=
  rfl

private def strip1 : List ℕ → List ℕ
  | 1 :: U => strip1 U
  | U => U

@[simp] private theorem strip1_nil : strip1 [] = [] := rfl
@[simp] private theorem strip1_0 (U : List ℕ) : strip1 (0 :: U) = 0 :: U := rfl
@[simp] private theorem strip1_1 (U : List ℕ) : strip1 (1 :: U) = strip1 U := rfl
@[simp] private theorem strip1_add2 (k : ℕ) (U : List ℕ) : strip1 ((k + 2) :: U) = (k + 2) :: U :=
  rfl

private theorem potU_strip2_le : ∀ U : List ℕ, potU (strip2 U) ≤ potU U
  | [] => by simp
  | 0 :: U => by simp
  | 1 :: U => by simp
  | 2 :: U => by have ih := potU_strip2_le U; simp only [strip2_2, potU_cons, potElem_add2]; omega
  | (_ + 3) :: U => by simp

private theorem weightU_strip2_le : ∀ U : List ℕ, weightU (strip2 U) ≤ weightU U
  | [] => by simp
  | 0 :: U => by simp
  | 1 :: U => by simp
  | 2 :: U => by have ih := weightU_strip2_le U; simp only [strip2_2, weightU_cons]; omega
  | (_ + 3) :: U => by simp

private theorem weightU_strip1_le : ∀ U : List ℕ, weightU (strip1 U) ≤ weightU U
  | [] => by simp
  | 0 :: U => by simp
  | 1 :: U => by have ih := weightU_strip1_le U; simp only [strip1_1, weightU_cons]; omega
  | (_ + 2) :: U => by simp

private def phaseAux : Bool → List ℕ → ℕ
  | p, 1 :: U => phaseAux (!p) U
  | false, [] => 1
  | true, [] => 0
  | false, 0 :: _ => 1
  | true, 0 :: _ => 0
  | false, (_ + 2) :: _ => 2
  | true, (_ + 2) :: _ => 3

@[simp] private theorem phaseAux_1 (p : Bool) (U : List ℕ) : phaseAux p (1 :: U) = phaseAux (!p) U
  := rfl
@[simp] private theorem phaseAux_false_nil : phaseAux false [] = 1 := rfl
@[simp] private theorem phaseAux_true_nil : phaseAux true [] = 0 := rfl
@[simp] private theorem phaseAux_false_0 (U : List ℕ) : phaseAux false (0 :: U) = 1 := rfl
@[simp] private theorem phaseAux_true_0 (U : List ℕ) : phaseAux true (0 :: U) = 0 := rfl
@[simp] private theorem phaseAux_false_add2 (k : ℕ) (U : List ℕ) : phaseAux false ((k + 2) :: U) =
  2 := rfl
@[simp] private theorem phaseAux_true_add2 (k : ℕ) (U : List ℕ) : phaseAux true ((k + 2) :: U) = 3
  := rfl

private theorem phaseAux_le : ∀ (p : Bool) (U : List ℕ), phaseAux p U ≤ 3
  | p, [] => by cases p <;> simp
  | p, 0 :: _ => by cases p <;> simp
  | p, 1 :: U => phaseAux_le (!p) U
  | p, (_ + 2) :: _ => by cases p <;> simp

private theorem phaseAux_flip : ∀ (W : List ℕ) (p : Bool),
    (phaseAux p W = 0 → phaseAux (!p) W = 1) ∧
    (phaseAux p W = 2 → phaseAux (!p) W = 3)
  | [], p => by cases p <;> simp
  | 0 :: _, p => by cases p <;> simp
  | (_ + 2) :: _, p => by cases p <;> simp
  | 1 :: W, p => by
    have ih := phaseAux_flip W (!p)
    simpa only [phaseAux_1, Bool.not_not] using ih

private def B_meas (U : List ℕ) : ℕ :=
  4 * potU (strip2 U) + weightU (strip1 (strip2 U))

private def phaseU (U : List ℕ) : ℕ :=
  phaseAux false (strip2 U)

private def phi (U : List ℕ) : ℕ :=
  4 * B_meas U + phaseU U

private theorem B_meas_2 (U : List ℕ) : B_meas (2 :: U) = B_meas U := by simp [B_meas]
private theorem phaseU_2 (U : List ℕ) : phaseU (2 :: U) = phaseU U := by simp [phaseU]
private theorem B_meas_11 (W : List ℕ) : B_meas (1 :: 1 :: W) = B_meas (1 :: W) := by
  simp [B_meas]
private theorem phaseU_11_11 (Z : List ℕ) : phaseU (1 :: 1 :: 1 :: 1 :: Z) = phaseU (1 :: 1 :: Z) :=
  by
  simp [phaseU]
private theorem B_meas_11_11 (Z : List ℕ) : B_meas (1 :: 1 :: 1 :: 1 :: Z) = B_meas (1 :: 1 :: Z) :=
  by
  simp [B_meas]

private def ERPost (U U' : List ℕ) : Prop :=
  weightU U' = weightU U + 2 ∧
  potU U' ≤ potU U ∧
  ((U.head? = some 1 ∧ ∃ W, U' = 1 :: 1 :: W) ∨
   (U.head? ≠ some 1 ∧ ∃ W, U' = 2 :: W)) ∧
  (B_meas U' < B_meas U ∨
   (B_meas U' = B_meas U ∧
    ((phaseU U = 1 ∧ phaseU U' = 0) ∨
     (phaseU U = 2 ∧ phaseU U' = 0) ∨
     (phaseU U = 3 ∧ phaseU U' = 2))))

private theorem phi_lt_of_ERPost {U U' : List ℕ} (h : ERPost U U') : phi U' < phi U := by
  have hp1 := phaseAux_le false (strip2 U)
  have hp2 := phaseAux_le false (strip2 U')
  dsimp only [phi, phaseU] at hp1 hp2 ⊢
  rcases h.2.2.2 with hlt | ⟨heq, hph⟩
  · change 4 * B_meas U' + phaseU U' < 4 * B_meas U + phaseU U
    unfold phaseU at *; omega
  · change 4 * B_meas U' + phaseU U' < 4 * B_meas U + phaseU U
    rcases hph with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

-- Left-scan micro-step lemmas (ModeDL and ModeBL)
private theorem step_ModeDL_nil (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeDL [] U R) [target_tm]⊢⁺ ModeER [] U R := by
  unfold ModeDL ModeER; execute 5

private theorem step_ModeDL_00 (L : List (ℕ × ℕ)) (b : ℕ) (hb : b % 3 = 0) (U : List ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeDL ((0, b) :: L) U R) [target_tm]⊢⁺ ModeDL L (1 :: U) R := by
  unfold ModeDL; rw [encLeft_mod3, hb, encLeft_00]; execute 2

private theorem step_ModeDL_01 (L : List (ℕ × ℕ)) (b : ℕ) (hb : b % 3 = 1) (U : List ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeDL ((0, b) :: L) U R) [target_tm]⊢⁺ ModeBL L (2 :: U) R := by
  unfold ModeDL ModeBL; rw [encLeft_mod3, hb, encLeft_01]; execute 3
private theorem step_ModeDL_02 (L : List (ℕ × ℕ)) (b : ℕ) (hb : b % 3 = 2) (U : List ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeDL ((0, b) :: L) U R) [target_tm]⊢⁺ ModeER ((0, 0) :: L) U R := by
  unfold ModeDL ModeER; rw [encLeft_mod3, hb, encLeft_02, encLeft_00]; execute 7
private theorem step_ModeDL_10 (L : List (ℕ × ℕ)) (b : ℕ) (hb : b % 3 = 0) (U : List ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeDL ((1, b) :: L) U R) [target_tm]⊢⁺ ModeCR ((0, 0) :: incHead L) U R := by
  unfold ModeDL ModeCR; rw [encLeft_mod3, hb, encLeft_10, encLeft_00, ← encLeft_incHead]; execute 5

private theorem step_ModeDL_11 (L : List (ℕ × ℕ)) (b : ℕ) (hb : b % 3 = 1) (U : List ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeDL ((1, b) :: L) U R) [target_tm]⊢⁺ ModeCR ((0, 0) :: (0, 0) :: L) U R := by
  unfold ModeDL ModeCR; rw [encLeft_mod3, hb, encLeft_11, encLeft_00, encLeft_00]; execute 5

private theorem step_ModeDL_12 (L : List (ℕ × ℕ)) (b : ℕ) (hb : b % 3 = 2) (U : List ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeDL ((1, b) :: L) U R) [target_tm]⊢⁺ ModeCR ((0, 0) :: (0, 1) :: L) U R := by
  unfold ModeDL ModeCR; rw [encLeft_mod3, hb, encLeft_12, encLeft_00, encLeft_01]; execute 5

private theorem step_ModeDL_add2 (a b : ℕ) (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeDL ((a + 2, b) :: L) U R) [target_tm]⊢⁺ ModeER ((a, b) :: L) U R := by
  unfold ModeDL ModeER
  rw [show a + 2 = (a + 1) + 1 by omega, encLeft_succ, encLeft_succ]; execute 5
private theorem step_ModeBL_nil (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeBL [] U R) [target_tm]⊢⁺ ModeER [] U R := by
  unfold ModeBL ModeER; execute 5

private theorem step_ModeBL_00 (L : List (ℕ × ℕ)) (b : ℕ) (hb : b % 3 = 0) (U : List ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeBL ((0, b) :: L) U R) [target_tm]⊢⁺ ModeDL L (1 :: U) R := by
  unfold ModeBL ModeDL; rw [encLeft_mod3, hb, encLeft_00]; execute 2

private theorem step_ModeBL_01 (L : List (ℕ × ℕ)) (b : ℕ) (hb : b % 3 = 1) (U : List ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeBL ((0, b) :: L) U R) [target_tm]⊢⁺ ModeBL L (2 :: U) R := by
  unfold ModeBL; rw [encLeft_mod3, hb, encLeft_01]; execute 3

private theorem step_ModeBL_02 (L : List (ℕ × ℕ)) (b : ℕ) (hb : b % 3 = 2) (U : List ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeBL ((0, b) :: L) U R) [target_tm]⊢⁺ ModeER ((0, 0) :: L) U R := by
  unfold ModeBL ModeER; rw [encLeft_mod3, hb, encLeft_02, encLeft_00]; execute 7

private theorem step_ModeBL_10 (L : List (ℕ × ℕ)) (b : ℕ) (hb : b % 3 = 0) (U : List ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeBL ((1, b) :: L) U R) [target_tm]⊢⁺ ModeCR ((0, 0) :: incHead L) U R := by
  unfold ModeBL ModeCR; rw [encLeft_mod3, hb, encLeft_10, encLeft_00, ← encLeft_incHead]; execute 5

private theorem step_ModeBL_11 (L : List (ℕ × ℕ)) (b : ℕ) (hb : b % 3 = 1) (U : List ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeBL ((1, b) :: L) U R) [target_tm]⊢⁺ ModeCR ((0, 0) :: (0, 0) :: L) U R := by
  unfold ModeBL ModeCR; rw [encLeft_mod3, hb, encLeft_11, encLeft_00, encLeft_00]; execute 5

private theorem step_ModeBL_12 (L : List (ℕ × ℕ)) (b : ℕ) (hb : b % 3 = 2) (U : List ℕ) (R : List
  (ℕ × ℕ)) :
    (ModeBL ((1, b) :: L) U R) [target_tm]⊢⁺ ModeCR ((0, 0) :: (0, 1) :: L) U R := by
  unfold ModeBL ModeCR; rw [encLeft_mod3, hb, encLeft_12, encLeft_00, encLeft_01]; execute 5

private theorem step_ModeBL_add2 (a b : ℕ) (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeBL ((a + 2, b) :: L) U R) [target_tm]⊢⁺ ModeER ((a, b) :: L) U R := by
  unfold ModeBL ModeER
  rw [show a + 2 = (a + 1) + 1 by omega, encLeft_succ, encLeft_succ]; execute 5
-- Micro-step lemmas for ModeCR, ModeER, ModeFR
private theorem step_ModeCR_nil (L R : List (ℕ × ℕ)) :
    (ModeCR L [] R) [target_tm]⊢⁺ cfg_MA L R := by
  unfold ModeCR cfg_MA; execute 2

private theorem close_ModeCR_0_nil (L R : List (ℕ × ℕ)) : Closes (ModeCR L [0] R) := by
  have h : (ModeCR L [0] R) [target_tm]⊢⁺ cfg_MD L (incHead R) := by
    unfold ModeCR cfg_MD; rw [← encRight_incHead]; execute 1
  exact closes_of_plus_in h (in_MD L (incHead R))

private theorem step_ModeCR_0_cons (L : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeCR L (0 :: k :: U) R) [target_tm]⊢⁺ ModeDL L ((k + 1) :: U) R := by
  unfold ModeCR ModeDL; execute 1

private theorem step_ModeCR_1 (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeCR L (1 :: U) R) [target_tm]⊢⁺ ModeER L U R := by
  unfold ModeCR ModeER; execute 4

private theorem step_ModeCR_add2 (L : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeCR L ((k + 2) :: U) R) [target_tm]⊢⁺ ModeDL L (1 :: k :: U) R := by
  unfold ModeCR ModeDL; execute 5

private theorem close_ModeER_nil (L R : List (ℕ × ℕ)) : Closes (ModeER L [] R) := by
  have h : (ModeER L [] R) [target_tm]⊢⁺ cfg_MAt ((0, 1) :: L) R := by
    unfold ModeER cfg_MAt; rw [encLeft_01]; execute 1
  exact closes_of_plus_in h (in_MAt ((0, 1) :: L) R)

private theorem step_ModeER_0 (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeER L (0 :: U) R) [target_tm]⊢⁺ ModeFR ((0, 1) :: L) U R := by
  unfold ModeER ModeFR; rw [encLeft_01]; execute 1

private theorem step_ModeER_1 (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeER L (1 :: U) R) [target_tm]⊢⁺ ModeCR ((1, 1) :: L) U R := by
  unfold ModeER ModeCR; rw [encLeft_11]; execute 2

private theorem step_ModeER_2 (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeER L (2 :: U) R) [target_tm]⊢⁺ ModeER ((0, 1) :: L) U R := by
  unfold ModeER; rw [encLeft_01]; execute 3

private theorem step_ModeER_add3 (L : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeER L ((k + 3) :: U) R) [target_tm]⊢⁺ ModeBL L (2 :: 1 :: k :: U) R := by
  have h1 : (ModeER L ((k + 3) :: U) R) [target_tm]⊢⁺ ModeDL ((0, 1) :: L) (1 :: k :: U) R := by
    unfold ModeER ModeDL; rw [encLeft_01]; execute 4
  exact stepPlus_trans h1 (step_ModeDL_01 L 1 rfl (1 :: k :: U) R)

private theorem halt_ModeFR_0 (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (step target_tm (ModeFR L (0 :: U) R)).isNone := by
  unfold ModeFR; rw [encU_zero]; exact isNone_F_gt _ _

private theorem step_ModeFR_1 (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeFR L (1 :: U) R) [target_tm]⊢⁺ ModeCR ((0, 0) :: L) U R := by
  unfold ModeFR ModeCR; rw [encLeft_00]; execute 2

private theorem close_ModeFR_2_nil (L R : List (ℕ × ℕ)) : Closes (ModeFR L [2] R) := by
  have h : (ModeFR L [2] R) [target_tm]⊢⁺ cfg_MAt ((0, 2) :: L) R := by
    unfold ModeFR cfg_MAt; rw [encLeft_02]; execute 4
  exact closes_of_plus_in h (in_MAt ((0, 2) :: L) R)

private theorem step_ModeFR_2_0 (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeFR L (2 :: 0 :: U) R) [target_tm]⊢⁺ ModeFR ((0, 2) :: L) U R := by
  unfold ModeFR; rw [encLeft_02]; execute 4

private theorem step_ModeFR_2_1 (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeFR L (2 :: 1 :: U) R) [target_tm]⊢⁺ ModeCR ((1, 2) :: L) U R := by
  unfold ModeFR ModeCR; rw [encLeft_12]; execute 5

private theorem step_ModeFR_2_2 (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeFR L (2 :: 2 :: U) R) [target_tm]⊢⁺ ModeER ((0, 2) :: L) U R := by
  unfold ModeFR ModeER; rw [encLeft_02]; execute 6

private theorem step_ModeFR_2_add3 (L : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeFR L (2 :: (k + 3) :: U) R) [target_tm]⊢⁺ ModeDL ((0, 2) :: L) (1 :: k :: U) R := by
  unfold ModeFR ModeDL; rw [encLeft_02]; execute 7

private theorem step_ModeFR_add3 (L : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeFR L ((k + 3) :: U) R) [target_tm]⊢⁺ ModeBL L (2 :: k :: U) R := by
  unfold ModeFR ModeBL; execute 5
-- Unified left-mode reachability helper
private def ReachLeft (c : Cfg (Fin 2) (Fin 6)) (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ))
  : Prop :=
  ((c) [target_tm]⊢⁺ ModeDL L U R) ∨ ((c) [target_tm]⊢⁺ ModeBL L U R)

private theorem reachLeft_dl {c : Cfg (Fin 2) (Fin 6)} {L : List (ℕ × ℕ)} {U : List ℕ} {R : List (ℕ
  × ℕ)}
    (h : (c) [target_tm]⊢⁺ ModeDL L U R) : ReachLeft c L U R := Or.inl h

private theorem reachLeft_bl {c : Cfg (Fin 2) (Fin 6)} {L : List (ℕ × ℕ)} {U : List ℕ} {R : List (ℕ
  × ℕ)}
    (h : (c) [target_tm]⊢⁺ ModeBL L U R) : ReachLeft c L U R := Or.inr h

private theorem reachLeft_prepend {c1 c2 : Cfg (Fin 2) (Fin 6)} {L : List (ℕ × ℕ)} {U : List ℕ} {R
  : List (ℕ × ℕ)}
    (h1 : (c1) [target_tm]⊢⁺ c2) (h2 : ReachLeft c2 L U R) : ReachLeft c1 L U R := by
  rcases h2 with h | h
  · exact Or.inl (stepPlus_trans h1 h)
  · exact Or.inr (stepPlus_trans h1 h)

private theorem unwind_left_00 {c : Cfg (Fin 2) (Fin 6)} {L : List (ℕ × ℕ)} {U : List ℕ} {R : List
  (ℕ × ℕ)}
    (h : ReachLeft c ((0, 0) :: L) U R) : ReachLeft c L (1 :: U) R := by
  rcases h with h | h
  · exact Or.inl (stepPlus_trans h (step_ModeDL_00 L 0 rfl U R))
  · exact Or.inl (stepPlus_trans h (step_ModeBL_00 L 0 rfl U R))

private theorem unwind_left_01 {c : Cfg (Fin 2) (Fin 6)} {L : List (ℕ × ℕ)} {U : List ℕ} {R : List
  (ℕ × ℕ)}
    (h : ReachLeft c ((0, 1) :: L) U R) : ReachLeft c L (2 :: U) R := by
  rcases h with h | h
  · exact Or.inr (stepPlus_trans h (step_ModeDL_01 L 1 rfl U R))
  · exact Or.inr (stepPlus_trans h (step_ModeBL_01 L 1 rfl U R))

private theorem unwind_left_02_to_ER {c : Cfg (Fin 2) (Fin 6)} {L : List (ℕ × ℕ)} {U : List ℕ} {R :
  List (ℕ × ℕ)}
    (h : ReachLeft c ((0, 2) :: L) U R) : (c) [target_tm]⊢⁺ ModeER ((0, 0) :: L) U R := by
  rcases h with h | h
  · exact stepPlus_trans h (step_ModeDL_02 L 2 rfl U R)
  · exact stepPlus_trans h (step_ModeBL_02 L 2 rfl U R)

private theorem unwind_left_11_to_CR {c : Cfg (Fin 2) (Fin 6)} {L : List (ℕ × ℕ)} {U : List ℕ} {R :
  List (ℕ × ℕ)}
    (h : ReachLeft c ((1, 1) :: L) U R) : (c) [target_tm]⊢⁺ ModeCR ((0, 0) :: (0, 0) :: L) U R := by
  rcases h with h | h
  · exact stepPlus_trans h (step_ModeDL_11 L 1 rfl U R)
  · exact stepPlus_trans h (step_ModeBL_11 L 1 rfl U R)

private theorem unwind_left_12_to_CR {c : Cfg (Fin 2) (Fin 6)} {L : List (ℕ × ℕ)} {U : List ℕ} {R :
  List (ℕ × ℕ)}
    (h : ReachLeft c ((1, 2) :: L) U R) : (c) [target_tm]⊢⁺ ModeCR ((0, 0) :: (0, 1) :: L) U R := by
  rcases h with h | h
  · exact stepPlus_trans h (step_ModeDL_12 L 2 rfl U R)
  · exact stepPlus_trans h (step_ModeBL_12 L 2 rfl U R)
-- Inner Mutual Induction over weightU U
private def OutER (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Prop :=
  Closes (ModeER L U R) ∨
  ∃ U', ReachLeft (ModeER L U R) L U' R ∧ ERPost U U'

private def OutFR (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Prop :=
  ClosesOrHalts (ModeFR L U R) ∨
  ∃ U', ReachLeft (ModeFR L U R) L U' R ∧ weightU U' = weightU U ∧ potU U' ≤ potU U

private def InnerIH (R : List (ℕ × ℕ)) (n : ℕ) : Prop :=
  ∀ U : List ℕ, weightU U = n →
    (∀ L : List (ℕ × ℕ), OutER L U R) ∧
    (∀ L : List (ℕ × ℕ), OutFR L U R)

private theorem eval_ModeCR_sub (R : List (ℕ × ℕ))
    (hR_MA : ∀ L, Closes (cfg_MA L R))
    (n : ℕ) (ih : ∀ m < n, InnerIH R m)
    (L : List (ℕ × ℕ)) (U : List ℕ) (hU : weightU U < n) :
    Closes (ModeCR L U R) ∨
    ∃ r, ReachLeft (ModeCR L U R) L r R ∧ weightU r = weightU U ∧ potU r ≤ potU U := by
  rcases U with _ | ⟨_ | _ | k, U'⟩
  · exact Or.inl (closes_of_plus_closes (step_ModeCR_nil L R) (hR_MA L))
  · rcases U' with _ | ⟨k, U2⟩
    · exact Or.inl (close_ModeCR_0_nil L R)
    · refine Or.inr ⟨(k + 1) :: U2, reachLeft_dl (step_ModeCR_0_cons L k U2 R), ?_, ?_⟩
      · dsimp [weightU]; omega
      · rcases k with _ | _ | _ <;> (simp [potU, potElem]; try omega)
  · have hs := step_ModeCR_1 L U' R
    have hm : weightU U' < n := by dsimp [weightU] at hU; omega
    rcases (ih (weightU U') hm U' rfl).1 L with hcl | ⟨r, hr, hpost⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · exact Or.inr ⟨r, reachLeft_prepend hs hr,
        by have hw := hpost.1; dsimp [weightU] at hw ⊢; omega,
        by have hp := hpost.2.1; dsimp [potU, potElem]; omega⟩
  · refine Or.inr ⟨1 :: k :: U', reachLeft_dl (step_ModeCR_add2 L k U' R), ?_, ?_⟩
    · dsimp [weightU]; omega
    · rcases k with _ | _ | k' <;> (simp [potU, potElem]; try omega)

private theorem step_inner_ER (R : List (ℕ × ℕ))
    (hR_MA : ∀ L, Closes (cfg_MA L R))
    (n : ℕ) (ih : ∀ m < n, InnerIH R m)
    (U : List ℕ) (hU : weightU U = n) (L : List (ℕ × ℕ)) :
    OutER L U R := by
  rcases U with _ | ⟨_ | _ | _ | k, U1⟩
  · exact Or.inl (close_ModeER_nil L R)
  · have hs := step_ModeER_0 L U1 R
    have hm : weightU U1 < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U1) hm U1 rfl).2 ((0, 1) :: L) with hch | ⟨r, hr, hwr, hpr⟩
    · exact Or.inl (closes_of_plus_closesOrHalts hs hch)
    · refine Or.inr ⟨2 :: r, unwind_left_01 (reachLeft_prepend hs hr), ?_⟩
      refine ⟨by dsimp [weightU]; omega, by dsimp [potU, potElem]; omega,
        Or.inr ⟨by simp, ⟨r, rfl⟩⟩, Or.inl ?_⟩
      have hp_s := potU_strip2_le r
      have hw_s2 := weightU_strip2_le r
      have hw_s1 := weightU_strip1_le (strip2 r)
      dsimp only [B_meas]
      simp only [strip2_2, strip2_0, strip1_0, potU_cons, potElem_0, weightU_cons]
      omega
  · -- U = 1 :: U1
    have hs0 := step_ModeER_1 L U1 R
    rcases U1 with _ | ⟨_ | _ | k, U2⟩
    · exact Or.inl (closes_of_plus_closes (stepPlus_trans hs0 (step_ModeCR_nil ((1,
        1) :: L) R)) (hR_MA ((1, 1) :: L)))
    · -- U1 = 0 :: U2
      rcases U2 with _ | ⟨_ | k, U3⟩
      · exact Or.inl (closes_of_plus_closes hs0 (close_ModeCR_0_nil ((1, 1) :: L) R))
      · -- U = 1 :: 0 :: 0 :: U3
        have hs1 := step_ModeCR_0_cons ((1, 1) :: L) 0 U3 R
        have hs2 := step_ModeDL_11 L 1 rfl (1 :: U3) R
        have hs3 := step_ModeCR_1 ((0, 0) :: (0, 0) :: L) U3 R
        have htot := stepPlus_trans hs0 (stepPlus_trans hs1 (stepPlus_trans hs2 hs3))
        have hm : weightU U3 < n := by rw [← hU]; dsimp [weightU]; omega
        rcases (ih (weightU U3) hm U3 rfl).1 ((0, 0) :: (0, 0) :: L) with hcl | ⟨r2, hr2, hpost2⟩
        · exact Or.inl (closes_of_plus_closes htot hcl)
        · have hfin := unwind_left_00 (unwind_left_00 (reachLeft_prepend htot hr2))
          have hwr2 := hpost2.1
          have hpr2 := hpost2.2.1
          have hw_s1 := weightU_strip1_le r2
          refine Or.inr ⟨1 :: 1 :: r2, hfin,
            by dsimp [weightU] at hwr2 ⊢; omega,
            by dsimp [potU, potElem]; omega,
            Or.inl ⟨rfl, ⟨r2, rfl⟩⟩, Or.inl ?_⟩
          dsimp only [B_meas]
          simp only [Nat.zero_add, strip2_1, strip1_1, strip1_0, potU_cons, potElem_1, potElem_0,
            weightU_cons]
          omega
      · -- U = 1 :: 0 :: (k + 1) :: U3
        have hs1 := step_ModeCR_0_cons ((1, 1) :: L) (k + 1) U3 R
        have hs2 := step_ModeDL_11 L 1 rfl ((k + 2) :: U3) R
        have hs3 := step_ModeCR_add2 ((0, 0) :: (0, 0) :: L) k U3 R
        have htot := stepPlus_trans hs0 (stepPlus_trans hs1 (stepPlus_trans hs2 hs3))
        have hfin := unwind_left_00 (unwind_left_00 (reachLeft_dl htot))
        refine Or.inr ⟨1 :: 1 :: 1 :: k :: U3, hfin,
          by dsimp [weightU]; omega,
          ?_, Or.inl ⟨rfl, ⟨1 :: k :: U3, rfl⟩⟩, Or.inl ?_⟩
        · rcases k with _ | _ | k' <;> (simp [potU, potElem]; try omega)
        · rcases k with _ | _ | k'
          · dsimp only [B_meas]
            simp only [Nat.zero_add, strip2_1, strip1_1, strip1_0, potU_cons, potElem_1, potElem_0,
              weightU_cons]
            omega
          · have hw_s1 := weightU_strip1_le U3
            dsimp only [B_meas]
            simp only [Nat.zero_add, strip2_1, strip1_1, strip1_0, potU_cons, potElem_1, potElem_0,
              potElem_add2, weightU_cons]
            omega
          · dsimp only [B_meas]
            simp only [Nat.zero_add, strip2_1, strip1_1, strip1_0, strip1_add2, potU_cons,
              potElem_1, potElem_0, potElem_add2, weightU_cons]
            omega
    · -- U1 = 1 :: U2 (U = 1 :: 1 :: U2)
      have hs1 := step_ModeCR_1 ((1, 1) :: L) U2 R
      have hm1 : weightU U2 < n := by rw [← hU]; dsimp [weightU]; omega
      rcases (ih (weightU U2) hm1 U2 rfl).1 ((1, 1) :: L) with hcl1 | ⟨r1, hr1, hpost1⟩
      · exact Or.inl (closes_of_plus_closes (stepPlus_trans hs0 hs1) hcl1)
      · have hs_cr := unwind_left_11_to_CR (reachLeft_prepend (stepPlus_trans hs0 hs1) hr1)
        have hwr1 := hpost1.1
        have hpr1 := hpost1.2.1
        rcases hpost1.2.2.1 with ⟨hhd1, ⟨W, rfl⟩⟩ | ⟨hhd_ne1, ⟨W, rfl⟩⟩
        · -- r1 = 1 :: 1 :: W, so U2 starts with 1: U2 = 1 :: V
          rcases U2 with _ | ⟨u2_hd, V⟩
          · simp at hhd1
          · simp only [List.head?_cons, Option.some.injEq] at hhd1
            subst hhd1
            have hs_er2 := stepPlus_trans hs_cr (step_ModeCR_1 ((0, 0) :: (0, 0) :: L) (1 :: W) R)
            have hm2 : weightU (1 :: W) < n := by
              rw [← hU]; dsimp [weightU] at hwr1 ⊢; omega
            rcases (ih (weightU (1 :: W)) hm2 (1 :: W) rfl).1 ((0, 0) :: (0, 0) :: L) with hcl2 |
              ⟨r2, hr2, hpost2⟩
            · exact Or.inl (closes_of_plus_closes hs_er2 hcl2)
            · have hfin := unwind_left_00 (unwind_left_00 (reachLeft_prepend hs_er2 hr2))
              have hwr2 := hpost2.1
              have hpr2 := hpost2.2.1
              rcases hpost2.2.2.1 with ⟨_, ⟨Z, rfl⟩⟩ | ⟨hhd2_ne, _⟩
              · refine Or.inr ⟨1 :: 1 :: 1 :: 1 :: Z, hfin,
                  by dsimp [weightU] at hwr1 hwr2 ⊢; omega,
                  by dsimp [potU, potElem] at hpr1 hpr2 ⊢; omega,
                  Or.inl ⟨rfl, ⟨1 :: 1 :: Z, rfl⟩⟩, ?_⟩
                change B_meas (1 :: 1 :: 1 :: 1 :: Z) < B_meas (1 :: 1 :: 1 :: V) ∨
                  (B_meas (1 :: 1 :: 1 :: 1 :: Z) = B_meas (1 :: 1 :: 1 :: V) ∧
                   ((phaseU (1 :: 1 :: 1 :: V) = 1 ∧ phaseU (1 :: 1 :: 1 :: 1 :: Z) = 0) ∨
                    (phaseU (1 :: 1 :: 1 :: V) = 2 ∧ phaseU (1 :: 1 :: 1 :: 1 :: Z) = 0) ∨
                    (phaseU (1 :: 1 :: 1 :: V) = 3 ∧ phaseU (1 :: 1 :: 1 :: 1 :: Z) = 2)))
                have hbU : B_meas (1 :: 1 :: 1 :: V) = B_meas (1 :: V) := by simp [B_meas]
                have hpU : phaseU (1 :: 1 :: 1 :: V) = phaseU (1 :: V) := by simp [phaseU]
                have hbr1 : B_meas (1 :: 1 :: W) = B_meas (1 :: W) := B_meas_11 W
                have hbOut : B_meas (1 :: 1 :: 1 :: 1 :: Z) = B_meas (1 :: 1 :: Z) := B_meas_11_11 Z
                have hpOut : phaseU (1 :: 1 :: 1 :: 1 :: Z) = phaseU (1 :: 1 :: Z) := phaseU_11_11 Z
                rcases hpost1.2.2.2 with hlt1 | ⟨heq1, hph1⟩
                · rcases hpost2.2.2.2 with hlt2 | ⟨heq2, _⟩
                  · exact Or.inl (by omega)
                  · exact Or.inl (by omega)
                · rcases hpost2.2.2.2 with hlt2 | ⟨heq2, hph2⟩
                  · exact Or.inl (by omega)
                  · refine Or.inr ⟨by omega, ?_⟩
                    have hflip := phaseAux_flip W false
                    have hp_r1_def : phaseU (1 :: 1 :: W) = phaseAux false W := by simp [phaseU]
                    have hp_1W_def : phaseU (1 :: W) = phaseAux true W := by simp [phaseU]
                    rcases hph1 with ⟨hu1, hr1_0⟩ | ⟨hu2, hr1_0⟩ | ⟨hu3, hr1_2⟩
                    · have h1W : phaseU (1 :: W) = 1 := by
                        rw [hp_1W_def]; exact hflip.1 (by rw [← hp_r1_def]; exact hr1_0)
                      rcases hph2 with ⟨_, hz0⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
                      · exact Or.inl ⟨by omega, by omega⟩
                      · omega
                      · omega
                    · have h1W : phaseU (1 :: W) = 1 := by
                        rw [hp_1W_def]; exact hflip.1 (by rw [← hp_r1_def]; exact hr1_0)
                      rcases hph2 with ⟨_, hz0⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
                      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
                      · omega
                      · omega
                    · have h1W : phaseU (1 :: W) = 3 := by
                        rw [hp_1W_def]; exact hflip.2 (by rw [← hp_r1_def]; exact hr1_2)
                      rcases hph2 with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, hz2⟩
                      · omega
                      · omega
                      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
              · simp at hhd2_ne
        · -- r1 = 2 :: W, so U2 does not start with 1!
          have hs_er2 := stepPlus_trans hs_cr (step_ModeCR_add2 ((0, 0) :: (0, 0) :: L) 0 W R)
          have hfin := unwind_left_00 (unwind_left_00 (reachLeft_dl hs_er2))
          refine Or.inr ⟨1 :: 1 :: 1 :: 0 :: W, hfin,
            by dsimp [weightU] at hwr1 ⊢; omega,
            by dsimp [potU, potElem] at hpr1 ⊢; omega,
            Or.inl ⟨rfl, ⟨1 :: 0 :: W, rfl⟩⟩, ?_⟩
          rcases U2 with _ | ⟨_ | _ | k2, V⟩
          · dsimp [weightU] at hwr1; omega
          · change B_meas (1 :: 1 :: 1 :: 0 :: W) < B_meas (1 :: 1 :: 0 :: V) ∨
              (B_meas (1 :: 1 :: 1 :: 0 :: W) = B_meas (1 :: 1 :: 0 :: V) ∧ _)
            have hb_le : B_meas (1 :: 1 :: 1 :: 0 :: W) ≤ B_meas (1 :: 1 :: 0 :: V) := by
              dsimp only [B_meas]
              simp only [strip2_1, strip1_1, strip1_0, potU_cons, potElem_1, potElem_0,
                weightU_cons]
              dsimp [weightU, potU, potElem] at hwr1 hpr1
              omega
            by_cases hlt : B_meas (1 :: 1 :: 1 :: 0 :: W) < B_meas (1 :: 1 :: 0 :: V)
            · exact Or.inl hlt
            · refine Or.inr ⟨by omega, Or.inl ⟨?_, ?_⟩⟩
              · simp [phaseU]
              · simp [phaseU]
          · simp at hhd_ne1
          · change B_meas (1 :: 1 :: 1 :: 0 :: W) < B_meas (1 :: 1 :: (k2 + 2) :: V) ∨
              (B_meas (1 :: 1 :: 1 :: 0 :: W) = B_meas (1 :: 1 :: (k2 + 2) :: V) ∧ _)
            have hb_le : B_meas (1 :: 1 :: 1 :: 0 :: W) ≤ B_meas (1 :: 1 :: (k2 + 2) :: V) := by
              dsimp only [B_meas]
              simp only [strip2_1, strip1_1, strip1_0, strip1_add2, potU_cons, potElem_1, potElem_0,
                potElem_add2, weightU_cons]
              dsimp [weightU, potU, potElem] at hwr1 hpr1
              omega
            by_cases hlt : B_meas (1 :: 1 :: 1 :: 0 :: W) < B_meas (1 :: 1 :: (k2 + 2) :: V)
            · exact Or.inl hlt
            · refine Or.inr ⟨by omega, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
              · simp [phaseU]
              · simp [phaseU]
    · -- U1 = (k + 2) :: U2
      have hs1 := step_ModeCR_add2 ((1, 1) :: L) k U2 R
      have hs2 := step_ModeDL_11 L 1 rfl (1 :: k :: U2) R
      have hs3 := step_ModeCR_1 ((0, 0) :: (0, 0) :: L) (k :: U2) R
      have htot := stepPlus_trans hs0 (stepPlus_trans hs1 (stepPlus_trans hs2 hs3))
      have hm : weightU (k :: U2) < n := by rw [← hU]; dsimp [weightU]; omega
      rcases (ih (weightU (k :: U2)) hm (k :: U2) rfl).1 ((0, 0) :: (0, 0) :: L) with hcl |
        ⟨r2, hr2, hpost2⟩
      · exact Or.inl (closes_of_plus_closes htot hcl)
      · have hfin := unwind_left_00 (unwind_left_00 (reachLeft_prepend htot hr2))
        have hwr2 := hpost2.1
        have hpr2 := hpost2.2.1
        refine Or.inr ⟨1 :: 1 :: r2, hfin,
          by dsimp [weightU] at hwr2 ⊢; omega,
          ?_, Or.inl ⟨rfl, ⟨r2, rfl⟩⟩, ?_⟩
        · rcases k with _ | _ | k' <;> (dsimp [potU, potElem] at hpr2 ⊢; omega)
        · rcases k with _ | _ | k'
          · rcases hpost2.2.2.1 with ⟨hhd, _⟩ | ⟨_, ⟨W, rfl⟩⟩
            · simp at hhd
            · change B_meas (1 :: 1 :: 2 :: W) < B_meas (1 :: 2 :: U2) ∨
                (B_meas (1 :: 1 :: 2 :: W) = B_meas (1 :: 2 :: U2) ∧ _)
              have hb_le : B_meas (1 :: 1 :: 2 :: W) ≤ B_meas (1 :: 2 :: U2) := by
                dsimp only [B_meas]
                simp only [strip2_1, strip1_1, strip1_add2, potU_cons, potElem_1, potElem_add2,
                  weightU_cons]
                dsimp [weightU, potU, potElem] at hwr2 hpr2
                omega
              by_cases hlt : B_meas (1 :: 1 :: 2 :: W) < B_meas (1 :: 2 :: U2)
              · exact Or.inl hlt
              · refine Or.inr ⟨by omega, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
                · simp [phaseU]
                · simp [phaseU]
          · rcases hpost2.2.2.1 with ⟨_, ⟨W, rfl⟩⟩ | ⟨hhd, _⟩
            · have hw_s1 := weightU_strip1_le W
              refine Or.inl ?_
              dsimp only [B_meas]
              simp only [Nat.zero_add, strip2_1, strip1_1, strip1_add2, potU_cons, potElem_1,
                potElem_add2, weightU_cons]
              dsimp [weightU, potU, potElem] at hwr2 hpr2
              omega
            · simp at hhd
          · have hw_s1 := weightU_strip1_le r2
            refine Or.inl ?_
            dsimp only [B_meas]
            simp only [Nat.zero_add, strip2_1, strip1_1, strip1_add2, potU_cons, potElem_1,
              potElem_add2, weightU_cons]
            dsimp [weightU, potU, potElem] at hwr2 hpr2
            omega
  · -- U = 2 :: U1
    have hs := step_ModeER_2 L U1 R
    have hm : weightU U1 < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U1) hm U1 rfl).1 ((0, 1) :: L) with hcl | ⟨r, hr, hpost⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · refine Or.inr ⟨2 :: r, unwind_left_01 (reachLeft_prepend hs hr), ?_⟩
      have hwr := hpost.1
      have hpr := hpost.2.1
      refine ⟨by dsimp [weightU] at hwr ⊢; omega,
        by dsimp [potU, potElem]; omega,
        Or.inr ⟨by simp, ⟨r, rfl⟩⟩, ?_⟩
      change B_meas (2 :: r) < B_meas (2 :: U1) ∨ _
      rw [B_meas_2, B_meas_2]
      change _ ∨
        (B_meas r = B_meas U1 ∧
          ((phaseU (2 :: U1) = 1 ∧ _) ∨ (phaseU (2 :: U1) = 2 ∧ _) ∨ (phaseU (2 :: U1) = 3 ∧ _)))
      rw [phaseU_2, phaseU_2]
      exact hpost.2.2.2
  · -- U = (k + 3) :: U1
    refine Or.inr ⟨2 :: 1 :: k :: U1, reachLeft_bl (step_ModeER_add3 L k U1 R),
      by dsimp [weightU]; omega,
      ?_, Or.inr ⟨by simp, ⟨1 :: k :: U1, rfl⟩⟩, Or.inl ?_⟩
    · rcases k with _ | _ | _ <;> (simp [potU, potElem]; try omega)
    · rcases k with _ | _ | _
      · dsimp only [B_meas]
        simp only [Nat.zero_add, strip2_2, strip2_1, strip2_add3, strip1_1, strip1_0, strip1_add2,
          potU_cons, potElem_1, potElem_0, potElem_add2, weightU_cons]
        omega
      · have hw_s1' := weightU_strip1_le U1
        dsimp only [B_meas]
        simp only [Nat.zero_add, strip2_2, strip2_1, strip2_add3, strip1_1, strip1_add2, potU_cons,
          potElem_1, potElem_add2, weightU_cons]
        omega
      · dsimp only [B_meas]
        simp only [Nat.zero_add, strip2_2, strip2_1, strip2_add3, strip1_1, strip1_add2, potU_cons,
          potElem_1, potElem_add2, weightU_cons]
        omega
private theorem step_inner_FR (R : List (ℕ × ℕ))
    (hR_MA : ∀ L, Closes (cfg_MA L R))
    (hR_MFR : ∀ L, Closes (cfg_MFR L R))
    (n : ℕ) (ih : ∀ m < n, InnerIH R m)
    (U : List ℕ) (hU : weightU U = n) (L : List (ℕ × ℕ)) :
    OutFR L U R := by
  rcases U with _ | ⟨_ | _ | _ | k, U1⟩
  · exact Or.inl (Or.inl (hR_MFR L))
  · exact Or.inl (Or.inr (halt_ModeFR_0 L U1 R))
  · -- U = 1 :: U1
    have hs := step_ModeFR_1 L U1 R
    have hm : weightU U1 < n := by rw [← hU]; dsimp [weightU]; omega
    rcases eval_ModeCR_sub R hR_MA n ih ((0, 0) :: L) U1 hm with hcl | ⟨r1, hr1, hwr1, hpr1⟩
    · exact Or.inl (Or.inl (closes_of_plus_closes hs hcl))
    · exact Or.inr ⟨1 :: r1, unwind_left_00 (reachLeft_prepend hs hr1),
        by dsimp [weightU]; omega, by dsimp [potU, potElem]; omega⟩
  · -- U = 2 :: U1
    rcases U1 with _ | ⟨_ | _ | _ | k, U2⟩
    · exact Or.inl (Or.inl (close_ModeFR_2_nil L R))
    · have hs := step_ModeFR_2_0 L U2 R
      have hm : weightU U2 < n := by rw [← hU]; dsimp [weightU]; omega
      rcases (ih (weightU U2) hm U2 rfl).2 ((0, 2) :: L) with hch | ⟨r, hr, hwr, hpr⟩
      · exact Or.inl (Or.inl (closes_of_plus_closesOrHalts hs hch))
      · have hs2 := unwind_left_02_to_ER (reachLeft_prepend hs hr)
        have hm2 : weightU r < n := by rw [← hU]; dsimp [weightU] at hwr ⊢; omega
        rcases (ih (weightU r) hm2 r rfl).1 ((0, 0) :: L) with hcl2 | ⟨r2, hr2, hpost2⟩
        · exact Or.inl (Or.inl (closes_of_plus_closes hs2 hcl2))
        · refine Or.inr ⟨1 :: r2, unwind_left_00 (reachLeft_prepend hs2 hr2),
            by have hw2 := hpost2.1; dsimp [weightU] at hwr hw2 ⊢; omega,
            by have hp2 := hpost2.2.1; dsimp [potU, potElem]; omega⟩
    · have hs := step_ModeFR_2_1 L U2 R
      have hm1 : weightU U2 < n := by rw [← hU]; dsimp [weightU]; omega
      rcases eval_ModeCR_sub R hR_MA n ih ((1, 2) :: L) U2 hm1 with hcl1 | ⟨r1, hr1, hwr1, hpr1⟩
      · exact Or.inl (Or.inl (closes_of_plus_closes hs hcl1))
      · have hs_cr := unwind_left_12_to_CR (reachLeft_prepend hs hr1)
        have hm2 : weightU r1 < n := by rw [← hU]; dsimp [weightU] at hwr1 ⊢; omega
        rcases eval_ModeCR_sub R hR_MA n ih ((0, 0) :: (0, 1) :: L) r1 hm2 with hcl2 |
          ⟨r2, hr2, hwr2, hpr2⟩
        · exact Or.inl (Or.inl (closes_of_plus_closes hs_cr hcl2))
        · exact Or.inr ⟨2 :: 1 :: r2, unwind_left_01 (unwind_left_00 (reachLeft_prepend hs_cr hr2)),
            by dsimp [weightU]; omega, by dsimp [potU, potElem]; omega⟩
    · have hs := step_ModeFR_2_2 L U2 R
      have hm1 : weightU U2 < n := by rw [← hU]; dsimp [weightU]; omega
      rcases (ih (weightU U2) hm1 U2 rfl).1 ((0, 2) :: L) with hcl | ⟨r, hr, hpost⟩
      · exact Or.inl (Or.inl (closes_of_plus_closes hs hcl))
      · have hs2 := unwind_left_02_to_ER (reachLeft_prepend hs hr)
        have hwr := hpost.1
        have hpr := hpost.2.1
        have hm2 : weightU r < n := by rw [← hU]; dsimp [weightU] at hwr ⊢; omega
        rcases (ih (weightU r) hm2 r rfl).1 ((0, 0) :: L) with hcl2 | ⟨r2, hr2, hpost2⟩
        · exact Or.inl (Or.inl (closes_of_plus_closes hs2 hcl2))
        · refine Or.inr ⟨1 :: r2, unwind_left_00 (reachLeft_prepend hs2 hr2),
            by have hw2 := hpost2.1; dsimp [weightU] at hwr hw2 ⊢; omega,
            by have hp2 := hpost2.2.1; dsimp [potU, potElem]; omega⟩
    · have hs1 := step_ModeFR_2_add3 L k U2 R
      have hs2 := step_ModeDL_02 L 2 rfl (1 :: k :: U2) R
      have htot := stepPlus_trans hs1 hs2
      have hm : weightU (1 :: k :: U2) < n := by rw [← hU]; dsimp [weightU]; omega
      rcases (ih (weightU (1 :: k :: U2)) hm (1 :: k :: U2) rfl).1 ((0, 0) :: L) with hcl |
        ⟨r2, hr2, hpost2⟩
      · exact Or.inl (Or.inl (closes_of_plus_closes htot hcl))
      · refine Or.inr ⟨1 :: r2, unwind_left_00 (reachLeft_prepend htot hr2),
          by have hw2 := hpost2.1; dsimp [weightU] at hw2 ⊢; omega,
          by have hp2 := hpost2.2.1; rcases k with _ | _ | _ <;> (
            simp [potU, potElem] at hp2 ⊢; omega)⟩
  · -- U = (k + 3) :: U1
    refine Or.inr ⟨2 :: k :: U1, reachLeft_bl (step_ModeFR_add3 L k U1 R),
      by dsimp [weightU]; omega,
      by rcases k with _ | _ | k' <;> (simp [potU, potElem]; try omega)⟩

private theorem run_inner (R : List (ℕ × ℕ))
    (hR_MA : ∀ L, Closes (cfg_MA L R))
    (hR_MFR : ∀ L, Closes (cfg_MFR L R)) (n : ℕ) : InnerIH R n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hU
    exact ⟨fun L => step_inner_ER R hR_MA n ih U hU L,
           fun L => step_inner_FR R hR_MA hR_MFR n ih U hU L⟩

private theorem close_ModeER_nil_loop (R : List (ℕ × ℕ))
    (hR_MA : ∀ L, Closes (cfg_MA L R))
    (hR_MFR : ∀ L, Closes (cfg_MFR L R)) (m : ℕ) :
    ∀ U : List ℕ, phi U = m → Closes (ModeER [] U R) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro U hm
    rcases (run_inner R hR_MA hR_MFR (weightU U) U rfl).1 [] with hcl | ⟨U', hr, hpost⟩
    · exact hcl
    · have hphi : phi U' < m := by rw [← hm]; exact phi_lt_of_ERPost hpost
      have h_er : (ModeER [] U R) [target_tm]⊢⁺ ModeER [] U' R := by
        rcases hr with h | h
        · exact stepPlus_trans h (step_ModeDL_nil U' R)
        · exact stepPlus_trans h (step_ModeBL_nil U' R)
      exact closes_of_plus_closes h_er (ih (phi U') hphi U' rfl)

private def ClosesLeft (L : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Prop :=
  Closes (ModeDL L U R) ∧ Closes (ModeBL L U R)

private theorem closes_of_reachLeft {c : Cfg (Fin 2) (Fin 6)} {L : List (ℕ × ℕ)} {U : List ℕ} {R :
  List (ℕ × ℕ)}
    (hr : ReachLeft c L U R) (hcl : ClosesLeft L U R) : Closes c := by
  rcases hr with h | h
  · exact closes_of_plus_closes h hcl.1
  · exact closes_of_plus_closes h hcl.2

private theorem close_ModeCR_00 (R : List (ℕ × ℕ))
    (hR_MA : ∀ L, Closes (cfg_MA L R))
    (hR_MFR : ∀ L, Closes (cfg_MFR L R))
    (L_next : List (ℕ × ℕ)) (hL_next : ∀ U, ClosesLeft L_next U R)
    (U : List ℕ) : Closes (ModeCR ((0, 0) :: L_next) U R) := by
  rcases U with _ | ⟨_ | _ | k, U'⟩
  · exact closes_of_plus_closes (step_ModeCR_nil ((0, 0) :: L_next) R) (hR_MA ((0, 0) :: L_next))
  · rcases U' with _ | ⟨k, U2⟩
    · exact close_ModeCR_0_nil ((0, 0) :: L_next) R
    · have h1 := step_ModeCR_0_cons ((0, 0) :: L_next) k U2 R
      have h2 := step_ModeDL_00 L_next 0 rfl ((k + 1) :: U2) R
      exact closes_of_plus_closes (stepPlus_trans h1 h2) (hL_next (1 :: (k + 1) :: U2)).1
  · have h1 := step_ModeCR_1 ((0, 0) :: L_next) U' R
    rcases (run_inner R hR_MA hR_MFR (weightU U') U' rfl).1 ((0, 0) :: L_next) with hcl | ⟨r, hr, _⟩
    · exact closes_of_plus_closes h1 hcl
    · exact closes_of_reachLeft (unwind_left_00 (reachLeft_prepend h1 hr)) (hL_next (1 :: r))
  · have h1 := step_ModeCR_add2 ((0, 0) :: L_next) k U' R
    have h2 := step_ModeDL_00 L_next 0 rfl (1 :: k :: U') R
    exact closes_of_plus_closes (stepPlus_trans h1 h2) (hL_next (1 :: 1 :: k :: U')).1

private def weightL : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b) :: L => (6 * a + b % 3 + 4) + weightL L

private theorem weightL_incHead (L : List (ℕ × ℕ)) : weightL (incHead L) ≤ weightL L + 6 := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩ <;> (simp [incHead, weightL]; try omega)

private theorem close_ModeDL_BL_aux (R : List (ℕ × ℕ))
    (hR_MA : ∀ L, Closes (cfg_MA L R))
    (hR_MFR : ∀ L, Closes (cfg_MFR L R)) (w : ℕ) :
    ∀ L : List (ℕ × ℕ), weightL L = w → ∀ U : List ℕ, ClosesLeft L U R := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro L hL U
    rcases L with _ | ⟨⟨_ | _ | a, b⟩, L'⟩
    · exact
        ⟨closes_of_plus_closes (step_ModeDL_nil U R) (close_ModeER_nil_loop R hR_MA hR_MFR (phi U)
          U rfl),
             closes_of_plus_closes (step_ModeBL_nil U R) (close_ModeER_nil_loop R hR_MA hR_MFR (phi
               U) U rfl)⟩
    · have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hb with hb0 | hb1 | hb2
      · have hw' : weightL L' < w := by rw [← hL]; dsimp [weightL]; omega
        have hc := (ih (weightL L') hw' L' rfl (1 :: U)).1
        exact ⟨closes_of_plus_closes (step_ModeDL_00 L' b hb0 U R) hc,
               closes_of_plus_closes (step_ModeBL_00 L' b hb0 U R) hc⟩
      · have hw' : weightL L' < w := by rw [← hL]; dsimp [weightL]; omega
        have hc := (ih (weightL L') hw' L' rfl (2 :: U)).2
        exact ⟨closes_of_plus_closes (step_ModeDL_01 L' b hb1 U R) hc,
               closes_of_plus_closes (step_ModeBL_01 L' b hb1 U R) hc⟩
      · have hw' : weightL ((0, 0) :: L') < w := by rw [← hL]; dsimp [weightL]; omega
        have h_er_cl : Closes (ModeER ((0, 0) :: L') U R) := by
          rcases (run_inner R hR_MA hR_MFR (weightU U) U rfl).1 ((0, 0) :: L') with hcl |
            ⟨U', hr, _⟩
          · exact hcl
          · exact closes_of_reachLeft hr (ih (weightL ((0, 0) :: L')) hw' ((0, 0) :: L') rfl U')
        exact ⟨closes_of_plus_closes (step_ModeDL_02 L' b hb2 U R) h_er_cl,
               closes_of_plus_closes (step_ModeBL_02 L' b hb2 U R) h_er_cl⟩
    · have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hb with hb0 | hb1 | hb2
      · have hinc := weightL_incHead L'
        have hw' : weightL (incHead L') < w := by rw [← hL]; dsimp [weightL]; omega
        have hcr :=
          close_ModeCR_00 R hR_MA hR_MFR (incHead L') (ih (weightL (incHead L')) hw' (incHead L')
            rfl) U
        exact ⟨closes_of_plus_closes (step_ModeDL_10 L' b hb0 U R) hcr,
               closes_of_plus_closes (step_ModeBL_10 L' b hb0 U R) hcr⟩
      · have hw' : weightL ((0, 0) :: L') < w := by rw [← hL]; dsimp [weightL]; omega
        have hcr := close_ModeCR_00 R hR_MA hR_MFR ((0,
          0) :: L') (ih (weightL ((0, 0) :: L')) hw' ((0, 0) :: L') rfl) U
        exact ⟨closes_of_plus_closes (step_ModeDL_11 L' b hb1 U R) hcr,
               closes_of_plus_closes (step_ModeBL_11 L' b hb1 U R) hcr⟩
      · have hw' : weightL ((0, 1) :: L') < w := by rw [← hL]; dsimp [weightL]; omega
        have hcr := close_ModeCR_00 R hR_MA hR_MFR ((0,
          1) :: L') (ih (weightL ((0, 1) :: L')) hw' ((0, 1) :: L') rfl) U
        exact ⟨closes_of_plus_closes (step_ModeDL_12 L' b hb2 U R) hcr,
               closes_of_plus_closes (step_ModeBL_12 L' b hb2 U R) hcr⟩
    · have hw' : weightL ((a, b) :: L') < w := by rw [← hL]; dsimp [weightL]; omega
      have h_er_cl : Closes (ModeER ((a, b) :: L') U R) := by
        rcases (run_inner R hR_MA hR_MFR (weightU U) U rfl).1 ((a, b) :: L') with hcl | ⟨U', hr, _⟩
        · exact hcl
        · exact closes_of_reachLeft hr (ih (weightL ((a, b) :: L')) hw' ((a, b) :: L') rfl U')
      exact ⟨closes_of_plus_closes (step_ModeDL_add2 a b L' U R) h_er_cl,
             closes_of_plus_closes (step_ModeBL_add2 a b L' U R) h_er_cl⟩

private theorem close_ModeDL_BL (R : List (ℕ × ℕ))
    (hR_MA : ∀ L, Closes (cfg_MA L R))
    (hR_MFR : ∀ L, Closes (cfg_MFR L R))
    (L : List (ℕ × ℕ)) (U : List ℕ) : ClosesLeft L U R :=
  close_ModeDL_BL_aux R hR_MA hR_MFR (weightL L) L rfl U
-- Structural list induction on R for cfg_MA and cfg_MFR
private theorem close_MA_step_R (L : List (ℕ × ℕ)) (d b : ℕ) (R' : List (ℕ × ℕ))
    (hLeft : ∀ L U, ClosesLeft L U R') :
    Closes (cfg_MA L ((d, b) :: R')) := by
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases d with _ | _ | d
  · rcases hb with hb0 | hb1
    · have h : (cfg_MA L ((0, b) :: R')) [target_tm]⊢⁺ cfg_MAt ((0, 1) :: L) R' := by
        unfold cfg_MA cfg_MAt; rw [encRight_mod2, hb0, encRight_00, encLeft_01]; execute 3
      exact closes_of_plus_in h (in_MAt ((0, 1) :: L) R')
    · have h : (cfg_MA L ((0, b) :: R')) [target_tm]⊢⁺ cfg_MFR ((0, 1) :: L) R' := by
        unfold cfg_MA cfg_MFR; rw [encRight_mod2, hb1, encRight_01, encLeft_01]; execute 3
      exact closes_of_plus_in h (in_MFR ((0, 1) :: L) R')
  · rcases hb with hb0 | hb1
    · have h : (cfg_MA L ((1, b) :: R')) [target_tm]⊢⁺ cfg_MD L ((0, 1) :: R') := by
        unfold cfg_MA cfg_MD; rw [encRight_mod2, hb0, encRight_10, encRight_01]; execute 3
      exact closes_of_plus_in h (in_MD L ((0, 1) :: R'))
    · have h : (cfg_MA L ((1, b) :: R')) [target_tm]⊢⁺ ModeDL L [1, 0, 0] R' := by
        unfold cfg_MA ModeDL; rw [encRight_mod2, hb1, encRight_11]; execute 3
      exact closes_of_plus_closes h (hLeft L [1, 0, 0]).1
  · have h : (cfg_MA L ((d + 2, b) :: R')) [target_tm]⊢⁺ cfg_MD L ((0, 0) :: (d, b) :: R') := by
      unfold cfg_MA cfg_MD
      rw [show d + 2 = (d + 1) + 1 by omega, encRight_succ, encRight_succ, encRight_00]
      execute 3
    exact closes_of_plus_in h (in_MD L ((0, 0) :: (d, b) :: R'))

private theorem close_MFR_step_R (L : List (ℕ × ℕ)) (d b : ℕ) (R' : List (ℕ × ℕ))
    (hLeft : ∀ L U, ClosesLeft L U R') :
    Closes (cfg_MFR L ((d, b) :: R')) := by
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases d with _ | _ | _ | d
  · rcases hb with hb0 | hb1
    · have h : (cfg_MFR L ((0, b) :: R')) [target_tm]⊢⁺ cfg_MA ((0, 0) :: L) R' := by
        unfold cfg_MFR cfg_MA; rw [encRight_mod2, hb0, encRight_00, encLeft_00]; execute 4
      exact closes_of_plus_in h (in_MA ((0, 0) :: L) R')
    · have h : (cfg_MFR L ((0, b) :: R')) [target_tm]⊢⁺ cfg_MD ((0, 0) :: L) (incHead R') := by
        unfold cfg_MFR cfg_MD; rw [encRight_mod2, hb1, encRight_01, encLeft_00, ← encRight_incHead];
          execute 3
      exact closes_of_plus_in h (in_MD ((0, 0) :: L) (incHead R'))
  · rcases hb with hb0 | hb1
    · have h : (cfg_MFR L ((1, b) :: R')) [target_tm]⊢⁺ cfg_MAt ((0, 2) :: L) R' := by
        unfold cfg_MFR cfg_MAt; rw [encRight_mod2, hb0, encRight_10, encLeft_02]; execute 4
      exact closes_of_plus_in h (in_MAt ((0, 2) :: L) R')
    · have h : (cfg_MFR L ((1, b) :: R')) [target_tm]⊢⁺ cfg_MFR ((0, 2) :: L) R' := by
        unfold cfg_MFR; rw [encRight_mod2, hb1, encRight_11, encLeft_02]; execute 4
      exact closes_of_plus_in h (in_MFR ((0, 2) :: L) R')
  · rcases hb with hb0 | hb1
    · have h : (cfg_MFR L ((2, b) :: R')) [target_tm]⊢⁺ cfg_MBL L ((1, 1) :: R') := by
        unfold cfg_MFR cfg_MBL; rw [encRight_mod2, hb0, encRight_20, encRight_11]; execute 5
      exact closes_of_plus_in h (in_MBL L ((1, 1) :: R'))
    · have h : (cfg_MFR L ((2, b) :: R')) [target_tm]⊢⁺ ModeBL L [2, 0, 0] R' := by
        unfold cfg_MFR ModeBL; rw [encRight_mod2, hb1, encRight_21]; execute 5
      exact closes_of_plus_closes h (hLeft L [2, 0, 0]).2
  · have h : (cfg_MFR L ((d + 3, b) :: R')) [target_tm]⊢⁺ cfg_MBL L ((1, 0) :: (d, b) :: R') := by
      unfold cfg_MFR cfg_MBL
      rw [show d + 3 = ((d + 1) + 1) + 1 by omega, encRight_succ, encRight_succ, encRight_succ,
        encRight_10]
      execute 5
    exact closes_of_plus_in h (in_MBL L ((1, 0) :: (d, b) :: R'))

private theorem close_MA_MFR_ind (R : List (ℕ × ℕ)) :
    (∀ L, Closes (cfg_MA L R)) ∧ (∀ L, Closes (cfg_MFR L R)) := by
  induction R with
  | nil =>
    refine ⟨fun L => ?_, fun L => ?_⟩
    · have h : (cfg_MA L []) [target_tm]⊢⁺ cfg_MD L [(0, 0)] := by
        unfold cfg_MA cfg_MD; rw [encRight_00]; execute 3
      exact closes_of_plus_in h (in_MD L [(0, 0)])
    · have h : (cfg_MFR L []) [target_tm]⊢⁺ cfg_MBL L [(1, 0)] := by
        unfold cfg_MFR cfg_MBL; rw [encRight_10]; execute 5
      exact closes_of_plus_in h (in_MBL L [(1, 0)])
  | cons hd R' ih =>
    rcases hd with ⟨d, b⟩
    have hLeft := close_ModeDL_BL R' ih.1 ih.2
    exact ⟨fun L => close_MA_step_R L d b R' hLeft,
           fun L => close_MFR_step_R L d b R' hLeft⟩

private theorem close_MA (L R : List (ℕ × ℕ)) : Closes (cfg_MA L R) :=
  (close_MA_MFR_ind R).1 L

private theorem close_MFR (L R : List (ℕ × ℕ)) : Closes (cfg_MFR L R) :=
  (close_MA_MFR_ind R).2 L

private theorem close_MAt (L R : List (ℕ × ℕ)) : Closes (cfg_MAt L R) := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have heq : cfg_MAt L [] = cfg_MA L [] := rfl
    rw [heq]; exact close_MA L []
  · have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hb with hb0 | hb1
    · have h : (cfg_MAt L ((0, b) :: R')) [target_tm]⊢⁺ cfg_MA (incHead L) R' := by
        unfold cfg_MAt cfg_MA; rw [encRight_mod2, hb0, encRight_00, ← encLeft_incHead]; execute 3
      exact closes_of_plus_in h (in_MA (incHead L) R')
    · have h : (cfg_MAt L ((0, b) :: R')) [target_tm]⊢⁺ cfg_MD (incHead L) (incHead R') := by
        unfold cfg_MAt cfg_MD;
          rw [encRight_mod2, hb1, encRight_01, ← encLeft_incHead, ← encRight_incHead]; execute 2
      exact closes_of_plus_in h (in_MD (incHead L) (incHead R'))
  · have heq : cfg_MAt L ((d + 1, b) :: R') = cfg_MA L ((d, b) :: R') := by
      unfold cfg_MAt cfg_MA; rw [encRight_succ, Turing.ListBlank.tail_cons]
    rw [heq]; exact close_MA L ((d, b) :: R')

private theorem close_MD (L R : List (ℕ × ℕ)) : Closes (cfg_MD L R) := by
  have heq : cfg_MD L R = ModeDL L [] R := rfl
  rw [heq]
  have hi := close_MA_MFR_ind R
  exact (close_ModeDL_BL R hi.1 hi.2 L []).1
private theorem close_MBL (L R : List (ℕ × ℕ)) : Closes (cfg_MBL L R) := by
  have heq : cfg_MBL L R = ModeBL L [] R := rfl
  rw [heq]
  have hi := close_MA_MFR_ind R
  exact (close_ModeDL_BL R hi.1 hi.2 L []).2

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', ((cfg) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | MA => exact close_MA L R
  | MAt => exact close_MAt L R
  | MFR => exact close_MFR L R
  | MD => exact close_MD L R
  | MBL => exact close_MBL L R
private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine
    ⟨.MA, [], [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_MA
  rw [encLeft_nil,
      encRight_00 [(0, 0), (0, 0), (1, 0), (0, 0)],
      encRight_00 [(0, 0), (1, 0), (0, 0)],
      encRight_00 [(1, 0), (0, 0)],
      encRight_10 [(0, 0)],
      encRight_00 [],
      encRight_nil]
  execute 38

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
  refine Or.inl ⟨.MD, .MD, (0, 0), id, fun R => (0, 0) :: R, fun s => by simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg]
  unfold cfg_MD
  rw [encLeft_00 (z :: L), encRight_00 R]
  execute 2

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
  refine ⟨1, 1, 1, 3, 1, 1, 1, 2,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun a b L => rfl, fun d b R => rfl⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.MA, .MAt, .MFR, .MD, .MBL], by decide, ?_⟩
  intro m; cases m <;> decide

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | MA => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | MAt => exact ⟨A, .id [], .tail [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | MFR => exact ⟨F, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | MD => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | MBL => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
    ⟨StackMode, (0 : Fin 2), (1 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inr ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RAHHH
