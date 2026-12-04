/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---`

Formal `HasStackReduction` proof for `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---`,
a 4-mode (`AR_n_n`, `CL_n_n`, `CL_1_n`, `FL_n_11`) asymmetric `(3, 1)`-separator zero-digit
pair-stack (`dSym = 0, sSym = 1`) with mod-3 sweeps; E1 sibling of
`1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RBHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 1 => none

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack

private def A : Fin 6 := 3
private def B : Fin 6 := 4
private def C : Fin 6 := 0
private def D : Fin 6 := 5
private def E : Fin 6 := 1
private def F : Fin 6 := 2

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
    (h₁ : (c₁) [M]⊢^{n} c₂) (h₂ : (c₂) [M]⊢^{m} c₃) :
    (c₁) [M]⊢^{n+m} c₃ := by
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
@[simp] private theorem init_nil : (init ([] : List (Fin 2)) : Cfg (Fin 2) (Fin 6)) =
  ⟨some 0, ⟨0, default, default⟩⟩ := rfl

omit [Inhabited Γ] in
@[simp]
private theorem list_pow_add (l : List Γ) (n m : Nat) : l^(n + m) = l^n ++ l^m :=
  BusyBeaver.list_pow_add l n m

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encRight L <+ (([1] : List (Fin 2)) ^ (1 + b % 1))) <+ (([0] : List (Fin 2)) ^ (1 * a + 1))

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([0] : List (Fin 2)) ^ (1 * d + 1)) +> ((([1] : List (Fin 2)) ^ (1 + b % 3)) +> encLeft R)

@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a,
      b) :: L) = (encRight L <+ (([1] : List (Fin 2)) ^ (1 + b % 1))) <+
        (([0] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((d,
      b) :: R) = (([0] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([1] : List (Fin 2)) ^ (1 + b % 3)) +> encLeft R) := rfl

private theorem encRight_zero (b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((0, b) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> encRight L := by
  have hb : b % 1 = 0 := Nat.mod_one b
  simp only [encRight_cons, hb]; rfl

private theorem encRight_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a + 1, b) :: L) = (0 : Fin 2) >> encRight ((a, b) :: L) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_one (b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((1, b) :: L) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight L := by
  rw [encRight_succ 0 b L, encRight_zero b L]

private theorem encRight_two (b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((2,
      b) :: L) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight L := by
  rw [encRight_succ 1 b L, encRight_one b L]

private theorem encLeft_00 (R : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> encLeft R := rfl

private theorem encLeft_01 (R : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft R := rfl

private theorem encLeft_02 (R : List (ℕ × ℕ)) :
    encLeft ((0,
      2) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft R := rfl

private theorem encLeft_10 (R : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLeft R := rfl

private theorem encLeft_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((d + 1, b) :: R) = (0 : Fin 2) >> encLeft ((d, b) :: R) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_mod3 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((d, b) :: R) = encLeft ((d, b % 3) :: R) := by
  simp [encLeft_cons]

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
  · rw [encRight_zero]; simp only [Turing.ListBlank.tail_cons]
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
  refine ⟨(0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.tail.head) h
    simp at h1
  · rw [encRight_zero] at h
    have h1 := congrArg (fun s => s.tail.tail.head) h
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
  | (a, b) :: L => (a + k, b) :: L

private theorem encRight_addZerosL_3 (L : List (ℕ × ℕ)) :
    (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight L = encRight (addZerosL 3 L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [addZerosL]
  · simp only [addZerosL]
    rw [show a + 3 = ((a + 1) + 1) + 1 by omega, encRight_succ, encRight_succ, encRight_succ]

private theorem encRight_addZerosL_4 (L : List (ℕ × ℕ)) :
    (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight L = encRight (addZerosL 4
      L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [addZerosL]
  · simp only [addZerosL]
    rw [show a + 4 = (((a + 1) + 1) + 1) + 1 by omega, encRight_succ, encRight_succ, encRight_succ,
      encRight_succ]

-- Inner Transducer encoding encU
private def encU (L_tail : List (ℕ × ℕ)) : List ℕ → ListBlank (Fin 2)
  | [] => encRight L_tail
  | k :: U => (([0] : List (Fin 2)) ^ k) +> ([1] +> encU L_tail U)

@[simp] private theorem encU_nil (L_tail : List (ℕ × ℕ)) : encU L_tail [] = encRight L_tail := rfl
@[simp] private theorem encU_zero (L_tail : List (ℕ × ℕ)) (U : List ℕ) :
    encU L_tail (0 :: U) = (1 : Fin 2) >> encU L_tail U := rfl
@[simp] private theorem encU_succ (L_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) :
    encU L_tail ((k + 1) :: U) = (0 : Fin 2) >> encU L_tail (k :: U) := by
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
  | AR_n_n
  | CL_n_n
  | CL_1_n
  | FL_n_11
  deriving DecidableEq

private def cfg_AR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) <{{A}} (encRight L)

private def cfg_CL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) {{C}}> (encRight L)

private def cfg_CL_1_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) {{C}}> ((1 : Fin 2) >> encRight L)

private def cfg_FL_n_11 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> (1 : Fin 2) >> encLeft R) {{F}}> (encRight L)

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .AR_n_n, L, R => cfg_AR_n_n R L
  | .CL_n_n, L, R => cfg_CL_n_n R L
  | .CL_1_n, L, R => cfg_CL_1_n R L
  | .FL_n_11, L, R => cfg_FL_n_11 R L

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private def Closes (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', ((cfg) [target_tm]⊢⁺ cfg') ∧
    (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)

private theorem in_AR_n_n (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_AR_n_n L R) :=
  ⟨.AR_n_n, R, L, rfl⟩
private theorem in_CL_n_n (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_CL_n_n L R) :=
  ⟨.CL_n_n, R, L, rfl⟩
private theorem in_CL_1_n (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_CL_1_n L R) :=
  ⟨.CL_1_n, R, L, rfl⟩
private theorem in_FL_n_11 (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_FL_n_11 L R) :=
  ⟨.FL_n_11, R, L, rfl⟩

private theorem closes_of_plus_in {c1 c2 : Cfg (Fin 2) (Fin 6)} (h : (c1) [target_tm]⊢⁺ c2) (hin :
  IsInStackSystem c2) :
    Closes c1 := ⟨c2, h, Or.inl hin⟩

private theorem closes_of_plus_closes {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : (c1) [target_tm]⊢⁺ c2)
  (h2 : Closes c2) :
    Closes c1 := by
  rcases h2 with ⟨c3, h23, h3⟩
  exact ⟨c3, stepPlus_trans h1 h23, h3⟩

private theorem close_CL_tail (L : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) :
    IsInStackSystem ((encLeft R) {{C}}> ((encRight L).tail)) := by
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · rw [encRight_nil, default_tail]
    exact in_CL_n_n [] R
  · rw [encRight_zero, Turing.ListBlank.tail_cons]
    exact in_CL_1_n L' R
  · rw [encRight_succ, Turing.ListBlank.tail_cons]
    exact in_CL_n_n ((a, b) :: L') R

-- 1. Closure of AR_n_n
private theorem close_AR_n_n (L R : List (ℕ × ℕ)) : Closes (cfg_AR_n_n L R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · have h : (cfg_AR_n_n L []) [target_tm]⊢⁺ cfg_CL_1_n L [] := by
      unfold cfg_AR_n_n cfg_CL_1_n; execute 2
    exact closes_of_plus_in h (in_CL_1_n L [])
  · cases d with
    | succ d =>
      have h : (cfg_AR_n_n L ((d + 1, b) :: R')) [target_tm]⊢⁺ cfg_CL_1_n L ((d, b) :: R') := by
        unfold cfg_AR_n_n cfg_CL_1_n; rw [encLeft_succ]; execute 2
      exact closes_of_plus_in h (in_CL_1_n L ((d, b) :: R'))
    | zero =>
      have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hb with hb0 | hb1 | hb2
      · have h : (cfg_AR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_AR_n_n ((0, 0) :: L) R' := by
          unfold cfg_AR_n_n; rw [encLeft_mod3, hb0, encLeft_00, encRight_zero]; execute 2
        exact closes_of_plus_in h (in_AR_n_n ((0, 0) :: L) R')
      · have h : (cfg_AR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_CL_n_n ((1, 0) :: L) R' := by
          unfold cfg_AR_n_n cfg_CL_n_n; rw [encLeft_mod3, hb1, encLeft_01, encRight_one]; execute 4
        exact closes_of_plus_in h (in_CL_n_n ((1, 0) :: L) R')
      · have h : (cfg_AR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_AR_n_n ((2, 0) :: L) R' := by
          unfold cfg_AR_n_n; rw [encLeft_mod3, hb2, encLeft_02, encRight_two]; execute 4
        exact closes_of_plus_in h (in_AR_n_n ((2, 0) :: L) R')

-- 2. Closure of CL_n_n
private theorem close_CL_n_n (L R : List (ℕ × ℕ)) : Closes (cfg_CL_n_n L R) := by
  rcases L with _ | ⟨⟨_ | _ | a, b⟩, L'⟩
  · have h : (cfg_CL_n_n [] R) [target_tm]⊢⁺ cfg_FL_n_11 [] R := by
      unfold cfg_CL_n_n cfg_FL_n_11; execute 2
    exact closes_of_plus_in h (in_FL_n_11 [] R)
  · have h : (cfg_CL_n_n ((0, b) :: L') R) [target_tm]⊢⁺ cfg_CL_n_n L' ((0, 0) :: R) := by
      unfold cfg_CL_n_n; rw [encRight_zero, encLeft_00]; execute 2
    exact closes_of_plus_in h (in_CL_n_n L' ((0, 0) :: R))
  · have h : (cfg_CL_n_n ((1, b) :: L') R) [target_tm]⊢⁺
        ((encLeft ((0, 2) :: R)) {{C}}> ((encRight L').tail)) := by
      unfold cfg_CL_n_n; rw [encRight_one, encLeft_02]; execute 4
    exact closes_of_plus_in h (close_CL_tail L' ((0, 2) :: R))
  · have h : (cfg_CL_n_n ((a + 2, b) :: L') R) [target_tm]⊢⁺ cfg_FL_n_11 ((a, b) :: L') R := by
      unfold cfg_CL_n_n cfg_FL_n_11; rw [encRight_succ (a + 1), encRight_succ a]; execute 2
    exact closes_of_plus_in h (in_FL_n_11 ((a, b) :: L') R)

-- 3. Closure of CL_1_n
private theorem close_CL_1_n (L R : List (ℕ × ℕ)) : Closes (cfg_CL_1_n L R) := by
  rcases L with _ | ⟨⟨_ | _ | a, b⟩, L'⟩
  · have h : (cfg_CL_1_n [] R) [target_tm]⊢⁺ cfg_CL_n_n [] ((0, 0) :: (0, 0) :: R) := by
      unfold cfg_CL_1_n cfg_CL_n_n; rw [encLeft_00, encLeft_00]; execute 8
    exact closes_of_plus_in h (in_CL_n_n [] ((0, 0) :: (0, 0) :: R))
  · have h : (cfg_CL_1_n ((0, b) :: L') R) [target_tm]⊢⁺ cfg_CL_n_n L' ((1, 0) :: R) := by
      unfold cfg_CL_1_n cfg_CL_n_n; rw [encRight_zero, encLeft_10]; execute 3
    exact closes_of_plus_in h (in_CL_n_n L' ((1, 0) :: R))
  · have h : (cfg_CL_1_n ((1, b) :: L') R) [target_tm]⊢⁺
        ((encLeft ((0, 1) :: (0, 0) :: R)) {{C}}> ((encRight L').tail)) := by
      unfold cfg_CL_1_n; rw [encRight_one, encLeft_01, encLeft_00]; execute 5
    exact closes_of_plus_in h (close_CL_tail L' ((0, 1) :: (0, 0) :: R))
  · have h : (cfg_CL_1_n ((a + 2, b) :: L') R) [target_tm]⊢⁺
        ((encLeft ((0, 0) :: (0, 0) :: R)) {{C}}> ((encRight ((a, b) :: L')).tail)) := by
      unfold cfg_CL_1_n; rw [encRight_succ (a + 1), encRight_succ a, encLeft_00, encLeft_00];
        execute 8
    exact closes_of_plus_in h (close_CL_tail ((a, b) :: L') ((0, 0) :: (0, 0) :: R))

-- 4. Inner Transducer (ModeA, ModeC1, ModeE1, ModeF1, ModeF2)
private def weightU : List ℕ → ℕ
  | [] => 0
  | k :: U => (k + 1) + weightU U

@[simp] private theorem weightU_nil : weightU [] = 0 := rfl
@[simp] private theorem weightU_cons (k : ℕ) (U : List ℕ) : weightU (k :: U) = (k + 1) + weightU U
  := rfl

private def strip1 : List ℕ → List ℕ
  | 1 :: U => strip1 U
  | U => U

@[simp] private theorem strip1_nil : strip1 [] = [] := rfl
@[simp] private theorem strip1_one (U : List ℕ) : strip1 (1 :: U) = strip1 U := rfl
@[simp] private theorem strip1_zero (U : List ℕ) : strip1 (0 :: U) = 0 :: U := rfl
@[simp] private theorem strip1_add_two (k : ℕ) (U : List ℕ) : strip1 ((k + 2) :: U) = (k + 2) :: U
  := rfl

private theorem weightU_strip1_le (U : List ℕ) : weightU (strip1 U) ≤ weightU U := by
  induction U with
  | nil => exact Nat.le_refl 0
  | cons k U ih =>
    rcases k with _ | _ | k
    · exact Nat.le_refl _
    · rw [strip1_one, weightU_cons]; omega
    · rw [strip1_add_two]

private def ModeA (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) <{{A}} (encU L_tail U)

private def ModeC1 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨1, encLeft R, encU L_tail U⟩⟩

private def ModeE1 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨1, (1 : Fin 2) >> encLeft R, encU L_tail U⟩⟩

private def ModeF1 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨1, (1 : Fin 2) >> encLeft R, encU L_tail U⟩⟩

private def ModeF2 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> encLeft R, encU L_tail U⟩⟩

-- ModeA step lemmas
private theorem step_A_nil (L_tail : List (ℕ × ℕ)) (U : List ℕ) :
    (ModeA L_tail U []) [target_tm]⊢⁺ ModeC1 L_tail U [] := by
  unfold ModeA ModeC1; execute 2

private theorem step_A_succ (L_tail : List (ℕ × ℕ)) (U : List ℕ) (d b : ℕ) (R : List (ℕ × ℕ)) :
    (ModeA L_tail U ((d + 1, b) :: R)) [target_tm]⊢⁺ ModeC1 L_tail U ((d, b) :: R) := by
  unfold ModeA ModeC1; rw [encLeft_succ]; execute 2

private theorem step_A_00 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (b : ℕ) (hb : b % 3 = 0) (R : List
  (ℕ × ℕ)) :
    (ModeA L_tail U ((0, b) :: R)) [target_tm]⊢⁺ ModeA L_tail (1 :: U) R := by
  unfold ModeA; rw [encLeft_mod3, hb, encLeft_00]; execute 2

private theorem step_A_01 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (b : ℕ) (hb : b % 3 = 1) (R : List
  (ℕ × ℕ)) :
    (ModeA L_tail U ((0, b) :: R)) [target_tm]⊢⁺ ModeF2 L_tail U R := by
  unfold ModeA ModeF2; rw [encLeft_mod3, hb, encLeft_01]; execute 6

private theorem step_A_02 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (b : ℕ) (hb : b % 3 = 2) (R : List
  (ℕ × ℕ)) :
    (ModeA L_tail U ((0, b) :: R)) [target_tm]⊢⁺ ModeA L_tail (3 :: U) R := by
  unfold ModeA; rw [encLeft_mod3, hb, encLeft_02]; execute 4

-- ModeC1 micro-step lemmas
private theorem close_C1_nil (L_tail : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) :
    Closes (ModeC1 L_tail [] R) := by
  have heq : ModeC1 L_tail [] R = cfg_CL_1_n L_tail R := by
    unfold ModeC1 cfg_CL_1_n
    simp only [encU_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  rw [heq]; exact close_CL_1_n L_tail R

private theorem close_C1_zero (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    Closes (ModeC1 L_tail (0 :: U) R) := by
  refine ⟨⟨some D, ⟨1, (1 : Fin 2) >> encLeft R, encU L_tail U⟩⟩, ?_, Or.inr rfl⟩
  unfold ModeC1; execute 1

private theorem close_C1_1_nil (L_tail : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) :
    Closes (ModeC1 L_tail [1] R) := by
  have heq : ModeC1 L_tail [1] R = cfg_CL_1_n ((0, 0) :: L_tail) R := by
    unfold ModeC1 cfg_CL_1_n
    rw [encRight_zero]
    simp only [encU_succ, encU_zero, encU_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons]
  rw [heq]; exact close_CL_1_n ((0, 0) :: L_tail) R

private theorem step_C1_1_0 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeC1 L_tail (1 :: 0 :: U) R) [target_tm]⊢⁺ ModeC1 L_tail U ((1, 0) :: R) := by
  unfold ModeC1; rw [encLeft_10]; execute 3

private theorem step_C1_1_1 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeC1 L_tail (1 :: 1 :: U) R) [target_tm]⊢⁺ ModeE1 L_tail U ((1, 0) :: R) := by
  unfold ModeC1 ModeE1; rw [encLeft_10]; execute 4

private theorem step_C1_1_2 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeC1 L_tail (1 :: 2 :: U) R) [target_tm]⊢⁺ ModeF2 L_tail U ((1, 0) :: R) := by
  unfold ModeC1 ModeF2; rw [encLeft_10]; execute 5

private theorem step_C1_1_add3 (L_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeC1 L_tail (1 :: (k + 3) :: U) R) [target_tm]⊢⁺ ModeF1 L_tail (k :: U) ((0, 0) :: (0,
      0) :: R) := by
  unfold ModeC1 ModeF1; rw [encLeft_00, encLeft_00]; execute 13

private theorem step_C1_2 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeC1 L_tail (2 :: U) R) [target_tm]⊢⁺ ModeF1 L_tail U ((0, 0) :: R) := by
  unfold ModeC1 ModeF1; rw [encLeft_00]; execute 3

private theorem step_C1_add3 (L_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeC1 L_tail ((k + 3) :: U) R) [target_tm]⊢⁺ ModeE1 L_tail (k :: U) ((0, 0) :: R) := by
  unfold ModeC1 ModeE1; rw [encLeft_00]; execute 7

-- ModeE1 micro-step lemmas
private theorem close_E1_nil (L_tail : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) :
    Closes (ModeE1 L_tail [] R) := by
  have h : (ModeE1 L_tail [] R) [target_tm]⊢⁺ cfg_CL_n_n L_tail ((0, 0) :: R) := by
    unfold ModeE1 cfg_CL_n_n; rw [encLeft_00]; execute 1
  exact closes_of_plus_in h (in_CL_n_n L_tail ((0, 0) :: R))

private theorem step_E1_0 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeE1 L_tail (0 :: U) R) [target_tm]⊢⁺ ModeC1 L_tail U ((0, 0) :: R) := by
  unfold ModeE1 ModeC1; rw [encLeft_00]; execute 1

private theorem step_E1_1 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeE1 L_tail (1 :: U) R) [target_tm]⊢⁺ ModeE1 L_tail U ((0, 0) :: R) := by
  unfold ModeE1; rw [encLeft_00]; execute 2

private theorem step_E1_2 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeE1 L_tail (2 :: U) R) [target_tm]⊢⁺ ModeF2 L_tail U ((0, 0) :: R) := by
  unfold ModeE1 ModeF2; rw [encLeft_00]; execute 3

private theorem step_E1_add3 (L_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeE1 L_tail ((k + 3) :: U) R) [target_tm]⊢⁺ ModeA L_tail (1 :: 2 :: k :: U) R := by
  unfold ModeE1 ModeA; execute 8

-- ModeF2 micro-step lemmas
private theorem close_F2_nil (L_tail : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) :
    Closes (ModeF2 L_tail [] R) := by
  have h : (ModeF2 L_tail [] R) [target_tm]⊢⁺ ((encLeft ((0,
    2) :: R)) {{C}}> ((encRight L_tail).tail)) := by
    unfold ModeF2; rw [encLeft_02]; execute 2
  exact closes_of_plus_in h (close_CL_tail L_tail ((0, 2) :: R))

private theorem close_F2_0_nil (L_tail : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) :
    Closes (ModeF2 L_tail [0] R) := by
  have h : (ModeF2 L_tail [0] R) [target_tm]⊢⁺ cfg_CL_n_n (addZerosL 4 L_tail) R := by
    unfold ModeF2 cfg_CL_n_n; rw [← encRight_addZerosL_4]; execute 6
  exact closes_of_plus_in h (in_CL_n_n (addZerosL 4 L_tail) R)

private theorem step_F2_0_cons (L_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeF2 L_tail (0 :: k :: U) R) [target_tm]⊢⁺ ModeA L_tail (2 :: (k + 1) :: U) R := by
  unfold ModeF2 ModeA; execute 11

private theorem step_F2_1 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeF2 L_tail (1 :: U) R) [target_tm]⊢⁺ ModeC1 L_tail U ((0, 2) :: R) := by
  unfold ModeF2 ModeC1; rw [encLeft_02]; execute 2

private theorem step_F2_2 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeF2 L_tail (2 :: U) R) [target_tm]⊢⁺ ModeE1 L_tail U ((0, 2) :: R) := by
  unfold ModeF2 ModeE1; rw [encLeft_02]; execute 3

private theorem step_F2_3 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeF2 L_tail (3 :: U) R) [target_tm]⊢⁺ ModeF2 L_tail U ((0, 2) :: R) := by
  unfold ModeF2; rw [encLeft_02]; execute 4

private theorem step_F2_add4 (L_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeF2 L_tail ((k + 4) :: U) R) [target_tm]⊢⁺ ModeA L_tail (3 :: 2 :: k :: U) R := by
  unfold ModeF2 ModeA; execute 11

-- ModeF1 micro-step lemmas
private theorem close_F1_nil (L_tail : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) :
    Closes (ModeF1 L_tail [] R) := by
  have h : (ModeF1 L_tail [] R) [target_tm]⊢⁺ ((encLeft ((0,
    1) :: R)) {{C}}> ((encRight L_tail).tail)) := by
    unfold ModeF1; rw [encLeft_01]; execute 2
  exact closes_of_plus_in h (close_CL_tail L_tail ((0, 1) :: R))

private theorem close_F1_0_nil (L_tail : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) :
    Closes (ModeF1 L_tail [0] R) := by
  have h : (ModeF1 L_tail [0] R) [target_tm]⊢⁺ cfg_AR_n_n (addZerosL 3 L_tail) R := by
    unfold ModeF1 cfg_AR_n_n; rw [← encRight_addZerosL_3]; execute 4
  exact closes_of_plus_in h (in_AR_n_n (addZerosL 3 L_tail) R)

private theorem step_F1_0_cons (L_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeF1 L_tail (0 :: k :: U) R) [target_tm]⊢⁺ ModeA L_tail ((k + 3) :: U) R := by
  unfold ModeF1 ModeA; execute 4

private theorem step_F1_1 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeF1 L_tail (1 :: U) R) [target_tm]⊢⁺ ModeC1 L_tail U ((0, 1) :: R) := by
  unfold ModeF1 ModeC1; rw [encLeft_01]; execute 2

private theorem step_F1_2 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeF1 L_tail (2 :: U) R) [target_tm]⊢⁺ ModeE1 L_tail U ((0, 1) :: R) := by
  unfold ModeF1 ModeE1; rw [encLeft_01]; execute 3

private theorem step_F1_3 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeF1 L_tail (3 :: U) R) [target_tm]⊢⁺ ModeF2 L_tail U ((0, 1) :: R) := by
  unfold ModeF1 ModeF2; rw [encLeft_01]; execute 4

private theorem step_F1_add4 (L_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) :
    (ModeF1 L_tail ((k + 4) :: U) R) [target_tm]⊢⁺ ModeE1 L_tail (k :: U) ((0, 2) :: R) := by
  unfold ModeF1 ModeE1; rw [encLeft_02]; execute 16

-- Mutual induction over weightU U
private def OutC1 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Prop :=
  Closes (ModeC1 L_tail U R) ∨
  ∃ U', ((ModeC1 L_tail U R) [target_tm]⊢⁺ ModeA L_tail U' R) ∧
    weightU U' = weightU U + 1 ∧
    weightU (strip1 U') < weightU (strip1 U) ∧
    weightU (strip1 U') < weightU U

private def OutE1 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Prop :=
  Closes (ModeE1 L_tail U R) ∨
  ∃ U', ((ModeE1 L_tail U R) [target_tm]⊢⁺ ModeA L_tail U' R) ∧
    weightU U' = weightU U + 2 ∧
    weightU (strip1 U') ≤ weightU (strip1 U)

private def OutF2 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Prop :=
  Closes (ModeF2 L_tail U R) ∨
  ∃ U', ((ModeF2 L_tail U R) [target_tm]⊢⁺ ModeA L_tail U' R) ∧
    weightU U' = weightU U + 3

private def OutF1 (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : Prop :=
  Closes (ModeF1 L_tail U R) ∨
  ∃ U', ((ModeF1 L_tail U R) [target_tm]⊢⁺ ModeA L_tail U' R) ∧
    weightU U' = weightU U + 2

private def InnerIH (n : ℕ) : Prop :=
  ∀ U : List ℕ, weightU U = n → ∀ L_tail R : List (ℕ × ℕ),
    OutC1 L_tail U R ∧ OutE1 L_tail U R ∧ OutF2 L_tail U R ∧ OutF1 L_tail U R

private theorem chain_10_C1 {L_tail : List (ℕ × ℕ)} {U r1 : List ℕ} {R : List (ℕ × ℕ)}
    (h1 : (ModeC1 L_tail U R) [target_tm]⊢⁺ ModeA L_tail r1 ((1, 0) :: R))
    (hw1 : weightU r1 + 2 = weightU U)
    (hstrip : weightU r1 ≤ weightU (strip1 U) ∨ weightU (strip1 r1) ≤ weightU (strip1 U))
    (h2 : OutC1 L_tail r1 ((0, 0) :: R)) :
    OutC1 L_tail U R := by
  have h12 : (ModeC1 L_tail U R) [target_tm]⊢⁺ ModeC1 L_tail r1 ((0, 0) :: R) :=
    stepPlus_trans h1 (step_A_succ L_tail r1 0 0 R)
  rcases h2 with hcl | ⟨r2, hr2, hw2, hs2a, hs2b⟩
  · exact Or.inl (closes_of_plus_closes h12 hcl)
  · refine Or.inr
      ⟨1 :: r2, stepPlus_trans h12 (stepPlus_trans hr2 (step_A_00 L_tail r2 0 rfl R)), ?_, ?_, ?_⟩
    · simp only [weightU_cons]; omega
    · simp only [strip1_one]; rcases hstrip with hstrip | hstrip <;> omega
    · simp only [strip1_one]; omega

private theorem chain_01_F2 {L_tail : List (ℕ × ℕ)} {U r1 : List ℕ} {R : List (ℕ × ℕ)}
    (h1 : (ModeF1 L_tail U R) [target_tm]⊢⁺ ModeA L_tail r1 ((0, 1) :: R))
    (hw1 : weightU r1 + 1 = weightU U)
    (h2 : OutF2 L_tail r1 R) :
    OutF1 L_tail U R := by
  have h12 : (ModeF1 L_tail U R) [target_tm]⊢⁺ ModeF2 L_tail r1 R :=
    stepPlus_trans h1 (step_A_01 L_tail r1 1 rfl R)
  rcases h2 with hcl | ⟨r2, hr2, hw2⟩
  · exact Or.inl (closes_of_plus_closes h12 hcl)
  · refine Or.inr ⟨r2, stepPlus_trans h12 hr2, by omega⟩

private theorem step_inner_C1 (n : ℕ) (ih : ∀ m < n, InnerIH m)
    (U : List ℕ) (hU : weightU U = n) (L_tail R : List (ℕ × ℕ)) :
    OutC1 L_tail U R := by
  rcases U with _ | ⟨_ | _ | _ | k, U'⟩
  · exact Or.inl (close_C1_nil L_tail R)
  · exact Or.inl (close_C1_zero L_tail U' R)
  · rcases U' with _ | ⟨_ | _ | _ | k, U2⟩
    · exact Or.inl (close_C1_1_nil L_tail R)
    · have hs := step_C1_1_0 L_tail U2 R
      have hm1 : weightU U2 < n := by rw [← hU]; dsimp [weightU]; omega
      rcases (ih (weightU U2) hm1 U2 rfl L_tail ((1, 0) :: R)).1 with hcl | ⟨r1, hr1, hw1, _, _⟩
      · exact Or.inl (closes_of_plus_closes hs hcl)
      · have hm2 : weightU r1 < n := by rw [← hU]; dsimp [weightU] at hw1 ⊢; omega
        refine chain_10_C1 (stepPlus_trans hs hr1)
          (by dsimp [weightU] at hw1 ⊢; omega) (Or.inl
            (by dsimp [strip1, weightU] at hw1 ⊢; omega)) ?_
        exact (ih (weightU r1) hm2 r1 rfl L_tail ((0, 0) :: R)).1
    · have hs := step_C1_1_1 L_tail U2 R
      have hm1 : weightU U2 < n := by rw [← hU]; dsimp [weightU]; omega
      rcases (ih (weightU U2) hm1 U2 rfl L_tail ((1, 0) :: R)).2.1 with hcl | ⟨r1, hr1, hw1, hs1⟩
      · exact Or.inl (closes_of_plus_closes hs hcl)
      · have hm2 : weightU r1 < n := by rw [← hU]; dsimp [weightU] at hw1 ⊢; omega
        refine chain_10_C1 (stepPlus_trans hs hr1)
          (by dsimp [weightU] at hw1 ⊢; omega) (Or.inr (by dsimp [strip1] at hs1 ⊢; omega)) ?_
        exact (ih (weightU r1) hm2 r1 rfl L_tail ((0, 0) :: R)).1
    · have hs := step_C1_1_2 L_tail U2 R
      have hm1 : weightU U2 < n := by rw [← hU]; dsimp [weightU]; omega
      rcases (ih (weightU U2) hm1 U2 rfl L_tail ((1, 0) :: R)).2.2.1 with hcl | ⟨r1, hr1, hw1⟩
      · exact Or.inl (closes_of_plus_closes hs hcl)
      · have hm2 : weightU r1 < n := by rw [← hU]; dsimp [weightU] at hw1 ⊢; omega
        refine chain_10_C1 (stepPlus_trans hs hr1)
          (by dsimp [weightU] at hw1 ⊢; omega) (Or.inl
            (by dsimp [strip1, weightU] at hw1 ⊢; omega)) ?_
        exact (ih (weightU r1) hm2 r1 rfl L_tail ((0, 0) :: R)).1
    · have hs := step_C1_1_add3 L_tail k U2 R
      have hm1 : weightU (k :: U2) < n := by rw [← hU]; dsimp [weightU]; omega
      rcases (ih (weightU (k :: U2)) hm1 (k :: U2) rfl L_tail ((0, 0) :: (0,
        0) :: R)).2.2.2 with hcl | ⟨r1, hr1, hw1⟩
      · exact Or.inl (closes_of_plus_closes hs hcl)
      · have hA1 := step_A_00 L_tail r1 0 rfl ((0, 0) :: R)
        have hA2 := step_A_00 L_tail (1 :: r1) 0 rfl R
        have hle := weightU_strip1_le r1
        refine Or.inr
          ⟨1 :: 1 :: r1, stepPlus_trans hs (stepPlus_trans hr1 (stepPlus_trans hA1 hA2)), ?_,
            ?_, ?_⟩
        · dsimp [weightU] at hw1 ⊢; omega
        · dsimp [strip1, weightU] at hw1 ⊢; omega
        · dsimp [strip1, weightU] at hw1 ⊢; omega
  · have hs := step_C1_2 L_tail U' R
    have hm1 : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm1 U' rfl L_tail ((0, 0) :: R)).2.2.2 with hcl | ⟨r1, hr1, hw1⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · have hA1 := step_A_00 L_tail r1 0 rfl R
      have hle := weightU_strip1_le r1
      refine Or.inr ⟨1 :: r1, stepPlus_trans hs (stepPlus_trans hr1 hA1), ?_, ?_, ?_⟩
      · dsimp [weightU] at hw1 ⊢; omega
      · dsimp [strip1, weightU] at hw1 ⊢; omega
      · dsimp [strip1, weightU] at hw1 ⊢; omega
  · have hs := step_C1_add3 L_tail k U' R
    have hm1 : weightU (k :: U') < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU (k :: U')) hm1 (k :: U') rfl L_tail ((0, 0) :: R)).2.1 with hcl |
      ⟨r1, hr1, hw1, _⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · have hA1 := step_A_00 L_tail r1 0 rfl R
      have hle := weightU_strip1_le r1
      refine Or.inr ⟨1 :: r1, stepPlus_trans hs (stepPlus_trans hr1 hA1), ?_, ?_, ?_⟩
      · dsimp [weightU] at hw1 ⊢; omega
      · dsimp [strip1, weightU] at hw1 ⊢; omega
      · dsimp [strip1, weightU] at hw1 ⊢; omega

private theorem step_inner_E1 (n : ℕ) (ih : ∀ m < n, InnerIH m)
    (U : List ℕ) (hU : weightU U = n) (L_tail R : List (ℕ × ℕ)) :
    OutE1 L_tail U R := by
  rcases U with _ | ⟨_ | _ | _ | k, U'⟩
  · exact Or.inl (close_E1_nil L_tail R)
  · have hs := step_E1_0 L_tail U' R
    have hm : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm U' rfl L_tail ((0, 0) :: R)).1 with hcl | ⟨r1, hr1, hw1, _, hs1⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · have hA1 := step_A_00 L_tail r1 0 rfl R
      refine Or.inr ⟨1 :: r1, stepPlus_trans hs (stepPlus_trans hr1 hA1), ?_, ?_⟩
      · dsimp [weightU] at hw1 ⊢; omega
      · dsimp [strip1, weightU] at hs1 ⊢; omega
  · have hs := step_E1_1 L_tail U' R
    have hm : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm U' rfl L_tail ((0, 0) :: R)).2.1 with hcl | ⟨r1, hr1, hw1, hs1⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · have hA1 := step_A_00 L_tail r1 0 rfl R
      refine Or.inr ⟨1 :: r1, stepPlus_trans hs (stepPlus_trans hr1 hA1), ?_, ?_⟩
      · dsimp [weightU] at hw1 ⊢; omega
      · dsimp [strip1] at hs1 ⊢; omega
  · have hs := step_E1_2 L_tail U' R
    have hm : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm U' rfl L_tail ((0, 0) :: R)).2.2.1 with hcl | ⟨r1, hr1, hw1⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · have hA1 := step_A_00 L_tail r1 0 rfl R
      have hle := weightU_strip1_le r1
      refine Or.inr ⟨1 :: r1, stepPlus_trans hs (stepPlus_trans hr1 hA1), ?_, ?_⟩
      · dsimp [weightU] at hw1 ⊢; omega
      · dsimp [strip1, weightU] at hw1 ⊢; omega
  · have hs := step_E1_add3 L_tail k U' R
    refine Or.inr ⟨1 :: 2 :: k :: U', hs, ?_, ?_⟩
    · dsimp [weightU]; omega
    · dsimp [strip1, weightU]; omega

private theorem step_inner_F2 (n : ℕ) (ih : ∀ m < n, InnerIH m)
    (U : List ℕ) (hU : weightU U = n) (L_tail R : List (ℕ × ℕ)) :
    OutF2 L_tail U R := by
  rcases U with _ | ⟨_ | _ | _ | _ | k, U'⟩
  · exact Or.inl (close_F2_nil L_tail R)
  · rcases U' with _ | ⟨k, U2⟩
    · exact Or.inl (close_F2_0_nil L_tail R)
    · exact Or.inr ⟨2 :: (k + 1) :: U2, step_F2_0_cons L_tail k U2 R, by dsimp [weightU]; omega⟩
  · have hs := step_F2_1 L_tail U' R
    have hm : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm U' rfl L_tail ((0, 2) :: R)).1 with hcl | ⟨r1, hr1, hw1, _, _⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · have hA1 := step_A_02 L_tail r1 2 rfl R
      exact Or.inr
        ⟨3 :: r1, stepPlus_trans hs (stepPlus_trans hr1 hA1), by dsimp [weightU] at hw1 ⊢; omega⟩
  · have hs := step_F2_2 L_tail U' R
    have hm : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm U' rfl L_tail ((0, 2) :: R)).2.1 with hcl | ⟨r1, hr1, hw1, _⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · have hA1 := step_A_02 L_tail r1 2 rfl R
      exact Or.inr
        ⟨3 :: r1, stepPlus_trans hs (stepPlus_trans hr1 hA1), by dsimp [weightU] at hw1 ⊢; omega⟩
  · have hs := step_F2_3 L_tail U' R
    have hm : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm U' rfl L_tail ((0, 2) :: R)).2.2.1 with hcl | ⟨r1, hr1, hw1⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · have hA1 := step_A_02 L_tail r1 2 rfl R
      exact Or.inr
        ⟨3 :: r1, stepPlus_trans hs (stepPlus_trans hr1 hA1), by dsimp [weightU] at hw1 ⊢; omega⟩
  · exact Or.inr ⟨3 :: 2 :: k :: U', step_F2_add4 L_tail k U' R, by dsimp [weightU]; omega⟩

private theorem step_inner_F1 (n : ℕ) (ih : ∀ m < n, InnerIH m)
    (U : List ℕ) (hU : weightU U = n) (L_tail R : List (ℕ × ℕ)) :
    OutF1 L_tail U R := by
  rcases U with _ | ⟨_ | _ | _ | _ | k, U'⟩
  · exact Or.inl (close_F1_nil L_tail R)
  · rcases U' with _ | ⟨k, U2⟩
    · exact Or.inl (close_F1_0_nil L_tail R)
    · exact Or.inr ⟨(k + 3) :: U2, step_F1_0_cons L_tail k U2 R, by dsimp [weightU]; omega⟩
  · have hs := step_F1_1 L_tail U' R
    have hm1 : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm1 U' rfl L_tail ((0, 1) :: R)).1 with hcl | ⟨r1, hr1, hw1, _, _⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · have hm2 : weightU r1 < n := by rw [← hU]; dsimp [weightU] at hw1 ⊢; omega
      exact chain_01_F2 (stepPlus_trans hs hr1) (by dsimp [weightU] at hw1 ⊢; omega)
        (ih (weightU r1) hm2 r1 rfl L_tail R).2.2.1
  · have hs := step_F1_2 L_tail U' R
    have hm1 : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm1 U' rfl L_tail ((0, 1) :: R)).2.1 with hcl | ⟨r1, hr1, hw1, _⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · have hm2 : weightU r1 < n := by rw [← hU]; dsimp [weightU] at hw1 ⊢; omega
      exact chain_01_F2 (stepPlus_trans hs hr1) (by dsimp [weightU] at hw1 ⊢; omega)
        (ih (weightU r1) hm2 r1 rfl L_tail R).2.2.1
  · have hs := step_F1_3 L_tail U' R
    have hm1 : weightU U' < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU U') hm1 U' rfl L_tail ((0, 1) :: R)).2.2.1 with hcl | ⟨r1, hr1, hw1⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · have hm2 : weightU r1 < n := by rw [← hU]; dsimp [weightU] at hw1 ⊢; omega
      exact chain_01_F2 (stepPlus_trans hs hr1) (by dsimp [weightU] at hw1 ⊢; omega)
        (ih (weightU r1) hm2 r1 rfl L_tail R).2.2.1
  · have hs := step_F1_add4 L_tail k U' R
    have hm1 : weightU (k :: U') < n := by rw [← hU]; dsimp [weightU]; omega
    rcases (ih (weightU (k :: U')) hm1 (k :: U') rfl L_tail ((0, 2) :: R)).2.1 with hcl |
      ⟨r1, hr1, hw1, _⟩
    · exact Or.inl (closes_of_plus_closes hs hcl)
    · have hA1 := step_A_02 L_tail r1 2 rfl R
      exact Or.inr
        ⟨3 :: r1, stepPlus_trans hs (stepPlus_trans hr1 hA1), by dsimp [weightU] at hw1 ⊢; omega⟩

private theorem run_inner (n : ℕ) : InnerIH n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hU L_tail R
    exact ⟨step_inner_C1 n ih U hU L_tail R,
           step_inner_E1 n ih U hU L_tail R,
           step_inner_F2 n ih U hU L_tail R,
           step_inner_F1 n ih U hU L_tail R⟩

private theorem close_ModeA_nil_aux (m : ℕ) :
    ∀ U : List ℕ, weightU (strip1 U) = m → ∀ L_tail : List (ℕ × ℕ),
      Closes (ModeA L_tail U []) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro U hU L_tail
    have hs := step_A_nil L_tail U
    rcases (run_inner (weightU U) U rfl L_tail []).1 with hcl | ⟨U', hU', _, hs1, _⟩
    · exact closes_of_plus_closes hs hcl
    · have hm' : weightU (strip1 U') < m := by omega
      exact closes_of_plus_closes (stepPlus_trans hs hU') (ih (weightU (strip1 U')) hm' U' rfl
        L_tail)

private theorem close_ModeA_nil (L_tail : List (ℕ × ℕ)) (U : List ℕ) :
    Closes (ModeA L_tail U []) :=
  close_ModeA_nil_aux (weightU (strip1 U)) U rfl L_tail

private def weightR : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (d, _) :: R => (d + 1) + weightR R

@[simp] private theorem weightR_nil : weightR [] = 0 := rfl
@[simp] private theorem weightR_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    weightR ((d, b) :: R) = (d + 1) + weightR R := rfl

private theorem close_ModeA_aux (r : ℕ) :
    ∀ R : List (ℕ × ℕ), weightR R = r → ∀ L_tail : List (ℕ × ℕ), ∀ U : List ℕ,
      Closes (ModeA L_tail U R) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro R hR L_tail U
    rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
    · exact close_ModeA_nil L_tail U
    · have hr' : weightR R' < r := by rw [← hR]; dsimp [weightR]; omega
      have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hb with hb0 | hb1 | hb2
      · exact closes_of_plus_closes (step_A_00 L_tail U b hb0 R') (ih (weightR R') hr' R' rfl
          L_tail (1 :: U))
      · have hs := step_A_01 L_tail U b hb1 R'
        rcases (run_inner (weightU U) U rfl L_tail R').2.2.1 with hcl | ⟨U', hU', _⟩
        · exact closes_of_plus_closes hs hcl
        · exact closes_of_plus_closes (stepPlus_trans hs hU') (ih (weightR R') hr' R' rfl L_tail U')
      · exact closes_of_plus_closes (step_A_02 L_tail U b hb2 R') (ih (weightR R') hr' R' rfl
          L_tail (3 :: U))
    · have hr' : weightR ((d, b) :: R') < r := by rw [← hR]; dsimp [weightR]; omega
      have hs := step_A_succ L_tail U d b R'
      rcases (run_inner (weightU U) U rfl L_tail ((d, b) :: R')).1 with hcl | ⟨U', hU', _, _, _⟩
      · exact closes_of_plus_closes hs hcl
      · exact closes_of_plus_closes (stepPlus_trans hs hU')
          (ih (weightR ((d, b) :: R')) hr' ((d, b) :: R') rfl L_tail U')

private theorem close_ModeA (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) :
    Closes (ModeA L_tail U R) :=
  close_ModeA_aux (weightR R) R rfl L_tail U

-- 5. Closure of FL_n_11
private theorem close_FL_n_11 (L R : List (ℕ × ℕ)) : Closes (cfg_FL_n_11 L R) := by
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h : (cfg_FL_n_11 [] R) [target_tm]⊢⁺ cfg_AR_n_n [(1, 0)] R := by
      unfold cfg_FL_n_11 cfg_AR_n_n; rw [encRight_one]; execute 3
    exact closes_of_plus_in h (in_AR_n_n [(1, 0)] R)
  · have h : (cfg_FL_n_11 ((0, b) :: L') R) [target_tm]⊢⁺ ModeA L' [2, 0] R := by
      unfold cfg_FL_n_11 ModeA; rw [encRight_zero]; execute 3
    exact closes_of_plus_closes h (close_ModeA L' [2, 0] R)
  · have h : (cfg_FL_n_11 ((a + 1, b) :: L') R) [target_tm]⊢⁺ cfg_AR_n_n ((1, 0) :: (a,
      b) :: L') R := by
      unfold cfg_FL_n_11 cfg_AR_n_n; rw [encRight_succ, encRight_one]; execute 3
    exact closes_of_plus_in h (in_AR_n_n ((1, 0) :: (a, b) :: L') R)

-- 6. Stack System Closure and Audit Obligations
private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', ((cfg) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, R, L, rfl⟩
  cases m with
  | AR_n_n => exact close_AR_n_n L R
  | CL_n_n => exact close_CL_n_n L R
  | CL_1_n => exact close_CL_1_n L R
  | FL_n_11 => exact close_FL_n_11 L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.AR_n_n, [(0, 1), (0, 0)], [(1, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_AR_n_n
  rw [encLeft_01 [(0, 0)], encLeft_00 [], encLeft_nil, encRight_one 0 [], encRight_nil]
  execute 17

private theorem audit_block_encoding :
    ∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ a b L, encLeft ((a, b) :: L) =
        (encLeft L <+ (([(1 : Fin 2)] : List (Fin 2)) ^ (sepL + b % maxSepL))) <+
          (([(0 : Fin 2)] : List (Fin 2)) ^ (strideL * a + offsetL))) ∧
      (∀ d b R, encRight ((d, b) :: R) =
        (([(0 : Fin 2)] : List (Fin 2)) ^ (strideR * d + offsetR)) +>
          ((([(1 : Fin 2)] : List (Fin 2)) ^ (sepR + b % maxSepR)) +> encRight R)) := by
  refine ⟨1, 1, 1, 3, 1, 1, 1, 1,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun a b L => rfl, fun d b R => rfl⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.AR_n_n, .CL_n_n, .CL_1_n, .FL_n_11], by decide, ?_⟩
  intro m; cases m <;> decide

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | AR_n_n => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | CL_n_n => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | CL_1_n => exact ⟨C, .id [], .id [1], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | FL_n_11 => exact ⟨F, .id [1, 1], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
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
  refine Or.inr ⟨.CL_1_n, .CL_n_n, (0, 0), id, fun L => (1, 0) :: L, fun s => by simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg]
  unfold cfg_CL_1_n cfg_CL_n_n
  rw [encRight_zero 0 (z :: R), encLeft_10 L]
  execute 3

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  ⟨StackMode, (0 : Fin 2), (1 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inr ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RBHHH
