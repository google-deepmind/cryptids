/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA`

Formal `HasStackReduction` proof for `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA`,
a 6-mode asymmetric `(3, 2)`-separator zero-digit pair-stack (`dSym = 0, sSym = 1`)
with stride-3 left digits; mirrored E1 twin of
`1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RE_0LC1RF_HHH1LD_1LE0LD_1LA1LB_1RF0RA

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 2, 0 => none
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 0, Stmt.write 0 Dir.right)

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
  ⟨some A, ⟨0, default, default⟩⟩ := rfl

omit [Inhabited Γ] in
@[simp]
private theorem list_pow_add (l : List Γ) (n m : Nat) : l^(n + m) = l^n ++ l^m :=
  BusyBeaver.list_pow_add l n m

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([1] : List (Fin 2)) ^ (1 + b % 3))) <+ (([0] : List (Fin 2)) ^ (3 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([0] : List (Fin 2)) ^ (1 * d + 1)) +> ((([1] : List (Fin 2)) ^ (2 + b % 2)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([1] : List (Fin 2)) ^ (1 + b % 3))) <+
        (([0] : List (Fin 2)) ^ (3 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([0] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([1] : List (Fin 2)) ^ (2 + b % 2)) +> encRight R) := rfl

private theorem encLeft_00 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

private theorem encLeft_01 (L : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

private theorem encLeft_02 (L : List (ℕ × ℕ)) :
    encLeft ((0,
      2) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft ((a,
      b) :: L) := by
  simp only [encLeft_cons]
  rw [show 3 * (a + 1) + 1 = 3 + (3 * a + 1) by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_mod3 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 3) :: L) := by
  simp [encLeft_cons]

private theorem encRight_00 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

private theorem encRight_01 (R : List (ℕ × ℕ)) :
    encRight ((0,
      1) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

private theorem encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (0 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_mod2 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = encRight ((d, b % 2) :: R) := by
  simp [encRight_cons]

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) : (encLeft ((a,
  b) :: L)).head = 0 := by
  simp only [encLeft_cons]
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
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
    contradiction

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 0 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine ⟨(0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.tail.head) h
    simp at h1
  · rw [encRight_mod2] at h
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hb with hb0 | hb1
    · rw [hb0, encRight_00] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      contradiction
    · rw [hb1, encRight_01] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      contradiction
  · rw [encRight_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, encRight_head_all] at h1
    contradiction

-- Transient right-token stream encoding for the `F0 = 1RF` erasure phase
private inductive Tok where
  | t0
  | t1
  | t2
  | t3
  | t4
  | t5

private def tokBits : Tok → List (Fin 2)
  | .t0 => [0, 1, 1]
  | .t1 => [0, 1, 1, 1]
  | .t2 => [0, 1, 0, 1, 1]
  | .t3 => [0, 1, 0, 1, 1, 1]
  | .t4 => [0, 0, 1, 0, 1, 1]
  | .t5 => [0, 0, 1, 0, 1, 1, 1]

private def encU (R : List (ℕ × ℕ)) : List Tok → ListBlank (Fin 2)
  | [] => encRight R
  | u :: U => (tokBits u) +> encU R U

@[simp] private theorem encU_nil (R : List (ℕ × ℕ)) : encU R [] = encRight R := rfl
@[simp] private theorem encU_cons (R : List (ℕ × ℕ)) (u : Tok) (U : List Tok) :
    encU R (u :: U) = (tokBits u) +> encU R U := rfl

@[simp] private theorem encU_head_all (R : List (ℕ × ℕ)) (U : List Tok) : (encU R U).head = 0 := by
  cases U with
  | nil => exact encRight_head_all R
  | cons u _ =>
    rw [encU_cons];
      cases u <;> simp only [tokBits, listblank_append_cons, Turing.ListBlank.head_cons]

@[simp] private theorem zero_cons_encU_tail (R : List (ℕ × ℕ)) (U : List Tok) :
    (0 : Fin 2) >> (encU R U).tail = encU R U := by
  cases U with
  | nil => exact zero_cons_encRight_tail R
  | cons u _ =>
    rw [encU_cons];
      cases u <;> simp only [tokBits, listblank_append_cons, Turing.ListBlank.tail_cons]

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil,
    encLeft_head_all, encRight_head_all, encU_head_all,
    zero_cons_encLeft_tail, zero_cons_encRight_tail, zero_cons_encU_tail,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons,
    default_head, default_tail, multiStep_zero]
  try rfl))

local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [encLeft_head_all, encRight_head_all, encU_head_all,
    zero_cons_encLeft_tail, zero_cons_encRight_tail, zero_cons_encU_tail,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons,
    default_head, default_tail, zero_cons_default]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, Tape.write,
    encLeft_head_all, encRight_head_all, encU_head_all,
    zero_cons_encLeft_tail, zero_cons_encRight_tail, zero_cons_encU_tail,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]))

local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

private inductive StackMode where
  | AR_n_n
  | AR_n_1
  | AR_n_11
  | DL_n_n
  | DL_n_1
  | AR_n_tail
  deriving DecidableEq

private def cfg_AR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{A}}> (encRight R)

private def cfg_AR_n_1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{A}}> ((1 : Fin 2) >> encRight R)

private def cfg_AR_n_11 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{A}}> ((1 : Fin 2) >> (1 : Fin 2) >> encRight R)

private def cfg_DL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{D}} (encRight R)

private def cfg_DL_n_1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{D}} ((1 : Fin 2) >> encRight R)

private def cfg_AR_n_tail (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{A}}> (encRight R).tail

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .AR_n_n, L, R => cfg_AR_n_n L R
  | .AR_n_1, L, R => cfg_AR_n_1 L R
  | .AR_n_11, L, R => cfg_AR_n_11 L R
  | .DL_n_n, L, R => cfg_DL_n_n L R
  | .DL_n_1, L, R => cfg_DL_n_1 L R
  | .AR_n_tail, L, R => cfg_AR_n_tail L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private def Closes (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', ((cfg) [target_tm]⊢⁺ cfg') ∧
    (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)

private theorem in_AR_n_n (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_AR_n_n L R) :=
  ⟨.AR_n_n, L, R, rfl⟩
private theorem in_AR_n_1 (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_AR_n_1 L R) :=
  ⟨.AR_n_1, L, R, rfl⟩
private theorem in_AR_n_11 (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_AR_n_11 L R) :=
  ⟨.AR_n_11, L, R, rfl⟩
private theorem in_DL_n_n (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_DL_n_n L R) :=
  ⟨.DL_n_n, L, R, rfl⟩
private theorem in_DL_n_1 (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_DL_n_1 L R) :=
  ⟨.DL_n_1, L, R, rfl⟩
private theorem in_AR_n_tail (L R : List (ℕ × ℕ)) : IsInStackSystem (cfg_AR_n_tail L R) :=
  ⟨.AR_n_tail, L, R, rfl⟩

private theorem closes_of_plus_in {c1 c2 : Cfg (Fin 2) (Fin 6)} (h : (c1) [target_tm]⊢⁺ c2) (hin :
  IsInStackSystem c2) :
    Closes c1 := ⟨c2, h, Or.inl hin⟩

private theorem closes_of_plus_halt {c1 c2 : Cfg (Fin 2) (Fin 6)} (h : (c1) [target_tm]⊢⁺ c2)
  (hhalt : (step target_tm c2).isNone) :
    Closes c1 := ⟨c2, h, Or.inr hhalt⟩

private theorem closes_of_plus_closes {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : (c1) [target_tm]⊢⁺ c2)
  (h2 : Closes c2) :
    Closes c1 := by
  rcases h2 with ⟨c3, h23, h3⟩
  exact ⟨c3, stepPlus_trans h1 h23, h3⟩

-- 1. Immediate closure of right-moving stack modes (`AR_n_11`, `AR_n_n`, `AR_n_1`)
private theorem close_AR_n_11 (L R : List (ℕ × ℕ)) : Closes (cfg_AR_n_11 L R) := by
  have h : (cfg_AR_n_11 L R) [target_tm]⊢⁺ cfg_AR_n_n ((0, 0) :: L) R := by
    unfold cfg_AR_n_11 cfg_AR_n_n; rw [encLeft_00]; execute 4
  exact closes_of_plus_in h (in_AR_n_n ((0, 0) :: L) R)

private theorem close_AR_n_n (L R : List (ℕ × ℕ)) : Closes (cfg_AR_n_n L R) := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h : (cfg_AR_n_n L []) [target_tm]⊢⁺ cfg_DL_n_1 L [] := by
      unfold cfg_AR_n_n cfg_DL_n_1; execute 3
    exact closes_of_plus_in h (in_DL_n_1 L [])
  · have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hb with hb0 | hb1
    · have h : (cfg_AR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_AR_n_n ((0, 1) :: L) R' := by
        unfold cfg_AR_n_n; rw [encRight_mod2, hb0, encRight_00, encLeft_01]; execute 3
      exact closes_of_plus_in h (in_AR_n_n ((0, 1) :: L) R')
    · have h : (cfg_AR_n_n L ((0, b) :: R')) [target_tm]⊢⁺ cfg_AR_n_1 ((0, 1) :: L) R' := by
        unfold cfg_AR_n_n cfg_AR_n_1; rw [encRight_mod2, hb1, encRight_01, encLeft_01]; execute 3
      exact closes_of_plus_in h (in_AR_n_1 ((0, 1) :: L) R')
  · have h : (cfg_AR_n_n L ((d + 1, b) :: R')) [target_tm]⊢⁺ cfg_DL_n_1 L ((d, b) :: R') := by
      unfold cfg_AR_n_n cfg_DL_n_1; rw [encRight_succ]; execute 3
    exact closes_of_plus_in h (in_DL_n_1 L ((d, b) :: R'))

private theorem close_AR_n_1 (L R : List (ℕ × ℕ)) : Closes (cfg_AR_n_1 L R) := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h : (cfg_AR_n_1 L []) [target_tm]⊢⁺ cfg_AR_n_n ((0, 0) :: L) [] := by
      unfold cfg_AR_n_1 cfg_AR_n_n; rw [encLeft_00]; execute 6
    exact closes_of_plus_in h (in_AR_n_n ((0, 0) :: L) [])
  · have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hb with hb0 | hb1
    · have h : (cfg_AR_n_1 L ((0, b) :: R')) [target_tm]⊢⁺ cfg_AR_n_11 ((0, 0) :: L) R' := by
        unfold cfg_AR_n_1 cfg_AR_n_11; rw [encRight_mod2, hb0, encRight_00, encLeft_00]; execute 6
      exact closes_of_plus_in h (in_AR_n_11 ((0, 0) :: L) R')
    · have h : (cfg_AR_n_1 L ((0, b) :: R')) [target_tm]⊢⁺ cfg_AR_n_1 ((0, 0) :: (0,
        0) :: L) R' := by
        unfold cfg_AR_n_1; rw [encRight_mod2, hb1, encRight_01, encLeft_00, encLeft_00]; execute 10
      exact closes_of_plus_in h (in_AR_n_1 ((0, 0) :: (0, 0) :: L) R')
  · have h : (cfg_AR_n_1 L ((d + 1, b) :: R')) [target_tm]⊢⁺ cfg_AR_n_n ((0, 0) :: L) ((d,
      b) :: R') := by
      unfold cfg_AR_n_1 cfg_AR_n_n; rw [encRight_succ, encLeft_00]; execute 6
    exact closes_of_plus_in h (in_AR_n_n ((0, 0) :: L) ((d, b) :: R'))

private theorem close_AR_n_tail (L R : List (ℕ × ℕ)) : Closes (cfg_AR_n_tail L R) := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · change Closes (cfg_AR_n_n L [])
    exact close_AR_n_n L []
  · have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hb with hb0 | hb1
    · have heq : cfg_AR_n_tail L ((0, b) :: R') = cfg_AR_n_11 L R' := by
        unfold cfg_AR_n_tail cfg_AR_n_11
        rw [encRight_mod2, hb0, encRight_00]
        simp only [Turing.ListBlank.tail_cons]
      rw [heq]
      exact close_AR_n_11 L R'
    · have h : (cfg_AR_n_tail L ((0, b) :: R')) [target_tm]⊢⁺ cfg_AR_n_1 ((0, 0) :: L) R' := by
        unfold cfg_AR_n_tail cfg_AR_n_1
        rw [encRight_mod2, hb1, encRight_01, encLeft_00]
        execute 4
      exact closes_of_plus_in h (in_AR_n_1 ((0, 0) :: L) R')
  · have heq : cfg_AR_n_tail L ((d + 1, b) :: R') = cfg_AR_n_n L ((d, b) :: R') := by
      unfold cfg_AR_n_tail cfg_AR_n_n
      rw [encRight_succ]
      simp only [Turing.ListBlank.tail_cons]
    rw [heq]
    exact close_AR_n_n L ((d, b) :: R')

-- 2. Inner `encU` transducer configurations and atomic symbolic transitions
private def bval : Bool → ℕ
  | false => 0
  | true => 1

@[simp] private theorem bval_false : bval false = 0 := rfl
@[simp] private theorem bval_true : bval true = 1 := rfl

private def tok01 : Bool → Tok
  | false => .t0
  | true => .t1

private def tok23 : Bool → Tok
  | false => .t2
  | true => .t3

private def tok45 : Bool → Tok
  | false => .t4
  | true => .t5

private def opt00 : Bool → List (ℕ × ℕ) → List (ℕ × ℕ)
  | false, L => L
  | true, L => (0, 0) :: L

private def ModeAR0 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{A}}> (encU R U)

private def ModeAR1 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{A}}> ((1 : Fin 2) >> encU R U)

private def ModeAR (m : Bool) (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : Cfg (Fin 2)
  (Fin 6) :=
  match m with
  | false => ModeAR0 L U R
  | true => ModeAR1 L U R

private def cfgDL (dl : Bool) (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : Cfg (Fin 2)
  (Fin 6) :=
  match dl with
  | false => (encLeft L) <{{D}} (encU R U)
  | true => (encLeft L) <{{D}} ((1 : Fin 2) >> encU R U)

private def ModeDL (dl out : Bool) (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : Cfg (Fin
  2) (Fin 6) :=
  cfgDL dl (opt00 out L) U R

private theorem step_AR0_0 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (ModeAR0 L (.t0 :: U) R) [target_tm]⊢⁺ ModeAR0 ((0, 1) :: L) U R := by
  unfold ModeAR0; rw [encU_cons]; unfold tokBits; rw [encLeft_01]; execute 3

private theorem step_AR0_1 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (ModeAR0 L (.t1 :: U) R) [target_tm]⊢⁺ ModeAR1 ((0, 1) :: L) U R := by
  unfold ModeAR0 ModeAR1; rw [encU_cons]; unfold tokBits; rw [encLeft_01]; execute 3

private theorem step_AR0_2 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (ModeAR0 L (.t2 :: U) R) [target_tm]⊢⁺ ModeAR1 ((0, 2) :: L) U R := by
  unfold ModeAR0 ModeAR1; rw [encU_cons]; unfold tokBits; rw [encLeft_02]; execute 4

private theorem step_AR0_3 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (ModeAR0 L (.t3 :: U) R) [target_tm]⊢⁺ ModeAR0 ((0, 0) :: (0, 2) :: L) U R := by
  unfold ModeAR0; rw [encU_cons]; unfold tokBits; rw [encLeft_00, encLeft_02]; execute 8

private theorem step_AR0_4 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (ModeAR0 L (.t4 :: U) R) [target_tm]⊢⁺ ModeDL true false L (.t2 :: U) R := by
  unfold ModeAR0 ModeDL opt00 cfgDL; rw [encU_cons, encU_cons]; unfold tokBits; execute 3

private theorem step_AR0_5 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (ModeAR0 L (.t5 :: U) R) [target_tm]⊢⁺ ModeDL true false L (.t3 :: U) R := by
  unfold ModeAR0 ModeDL opt00 cfgDL; rw [encU_cons, encU_cons]; unfold tokBits; execute 3

private theorem step_AR1_0 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (ModeAR1 L (.t0 :: U) R) [target_tm]⊢⁺ ModeAR0 ((0, 0) :: (0, 0) :: L) U R := by
  unfold ModeAR1 ModeAR0; rw [encU_cons]; unfold tokBits; rw [encLeft_00, encLeft_00]; execute 10

private theorem step_AR1_1 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (ModeAR1 L (.t1 :: U) R) [target_tm]⊢⁺ ModeAR1 ((0, 0) :: (0, 0) :: L) U R := by
  unfold ModeAR1; rw [encU_cons]; unfold tokBits; rw [encLeft_00, encLeft_00]; execute 10

private theorem step_AR1_2 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (ModeAR1 L (.t2 :: U) R) [target_tm]⊢⁺ ModeAR1 ((0, 0) :: L) (.t0 :: U) R := by
  unfold ModeAR1; rw [encU_cons, encU_cons]; unfold tokBits; rw [encLeft_00]; execute 6

private theorem step_AR1_3 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (ModeAR1 L (.t3 :: U) R) [target_tm]⊢⁺ ModeAR1 ((0, 0) :: L) (.t1 :: U) R := by
  unfold ModeAR1; rw [encU_cons, encU_cons]; unfold tokBits; rw [encLeft_00]; execute 6

private theorem step_AR1_4 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (ModeAR1 L (.t4 :: U) R) [target_tm]⊢⁺ ModeAR0 ((0, 0) :: L) (.t2 :: U) R := by
  unfold ModeAR1 ModeAR0; rw [encU_cons, encU_cons]; unfold tokBits; rw [encLeft_00]; execute 6

private theorem step_AR1_5 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (ModeAR1 L (.t5 :: U) R) [target_tm]⊢⁺ ModeAR0 ((0, 0) :: L) (.t3 :: U) R := by
  unfold ModeAR1 ModeAR0; rw [encU_cons, encU_cons]; unfold tokBits; rw [encLeft_00]; execute 6

private theorem step_DL_nil (dl : Bool) (U : List Tok) (R : List (ℕ × ℕ)) :
    (cfgDL dl [] U R) [target_tm]⊢⁺ ModeAR dl [(0, 1)] U R := by
  cases dl <;> (unfold cfgDL ModeAR ModeAR0 ModeAR1; rw [encLeft_01]; execute 5)

private theorem step_DL_succ (dl : Bool) (a b : ℕ) (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ ×
  ℕ)) :
    (cfgDL dl ((a + 1, b) :: L) U R) [target_tm]⊢⁺ ModeAR dl ((0, 1) :: (a, b) :: L) U R := by
  cases dl <;> (unfold cfgDL ModeAR ModeAR0 ModeAR1; rw [encLeft_succ, encLeft_01]; execute 5)

private theorem step_DL0_01 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (cfgDL false ((0, 1) :: L) U R) [target_tm]⊢⁺ ModeAR1 ((0, 0) :: L) U R := by
  unfold cfgDL ModeAR1; rw [encLeft_01, encLeft_00]; execute 4

private theorem step_DL1_01 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (cfgDL true ((0, 1) :: L) U R) [target_tm]⊢⁺ ModeAR0 ((0, 0) :: (0, 0) :: L) U R := by
  unfold cfgDL ModeAR0; rw [encLeft_01, encLeft_00, encLeft_00]; execute 8

private theorem step_DL0_02 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (cfgDL false ((0, 2) :: L) U R) [target_tm]⊢⁺ ModeAR1 ((0, 1) :: L) U R := by
  unfold cfgDL ModeAR1; rw [encLeft_02, encLeft_01]; execute 4

private theorem step_DL1_02 (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (cfgDL true ((0, 2) :: L) U R) [target_tm]⊢⁺ ModeAR0 ((0, 0) :: (0, 1) :: L) U R := by
  unfold cfgDL ModeAR0; rw [encLeft_02, encLeft_00, encLeft_01]; execute 8

private theorem step_DL_00_00 (dl : Bool) (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (cfgDL dl ((0, 0) :: (0, 0) :: L) U R) [target_tm]⊢⁺ ModeDL true false L (tok01 dl :: U) R := by
  cases dl <;> (
    unfold ModeDL opt00 cfgDL tok01; rw [encU_cons]; unfold tokBits; rw [encLeft_00,
      encLeft_00]; execute 4)

private theorem step_DL_00_01 (dl : Bool) (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (cfgDL dl ((0, 0) :: (0,
      1) :: L) U R) [target_tm]⊢⁺ ModeDL false false L (tok23 dl :: U) R := by
  cases dl <;> (
    unfold ModeDL opt00 cfgDL tok23; rw [encU_cons]; unfold tokBits; rw [encLeft_00,
      encLeft_01]; execute 5)

private theorem step_DL_00_02 (dl : Bool) (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    (cfgDL dl ((0, 0) :: (0,
      2) :: L) U R) [target_tm]⊢⁺ ModeDL false false L (tok45 dl :: U) R := by
  cases dl <;> (
    unfold ModeDL opt00 cfgDL tok45; rw [encU_cons]; unfold tokBits; rw [encLeft_00,
      encLeft_02]; execute 6)

private theorem halt_DL_single00 (dl : Bool) (U : List Tok) (R : List (ℕ × ℕ)) :
    Closes (cfgDL dl [(0, 0)] U R) := by
  cases dl with
  | false =>
    have h : (cfgDL false [(0, 0)] U R) [target_tm]⊢⁺
        ⟨some C, ⟨0, default, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encU R U⟩⟩ := by
      unfold cfgDL; rw [encLeft_00]; execute 3
    exact closes_of_plus_halt h rfl
  | true =>
    have h : (cfgDL true [(0, 0)] U R) [target_tm]⊢⁺
        ⟨some C,
          ⟨0, default, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encU R U⟩⟩ := by
      unfold cfgDL; rw [encLeft_00]; execute 3
    exact closes_of_plus_halt h rfl

private theorem halt_DL_00_succ (dl : Bool) (a' b' : ℕ) (L'' : List (ℕ × ℕ)) (U : List Tok) (R :
  List (ℕ × ℕ)) :
    Closes (cfgDL dl ((0, 0) :: (a' + 1, b') :: L'') U R) := by
  cases dl with
  | false =>
    have h : (cfgDL false ((0, 0) :: (a' + 1, b') :: L'') U R) [target_tm]⊢⁺
        ⟨some C,
          ⟨0, (0 : Fin 2) >> encLeft ((a', b') :: L''),
            (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encU R U⟩⟩ := by
      unfold cfgDL; rw [encLeft_00, encLeft_succ]; execute 3
    exact closes_of_plus_halt h rfl
  | true =>
    have h : (cfgDL true ((0, 0) :: (a' + 1, b') :: L'') U R) [target_tm]⊢⁺
        ⟨some C,
          ⟨0, (0 : Fin 2) >> encLeft ((a', b') :: L''),
            (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encU R U⟩⟩ := by
      unfold cfgDL; rw [encLeft_00, encLeft_succ]; execute 3
    exact closes_of_plus_halt h rfl

-- 3. Linear `min`-capped integer Lyapunov measure (`capW`) & inner combinator calculus
private def wU : Tok → ℕ
  | .t0 => 3
  | .t1 => 4
  | .t2 => 5
  | .t3 => 6
  | .t4 => 6
  | .t5 => 7

private def eU : Tok → ℕ
  | .t0 => 0
  | .t1 => 1
  | .t2 => 2
  | .t3 => 3
  | .t4 => 3
  | .t5 => 4

private def weightU : List Tok → ℕ
  | [] => 0
  | u :: U => wU u + weightU U

private def sumEU : List Tok → ℕ
  | [] => 0
  | u :: U => eU u + sumEU U

private def capW : List Tok → ℕ
  | [] => 0
  | .t0 :: U => min (3 + capW U) (6 * sumEU U)
  | .t1 :: U => 4 + capW U
  | .t2 :: U => 5 + capW U
  | .t3 :: U => 6 + capW U
  | .t4 :: U => 6 + capW U
  | .t5 :: U => 7 + capW U

private theorem capW_le : ∀ U : List Tok, capW U ≤ 6 * sumEU U
  | [] => by simp [capW, sumEU]
  | u :: U => by
    have := capW_le U
    cases u <;> (simp only [capW, sumEU, eU]; omega)

private theorem bval_le_one (b : Bool) : bval b ≤ 1 := by
  cases b <;> decide

private def headGe2 : List Tok → Prop
  | .t2 :: _ => True
  | .t3 :: _ => True
  | .t4 :: _ => True
  | .t5 :: _ => True
  | _ => False

private def GoodExit (dl out : Bool) (r : List Tok) (W C Emax : ℕ) : Prop :=
  bval dl + 2 * bval out + weightU r = W ∧
  bval dl + 2 * bval out + capW r = C ∧
  capW r + 10 ≤ 3 * bval dl + 6 * sumEU r ∧
  bval dl + 2 * bval out + sumEU r ≤ Emax ∧
  (dl = false ∧ out = false → headGe2 r)

private def InnerExit (c₀ : Cfg (Fin 2) (Fin 6)) (L R : List (ℕ × ℕ)) (W C Emax : ℕ) : Prop :=
  Closes c₀ ∨
  ∃ (dl out : Bool) (r : List Tok),
    ((c₀) [target_tm]⊢⁺ ModeDL dl out L r R) ∧
    GoodExit dl out r W C Emax

private theorem innerExit_of_plus {c₁ c₂ : Cfg (Fin 2) (Fin 6)} {L R : List (ℕ × ℕ)} {W C Emax : ℕ}
    (h12 : (c₁) [target_tm]⊢⁺ c₂) (h2 : InnerExit c₂ L R W C Emax) :
    InnerExit c₁ L R W C Emax := by
  rcases h2 with hcl | ⟨dl, out, r, h23, hgood⟩
  · exact Or.inl (closes_of_plus_closes h12 hcl)
  · exact Or.inr ⟨dl, out, r, stepPlus_trans h12 h23, hgood⟩

private theorem innerExit_weaken {c₀ : Cfg (Fin 2) (Fin 6)} {L R : List (ℕ × ℕ)}
    {W₁ C₁ E₁ W₂ C₂ E₂ : ℕ}
    (h : InnerExit c₀ L R W₁ C₁ E₁) (hW : W₁ = W₂) (hC : C₁ = C₂) (hE : E₁ ≤ E₂) :
    InnerExit c₀ L R W₂ C₂ E₂ := by
  subst hW; subst hC
  rcases h with hcl | ⟨dl, out, r, hstep, hw, hc, hsl, he, hhd⟩
  · exact Or.inl hcl
  · exact Or.inr ⟨dl, out, r, hstep, hw, hc, hsl, le_trans he hE, hhd⟩

private theorem capW_zero_of_goodExit {dl out : Bool} {r U' : List Tok} {W : ℕ}
    (hg : GoodExit dl out r W (capW U') (sumEU U')) :
    capW (.t0 :: U') = 3 + capW U' := by
  have := bval_le_one dl
  have := bval_le_one out
  rcases hg with ⟨_, hC, hsl, hE, _⟩
  simp only [capW]
  omega

private theorem step_00_false {c₀ : Cfg (Fin 2) (Fin 6)} {dl : Bool} {L R : List (ℕ × ℕ)}
    {r : List Tok} {W C Emax : ℕ}
    (hstep : (c₀) [target_tm]⊢⁺ ModeDL dl false ((0, 0) :: L) r R)
    (hg : GoodExit dl false r W C Emax) :
    ((c₀) [target_tm]⊢⁺ ModeDL dl true L r R) ∧
    GoodExit dl true r (W + 2) (C + 2) (Emax + 2) ∧
    bval dl + 2 * bval true + sumEU r = (bval dl + 2 * bval false + sumEU r) + 2 := by
  rcases hg with ⟨hw, hc, hsl, he, _⟩
  refine ⟨hstep, ⟨?_, ?_, hsl, ?_, ?_⟩, ?_⟩
  · simp only [bval] at hw ⊢; omega
  · simp only [bval] at hc ⊢; omega
  · simp only [bval] at he ⊢; omega
  · rintro ⟨_, hfalse⟩; cases hfalse
  · simp only [bval]; omega

private theorem step_00_true {c₀ : Cfg (Fin 2) (Fin 6)} {dl : Bool} {L R : List (ℕ × ℕ)}
    {r : List Tok} {W C Emax : ℕ}
    (hstep : (c₀) [target_tm]⊢⁺ ModeDL dl true ((0, 0) :: L) r R)
    (hg : GoodExit dl true r W C Emax) :
    ((c₀) [target_tm]⊢⁺ ModeDL true false L (tok01 dl :: r) R) ∧
    GoodExit true false (tok01 dl :: r) (W + 2) (C + 2) (Emax - 1) ∧
    (bval true + 2 * bval false + sumEU (tok01 dl :: r)) + 1 = bval dl + 2 * bval true + sumEU r :=
      by
  rcases hg with ⟨hw, hc, hsl, he, _⟩
  have hstep' : (c₀) [target_tm]⊢⁺ ModeDL true false L (tok01 dl :: r) R :=
    stepPlus_trans hstep (step_DL_00_00 dl L r R)
  refine ⟨hstep', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · cases dl <;> (simp only [bval, tok01, weightU, wU] at hw ⊢; omega)
  · cases dl <;> (simp only [bval, tok01, capW] at hc hsl ⊢; omega)
  · cases dl <;> (simp only [bval, tok01, capW, sumEU, eU] at hsl ⊢; omega)
  · cases dl <;> (simp only [bval, tok01, sumEU, eU] at he ⊢; omega)
  · rintro ⟨hfalse, _⟩; cases hfalse
  · cases dl <;> (simp only [bval, tok01, sumEU, eU]; omega)

private theorem chain_00 {c₀ : Cfg (Fin 2) (Fin 6)} {L R : List (ℕ × ℕ)} {W C Emax : ℕ}
    (h : InnerExit c₀ ((0, 0) :: L) R W C Emax) :
    InnerExit c₀ L R (W + 2) (C + 2) (Emax + 2) := by
  rcases h with hcl | ⟨dl, out, r, hstep, hg⟩
  · exact Or.inl hcl
  · cases out with
    | false =>
      obtain ⟨hs, hg', _⟩ := step_00_false hstep hg
      exact Or.inr ⟨dl, true, r, hs, hg'⟩
    | true =>
      obtain ⟨hs, hg', _⟩ := step_00_true hstep hg
      exact innerExit_weaken (Or.inr ⟨true, false, tok01 dl :: r, hs, hg'⟩) rfl rfl (by omega)

private theorem chain_00_twice {c₀ : Cfg (Fin 2) (Fin 6)} {L R : List (ℕ × ℕ)} {W C Emax : ℕ}
    (h : InnerExit c₀ ((0, 0) :: (0, 0) :: L) R W C Emax) :
    InnerExit c₀ L R (W + 4) (C + 4) (Emax + 1) := by
  rcases h with hcl | ⟨dl, out, r, hstep, hg⟩
  · exact Or.inl hcl
  · cases out with
    | false =>
      obtain ⟨hs1, hg1, _⟩ := step_00_false hstep hg
      obtain ⟨hs2, hg2, _⟩ := step_00_true hs1 hg1
      exact innerExit_weaken (Or.inr ⟨true, false, tok01 dl :: r, hs2, hg2⟩)
        (by omega) (by omega) (by omega)
    | true =>
      obtain ⟨hs1, hg1, heq1⟩ := step_00_true hstep hg
      have : 1 ≤ Emax := by
        have h0 := hg.2.2.2.1; rw [← heq1] at h0; omega
      obtain ⟨hs2, hg2, _⟩ := step_00_false hs1 hg1
      exact innerExit_weaken (Or.inr ⟨true, true, tok01 dl :: r, hs2, hg2⟩)
        (by omega) (by omega) (by omega)

private def InnerIH (n : ℕ) : Prop :=
  ∀ U : List Tok, weightU U ≤ n →
    ∀ L R : List (ℕ × ℕ),
      InnerExit (ModeAR0 L U R) L R (weightU U) (capW U) (sumEU U) ∧
      InnerExit (ModeAR1 L U R) L R (1 + weightU U) (1 + capW U) (1 + sumEU U) ∧
      (headGe2 U →
        InnerExit (ModeAR1 ((0, 0) :: L) U R) L R (3 + weightU U) (3 + capW U) (sumEU U))

private theorem chain_01 {c₀ : Cfg (Fin 2) (Fin 6)} {L R : List (ℕ × ℕ)} {W C Emax : ℕ}
    (hIH : ∀ k, k ≤ W → InnerIH k)
    (h : InnerExit c₀ ((0, 1) :: L) R W C Emax) :
    InnerExit c₀ L R (W + 3) (C + 3) Emax := by
  rcases h with hcl | ⟨dl, out, r, hstep, hg⟩
  · exact Or.inl hcl
  · rcases out with _ | _
    · rcases dl with _ | _
      · have hhd := hg.2.2.2.2 ⟨rfl, rfl⟩
        rcases hg with ⟨hw, hc, _, he, _⟩
        simp only [bval_false, Nat.zero_add, Nat.mul_zero] at hw hc he
        have hs1 : (c₀) [target_tm]⊢⁺ ModeAR1 ((0, 0) :: L) r R :=
          stepPlus_trans hstep (step_DL0_01 L r R)
        have hsub := (hIH W le_rfl r (by omega) L R).2.2 hhd
        exact innerExit_weaken (innerExit_of_plus hs1 hsub) (by omega) (by omega) he
      · rcases hg with ⟨hw, hc, _, he, _⟩
        simp only [bval_false, bval_true, Nat.mul_zero, Nat.add_zero] at hw hc he
        have hs1 : (c₀) [target_tm]⊢⁺ ModeAR0 ((0, 0) :: (0, 0) :: L) r R :=
          stepPlus_trans hstep (step_DL1_01 L r R)
        have hsub := (hIH (weightU r) (by omega) r le_rfl ((0, 0) :: (0, 0) :: L) R).1
        have hsub2 := chain_00_twice (innerExit_of_plus hs1 hsub)
        exact innerExit_weaken hsub2 (by omega) (by omega) (by omega)
    · rcases hg with ⟨hw, hc, hsl, he, _⟩
      have hs1 : (c₀) [target_tm]⊢⁺ ModeDL false false L (tok23 dl :: r) R :=
        stepPlus_trans hstep (step_DL_00_01 dl L r R)
      refine Or.inr ⟨false, false, tok23 dl :: r, hs1, ?_, ?_, ?_, ?_, ?_⟩
      · cases dl <;> (simp only [bval, tok23, weightU, wU] at hw ⊢; omega)
      · cases dl <;> (simp only [bval, tok23, capW] at hc ⊢; omega)
      · cases dl <;> (simp only [bval, tok23, capW, sumEU, eU] at hsl ⊢; omega)
      · cases dl <;> (simp only [bval, tok23, sumEU, eU] at he ⊢; omega)
      · intro _; cases dl <;> trivial

private theorem chain_02 {c₀ : Cfg (Fin 2) (Fin 6)} {L R : List (ℕ × ℕ)} {W C Emax : ℕ}
    (hIH : ∀ k, k ≤ W + 1 → InnerIH k)
    (h : InnerExit c₀ ((0, 2) :: L) R W C Emax) :
    InnerExit c₀ L R (W + 4) (C + 4) (Emax + 1) := by
  rcases h with hcl | ⟨dl, out, r, hstep, hg⟩
  · exact Or.inl hcl
  · rcases out with _ | _
    · rcases dl with _ | _
      · rcases hg with ⟨hw, hc, _, he, _⟩
        simp only [bval_false, Nat.zero_add, Nat.mul_zero] at hw hc he
        have hs1 : (c₀) [target_tm]⊢⁺ ModeAR1 ((0, 1) :: L) r R :=
          stepPlus_trans hstep (step_DL0_02 L r R)
        have hsub := (hIH W (by omega) r (by omega) ((0, 1) :: L) R).2.1
        have hsub2 := chain_01 (fun k hk => hIH k (by omega)) (innerExit_of_plus hs1 hsub)
        exact innerExit_weaken hsub2 (by omega) (by omega) (by omega)
      · rcases hg with ⟨hw, hc, _, he, _⟩
        simp only [bval_false, bval_true, Nat.mul_zero, Nat.add_zero] at hw hc he
        have hs1 : (c₀) [target_tm]⊢⁺ ModeAR0 ((0, 0) :: (0, 1) :: L) r R :=
          stepPlus_trans hstep (step_DL1_02 L r R)
        have hsub := (hIH (weightU r) (by omega) r le_rfl ((0, 0) :: (0, 1) :: L) R).1
        have hsub1 := chain_00 (innerExit_of_plus hs1 hsub)
        have hsub2 := chain_01 (fun k hk => hIH k (by omega)) hsub1
        exact innerExit_weaken hsub2 (by omega) (by omega) (by omega)
    · rcases hg with ⟨hw, hc, hsl, he, _⟩
      have hs1 : (c₀) [target_tm]⊢⁺ ModeDL false false L (tok45 dl :: r) R :=
        stepPlus_trans hstep (step_DL_00_02 dl L r R)
      refine Or.inr ⟨false, false, tok45 dl :: r, hs1, ?_, ?_, ?_, ?_, ?_⟩
      · cases dl <;> (simp only [bval, tok45, weightU, wU] at hw ⊢; omega)
      · cases dl <;> (simp only [bval, tok45, capW] at hc ⊢; omega)
      · cases dl <;> (simp only [bval, tok45, capW, sumEU, eU] at hsl ⊢; omega)
      · cases dl <;> (simp only [bval, tok45, sumEU, eU] at he ⊢; omega)
      · intro _; cases dl <;> trivial

private theorem chain_02_after_00 {c₀ : Cfg (Fin 2) (Fin 6)} {L R : List (ℕ × ℕ)} {W C Emax : ℕ}
    (hIH : ∀ k, k ≤ W + 3 → InnerIH k)
    (h : InnerExit c₀ ((0, 0) :: (0, 2) :: L) R W C Emax) :
    InnerExit c₀ L R (W + 6) (C + 6) (Emax + 3) := by
  rcases h with hcl | ⟨dl, out, r, hstep, hg⟩
  · exact Or.inl hcl
  · cases out with
    | false =>
      obtain ⟨hs1, hg1, _⟩ := step_00_false hstep hg
      have hsub := chain_02 (fun k hk => hIH k (by omega)) (Or.inr ⟨dl, true, r, hs1, hg1⟩)
      exact innerExit_weaken hsub (by omega) (by omega) (by omega)
    | true =>
      obtain ⟨hs1, hg1, heq1⟩ := step_00_true hstep hg
      have : 1 ≤ Emax := by
        have h0 := hg.2.2.2.1; rw [← heq1] at h0; omega
      have hsub := chain_02 (fun k hk => hIH k
        (by omega)) (Or.inr ⟨true, false, tok01 dl :: r, hs1, hg1⟩)
      exact innerExit_weaken hsub (by omega) (by omega) (by omega)

private theorem run_inner (n : ℕ) : InnerIH n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hUn L R
    match U with
    | [] =>
      refine ⟨Or.inl (close_AR_n_n L R), Or.inl (close_AR_n_1 L R), ?_⟩
      intro h; cases h
    | u :: U' =>
      have hW' : weightU U' < n := by
        cases u <;> (simp only [weightU, wU] at hUn; omega)
      refine ⟨?_, ?_, ?_⟩
      · -- 1st conjunct: `ModeAR0 L (u :: U') R`
        cases u with
        | t0 =>
          simp only [weightU, wU] at hUn
          have hsub := (ih (weightU U') hW' U' le_rfl ((0, 1) :: L) R).1
          rcases hsub with hcl | ⟨dl1, out1, r1, hs1, hg1⟩
          · exact Or.inl (closes_of_plus_closes (step_AR0_0 L U' R) hcl)
          · have hcap0 := capW_zero_of_goodExit hg1
            have hres := chain_01 (fun k hk => ih k (by omega))
              (innerExit_of_plus (step_AR0_0 L U' R) (Or.inr ⟨dl1, out1, r1, hs1, hg1⟩))
            exact innerExit_weaken hres
              (by simp only [weightU, wU]; omega)
              (by rw [hcap0]; omega)
              (by simp only [sumEU, eU]; omega)
        | t1 =>
          simp only [weightU, wU] at hUn
          have hsub := (ih (weightU U') hW' U' le_rfl ((0, 1) :: L) R).2.1
          have hres := chain_01 (fun k hk => ih k (by omega))
            (innerExit_of_plus (step_AR0_1 L U' R) hsub)
          exact innerExit_weaken hres
            (by simp only [weightU, wU]; omega)
            (by simp only [capW]; omega)
            (by simp only [sumEU, eU]; omega)
        | t2 =>
          simp only [weightU, wU] at hUn
          have hsub := (ih (weightU U') hW' U' le_rfl ((0, 2) :: L) R).2.1
          have hres := chain_02 (fun k hk => ih k (by omega))
            (innerExit_of_plus (step_AR0_2 L U' R) hsub)
          exact innerExit_weaken hres
            (by simp only [weightU, wU]; omega)
            (by simp only [capW]; omega)
            (by simp only [sumEU, eU]; omega)
        | t3 =>
          simp only [weightU, wU] at hUn
          have hsub := (ih (weightU U') hW' U' le_rfl ((0, 0) :: (0, 2) :: L) R).1
          have hres := chain_02_after_00 (fun k hk => ih k (by omega))
            (innerExit_of_plus (step_AR0_3 L U' R) hsub)
          exact innerExit_weaken hres
            (by simp only [weightU, wU]; omega)
            (by simp only [capW]; omega)
            (by simp only [sumEU, eU]; omega)
        | t4 =>
          have := capW_le U'
          refine Or.inr ⟨true, false, .t2 :: U', step_AR0_4 L U' R, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [bval, weightU, wU]; omega
          · simp only [bval, capW]; omega
          · simp only [bval, capW, sumEU, eU]; omega
          · simp only [bval, sumEU, eU]; omega
          · rintro ⟨hf, _⟩; cases hf
        | t5 =>
          have := capW_le U'
          refine Or.inr ⟨true, false, .t3 :: U', step_AR0_5 L U' R, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [bval, weightU, wU]; omega
          · simp only [bval, capW]; omega
          · simp only [bval, capW, sumEU, eU]; omega
          · simp only [bval, sumEU, eU]; omega
          · rintro ⟨hf, _⟩; cases hf
      · -- 2nd conjunct: `ModeAR1 L (u :: U') R`
        cases u with
        | t0 =>
          have hsub := (ih (weightU U') hW' U' le_rfl ((0, 0) :: (0, 0) :: L) R).1
          rcases hsub with hcl | ⟨dl1, out1, r1, hs1, hg1⟩
          · exact Or.inl (closes_of_plus_closes (step_AR1_0 L U' R) hcl)
          · have hcap0 := capW_zero_of_goodExit hg1
            have hres := chain_00_twice
              (innerExit_of_plus (step_AR1_0 L U' R) (Or.inr ⟨dl1, out1, r1, hs1, hg1⟩))
            exact innerExit_weaken hres
              (by simp only [weightU, wU]; omega)
              (by rw [hcap0]; omega)
              (by simp only [sumEU, eU]; omega)
        | t1 =>
          have hsub := (ih (weightU U') hW' U' le_rfl ((0, 0) :: (0, 0) :: L) R).2.1
          have hres := chain_00_twice (innerExit_of_plus (step_AR1_1 L U' R) hsub)
          exact innerExit_weaken hres
            (by simp only [weightU, wU]; omega)
            (by simp only [capW]; omega)
            (by simp only [sumEU, eU]; omega)
        | t2 =>
          have hs16 := stepPlus_trans (step_AR1_2 L U' R) (step_AR1_0 ((0, 0) :: L) U' R)
          have hsub := (ih (weightU U') hW' U' le_rfl ((0, 0) :: (0, 0) :: (0, 0) :: L) R).1
          have hres := chain_00 (chain_00_twice (innerExit_of_plus hs16 hsub))
          exact innerExit_weaken hres
            (by simp only [weightU, wU]; omega)
            (by simp only [capW]; omega)
            (by simp only [sumEU, eU]; omega)
        | t3 =>
          have hs16 := stepPlus_trans (step_AR1_3 L U' R) (step_AR1_1 ((0, 0) :: L) U' R)
          have hsub := (ih (weightU U') hW' U' le_rfl ((0, 0) :: (0, 0) :: (0, 0) :: L) R).2.1
          have hres := chain_00 (chain_00_twice (innerExit_of_plus hs16 hsub))
          exact innerExit_weaken hres
            (by simp only [weightU, wU]; omega)
            (by simp only [capW]; omega)
            (by simp only [sumEU, eU]; omega)
        | t4 =>
          simp only [weightU, wU] at hUn
          have hsub := (ih (weightU (.t2 :: U'))
            (by simp only [weightU, wU]; omega) (.t2 :: U') le_rfl ((0, 0) :: L) R).1
          have hres := chain_00 (innerExit_of_plus (step_AR1_4 L U' R) hsub)
          exact innerExit_weaken hres
            (by simp only [weightU, wU]; omega)
            (by simp only [capW]; omega)
            (by simp only [sumEU, eU]; omega)
        | t5 =>
          simp only [weightU, wU] at hUn
          have hsub := (ih (weightU (.t3 :: U'))
            (by simp only [weightU, wU]; omega) (.t3 :: U') le_rfl ((0, 0) :: L) R).1
          have hres := chain_00 (innerExit_of_plus (step_AR1_5 L U' R) hsub)
          exact innerExit_weaken hres
            (by simp only [weightU, wU]; omega)
            (by simp only [capW]; omega)
            (by simp only [sumEU, eU]; omega)
      · -- 3rd conjunct: `ModeAR1 ((0, 0) :: L) (u :: U') R` for `headGe2 (u :: U')`
        cases u with
        | t0 => intro h; cases h
        | t1 => intro h; cases h
        | t2 =>
          intro _
          have hs16 := stepPlus_trans (step_AR1_2 ((0, 0) :: L) U' R) (step_AR1_0 ((0, 0) :: (0,
            0) :: L) U' R)
          have hsub := (ih (weightU U') hW' U' le_rfl ((0, 0) :: (0, 0) :: (0, 0) :: (0,
            0) :: L) R).1
          have hres := chain_00_twice (chain_00_twice (innerExit_of_plus hs16 hsub))
          exact innerExit_weaken hres
            (by simp only [weightU, wU]; omega)
            (by simp only [capW]; omega)
            (by simp only [sumEU, eU]; omega)
        | t3 =>
          intro _
          have hs16 := stepPlus_trans (step_AR1_3 ((0, 0) :: L) U' R) (step_AR1_1 ((0, 0) :: (0,
            0) :: L) U' R)
          have hsub := (ih (weightU U') hW' U' le_rfl ((0, 0) :: (0, 0) :: (0, 0) :: (0,
            0) :: L) R).2.1
          have hres := chain_00_twice (chain_00_twice (innerExit_of_plus hs16 hsub))
          exact innerExit_weaken hres
            (by simp only [weightU, wU]; omega)
            (by simp only [capW]; omega)
            (by simp only [sumEU, eU]; omega)
        | t4 =>
          intro _
          simp only [weightU, wU] at hUn
          have hsub := (ih (weightU (.t2 :: U'))
            (by simp only [weightU, wU]; omega) (.t2 :: U') le_rfl ((0, 0) :: (0, 0) :: L) R).1
          have hres := chain_00_twice (innerExit_of_plus (step_AR1_4 ((0, 0) :: L) U' R) hsub)
          exact innerExit_weaken hres
            (by simp only [weightU, wU]; omega)
            (by simp only [capW]; omega)
            (by simp only [sumEU, eU]; omega)
        | t5 =>
          intro _
          simp only [weightU, wU] at hUn
          have hsub := (ih (weightU (.t3 :: U'))
            (by simp only [weightU, wU]; omega) (.t3 :: U') le_rfl ((0, 0) :: (0, 0) :: L) R).1
          have hres := chain_00_twice (innerExit_of_plus (step_AR1_5 ((0, 0) :: L) U' R) hsub)
          exact innerExit_weaken hres
            (by simp only [weightU, wU]; omega)
            (by simp only [capW]; omega)
            (by simp only [sumEU, eU]; omega)

-- 4. Closure of `cfgDL` at empty left stack (`nilMeasure`) and arbitrary left stack (`leftMeasure`)
private theorem run_AR_any (m : Bool) (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) :
    InnerExit (ModeAR m L U R) L R (bval m + weightU U) (bval m + capW U) (bval m + sumEU U) := by
  cases m with
  | false =>
    exact innerExit_weaken ((run_inner (weightU U) U le_rfl L R).1)
      (by simp) (by simp) (by simp)
  | true =>
    exact (run_inner (weightU U) U le_rfl L R).2.1

private def nilMeasure (dl : Bool) (U : List Tok) : ℕ :=
  7 * (bval dl + sumEU U) - (bval dl + capW U)

private theorem close_DL_nil_aux (M : ℕ) :
    ∀ (dl : Bool) (U : List Tok) (R : List (ℕ × ℕ)),
      nilMeasure dl U ≤ M → Closes (cfgDL dl [] U R) := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro dl U R hM
    have h1 := step_DL_nil dl U R
    have h2 := run_AR_any dl [(0, 1)] U R
    have h3 := chain_01 (fun k _ => run_inner k) (innerExit_of_plus h1 h2)
    rcases h3 with hcl | ⟨dl', out', r', hstep, _, hc, _, he, _⟩
    · exact hcl
    · cases out' with
      | true =>
        exact closes_of_plus_closes hstep (halt_DL_single00 dl' r' R)
      | false =>
        have := capW_le U
        have := capW_le r'
        simp only [bval_false, Nat.mul_zero, Nat.add_zero] at hc he
        have hlt : nilMeasure dl' r' < M := by
          unfold nilMeasure at hM ⊢
          omega
        exact closes_of_plus_closes hstep (ih (nilMeasure dl' r') hlt dl' r' R le_rfl)

private theorem cfgDL_mod3 (dl : Bool) (a b : ℕ) (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ ×
  ℕ)) :
    cfgDL dl ((a, b) :: L) U R = cfgDL dl ((a, b % 3) :: L) U R := by
  cases dl <;> (dsimp only [cfgDL]; rw [encLeft_mod3])

private def leftMeasure : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, _) :: L => (a + 1) + leftMeasure L

private theorem close_DL_00_cons {L₁ : List (ℕ × ℕ)}
    (hrec : ∀ k, k < leftMeasure L₁ → ∀ (dl : Bool) (L₂ : List (ℕ × ℕ)), leftMeasure L₂ ≤ k →
      ∀ (U₂ : List Tok) (R₂ : List (ℕ × ℕ)), Closes (cfgDL dl L₂ U₂ R₂))
    (dl : Bool) (U : List Tok) (R : List (ℕ × ℕ)) :
    Closes (cfgDL dl ((0, 0) :: L₁) U R) := by
  rcases L₁ with _ | ⟨⟨_ | a', b'⟩, L''⟩
  · exact halt_DL_single00 dl U R
  · have hmod' : cfgDL dl ((0, 0) :: (0, b') :: L'') U R =
        cfgDL dl ((0, 0) :: (0, b' % 3) :: L'') U R := by
      cases dl <;> (dsimp only [cfgDL]; rw [encLeft_00, encLeft_00, encLeft_mod3 0 b' L''])
    rw [hmod']
    have hlt : leftMeasure L'' < leftMeasure ((0, b') :: L'') := by
      simp only [leftMeasure]; omega
    have hb' : b' % 3 = 0 ∨ b' % 3 = 1 ∨ b' % 3 = 2 := by omega
    rcases hb' with hb'0 | hb'1 | hb'2
    · rw [hb'0]
      exact closes_of_plus_closes (step_DL_00_00 dl L'' U R)
        (hrec (leftMeasure L'') hlt true L'' le_rfl (tok01 dl :: U) R)
    · rw [hb'1]
      exact closes_of_plus_closes (step_DL_00_01 dl L'' U R)
        (hrec (leftMeasure L'') hlt false L'' le_rfl (tok23 dl :: U) R)
    · rw [hb'2]
      exact closes_of_plus_closes (step_DL_00_02 dl L'' U R)
        (hrec (leftMeasure L'') hlt false L'' le_rfl (tok45 dl :: U) R)
  · exact halt_DL_00_succ dl a' b' L'' U R

private theorem finish_DL_exit {c₀ : Cfg (Fin 2) (Fin 6)} {L₁ R : List (ℕ × ℕ)} {W C Emax n : ℕ}
    (hlt : leftMeasure L₁ < n)
    (ih : ∀ k, k < n → ∀ (dl : Bool) (L₂ : List (ℕ × ℕ)), leftMeasure L₂ ≤ k →
      ∀ (U₂ : List Tok) (R₂ : List (ℕ × ℕ)), Closes (cfgDL dl L₂ U₂ R₂))
    (hex : InnerExit c₀ L₁ R W C Emax) :
    Closes c₀ := by
  rcases hex with hcl | ⟨dl', out', r', hstep, _⟩
  · exact hcl
  · cases out' with
    | false =>
      exact closes_of_plus_closes hstep (ih (leftMeasure L₁) hlt dl' L₁ le_rfl r' R)
    | true =>
      exact closes_of_plus_closes hstep
        (close_DL_00_cons (fun k hk => ih k (by omega)) dl' r' R)

private theorem close_DL_len (n : ℕ) :
    ∀ (dl : Bool) (L : List (ℕ × ℕ)), leftMeasure L ≤ n →
      ∀ (U : List Tok) (R : List (ℕ × ℕ)), Closes (cfgDL dl L U R) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro dl L hlen U R
    rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
    · exact close_DL_nil_aux (nilMeasure dl U) dl U R le_rfl
    · simp only [leftMeasure] at hlen
      have hlt : leftMeasure L' < n := by omega
      rw [cfgDL_mod3]
      have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hb with hb0 | hb1 | hb2
      · rw [hb0]
        exact close_DL_00_cons (fun k hk => ih k (by omega)) dl U R
      · rw [hb1]
        cases dl with
        | false =>
          have h1 := step_DL0_01 L' U R
          have h2 := (run_inner (weightU U) U le_rfl ((0, 0) :: L') R).2.1
          exact finish_DL_exit hlt ih (chain_00 (innerExit_of_plus h1 h2))
        | true =>
          have h1 := step_DL1_01 L' U R
          have h2 := (run_inner (weightU U) U le_rfl ((0, 0) :: (0, 0) :: L') R).1
          exact finish_DL_exit hlt ih (chain_00_twice (innerExit_of_plus h1 h2))
      · rw [hb2]
        cases dl with
        | false =>
          have h1 := step_DL0_02 L' U R
          have h2 := (run_inner (weightU U) U le_rfl ((0, 1) :: L') R).2.1
          have h3 := chain_01 (fun k _ => run_inner k) (innerExit_of_plus h1 h2)
          exact finish_DL_exit hlt ih h3
        | true =>
          have h1 := step_DL1_02 L' U R
          have h2 := (run_inner (weightU U) U le_rfl ((0, 0) :: (0, 1) :: L') R).1
          have h3 := chain_01 (fun k _ => run_inner k) (chain_00 (innerExit_of_plus h1 h2))
          exact finish_DL_exit hlt ih h3
    · simp only [leftMeasure] at hlen
      have hlt : leftMeasure ((a, b) :: L') < n := by simp only [leftMeasure]; omega
      have h1 := step_DL_succ dl a b L' U R
      have h2 := run_AR_any dl ((0, 1) :: (a, b) :: L') U R
      have h3 := chain_01 (fun k _ => run_inner k) (innerExit_of_plus h1 h2)
      exact finish_DL_exit hlt ih h3

private theorem close_DL_n_n (L R : List (ℕ × ℕ)) : Closes (cfg_DL_n_n L R) :=
  close_DL_len (leftMeasure L) false L le_rfl [] R

private theorem close_DL_n_1 (L R : List (ℕ × ℕ)) : Closes (cfg_DL_n_1 L R) :=
  close_DL_len (leftMeasure L) true L le_rfl [] R

-- 5. Stack System Closure and Audit Obligations
private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', ((cfg) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | AR_n_n => exact close_AR_n_n L R
  | AR_n_1 => exact close_AR_n_1 L R
  | AR_n_11 => exact close_AR_n_11 L R
  | DL_n_n => exact close_DL_n_n L R
  | DL_n_1 => exact close_DL_n_1 L R
  | AR_n_tail => exact close_AR_n_tail L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ((init []) [target_tm]⊢⁺ evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧
      (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.AR_n_tail, [(0, 0), (0, 0), (0, 0), (0, 0)], [(1, 1), (0, 1)], ?_, by decide,
    ⟨(1, 1), by simp, by decide⟩⟩
  rw [init_nil]
  dsimp only [evalStackCfg, cfg_AR_n_tail]
  execute 149

private theorem audit_block_encoding :
    ∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ a b L, encLeft ((a, b) :: L) =
        ListBlank.append (([(0 : Fin 2)] : List (Fin 2)) ^ (strideL * a + offsetL))
          (ListBlank.append
            (([(1 : Fin 2)] : List (Fin 2)) ^ (stackSepLen (n := 1) sepL maxSepL b))
            (encLeft L))) ∧
      (∀ d b R, encRight ((d, b) :: R) =
        ListBlank.append (([(0 : Fin 2)] : List (Fin 2)) ^ (strideR * d + offsetR))
          (ListBlank.append
            (([(1 : Fin 2)] : List (Fin 2)) ^ (stackSepLen (n := 1) sepR maxSepR b))
            (encRight R))) := by
  refine ⟨3, 1, 1, 3, 1, 1, 2, 2,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.AR_n_n, .AR_n_1, .AR_n_11, .DL_n_n, .DL_n_1, .AR_n_tail], by decide, ?_⟩
  intro m; cases m <;> decide

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | AR_n_n => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | AR_n_1 => exact ⟨A, .id [], .id [1], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | AR_n_11 => exact ⟨A, .id [], .id [1, 1], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | DL_n_n => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | DL_n_1 => exact ⟨D, .id [], .id [1], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | AR_n_tail => exact ⟨A, .id [], .tail [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩

-- ============================================================================
-- Multi-Step Contractions, Non-Halting Mode Closures, and ValidStack706 Shield
-- ============================================================================

private theorem replicate_append_cons {α : Type*} (k : ℕ) (x : α) (L : List α) :
    List.replicate k x ++ (x :: L) = x :: (List.replicate k x ++ L) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private theorem AR_n_n_drain_00_steps (k : ℕ) :
    ∀ (L R : List (ℕ × ℕ)),
      (cfg_AR_n_n L (List.replicate k (0, 0) ++ R)) [target_tm]⊢*
        cfg_AR_n_n (List.replicate k (0, 1) ++ L) R := by
  induction k with
  | zero =>
    intro L R
    exact ⟨0, rfl⟩
  | succ k ih =>
    intro L R
    simp only [List.replicate_succ, List.cons_append]
    have h1 : (cfg_AR_n_n L ((0, 0) :: (List.replicate k (0, 0) ++ R))) [target_tm]⊢⁺
        cfg_AR_n_n ((0, 1) :: L) (List.replicate k (0, 0) ++ R) := by
      unfold cfg_AR_n_n; rw [encRight_00, encLeft_01]; execute 3
    have h2 := ih ((0, 1) :: L) R
    rw [replicate_append_cons] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

private theorem AR_n_1_drain_01_steps (k : ℕ) :
    ∀ (L R : List (ℕ × ℕ)),
      (cfg_AR_n_1 L (List.replicate k (0, 1) ++ R)) [target_tm]⊢*
        cfg_AR_n_1 (List.replicate (2 * k) (0, 0) ++ L) R := by
  induction k with
  | zero =>
    intro L R
    exact ⟨0, rfl⟩
  | succ k ih =>
    intro L R
    simp only [List.replicate_succ, List.cons_append]
    have h1 : (cfg_AR_n_1 L ((0, 1) :: (List.replicate k (0, 1) ++ R))) [target_tm]⊢⁺
        cfg_AR_n_1 ((0, 0) :: (0, 0) :: L) (List.replicate k (0, 1) ++ R) := by
      unfold cfg_AR_n_1; rw [encRight_01, encLeft_00, encLeft_00]; execute 10
    have h2 := ih ((0, 0) :: (0, 0) :: L) R
    have h2k : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
    rw [h2k, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    rw [replicate_append_cons, replicate_append_cons] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

private theorem ModeAR0_drain_t0_steps (k : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)),
      (ModeAR0 L (List.replicate k .t0 ++ U) R) [target_tm]⊢*
        ModeAR0 (List.replicate k (0, 1) ++ L) U R := by
  induction k with
  | zero =>
    intro L U R
    exact ⟨0, rfl⟩
  | succ k ih =>
    intro L U R
    simp only [List.replicate_succ, List.cons_append]
    have h1 := step_AR0_0 L (List.replicate k .t0 ++ U) R
    have h2 := ih ((0, 1) :: L) U R
    rw [replicate_append_cons] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

private theorem mode_AR_n_11_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .AR_n_11 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨cfg_AR_n_n ((0, 0) :: L) R, ?_, in_AR_n_n ((0, 0) :: L) R⟩
  dsimp only [evalStackCfg]; unfold cfg_AR_n_11 cfg_AR_n_n; rw [encLeft_00]; execute 4

private theorem mode_AR_n_n_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .AR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · refine ⟨cfg_DL_n_1 L [], ?_, in_DL_n_1 L []⟩
    dsimp only [evalStackCfg]; unfold cfg_AR_n_n cfg_DL_n_1; execute 3
  · have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hb with hb0 | hb1
    · refine ⟨cfg_AR_n_n ((0, 1) :: L) R', ?_, in_AR_n_n ((0, 1) :: L) R'⟩
      dsimp only [evalStackCfg]; unfold cfg_AR_n_n;
        rw [encRight_mod2, hb0, encRight_00, encLeft_01]; execute 3
    · refine ⟨cfg_AR_n_1 ((0, 1) :: L) R', ?_, in_AR_n_1 ((0, 1) :: L) R'⟩
      dsimp only [evalStackCfg]; unfold cfg_AR_n_n cfg_AR_n_1;
        rw [encRight_mod2, hb1, encRight_01, encLeft_01]; execute 3
  · refine ⟨cfg_DL_n_1 L ((d, b) :: R'), ?_, in_DL_n_1 L ((d, b) :: R')⟩
    dsimp only [evalStackCfg]; unfold cfg_AR_n_n cfg_DL_n_1; rw [encRight_succ]; execute 3

private theorem mode_AR_n_1_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .AR_n_1 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · refine ⟨cfg_AR_n_n ((0, 0) :: L) [], ?_, in_AR_n_n ((0, 0) :: L) []⟩
    dsimp only [evalStackCfg]; unfold cfg_AR_n_1 cfg_AR_n_n; rw [encLeft_00]; execute 6
  · have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hb with hb0 | hb1
    · refine ⟨cfg_AR_n_11 ((0, 0) :: L) R', ?_, in_AR_n_11 ((0, 0) :: L) R'⟩
      dsimp only [evalStackCfg]; unfold cfg_AR_n_1 cfg_AR_n_11;
        rw [encRight_mod2, hb0, encRight_00, encLeft_00]; execute 6
    · refine ⟨cfg_AR_n_1 ((0, 0) :: (0, 0) :: L) R', ?_, in_AR_n_1 ((0, 0) :: (0, 0) :: L) R'⟩
      dsimp only [evalStackCfg]; unfold cfg_AR_n_1;
        rw [encRight_mod2, hb1, encRight_01, encLeft_00, encLeft_00]; execute 10
  · refine ⟨cfg_AR_n_n ((0, 0) :: L) ((d, b) :: R'), ?_, in_AR_n_n ((0, 0) :: L) ((d, b) :: R')⟩
    dsimp only [evalStackCfg]; unfold cfg_AR_n_1 cfg_AR_n_n; rw [encRight_succ, encLeft_00];
      execute 6

private theorem mode_DL_n_n_nil_nonhalting (R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .DL_n_n [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨cfg_AR_n_n [(0, 1)] R, ?_, in_AR_n_n [(0, 1)] R⟩
  simpa [evalStackCfg, cfg_DL_n_n, cfg_AR_n_n, cfgDL, ModeAR, ModeAR0] using
    step_DL_nil false [] R

private theorem mode_DL_n_1_nil_nonhalting (R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .DL_n_1 [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨cfg_AR_n_1 [(0, 1)] R, ?_, in_AR_n_1 [(0, 1)] R⟩
  simpa [evalStackCfg, cfg_DL_n_1, cfg_AR_n_1, cfgDL, ModeAR, ModeAR1] using
    step_DL_nil true [] R

private def ValidStack706 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R ∧ (L ≠ [] ∨ R ≠ [])

private theorem validStack706_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack706 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem step_empty_to_validStack706 (m : StackMode) :
    ∃ cfg', ((evalStackCfg m [] []) [target_tm]⊢⁺ cfg') ∧ ValidStack706 cfg' := by
  cases m with
  | AR_n_11 =>
    refine ⟨evalStackCfg .AR_n_n [(0, 0)] [], ?_, ⟨.AR_n_n, [(0, 0)], [], rfl, Or.inl (by simp)⟩⟩
    dsimp only [evalStackCfg]; unfold cfg_AR_n_11 cfg_AR_n_n; rw [encLeft_00]; execute 4
  | AR_n_1 =>
    refine ⟨evalStackCfg .AR_n_n [(0, 0)] [], ?_, ⟨.AR_n_n, [(0, 0)], [], rfl, Or.inl (by simp)⟩⟩
    dsimp only [evalStackCfg]; unfold cfg_AR_n_1 cfg_AR_n_n; rw [encLeft_00]; execute 6
  | DL_n_n =>
    refine ⟨evalStackCfg .AR_n_n [(0, 1)] [], ?_, ⟨.AR_n_n, [(0, 1)], [], rfl, Or.inl (by simp)⟩⟩
    simpa [evalStackCfg, cfg_DL_n_n, cfg_AR_n_n, cfgDL, ModeAR, ModeAR0] using
      step_DL_nil false [] []
  | DL_n_1 =>
    refine ⟨evalStackCfg .AR_n_1 [(0, 1)] [], ?_, ⟨.AR_n_1, [(0, 1)], [], rfl, Or.inl (by simp)⟩⟩
    simpa [evalStackCfg, cfg_DL_n_1, cfg_AR_n_1, cfgDL, ModeAR, ModeAR1] using
      step_DL_nil true [] []
  | AR_n_n | AR_n_tail =>
    refine ⟨evalStackCfg .AR_n_1 [(0, 1)] [], ?_, ⟨.AR_n_1, [(0, 1)], [], rfl, Or.inl (by simp)⟩⟩
    have h1 : (evalStackCfg .AR_n_n [] []) [target_tm]⊢⁺ cfg_DL_n_1 [] [] := by
      dsimp only [evalStackCfg]; unfold cfg_AR_n_n cfg_DL_n_1; execute 3
    have h2 : (cfg_DL_n_1 [] []) [target_tm]⊢⁺ evalStackCfg .AR_n_1 [(0, 1)] [] := by
      simpa [evalStackCfg, cfg_DL_n_1, cfg_AR_n_1, cfgDL, ModeAR, ModeAR1] using
        step_DL_nil true [] []
    exact stepPlus_trans h1 h2

private theorem init_reaches_validStack706 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack706 cfg₀ := by
  refine ⟨evalStackCfg .AR_n_1 [(0, 1)] [], ?_, ⟨.AR_n_1, [(0, 1)], [], rfl, Or.inl (by simp)⟩⟩
  have h1 : (init []) [target_tm]⊢⁺ cfg_DL_n_1 [] [] := by
    rw [init_nil]; unfold cfg_DL_n_1; execute 3
  have h2 : (cfg_DL_n_1 [] []) [target_tm]⊢⁺ evalStackCfg .AR_n_1 [(0, 1)] [] := by
    simpa [evalStackCfg, cfg_DL_n_1, cfg_AR_n_1, cfgDL, ModeAR, ModeAR1] using
      step_DL_nil true [] []
  exact stepPlus_trans h1 h2

private theorem validStack706_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack706 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (ValidStack706 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg₁, hstep₁, hnext₁⟩ := stack_system_closed cfg (validStack706_subset cfg h)
  rcases hnext₁ with ⟨m', L', R', rfl⟩ | hhalt
  · cases L' with
    | nil =>
      cases R' with
      | nil =>
        obtain ⟨cfg₂, hstep₂, hvalid₂⟩ := step_empty_to_validStack706 m'
        exact ⟨cfg₂, stepPlus_trans hstep₁ hstep₂, Or.inl hvalid₂⟩
      | cons p R'' =>
        exact ⟨evalStackCfg m' [] (p :: R''), hstep₁, Or.inl ⟨m', [], p :: R'', rfl, Or.inr
          (by simp)⟩⟩
    | cons p L'' =>
      exact ⟨evalStackCfg m' (p :: L'') R', hstep₁, Or.inl ⟨m', p :: L'', R', rfl, Or.inl
        (by simp)⟩⟩
  · exact ⟨cfg₁, hstep₁, Or.inr hhalt⟩

-- ============================================================================
-- Section 7B: Left Zero-Digit Invariant, DL Non-Halting Shields & Halting Witness
-- ============================================================================

/-- Left-stack zero-digit invariant: every pair `(a, b) ∈ L` has `a = 0`. -/
private def AllZeroFirstL (L : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ L, p.1 = 0

private theorem allZeroFirstL_nil : AllZeroFirstL [] := by
  intro p hp; cases hp

private theorem allZeroFirstL_cons (b : ℕ) {L : List (ℕ × ℕ)} (h : AllZeroFirstL L) :
    AllZeroFirstL ((0, b) :: L) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp'
  · rfl
  · exact h p hp'

private theorem allZeroFirstL_replicate (n b : ℕ) : AllZeroFirstL (List.replicate n (0, b)) := by
  induction n with
  | zero => exact allZeroFirstL_nil
  | succ n ih =>
    rw [List.replicate_succ]
    exact allZeroFirstL_cons b ih

/-- Under `AllZeroFirstL`, the `(0, 0) :: (a' + 1, b') :: L''` halting branch
 (`halt_DL_00_succ`) in `DL_n_n` and `DL_n_1` is unreachable. -/
private theorem allZeroFirstL_no_00_succ_halt (a' b' : ℕ) (L'' : List (ℕ × ℕ)) :
    ¬ AllZeroFirstL ((0, 0) :: (a' + 1, b') :: L'') := by
  intro h
  have h1 := h (a' + 1, b') (by simp)
  dsimp at h1
  omega

/-- Direct 4-step non-halting closure for `DL_n_n` on `(0, 1) :: L'`. -/
private theorem mode_DL_n_n_sep1_nonhalting (L' R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .DL_n_n ((0, 1) :: L') R) [target_tm]⊢⁺ cfg') ∧
      ValidStack706 cfg' := by
  refine ⟨evalStackCfg .AR_n_1 ((0, 0) :: L') R, ?_,
    ⟨.AR_n_1, (0, 0) :: L', R, rfl, Or.inl (by simp)⟩⟩
  simpa [evalStackCfg, cfg_DL_n_n, cfg_AR_n_1, cfgDL, ModeAR1] using
    step_DL0_01 L' [] R

/-- Direct 4-step non-halting closure for `DL_n_n` on `(0, 2) :: L'`. -/
private theorem mode_DL_n_n_sep2_nonhalting (L' R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .DL_n_n ((0, 2) :: L') R) [target_tm]⊢⁺ cfg') ∧
      ValidStack706 cfg' := by
  refine ⟨evalStackCfg .AR_n_1 ((0, 1) :: L') R, ?_,
    ⟨.AR_n_1, (0, 1) :: L', R, rfl, Or.inl (by simp)⟩⟩
  simpa [evalStackCfg, cfg_DL_n_n, cfg_AR_n_1, cfgDL, ModeAR1] using
    step_DL0_02 L' [] R

/-- Direct 8-step non-halting closure for `DL_n_1` on `(0, 1) :: L'`. -/
private theorem mode_DL_n_1_sep1_nonhalting (L' R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .DL_n_1 ((0, 1) :: L') R) [target_tm]⊢⁺ cfg') ∧
      ValidStack706 cfg' := by
  refine ⟨evalStackCfg .AR_n_n ((0, 0) :: (0, 0) :: L') R, ?_,
    ⟨.AR_n_n, (0, 0) :: (0, 0) :: L', R, rfl, Or.inl (by simp)⟩⟩
  simpa [evalStackCfg, cfg_DL_n_1, cfg_AR_n_n, cfgDL, ModeAR0] using
    step_DL1_01 L' [] R

/-- Direct 8-step non-halting closure for `DL_n_1` on `(0, 2) :: L'`. -/
private theorem mode_DL_n_1_sep2_nonhalting (L' R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .DL_n_1 ((0, 2) :: L') R) [target_tm]⊢⁺ cfg') ∧
      ValidStack706 cfg' := by
  refine ⟨evalStackCfg .AR_n_n ((0, 0) :: (0, 1) :: L') R, ?_,
    ⟨.AR_n_n, (0, 0) :: (0, 1) :: L', R, rfl, Or.inl (by simp)⟩⟩
  simpa [evalStackCfg, cfg_DL_n_1, cfg_AR_n_n, cfgDL, ModeAR0] using
    step_DL1_02 L' [] R

/-- Direct 5-step non-halting closure for `DL_n_n` on `(a + 1, b) :: L'`. -/
private theorem mode_DL_n_n_succ_nonhalting (a b : ℕ) (L' R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .DL_n_n ((a + 1, b) :: L') R) [target_tm]⊢⁺ cfg') ∧
      ValidStack706 cfg' := by
  refine ⟨evalStackCfg .AR_n_n ((0, 1) :: (a, b) :: L') R, ?_,
    ⟨.AR_n_n, (0, 1) :: (a, b) :: L', R, rfl, Or.inl (by simp)⟩⟩
  simpa [evalStackCfg, cfg_DL_n_n, cfg_AR_n_n, cfgDL, ModeAR, ModeAR0] using
    step_DL_succ false a b L' [] R

/-- Direct 5-step non-halting closure for `DL_n_1` on `(a + 1, b) :: L'`. -/
private theorem mode_DL_n_1_succ_nonhalting (a b : ℕ) (L' R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .DL_n_1 ((a + 1, b) :: L') R) [target_tm]⊢⁺ cfg') ∧
      ValidStack706 cfg' := by
  refine ⟨evalStackCfg .AR_n_1 ((0, 1) :: (a, b) :: L') R, ?_,
    ⟨.AR_n_1, (0, 1) :: (a, b) :: L', R, rfl, Or.inl (by simp)⟩⟩
  simpa [evalStackCfg, cfg_DL_n_1, cfg_AR_n_1, cfgDL, ModeAR, ModeAR1] using
    step_DL_succ true a b L' [] R

/-- Even-pair `[(0, 0), (0, 0)]` non-halting excursion in `DL_n_n`: pushes `.t0`, bounces
 at `L = []`, and returns to `cfg_AR_n_n [(0, 0), (0, 0), (0, 1)] R` inside `ValidStack706`. -/
private theorem mode_DL_n_n_pair_00_00_nil_nonhalting (R : List (ℕ × ℕ)) :
    ((evalStackCfg .DL_n_n [(0, 0), (0, 0)] R) [target_tm]⊢⁺
      evalStackCfg .AR_n_n [(0, 0), (0, 0), (0, 1)] R) ∧
    ValidStack706 (evalStackCfg .AR_n_n [(0, 0), (0, 0), (0, 1)] R) := by
  refine ⟨?_, ⟨.AR_n_n, [(0, 0), (0, 0), (0, 1)], R, rfl, Or.inl (by simp)⟩⟩
  have h1 := step_DL_00_00 false [] [] R
  dsimp [ModeDL, opt00, tok01] at h1
  have h2 := step_DL_nil true [.t0] R
  dsimp [ModeAR] at h2
  have h3 := step_AR1_0 [(0, 1)] [] R
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

/-- Even-pair `[(0, 0), (0, 0)]` non-halting excursion in `DL_n_1`: pushes `.t1`, bounces
 at `L = []`, and returns to `cfg_AR_n_1 [(0, 0), (0, 0), (0, 1)] R` inside `ValidStack706`. -/
private theorem mode_DL_n_1_pair_00_00_nil_nonhalting (R : List (ℕ × ℕ)) :
    ((evalStackCfg .DL_n_1 [(0, 0), (0, 0)] R) [target_tm]⊢⁺
      evalStackCfg .AR_n_1 [(0, 0), (0, 0), (0, 1)] R) ∧
    ValidStack706 (evalStackCfg .AR_n_1 [(0, 0), (0, 0), (0, 1)] R) := by
  refine ⟨?_, ⟨.AR_n_1, [(0, 0), (0, 0), (0, 1)], R, rfl, Or.inl (by simp)⟩⟩
  have h1 := step_DL_00_00 true [] [] R
  dsimp [ModeDL, opt00, tok01] at h1
  have h2 := step_DL_nil true [.t1] R
  dsimp [ModeAR] at h2
  have h3 := step_AR1_1 [(0, 1)] [] R
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

/-- Turnaround halting counterexample inside `ValidStack706`:
 `evalStackCfg .AR_n_n [(0, 0)] []` (produced by `step_empty_to_validStack706 .AR_n_1`
 and `.AR_n_11`) satisfies `ValidStack706` and `AllZeroFirstL [(0, 0)]`, turns around
 at `R = []` into `cfg_DL_n_1 [(0, 0)] []`, and halts in 3 steps on `C0 = ---`. -/
private theorem counterexample_validStack706_AR_n_n_00_nil_halts :
    ValidStack706 (evalStackCfg .AR_n_n [(0, 0)] []) ∧
    AllZeroFirstL [(0, 0)] ∧
    ∃ c, ((evalStackCfg .AR_n_n [(0, 0)] []) [target_tm]⊢⁺ c) ∧
      (step target_tm c).isNone := by
  refine ⟨⟨.AR_n_n, [(0, 0)], [], rfl, Or.inl (by simp)⟩,
    allZeroFirstL_cons 0 allZeroFirstL_nil, ?_⟩
  have h1 : (evalStackCfg .AR_n_n [(0, 0)] []) [target_tm]⊢⁺ cfg_DL_n_1 [(0, 0)] [] := by
    dsimp only [evalStackCfg]; unfold cfg_AR_n_n cfg_DL_n_1; execute 3
  have h2 : (cfg_DL_n_1 [(0, 0)] []) [target_tm]⊢⁺
      ⟨some C,
        ⟨0, default, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encU [] []⟩⟩ := by
    unfold cfg_DL_n_1; rw [encLeft_00]; execute 3
  exact ⟨_, stepPlus_trans h1 h2, rfl⟩

private theorem stack_transfer :
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ((evalStackCfg m (x :: z :: L) R) [target_tm]⊢⁺ evalStackCfg m' (g z :: L) (f R))) ∨
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ((evalStackCfg m L (x :: z :: R)) [target_tm]⊢⁺ evalStackCfg m' (f L) (g z :: R))) := by
  refine Or.inr ⟨.AR_n_n, .AR_n_n, (0, 0), id, (fun L => (0, 1) :: L),
    (fun s => by simp), ?_⟩
  intro z L R
  dsimp only [evalStackCfg, id]
  unfold cfg_AR_n_n
  rw [encRight_00, encLeft_01]
  execute 3
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  ⟨StackMode, (0 : Fin 2), (1 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inr ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB1RE_0LC1RF_HHH1LD_1LE0LD_1LA1LB_1RF0RA
