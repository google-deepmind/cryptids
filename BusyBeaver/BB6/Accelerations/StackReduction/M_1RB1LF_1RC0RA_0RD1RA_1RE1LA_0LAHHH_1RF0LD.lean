/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD`

Formal `HasStackReduction` proof for `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD`,
a symmetric `(2, 2)`-separator zero-digit pair-stack (`dSym = 0, sSym = 1`), E1 sibling
of `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC` and the `TransducerReduction/` machine
`1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LAHHH_1RF0LD

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 1 => none
  | 5, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 3, Stmt.write 0 Dir.left)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack

private def A : Fin 6 := 1
private def B : Fin 6 := 2
private def C : Fin 6 := 3
private def D : Fin 6 := 4
private def E : Fin 6 := 0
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
@[simp] private theorem init_nil : (init ([] : List (Fin 2)) : Cfg (Fin 2) (Fin 6)) =
  ⟨some E, ⟨0, default, default⟩⟩ := rfl

omit [Inhabited Γ] in
@[simp]
private theorem list_pow_add (l : List Γ) (n m : Nat) : l^(n + m) = l^n ++ l^m :=
  BusyBeaver.list_pow_add l n m

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([1] : List (Fin 2)) ^ (1 + b % 2))) <+ (([0] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([0] : List (Fin 2)) ^ (1 * d + 1)) +> ((([1] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([1] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([0] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([0] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([1] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R) := rfl

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil, multiStep_zero]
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

private def cfg_ER (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L).tail {{E}}> (encRight R).tail

private inductive StackMode
  | ER
  | ER_Step

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .ER, L, R => cfg_ER L R
  | .ER_Step, L, R => ((0 : Fin 2) >> (1 : Fin 2) >> (encLeft L).tail) {{E}}> encRight R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private def incHead : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: L => (a + 1, b) :: L

@[simp] private theorem incHead_nil : incHead [] = [] := rfl
@[simp] private theorem incHead_cons (a b : ℕ) (L : List (ℕ × ℕ)) : incHead ((a, b) :: L) = (a + 1,
  b) :: L := rfl

private theorem encLeft_zero_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

private theorem encLeft_zero_sep1 (L : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (0 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem zero_cons_encLeft (L : List (ℕ × ℕ)) :
    (0 : Fin 2) >> encLeft L = encLeft (incHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [incHead]
  · exact (encLeft_succ a b L').symm

private theorem encRight_zero_sep0 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

private theorem encRight_zero_sep1 (R : List (ℕ × ℕ)) :
    encRight ((0, 1) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

private theorem encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (0 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem zero_cons_encRight (R : List (ℕ × ℕ)) :
    (0 : Fin 2) >> encRight R = encRight (incHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [incHead]
  · exact (encRight_succ d b R').symm


private theorem encLeft_mod2 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 2) :: L) := by
  simp [encLeft_cons]

private theorem encRight_mod2 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = encRight ((d, b % 2) :: R) := by
  simp [encRight_cons]

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) : (encLeft ((a,
  b) :: L)).head = 0 := by
  simp only [encLeft_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) : (encRight ((d,
  b) :: R)).head = 0 := by
  simp only [encRight_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 0 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine ⟨(0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.tail.head) h
    simp at h1
  · rw [encLeft_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encLeft_zero_sep0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · simp at h1
      · rw [audit_encLeft_head a' b' L''] at h1; contradiction
    · rw [hb1, encLeft_zero_sep1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · simp at h1
      · rw [audit_encLeft_head a' b' L''] at h1; contradiction
  · rw [encLeft_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encLeft_head] at h1
    contradiction

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 0 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine ⟨(0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.tail.head) h
    simp at h1
  · rw [encRight_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encRight_zero_sep0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
      · simp at h1
      · rw [audit_encRight_head d' b' R''] at h1; contradiction
    · rw [hb1, encRight_zero_sep1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
      · simp at h1
      · rw [audit_encRight_head d' b' R''] at h1; contradiction
  · rw [encRight_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encRight_head] at h1
    contradiction

private theorem encLeft_tail_zero_sep0 (L : List (ℕ × ℕ)) :
    (encLeft ((0, 0) :: L)).tail = (1 : Fin 2) >> encLeft L := by
  rw [encLeft_zero_sep0, Turing.ListBlank.tail_cons]

private theorem encLeft_tail_zero_sep1 (L : List (ℕ × ℕ)) :
    (encLeft ((0, 1) :: L)).tail = (1 : Fin 2) >> (1 : Fin 2) >> encLeft L := by
  rw [encLeft_zero_sep1, Turing.ListBlank.tail_cons]

private theorem encLeft_tail_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a + 1, b) :: L)).tail = encLeft ((a, b) :: L) := by
  rw [encLeft_succ, Turing.ListBlank.tail_cons]

private theorem encLeft_incHead_tail (L : List (ℕ × ℕ)) :
    (encLeft (incHead L)).tail = encLeft L := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · rfl
  · exact encLeft_tail_succ a b L'

private theorem encLeft_eq_zero_cons_tail (L : List (ℕ × ℕ)) :
    encLeft L = (0 : Fin 2) >> (encLeft L).tail := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp
  · nth_rw 1 [← Turing.ListBlank.cons_head_tail (encLeft ((a, b) :: L'))]
    rw [audit_encLeft_head]

private theorem encRight_tail_zero_sep0 (R : List (ℕ × ℕ)) :
    (encRight ((0, 0) :: R)).tail = (1 : Fin 2) >> encRight R := by
  rw [encRight_zero_sep0, Turing.ListBlank.tail_cons]

private theorem encRight_tail_zero_sep1 (R : List (ℕ × ℕ)) :
    (encRight ((0, 1) :: R)).tail = (1 : Fin 2) >> (1 : Fin 2) >> encRight R := by
  rw [encRight_zero_sep1, Turing.ListBlank.tail_cons]

private theorem encRight_tail_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((d + 1, b) :: R)).tail = encRight ((d, b) :: R) := by
  rw [encRight_succ, Turing.ListBlank.tail_cons]

private theorem encRight_incHead_tail (R : List (ℕ × ℕ)) :
    (encRight (incHead R)).tail = encRight R := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · rfl
  · exact encRight_tail_succ d b R'

private theorem encRight_eq_zero_cons_tail (R : List (ℕ × ℕ)) :
    encRight R = (0 : Fin 2) >> (encRight R).tail := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp
  · nth_rw 1 [← Turing.ListBlank.cons_head_tail (encRight ((d, b) :: R'))]
    rw [audit_encRight_head]

/-! ### Right-Excursion Return Forms & Unwinding -/

private def Ret0_1 (W : ListBlank (Fin 2)) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  W {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> encRight R)

private def Ret1_0 (W : ListBlank (Fin 2)) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> encRight R)

private def Ret1_1 (W : ListBlank (Fin 2)) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> encRight R)

private def Ret2_1 (W : ListBlank (Fin 2)) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> encRight R)

private def ReachesRet (W : ListBlank (Fin 2)) (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
    ((step target_tm cfg').isNone ∨
     (∃ R', cfg' = Ret0_1 W R' ∨ cfg' = Ret1_0 W R' ∨ cfg' = Ret1_1 W R' ∨ cfg' = Ret2_1 W R'))

private theorem reachesRet_stepPlus {W : ListBlank (Fin 2)} {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : ReachesRet W c₂) :
    ReachesRet W c₁ := by
  rcases h₂ with ⟨cfg', hplus, hret⟩
  exact ⟨cfg', stepPlus_trans h₁ hplus, hret⟩

private theorem raw_base_five_zeros (W Z : ListBlank (Fin 2)) :
    (W {{E}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z))
      [target_tm]⊢⁺
    (((1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) :=
      by
  execute 9

private theorem raw_base_0_1 (W Z : ListBlank (Fin 2)) :
    (W {{E}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 6

private theorem raw_base_1_1 (W Z : ListBlank (Fin 2)) :
    (W {{E}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z))
      [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 6

private theorem raw_base_2_1 (W Z : ListBlank (Fin 2)) :
    (W {{E}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin
      2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 :
      Fin 2) >> Z)) := by
  execute 10

private theorem raw_halt_3 (W Z : ListBlank (Fin 2)) :
    (W {{E}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Z))
      [target_tm]⊢⁺
    (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) {{D}}> ((1 : Fin 2) >> Z)) :=
      by
  execute 4

private theorem raw_step_0_0 (W Z : ListBlank (Fin 2)) :
    (W {{E}}> ((0 : Fin 2) >> (1 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((0 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> Z) := by
  execute 2

private theorem raw_step_1_0 (W Z : ListBlank (Fin 2)) :
    (W {{E}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> Z) := by
  execute 3

private theorem raw_step_2_0 (W Z : ListBlank (Fin 2)) :
    (W {{E}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> Z) := by
  execute 6

private theorem raw_u01_Ret0_1 (W Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z))
      [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 4

private theorem raw_u01_Ret1_0 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> Z))
      [target_tm]⊢⁺
    (((1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) :=
      by
  execute 4

private theorem raw_u01_Ret1_1 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 :
      Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 :
      Fin 2) >> Z)) := by
  execute 4

private theorem raw_u01_Ret2_1 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 :
      Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 :
      Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 15

private theorem raw_u111_Ret0_1 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 :
      Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin
      2) >> Z)) := by
  execute 3

private theorem raw_u111_Ret1_0 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 :
      Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 :
      Fin 2) >> Z)) := by
  execute 3

private theorem raw_u111_Ret1_1 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 :
      Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 :
      Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 3

private theorem raw_u111_Ret2_1 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 :
      Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 :
      Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 3

private theorem unwind_01 {W : ListBlank (Fin 2)} {cfg : Cfg (Fin 2) (Fin 6)}
    (h : ReachesRet ((0 : Fin 2) >> (1 : Fin 2) >> W) cfg) :
    ReachesRet W cfg := by
  rcases h with ⟨cfg', hplus, hhalt | ⟨R', h0 | h10 | h11 | h2⟩⟩
  · exact ⟨cfg', hplus, Or.inl hhalt⟩
  · subst h0
    have hs : (Ret0_1 ((0 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret0_1 W ((0,
      0) :: R') := by
      unfold Ret0_1
      rw [encRight_zero_sep0, encRight_eq_zero_cons_tail R']
      exact raw_u01_Ret0_1 W (encRight R').tail
    exact ⟨Ret0_1 W ((0, 0) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 0) :: R', Or.inl rfl⟩⟩
  · subst h10
    have hs : (Ret1_0 ((0 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_0 W ((0,
      0) :: R') := by
      unfold Ret1_0
      rw [encRight_zero_sep0, encRight_eq_zero_cons_tail R']
      exact raw_u01_Ret1_0 W (encRight R').tail
    exact ⟨Ret1_0 W ((0, 0) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 0) :: R', Or.inr (Or.inl rfl)⟩⟩
  · subst h11
    have hs : (Ret1_1 ((0 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_0 W ((0,
      1) :: R') := by
      unfold Ret1_1 Ret1_0
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u01_Ret1_1 W (encRight R').tail
    exact ⟨Ret1_0 W ((0, 1) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 1) :: R', Or.inr (Or.inl rfl)⟩⟩
  · subst h2
    have hs : (Ret2_1 ((0 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_1 W ((0,
      0) :: incHead R') := by
      unfold Ret2_1 Ret1_1
      rw [encRight_zero_sep0, ← zero_cons_encRight R', encRight_eq_zero_cons_tail R']
      exact raw_u01_Ret2_1 W (encRight R').tail
    exact ⟨Ret1_1 W ((0, 0) :: incHead R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 0) :: incHead R', Or.inr (Or.inr (Or.inl rfl))⟩⟩

private theorem unwind_111 {W : ListBlank (Fin 2)} {cfg : Cfg (Fin 2) (Fin 6)}
    (h : ReachesRet ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) cfg) :
    ReachesRet W cfg := by
  rcases h with ⟨cfg', hplus, hhalt | ⟨R', h0 | h10 | h11 | h2⟩⟩
  · exact ⟨cfg', hplus, Or.inl hhalt⟩
  · subst h0
    have hs : (Ret0_1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret0_1 W
      ((0, 1) :: R') := by
      unfold Ret0_1
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret0_1 W (encRight R').tail
    exact ⟨Ret0_1 W ((0, 1) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 1) :: R', Or.inl rfl⟩⟩
  · subst h10
    have hs : (Ret1_0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_1 W
      ((0, 0) :: R') := by
      unfold Ret1_0 Ret1_1
      rw [encRight_zero_sep0, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret1_0 W (encRight R').tail
    exact ⟨Ret1_1 W ((0, 0) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 0) :: R', Or.inr (Or.inr (Or.inl rfl))⟩⟩
  · subst h11
    have hs : (Ret1_1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_1 W
      ((0, 1) :: R') := by
      unfold Ret1_1
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret1_1 W (encRight R').tail
    exact ⟨Ret1_1 W ((0, 1) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 1) :: R', Or.inr (Or.inr (Or.inl rfl))⟩⟩
  · subst h2
    have hs : (Ret2_1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret2_1 W
      ((0, 1) :: R') := by
      unfold Ret2_1
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret2_1 W (encRight R').tail
    exact ⟨Ret2_1 W ((0, 1) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 1) :: R', Or.inr (Or.inr (Or.inr rfl))⟩⟩

private theorem raw_u11_Ret1_0 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> Z))
      [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 3

private theorem isNone_step_D_one (L R : ListBlank (Fin 2)) :
    (step target_tm (L {{D}}> ((1 : Fin 2) >> R))).isNone = true := by
  simp [step, D, target_tm]

private theorem unwind_11 {W : ListBlank (Fin 2)} {cfg : Cfg (Fin 2) (Fin 6)}
    (h : ReachesRet ((1 : Fin 2) >> (1 : Fin 2) >> W) cfg) :
    ReachesRet W cfg := by
  rcases h with ⟨cfg', hplus, hhalt | ⟨R', h0 | h10 | h11 | h2⟩⟩
  · exact ⟨cfg', hplus, Or.inl hhalt⟩
  · subst h0
    exact ⟨Ret2_1 W R', hplus, Or.inr ⟨R', Or.inr (Or.inr (Or.inr rfl))⟩⟩
  · subst h10
    have hs : (Ret1_0 ((1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret0_1 W ((0,
      0) :: R') := by
      unfold Ret1_0 Ret0_1
      rw [encRight_zero_sep0, encRight_eq_zero_cons_tail R']
      exact raw_u11_Ret1_0 W (encRight R').tail
    exact ⟨Ret0_1 W ((0, 0) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 0) :: R', Or.inl rfl⟩⟩
  · subst h11
    have hs : (Ret1_1 ((1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret0_1 W ((0,
      1) :: R') := by
      unfold Ret1_1 Ret0_1
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret0_1 W (encRight R').tail
    exact ⟨Ret0_1 W ((0, 1) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 1) :: R', Or.inl rfl⟩⟩
  · subst h2
    have hs : (Ret2_1 ((1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_1 W ((0,
      1) :: R') := by
      unfold Ret2_1 Ret1_1
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret1_1 W (encRight R').tail
    exact ⟨Ret1_1 W ((0, 1) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 1) :: R', Or.inr (Or.inr (Or.inl rfl))⟩⟩

private theorem bounce_R (R : List (ℕ × ℕ)) (W : ListBlank (Fin 2)) :
    ReachesRet W (W {{E}}> encRight R) := by
  induction R generalizing W with
  | nil =>
    have hs : (W {{E}}> encRight []) [target_tm]⊢⁺ Ret1_1 W [] := by
      simpa [Ret1_1, encRight] using raw_base_five_zeros W default
    exact ⟨Ret1_1 W [], hs, Or.inr ⟨[], Or.inr (Or.inr (Or.inl rfl))⟩⟩
  | cons hd R₁ ih =>
    rcases hd with ⟨d, b⟩
    rw [encRight_mod2]
    rcases d with _ | _ | _ | _ | d'
    · rcases mod2_cases b with hb0 | hb1
      · rw [hb0, encRight_zero_sep0]
        exact unwind_01 (reachesRet_stepPlus (raw_step_0_0 W (encRight R₁)) (ih ((0 : Fin 2) >> (1
          : Fin 2) >> W)))
      · rw [hb1]
        have hs : (W {{E}}> encRight ((0, 1) :: R₁)) [target_tm]⊢⁺ Ret0_1 W (incHead R₁) := by
          unfold Ret0_1
          rw [encRight_zero_sep1, ← zero_cons_encRight R₁, encRight_eq_zero_cons_tail R₁]
          exact raw_base_0_1 W (encRight R₁).tail
        exact ⟨Ret0_1 W (incHead R₁), hs, Or.inr ⟨incHead R₁, Or.inl rfl⟩⟩
    · rcases mod2_cases b with hb0 | hb1
      · rw [hb0, encRight_succ, encRight_zero_sep0]
        exact unwind_111 (reachesRet_stepPlus (raw_step_1_0 W (encRight R₁)) (ih ((1 : Fin 2) >> (1
          : Fin 2) >> (1 : Fin 2) >> W)))
      · rw [hb1]
        have hs : (W {{E}}> encRight ((1, 1) :: R₁)) [target_tm]⊢⁺ Ret0_1 W ((0, 0) :: R₁) := by
          unfold Ret0_1
          rw [encRight_succ, encRight_zero_sep1, encRight_zero_sep0, encRight_eq_zero_cons_tail R₁]
          exact raw_base_1_1 W (encRight R₁).tail
        exact ⟨Ret0_1 W ((0, 0) :: R₁), hs, Or.inr ⟨(0, 0) :: R₁, Or.inl rfl⟩⟩
    · rcases mod2_cases b with hb0 | hb1
      · rw [hb0, encRight_succ, encRight_succ, encRight_zero_sep0]
        exact unwind_11 (unwind_01 (reachesRet_stepPlus (raw_step_2_0 W (encRight R₁)) (ih ((0 :
          Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W))))
      · rw [hb1]
        have hs : (W {{E}}> encRight ((2, 1) :: R₁)) [target_tm]⊢⁺ Ret2_1 W (incHead R₁) := by
          unfold Ret2_1
          rw [encRight_succ, encRight_succ, encRight_zero_sep1, ← zero_cons_encRight R₁,
            encRight_eq_zero_cons_tail R₁]
          exact raw_base_2_1 W (encRight R₁).tail
        exact ⟨Ret2_1 W (incHead R₁), hs, Or.inr ⟨incHead R₁, Or.inr (Or.inr (Or.inr rfl))⟩⟩
    · rcases mod2_cases b with hb0 | hb1
      · rw [hb0, encRight_succ, encRight_succ, encRight_succ, encRight_zero_sep0]
        exact ⟨_, raw_halt_3 W (encRight R₁), Or.inl (isNone_step_D_one _ _)⟩
      · rw [hb1, encRight_succ, encRight_succ, encRight_succ, encRight_zero_sep1]
        exact ⟨_, raw_halt_3 W ((1 : Fin 2) >> encRight R₁), Or.inl (isNone_step_D_one _ _)⟩
    · have hs : (W {{E}}> encRight ((d' + 4, b % 2) :: R₁)) [target_tm]⊢⁺ Ret1_1 W ((d' + 1,
        b % 2) :: R₁) := by
        unfold Ret1_1
        rw [encRight_succ (d' + 3), encRight_succ (d' + 2), encRight_succ (d' + 1),
          encRight_succ d',
          encRight_eq_zero_cons_tail ((d', b % 2) :: R₁)]
        exact raw_base_five_zeros W (encRight ((d', b % 2) :: R₁)).tail
      exact ⟨Ret1_1 W ((d' + 1, b % 2) :: R₁), hs,
        Or.inr ⟨(d' + 1, b % 2) :: R₁, Or.inr (Or.inr (Or.inl rfl))⟩⟩

/-! ### Closing `ReachesRet ((encLeft L).tail)` into `IsInStackSystem` -/

private theorem reachesRet_closes_ER (L : List (ℕ × ℕ)) {cfg : Cfg (Fin 2) (Fin 6)}
    (h : ReachesRet (encLeft L).tail cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨cfg', hplus, hhalt | ⟨R', h0 | h10 | h11 | h2⟩⟩
  · exact ⟨cfg', hplus, Or.inr hhalt⟩
  · subst h0
    have heq : Ret0_1 (encLeft L).tail R' = cfg_ER L ((0, 1) :: R') := by
      unfold Ret0_1 cfg_ER; rw [encRight_tail_zero_sep1]
    rw [heq] at hplus
    exact ⟨cfg_ER L ((0, 1) :: R'), hplus, Or.inl ⟨.ER, L, (0, 1) :: R', rfl⟩⟩
  · subst h10
    rcases L with _ | ⟨⟨_ | a, bL⟩, L₁⟩
    · have heq : Ret1_0 (encLeft []).tail R' = cfg_ER [(0, 0)] ((0, 0) :: R') := by
        unfold Ret1_0 cfg_ER; rw [encLeft_tail_zero_sep0, encRight_tail_zero_sep0]; simp
      rw [heq] at hplus
      exact ⟨cfg_ER [(0, 0)] ((0, 0) :: R'), hplus, Or.inl ⟨.ER, [(0, 0)], (0, 0) :: R', rfl⟩⟩
    · rw [encLeft_mod2] at hplus
      rcases mod2_cases bL with hb0 | hb1
      · rw [hb0] at hplus
        have heq : Ret1_0 (encLeft ((0, 0) :: L₁)).tail R' = cfg_ER ((0, 1) :: L₁) ((0,
          0) :: R') := by
          unfold Ret1_0 cfg_ER;
            rw [encLeft_tail_zero_sep0, encLeft_tail_zero_sep1, encRight_tail_zero_sep0]
        rw [heq] at hplus
        exact
          ⟨cfg_ER ((0, 1) :: L₁) ((0, 0) :: R'), hplus, Or.inl
            ⟨.ER, (0, 1) :: L₁, (0, 0) :: R', rfl⟩⟩
      · rw [hb1] at hplus
        have hs : (Ret1_0 (encLeft ((0, 1) :: L₁)).tail R') [target_tm]⊢⁺ cfg_ER (incHead L₁) ((0,
          1) :: (0, 0) :: R') := by
          unfold Ret1_0 cfg_ER
          rw [encLeft_tail_zero_sep1, encLeft_incHead_tail, encRight_tail_zero_sep1,
            encRight_zero_sep0,
            encRight_eq_zero_cons_tail R']
          exact raw_u11_Ret1_0 (encLeft L₁) (encRight R').tail
        exact ⟨cfg_ER (incHead L₁) ((0, 1) :: (0, 0) :: R'), stepPlus_trans hplus hs,
          Or.inl ⟨.ER, incHead L₁, (0, 1) :: (0, 0) :: R', rfl⟩⟩
    · have heq : Ret1_0 (encLeft ((a + 1, bL) :: L₁)).tail R' = cfg_ER ((0, 0) :: (a,
        bL) :: L₁) ((0, 0) :: R') := by
        unfold Ret1_0 cfg_ER;
          rw [encLeft_tail_succ, encLeft_tail_zero_sep0, encRight_tail_zero_sep0]
      rw [heq] at hplus
      exact ⟨cfg_ER ((0, 0) :: (a, bL) :: L₁) ((0, 0) :: R'), hplus,
        Or.inl ⟨.ER, (0, 0) :: (a, bL) :: L₁, (0, 0) :: R', rfl⟩⟩
  · subst h11
    rcases L with _ | ⟨⟨_ | a, bL⟩, L₁⟩
    · have heq : Ret1_1 (encLeft []).tail R' = cfg_ER [(0, 0)] ((0, 1) :: R') := by
        unfold Ret1_1 cfg_ER; rw [encLeft_tail_zero_sep0, encRight_tail_zero_sep1]; simp
      rw [heq] at hplus
      exact ⟨cfg_ER [(0, 0)] ((0, 1) :: R'), hplus, Or.inl ⟨.ER, [(0, 0)], (0, 1) :: R', rfl⟩⟩
    · rw [encLeft_mod2] at hplus
      rcases mod2_cases bL with hb0 | hb1
      · rw [hb0] at hplus
        have heq : Ret1_1 (encLeft ((0, 0) :: L₁)).tail R' = cfg_ER ((0, 1) :: L₁) ((0,
          1) :: R') := by
          unfold Ret1_1 cfg_ER;
            rw [encLeft_tail_zero_sep0, encLeft_tail_zero_sep1, encRight_tail_zero_sep1]
        rw [heq] at hplus
        exact
          ⟨cfg_ER ((0, 1) :: L₁) ((0, 1) :: R'), hplus, Or.inl
            ⟨.ER, (0, 1) :: L₁, (0, 1) :: R', rfl⟩⟩
      · rw [hb1] at hplus
        have hs : (Ret1_1 (encLeft ((0, 1) :: L₁)).tail R') [target_tm]⊢⁺ cfg_ER (incHead L₁) ((0,
          1) :: (0, 1) :: R') := by
          unfold Ret1_1 cfg_ER
          rw [encLeft_tail_zero_sep1, encLeft_incHead_tail, encRight_tail_zero_sep1,
            encRight_zero_sep1,
            encRight_eq_zero_cons_tail R']
          exact raw_u111_Ret0_1 (encLeft L₁) (encRight R').tail
        exact ⟨cfg_ER (incHead L₁) ((0, 1) :: (0, 1) :: R'), stepPlus_trans hplus hs,
          Or.inl ⟨.ER, incHead L₁, (0, 1) :: (0, 1) :: R', rfl⟩⟩
    · have heq : Ret1_1 (encLeft ((a + 1, bL) :: L₁)).tail R' = cfg_ER ((0, 0) :: (a,
        bL) :: L₁) ((0, 1) :: R') := by
        unfold Ret1_1 cfg_ER;
          rw [encLeft_tail_succ, encLeft_tail_zero_sep0, encRight_tail_zero_sep1]
      rw [heq] at hplus
      exact ⟨cfg_ER ((0, 0) :: (a, bL) :: L₁) ((0, 1) :: R'), hplus,
        Or.inl ⟨.ER, (0, 0) :: (a, bL) :: L₁, (0, 1) :: R', rfl⟩⟩
  · subst h2
    rcases L with _ | ⟨⟨_ | a, bL⟩, L₁⟩
    · have heq : Ret2_1 (encLeft []).tail R' = cfg_ER [(0, 1)] ((0, 1) :: R') := by
        unfold Ret2_1 cfg_ER; rw [encLeft_tail_zero_sep1, encRight_tail_zero_sep1]; simp
      rw [heq] at hplus
      exact ⟨cfg_ER [(0, 1)] ((0, 1) :: R'), hplus, Or.inl ⟨.ER, [(0, 1)], (0, 1) :: R', rfl⟩⟩
    · rw [encLeft_mod2] at hplus
      rcases mod2_cases bL with hb0 | hb1
      · rw [hb0] at hplus
        have hs : (Ret2_1 (encLeft ((0, 0) :: L₁)).tail R') [target_tm]⊢⁺ cfg_ER (incHead L₁) ((0,
          1) :: (0, 1) :: R') := by
          unfold Ret2_1 cfg_ER
          rw [encLeft_tail_zero_sep0, encLeft_incHead_tail, encRight_tail_zero_sep1,
            encRight_zero_sep1,
            encRight_eq_zero_cons_tail R']
          exact raw_u111_Ret0_1 (encLeft L₁) (encRight R').tail
        exact ⟨cfg_ER (incHead L₁) ((0, 1) :: (0, 1) :: R'), stepPlus_trans hplus hs,
          Or.inl ⟨.ER, incHead L₁, (0, 1) :: (0, 1) :: R', rfl⟩⟩
      · rw [hb1] at hplus
        have hs : (Ret2_1 (encLeft ((0, 1) :: L₁)).tail R') [target_tm]⊢⁺ cfg_ER ((0, 0) :: L₁) ((0,
          1) :: (0, 1) :: R') := by
          unfold Ret2_1 cfg_ER
          rw [encLeft_tail_zero_sep1, encLeft_tail_zero_sep0, encRight_tail_zero_sep1,
            encRight_zero_sep1,
            encRight_eq_zero_cons_tail R']
          exact raw_u111_Ret1_1 (encLeft L₁) (encRight R').tail
        exact ⟨cfg_ER ((0, 0) :: L₁) ((0, 1) :: (0, 1) :: R'), stepPlus_trans hplus hs,
          Or.inl ⟨.ER, (0, 0) :: L₁, (0, 1) :: (0, 1) :: R', rfl⟩⟩
    · have heq : Ret2_1 (encLeft ((a + 1, bL) :: L₁)).tail R' = cfg_ER ((0, 1) :: (a,
        bL) :: L₁) ((0, 1) :: R') := by
        unfold Ret2_1 cfg_ER;
          rw [encLeft_tail_succ, encLeft_tail_zero_sep1, encRight_tail_zero_sep1]
      rw [heq] at hplus
      exact ⟨cfg_ER ((0, 1) :: (a, bL) :: L₁) ((0, 1) :: R'), hplus,
        Or.inl ⟨.ER, (0, 1) :: (a, bL) :: L₁, (0, 1) :: R', rfl⟩⟩

/-! ### Direct Leaves for `R = (0, b) :: R₁` -/

private theorem raw_d0_L00 (W Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> (0 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 4

private theorem raw_d0_b1_L00 (W Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> (0 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z))
      [target_tm]⊢⁺
    (W {{E}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 4

private theorem raw_d0_L01 (W Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 4

private theorem raw_d0_b1_L01 (W Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z))
      [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 4

private theorem raw_d0_L10 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (0 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 4

private theorem raw_d0_b1_L10 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (0 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z))
      [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 4

private theorem raw_d0_L110 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> Z))
      [target_tm]⊢⁺
    (W {{E}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 3

private theorem raw_d0_b1_L110 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 :
      Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin
      2) >> Z)) := by
  execute 3

private theorem close_d0 (L : List (ℕ × ℕ)) (b : ℕ) (R₁ : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ER L ((0, b) :: R₁)) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  have hmod : cfg_ER L ((0, b) :: R₁) = cfg_ER L ((0, b % 2) :: R₁) := by
    unfold cfg_ER; rw [encRight_mod2]
  rw [hmod]
  rcases L with _ | ⟨⟨_ | _ | a, bL⟩, L₁⟩
  · rcases mod2_cases b with hb0 | hb1
    · rw [hb0]
      have hs : (cfg_ER [] ((0, 0) :: R₁)) [target_tm]⊢⁺ cfg_ER [] ((1, 0) :: incHead R₁) := by
        unfold cfg_ER
        rw [encRight_tail_zero_sep0, encRight_tail_succ, encRight_zero_sep0,
          ← zero_cons_encRight R₁,
          encRight_eq_zero_cons_tail R₁]
        simpa using raw_d0_L00 default (encRight R₁).tail
      exact ⟨cfg_ER [] ((1, 0) :: incHead R₁), hs, Or.inl ⟨.ER, [], (1, 0) :: incHead R₁, rfl⟩⟩
    · rw [hb1]
      have hs : (cfg_ER [] ((0, 1) :: R₁)) [target_tm]⊢⁺ cfg_ER [] ((1, 0) :: (0, 0) :: R₁) := by
        unfold cfg_ER
        rw [encRight_tail_zero_sep1, encRight_tail_succ, encRight_zero_sep0, encRight_zero_sep0,
          encRight_eq_zero_cons_tail R₁]
        simpa using raw_d0_b1_L00 default (encRight R₁).tail
      exact ⟨cfg_ER [] ((1, 0) :: (0, 0) :: R₁), hs, Or.inl ⟨.ER, [], (1, 0) :: (0, 0) :: R₁, rfl⟩⟩
  · have hmodL : cfg_ER ((0, bL) :: L₁) ((0, b % 2) :: R₁) = cfg_ER ((0, bL % 2) :: L₁) ((0,
      b % 2) :: R₁) := by
      unfold cfg_ER; rw [encLeft_mod2]
    rw [hmodL]
    rcases mod2_cases bL with hbL0 | hbL1
    · rw [hbL0]
      rcases mod2_cases b with hb0 | hb1
      · rw [hb0]
        have hs : (cfg_ER ((0, 0) :: L₁) ((0, 0) :: R₁)) [target_tm]⊢⁺ cfg_ER L₁ ((0, 0) :: (0,
          0) :: R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_zero_sep0, encLeft_eq_zero_cons_tail L₁, Turing.ListBlank.tail_cons,
            encRight_tail_zero_sep0,
            encRight_tail_zero_sep0, encRight_zero_sep0, encRight_eq_zero_cons_tail R₁]
          exact raw_d0_L10 (encLeft L₁).tail (encRight R₁).tail
        exact
          ⟨cfg_ER L₁ ((0, 0) :: (0, 0) :: R₁), hs, Or.inl ⟨.ER, L₁, (0, 0) :: (0, 0) :: R₁, rfl⟩⟩
      · rw [hb1]
        have hs : (cfg_ER ((0, 0) :: L₁) ((0, 1) :: R₁)) [target_tm]⊢⁺ cfg_ER L₁ ((0, 0) :: (0,
          1) :: R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_zero_sep0, encLeft_eq_zero_cons_tail L₁, Turing.ListBlank.tail_cons,
            encRight_tail_zero_sep1,
            encRight_tail_zero_sep0, encRight_zero_sep1, encRight_eq_zero_cons_tail R₁]
          exact raw_d0_b1_L10 (encLeft L₁).tail (encRight R₁).tail
        exact
          ⟨cfg_ER L₁ ((0, 0) :: (0, 1) :: R₁), hs, Or.inl ⟨.ER, L₁, (0, 0) :: (0, 1) :: R₁, rfl⟩⟩
    · rw [hbL1]
      rcases mod2_cases b with hb0 | hb1
      · rw [hb0]
        have hs : (cfg_ER ((0, 1) :: L₁) ((0, 0) :: R₁)) [target_tm]⊢⁺ cfg_ER L₁ ((1, 0) :: (0,
          0) :: R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_zero_sep1, encLeft_eq_zero_cons_tail L₁, Turing.ListBlank.tail_cons,
            encRight_tail_zero_sep0,
            encRight_tail_succ, encRight_zero_sep0, encRight_zero_sep0,
              encRight_eq_zero_cons_tail R₁]
          exact raw_d0_L110 (encLeft L₁).tail (encRight R₁).tail
        exact
          ⟨cfg_ER L₁ ((1, 0) :: (0, 0) :: R₁), hs, Or.inl ⟨.ER, L₁, (1, 0) :: (0, 0) :: R₁, rfl⟩⟩
      · rw [hb1]
        have hs : (cfg_ER ((0, 1) :: L₁) ((0, 1) :: R₁)) [target_tm]⊢⁺ cfg_ER L₁ ((1, 0) :: (0,
          1) :: R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_zero_sep1, encLeft_eq_zero_cons_tail L₁, Turing.ListBlank.tail_cons,
            encRight_tail_zero_sep1,
            encRight_tail_succ, encRight_zero_sep0, encRight_zero_sep1,
              encRight_eq_zero_cons_tail R₁]
          exact raw_d0_b1_L110 (encLeft L₁).tail (encRight R₁).tail
        exact
          ⟨cfg_ER L₁ ((1, 0) :: (0, 1) :: R₁), hs, Or.inl ⟨.ER, L₁, (1, 0) :: (0, 1) :: R₁, rfl⟩⟩
  · have hmodL : cfg_ER ((1, bL) :: L₁) ((0, b % 2) :: R₁) = cfg_ER ((1, bL % 2) :: L₁) ((0,
      b % 2) :: R₁) := by
      unfold cfg_ER; rw [encLeft_mod2]
    rw [hmodL]
    rcases mod2_cases bL with hbL0 | hbL1
    · rw [hbL0]
      rcases mod2_cases b with hb0 | hb1
      · rw [hb0]
        have hs : (cfg_ER ((1, 0) :: L₁) ((0, 0) :: R₁)) [target_tm]⊢⁺ cfg_ER (incHead L₁) ((0,
          1) :: incHead R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_succ, encLeft_zero_sep0, encLeft_incHead_tail, encRight_tail_zero_sep0,
            encRight_tail_zero_sep1, ← zero_cons_encRight R₁, encRight_eq_zero_cons_tail R₁]
          exact raw_d0_L01 (encLeft L₁) (encRight R₁).tail
        exact ⟨cfg_ER (incHead L₁) ((0, 1) :: incHead R₁), hs,
          Or.inl ⟨.ER, incHead L₁, (0, 1) :: incHead R₁, rfl⟩⟩
      · rw [hb1]
        have hs : (cfg_ER ((1, 0) :: L₁) ((0, 1) :: R₁)) [target_tm]⊢⁺ cfg_ER (incHead L₁) ((0,
          1) :: (0, 0) :: R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_succ, encLeft_zero_sep0, encLeft_incHead_tail, encRight_tail_zero_sep1,
            encRight_tail_zero_sep1, encRight_zero_sep0, encRight_eq_zero_cons_tail R₁]
          exact raw_d0_b1_L01 (encLeft L₁) (encRight R₁).tail
        exact ⟨cfg_ER (incHead L₁) ((0, 1) :: (0, 0) :: R₁), hs,
          Or.inl ⟨.ER, incHead L₁, (0, 1) :: (0, 0) :: R₁, rfl⟩⟩
    · rw [hbL1]
      rcases mod2_cases b with hb0 | hb1
      · rw [hb0]
        have hs : (cfg_ER ((1, 1) :: L₁) ((0, 0) :: R₁)) [target_tm]⊢⁺ cfg_ER ((0, 0) :: L₁) ((0,
          1) :: incHead R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_succ, encLeft_zero_sep1, encLeft_tail_zero_sep0, encRight_tail_zero_sep0,
            encRight_tail_zero_sep1, ← zero_cons_encRight R₁, encRight_eq_zero_cons_tail R₁]
          exact raw_d0_L01 ((1 : Fin 2) >> encLeft L₁) (encRight R₁).tail
        exact ⟨cfg_ER ((0, 0) :: L₁) ((0, 1) :: incHead R₁), hs,
          Or.inl ⟨.ER, (0, 0) :: L₁, (0, 1) :: incHead R₁, rfl⟩⟩
      · rw [hb1]
        have hs : (cfg_ER ((1, 1) :: L₁) ((0, 1) :: R₁)) [target_tm]⊢⁺ cfg_ER ((0, 0) :: L₁) ((0,
          1) :: (0, 0) :: R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_succ, encLeft_zero_sep1, encLeft_tail_zero_sep0, encRight_tail_zero_sep1,
            encRight_tail_zero_sep1, encRight_zero_sep0, encRight_eq_zero_cons_tail R₁]
          exact raw_d0_b1_L01 ((1 : Fin 2) >> encLeft L₁) (encRight R₁).tail
        exact ⟨cfg_ER ((0, 0) :: L₁) ((0, 1) :: (0, 0) :: R₁), hs,
          Or.inl ⟨.ER, (0, 0) :: L₁, (0, 1) :: (0, 0) :: R₁, rfl⟩⟩
  · rcases mod2_cases b with hb0 | hb1
    · rw [hb0]
      have hs : (cfg_ER ((a + 2, bL) :: L₁) ((0, 0) :: R₁)) [target_tm]⊢⁺ cfg_ER ((a,
        bL) :: L₁) ((1, 0) :: incHead R₁) := by
        unfold cfg_ER
        rw [encLeft_tail_succ (a + 1), encLeft_succ a, encLeft_eq_zero_cons_tail ((a, bL) :: L₁),
          Turing.ListBlank.tail_cons,
          encRight_tail_zero_sep0, encRight_tail_succ, encRight_zero_sep0, ← zero_cons_encRight R₁,
          encRight_eq_zero_cons_tail R₁]
        exact raw_d0_L00 (encLeft ((a, bL) :: L₁)).tail (encRight R₁).tail
      exact ⟨cfg_ER ((a, bL) :: L₁) ((1, 0) :: incHead R₁), hs,
        Or.inl ⟨.ER, (a, bL) :: L₁, (1, 0) :: incHead R₁, rfl⟩⟩
    · rw [hb1]
      have hs : (cfg_ER ((a + 2, bL) :: L₁) ((0, 1) :: R₁)) [target_tm]⊢⁺ cfg_ER ((a,
        bL) :: L₁) ((1, 0) :: (0, 0) :: R₁) := by
        unfold cfg_ER
        rw [encLeft_tail_succ (a + 1), encLeft_succ a, encLeft_eq_zero_cons_tail ((a, bL) :: L₁),
          Turing.ListBlank.tail_cons,
          encRight_tail_zero_sep1, encRight_tail_succ, encRight_zero_sep0, encRight_zero_sep0,
          encRight_eq_zero_cons_tail R₁]
        exact raw_d0_b1_L00 (encLeft ((a, bL) :: L₁)).tail (encRight R₁).tail
      exact ⟨cfg_ER ((a, bL) :: L₁) ((1, 0) :: (0, 0) :: R₁), hs,
        Or.inl ⟨.ER, (a, bL) :: L₁, (1, 0) :: (0, 0) :: R₁, rfl⟩⟩

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | ER =>
    dsimp only [evalStackCfg]
    rcases R with _ | ⟨⟨_ | d, b⟩, R₁⟩
    · exact reachesRet_closes_ER L (bounce_R [] (encLeft L).tail)
    · exact close_d0 L b R₁
    · have heq : cfg_ER L ((d + 1,
        b) :: R₁) = ((encLeft L).tail {{E}}> encRight ((d, b) :: R₁)) := by
        unfold cfg_ER; rw [encRight_tail_succ]
      rw [heq]
      exact reachesRet_closes_ER L (bounce_R ((d, b) :: R₁) (encLeft L).tail)
  | ER_Step =>
    dsimp only [evalStackCfg]
    exact reachesRet_closes_ER L
      (unwind_01 (bounce_R R ((0 : Fin 2) >> (1 : Fin 2) >> (encLeft L).tail)))

private theorem init_step_9 (W Z : ListBlank (Fin 2)) :
    (⟨some E,
      ⟨0, W,
        (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z⟩⟩ : Cfg (Fin 2) (Fin 6))
          [target_tm]⊢⁺
    (((1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) :=
      by
  execute 9

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.ER, [(1, 0)], [(0, 1), (0, 0)], ?_, by decide, ⟨(1, 0), by simp, le_rfl⟩⟩
  rw [init_nil]
  dsimp only [evalStackCfg, cfg_ER]
  rw [encLeft_tail_succ, encLeft_zero_sep0, encLeft_nil,
    encRight_tail_zero_sep1, encRight_zero_sep0, encRight_nil]
  execute 25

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
  refine ⟨1, 1, 1, 2, 1, 1, 1, 2,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro a b L; rfl
  · intro d b R; rfl

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.ER, .ER_Step], by decide, ?_⟩
  intro m; cases m <;> simp

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | ER => exact ⟨E, .tail [], .tail [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | ER_Step =>
    exact ⟨E, .tail [0, 1], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩

-- ============================================================================
-- Wave 16: Multi-Step Contractions, Non-Halting Closures, and `ValidStack791`
-- ============================================================================

private theorem er_d0_peel2_sep0_step (a bL : ℕ) (L₁ R₁ : List (ℕ × ℕ)) :
    (cfg_ER ((a + 2, bL) :: L₁) ((0, 0) :: R₁)) [target_tm]⊢⁺
      cfg_ER ((a, bL) :: L₁) ((1, 0) :: incHead R₁) := by
  unfold cfg_ER
  rw [encLeft_tail_succ (a + 1), encLeft_succ a, encLeft_eq_zero_cons_tail ((a, bL) :: L₁),
      Turing.ListBlank.tail_cons, encRight_tail_zero_sep0, encRight_tail_succ,
      encRight_zero_sep0, ← zero_cons_encRight R₁, encRight_eq_zero_cons_tail R₁]
  exact raw_d0_L00 (encLeft ((a, bL) :: L₁)).tail (encRight R₁).tail

private theorem er_d0_peel2_sep1_step (a bL : ℕ) (L₁ R₁ : List (ℕ × ℕ)) :
    (cfg_ER ((a + 2, bL) :: L₁) ((0, 1) :: R₁)) [target_tm]⊢⁺
      cfg_ER ((a, bL) :: L₁) ((1, 0) :: (0, 0) :: R₁) := by
  unfold cfg_ER
  rw [encLeft_tail_succ (a + 1), encLeft_succ a, encLeft_eq_zero_cons_tail ((a, bL) :: L₁),
      Turing.ListBlank.tail_cons, encRight_tail_zero_sep1, encRight_tail_succ,
      encRight_zero_sep0, encRight_zero_sep0, encRight_eq_zero_cons_tail R₁]
  exact raw_d0_b1_L00 (encLeft ((a, bL) :: L₁)).tail (encRight R₁).tail

private theorem er_d0_zero_sep0_step (L₁ R₁ : List (ℕ × ℕ)) :
    (cfg_ER ((0, 0) :: L₁) ((0, 0) :: R₁)) [target_tm]⊢⁺
      cfg_ER L₁ ((0, 0) :: (0, 0) :: R₁) := by
  unfold cfg_ER
  rw [encLeft_tail_zero_sep0, encLeft_eq_zero_cons_tail L₁, Turing.ListBlank.tail_cons,
      encRight_tail_zero_sep0, encRight_tail_zero_sep0, encRight_zero_sep0,
      encRight_eq_zero_cons_tail R₁]
  exact raw_d0_L10 (encLeft L₁).tail (encRight R₁).tail

private theorem replicate_zero_sep0_snoc (m : ℕ) (xs : List (ℕ × ℕ)) :
    List.replicate m (0, 0) ++ ((0, 0) :: xs) =
      (0, 0) :: (List.replicate m (0, 0) ++ xs) := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, ih]

private theorem er_d0_zero_sep0_sweep (m : ℕ) :
    ∀ (L₁ R₁ : List (ℕ × ℕ)),
      (cfg_ER (List.replicate m (0, 0) ++ L₁) ((0, 0) :: R₁)) [target_tm]⊢*
        cfg_ER L₁ (List.replicate (m + 1) (0, 0) ++ R₁) := by
  induction m with
  | zero =>
    intro L₁ R₁
    exact ⟨0, rfl⟩
  | succ m' ih =>
    intro L₁ R₁
    simp only [List.replicate_succ, List.cons_append]
    have h1 := er_d0_zero_sep0_step (List.replicate m' (0, 0) ++ L₁) R₁
    have h2 := ih L₁ ((0, 0) :: R₁)
    rw [List.replicate_succ, List.cons_append, replicate_zero_sep0_snoc] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

private theorem er_d0_zero_sep1_step (L₁ R₁ : List (ℕ × ℕ)) :
    (cfg_ER ((0, 0) :: L₁) ((0, 1) :: R₁)) [target_tm]⊢⁺
      cfg_ER L₁ ((0, 0) :: (0, 1) :: R₁) := by
  unfold cfg_ER
  rw [encLeft_tail_zero_sep0, encLeft_eq_zero_cons_tail L₁, Turing.ListBlank.tail_cons,
      encRight_tail_zero_sep1, encRight_tail_zero_sep0, encRight_zero_sep1,
      encRight_eq_zero_cons_tail R₁]
  exact raw_d0_b1_L10 (encLeft L₁).tail (encRight R₁).tail

private def ReachesRetSafe (W : ListBlank (Fin 2)) (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
    ∃ R', cfg' = Ret0_1 W R' ∨ cfg' = Ret1_0 W R' ∨ cfg' = Ret1_1 W R' ∨ cfg' = Ret2_1 W R'

private theorem reachesRetSafe_closes_ER_nonhalting (L : List (ℕ × ℕ)) {cfg : Cfg (Fin 2) (Fin 6)}
    (h : ReachesRetSafe (encLeft L).tail cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases h with ⟨cfg', hplus, R', h0 | h10 | h11 | h2⟩
  · subst h0
    have heq : Ret0_1 (encLeft L).tail R' = cfg_ER L ((0, 1) :: R') := by
      unfold Ret0_1 cfg_ER; rw [encRight_tail_zero_sep1]
    rw [heq] at hplus
    exact ⟨cfg_ER L ((0, 1) :: R'), hplus, ⟨.ER, L, (0, 1) :: R', rfl⟩⟩
  · subst h10
    rcases L with _ | ⟨⟨_ | a, bL⟩, L₁⟩
    · have heq : Ret1_0 (encLeft []).tail R' = cfg_ER [(0, 0)] ((0, 0) :: R') := by
        unfold Ret1_0 cfg_ER; rw [encLeft_tail_zero_sep0, encRight_tail_zero_sep0]; simp
      rw [heq] at hplus
      exact ⟨cfg_ER [(0, 0)] ((0, 0) :: R'), hplus, ⟨.ER, [(0, 0)], (0, 0) :: R', rfl⟩⟩
    · rw [encLeft_mod2] at hplus
      rcases mod2_cases bL with hb0 | hb1
      · rw [hb0] at hplus
        have heq : Ret1_0 (encLeft ((0, 0) :: L₁)).tail R' = cfg_ER ((0, 1) :: L₁) ((0,
          0) :: R') := by
          unfold Ret1_0 cfg_ER;
            rw [encLeft_tail_zero_sep0, encLeft_tail_zero_sep1, encRight_tail_zero_sep0]
        rw [heq] at hplus
        exact ⟨cfg_ER ((0, 1) :: L₁) ((0, 0) :: R'), hplus, ⟨.ER, (0, 1) :: L₁, (0, 0) :: R', rfl⟩⟩
      · rw [hb1] at hplus
        have hs : (Ret1_0 (encLeft ((0, 1) :: L₁)).tail R') [target_tm]⊢⁺ cfg_ER (incHead L₁) ((0,
          1) :: (0, 0) :: R') := by
          unfold Ret1_0 cfg_ER
          rw [encLeft_tail_zero_sep1, encLeft_incHead_tail, encRight_tail_zero_sep1,
            encRight_zero_sep0,
            encRight_eq_zero_cons_tail R']
          exact raw_u11_Ret1_0 (encLeft L₁) (encRight R').tail
        exact ⟨cfg_ER (incHead L₁) ((0, 1) :: (0, 0) :: R'), stepPlus_trans hplus hs,
          ⟨.ER, incHead L₁, (0, 1) :: (0, 0) :: R', rfl⟩⟩
    · have heq : Ret1_0 (encLeft ((a + 1, bL) :: L₁)).tail R' = cfg_ER ((0, 0) :: (a,
        bL) :: L₁) ((0, 0) :: R') := by
        unfold Ret1_0 cfg_ER;
          rw [encLeft_tail_succ, encLeft_tail_zero_sep0, encRight_tail_zero_sep0]
      rw [heq] at hplus
      exact ⟨cfg_ER ((0, 0) :: (a, bL) :: L₁) ((0, 0) :: R'), hplus,
        ⟨.ER, (0, 0) :: (a, bL) :: L₁, (0, 0) :: R', rfl⟩⟩
  · subst h11
    rcases L with _ | ⟨⟨_ | a, bL⟩, L₁⟩
    · have heq : Ret1_1 (encLeft []).tail R' = cfg_ER [(0, 0)] ((0, 1) :: R') := by
        unfold Ret1_1 cfg_ER; rw [encLeft_tail_zero_sep0, encRight_tail_zero_sep1]; simp
      rw [heq] at hplus
      exact ⟨cfg_ER [(0, 0)] ((0, 1) :: R'), hplus, ⟨.ER, [(0, 0)], (0, 1) :: R', rfl⟩⟩
    · rw [encLeft_mod2] at hplus
      rcases mod2_cases bL with hb0 | hb1
      · rw [hb0] at hplus
        have heq : Ret1_1 (encLeft ((0, 0) :: L₁)).tail R' = cfg_ER ((0, 1) :: L₁) ((0,
          1) :: R') := by
          unfold Ret1_1 cfg_ER;
            rw [encLeft_tail_zero_sep0, encLeft_tail_zero_sep1, encRight_tail_zero_sep1]
        rw [heq] at hplus
        exact ⟨cfg_ER ((0, 1) :: L₁) ((0, 1) :: R'), hplus, ⟨.ER, (0, 1) :: L₁, (0, 1) :: R', rfl⟩⟩
      · rw [hb1] at hplus
        have hs : (Ret1_1 (encLeft ((0, 1) :: L₁)).tail R') [target_tm]⊢⁺ cfg_ER (incHead L₁) ((0,
          1) :: (0, 1) :: R') := by
          unfold Ret1_1 cfg_ER
          rw [encLeft_tail_zero_sep1, encLeft_incHead_tail, encRight_tail_zero_sep1,
            encRight_zero_sep1,
            encRight_eq_zero_cons_tail R']
          exact raw_u111_Ret0_1 (encLeft L₁) (encRight R').tail
        exact ⟨cfg_ER (incHead L₁) ((0, 1) :: (0, 1) :: R'), stepPlus_trans hplus hs,
          ⟨.ER, incHead L₁, (0, 1) :: (0, 1) :: R', rfl⟩⟩
    · have heq : Ret1_1 (encLeft ((a + 1, bL) :: L₁)).tail R' = cfg_ER ((0, 0) :: (a,
        bL) :: L₁) ((0, 1) :: R') := by
        unfold Ret1_1 cfg_ER;
          rw [encLeft_tail_succ, encLeft_tail_zero_sep0, encRight_tail_zero_sep1]
      rw [heq] at hplus
      exact ⟨cfg_ER ((0, 0) :: (a, bL) :: L₁) ((0, 1) :: R'), hplus,
        ⟨.ER, (0, 0) :: (a, bL) :: L₁, (0, 1) :: R', rfl⟩⟩
  · subst h2
    rcases L with _ | ⟨⟨_ | a, bL⟩, L₁⟩
    · have heq : Ret2_1 (encLeft []).tail R' = cfg_ER [(0, 1)] ((0, 1) :: R') := by
        unfold Ret2_1 cfg_ER; rw [encLeft_tail_zero_sep1, encRight_tail_zero_sep1]; simp
      rw [heq] at hplus
      exact ⟨cfg_ER [(0, 1)] ((0, 1) :: R'), hplus, ⟨.ER, [(0, 1)], (0, 1) :: R', rfl⟩⟩
    · rw [encLeft_mod2] at hplus
      rcases mod2_cases bL with hb0 | hb1
      · rw [hb0] at hplus
        have hs : (Ret2_1 (encLeft ((0, 0) :: L₁)).tail R') [target_tm]⊢⁺ cfg_ER (incHead L₁) ((0,
          1) :: (0, 1) :: R') := by
          unfold Ret2_1 cfg_ER
          rw [encLeft_tail_zero_sep0, encLeft_incHead_tail, encRight_tail_zero_sep1,
            encRight_zero_sep1,
            encRight_eq_zero_cons_tail R']
          exact raw_u111_Ret0_1 (encLeft L₁) (encRight R').tail
        exact ⟨cfg_ER (incHead L₁) ((0, 1) :: (0, 1) :: R'), stepPlus_trans hplus hs,
          ⟨.ER, incHead L₁, (0, 1) :: (0, 1) :: R', rfl⟩⟩
      · rw [hb1] at hplus
        have hs : (Ret2_1 (encLeft ((0, 1) :: L₁)).tail R') [target_tm]⊢⁺ cfg_ER ((0, 0) :: L₁) ((0,
          1) :: (0, 1) :: R') := by
          unfold Ret2_1 cfg_ER
          rw [encLeft_tail_zero_sep1, encLeft_tail_zero_sep0, encRight_tail_zero_sep1,
            encRight_zero_sep1,
            encRight_eq_zero_cons_tail R']
          exact raw_u111_Ret1_1 (encLeft L₁) (encRight R').tail
        exact ⟨cfg_ER ((0, 0) :: L₁) ((0, 1) :: (0, 1) :: R'), stepPlus_trans hplus hs,
          ⟨.ER, (0, 0) :: L₁, (0, 1) :: (0, 1) :: R', rfl⟩⟩
    · have heq : Ret2_1 (encLeft ((a + 1, bL) :: L₁)).tail R' = cfg_ER ((0, 1) :: (a,
        bL) :: L₁) ((0, 1) :: R') := by
        unfold Ret2_1 cfg_ER;
          rw [encLeft_tail_succ, encLeft_tail_zero_sep1, encRight_tail_zero_sep1]
      rw [heq] at hplus
      exact ⟨cfg_ER ((0, 1) :: (a, bL) :: L₁) ((0, 1) :: R'), hplus,
        ⟨.ER, (0, 1) :: (a, bL) :: L₁, (0, 1) :: R', rfl⟩⟩

private theorem close_d0_nonhalting (L : List (ℕ × ℕ)) (b : ℕ) (R₁ : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ER L ((0, b) :: R₁)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  have hmod : cfg_ER L ((0, b) :: R₁) = cfg_ER L ((0, b % 2) :: R₁) := by
    unfold cfg_ER; rw [encRight_mod2]
  rw [hmod]
  rcases L with _ | ⟨⟨_ | _ | a, bL⟩, L₁⟩
  · rcases mod2_cases b with hb0 | hb1
    · rw [hb0]
      have hs : (cfg_ER [] ((0, 0) :: R₁)) [target_tm]⊢⁺ cfg_ER [] ((1, 0) :: incHead R₁) := by
        unfold cfg_ER
        rw [encRight_tail_zero_sep0, encRight_tail_succ, encRight_zero_sep0,
          ← zero_cons_encRight R₁,
          encRight_eq_zero_cons_tail R₁]
        simpa using raw_d0_L00 default (encRight R₁).tail
      exact ⟨cfg_ER [] ((1, 0) :: incHead R₁), hs, ⟨.ER, [], (1, 0) :: incHead R₁, rfl⟩⟩
    · rw [hb1]
      have hs : (cfg_ER [] ((0, 1) :: R₁)) [target_tm]⊢⁺ cfg_ER [] ((1, 0) :: (0, 0) :: R₁) := by
        unfold cfg_ER
        rw [encRight_tail_zero_sep1, encRight_tail_succ, encRight_zero_sep0, encRight_zero_sep0,
          encRight_eq_zero_cons_tail R₁]
        simpa using raw_d0_b1_L00 default (encRight R₁).tail
      exact ⟨cfg_ER [] ((1, 0) :: (0, 0) :: R₁), hs, ⟨.ER, [], (1, 0) :: (0, 0) :: R₁, rfl⟩⟩
  · have hmodL : cfg_ER ((0, bL) :: L₁) ((0, b % 2) :: R₁) = cfg_ER ((0, bL % 2) :: L₁) ((0,
      b % 2) :: R₁) := by
      unfold cfg_ER; rw [encLeft_mod2]
    rw [hmodL]
    rcases mod2_cases bL with hbL0 | hbL1
    · rw [hbL0]
      rcases mod2_cases b with hb0 | hb1
      · rw [hb0]
        exact ⟨cfg_ER L₁ ((0, 0) :: (0, 0) :: R₁), er_d0_zero_sep0_step L₁ R₁,
          ⟨.ER, L₁, (0, 0) :: (0, 0) :: R₁, rfl⟩⟩
      · rw [hb1]
        exact ⟨cfg_ER L₁ ((0, 0) :: (0, 1) :: R₁), er_d0_zero_sep1_step L₁ R₁,
          ⟨.ER, L₁, (0, 0) :: (0, 1) :: R₁, rfl⟩⟩
    · rw [hbL1]
      rcases mod2_cases b with hb0 | hb1
      · rw [hb0]
        have hs : (cfg_ER ((0, 1) :: L₁) ((0, 0) :: R₁)) [target_tm]⊢⁺ cfg_ER L₁ ((1, 0) :: (0,
          0) :: R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_zero_sep1, encLeft_eq_zero_cons_tail L₁, Turing.ListBlank.tail_cons,
            encRight_tail_zero_sep0,
            encRight_tail_succ, encRight_zero_sep0, encRight_zero_sep0,
              encRight_eq_zero_cons_tail R₁]
          exact raw_d0_L110 (encLeft L₁).tail (encRight R₁).tail
        exact ⟨cfg_ER L₁ ((1, 0) :: (0, 0) :: R₁), hs, ⟨.ER, L₁, (1, 0) :: (0, 0) :: R₁, rfl⟩⟩
      · rw [hb1]
        have hs : (cfg_ER ((0, 1) :: L₁) ((0, 1) :: R₁)) [target_tm]⊢⁺ cfg_ER L₁ ((1, 0) :: (0,
          1) :: R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_zero_sep1, encLeft_eq_zero_cons_tail L₁, Turing.ListBlank.tail_cons,
            encRight_tail_zero_sep1,
            encRight_tail_succ, encRight_zero_sep0, encRight_zero_sep1,
              encRight_eq_zero_cons_tail R₁]
          exact raw_d0_b1_L110 (encLeft L₁).tail (encRight R₁).tail
        exact ⟨cfg_ER L₁ ((1, 0) :: (0, 1) :: R₁), hs, ⟨.ER, L₁, (1, 0) :: (0, 1) :: R₁, rfl⟩⟩
  · have hmodL : cfg_ER ((1, bL) :: L₁) ((0, b % 2) :: R₁) = cfg_ER ((1, bL % 2) :: L₁) ((0,
      b % 2) :: R₁) := by
      unfold cfg_ER; rw [encLeft_mod2]
    rw [hmodL]
    rcases mod2_cases bL with hbL0 | hbL1
    · rw [hbL0]
      rcases mod2_cases b with hb0 | hb1
      · rw [hb0]
        have hs : (cfg_ER ((1, 0) :: L₁) ((0, 0) :: R₁)) [target_tm]⊢⁺ cfg_ER (incHead L₁) ((0,
          1) :: incHead R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_succ, encLeft_zero_sep0, encLeft_incHead_tail, encRight_tail_zero_sep0,
            encRight_tail_zero_sep1, ← zero_cons_encRight R₁, encRight_eq_zero_cons_tail R₁]
          exact raw_d0_L01 (encLeft L₁) (encRight R₁).tail
        exact ⟨cfg_ER (incHead L₁) ((0, 1) :: incHead R₁), hs,
          ⟨.ER, incHead L₁, (0, 1) :: incHead R₁, rfl⟩⟩
      · rw [hb1]
        have hs : (cfg_ER ((1, 0) :: L₁) ((0, 1) :: R₁)) [target_tm]⊢⁺ cfg_ER (incHead L₁) ((0,
          1) :: (0, 0) :: R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_succ, encLeft_zero_sep0, encLeft_incHead_tail, encRight_tail_zero_sep1,
            encRight_tail_zero_sep1, encRight_zero_sep0, encRight_eq_zero_cons_tail R₁]
          exact raw_d0_b1_L01 (encLeft L₁) (encRight R₁).tail
        exact ⟨cfg_ER (incHead L₁) ((0, 1) :: (0, 0) :: R₁), hs,
          ⟨.ER, incHead L₁, (0, 1) :: (0, 0) :: R₁, rfl⟩⟩
    · rw [hbL1]
      rcases mod2_cases b with hb0 | hb1
      · rw [hb0]
        have hs : (cfg_ER ((1, 1) :: L₁) ((0, 0) :: R₁)) [target_tm]⊢⁺ cfg_ER ((0, 0) :: L₁) ((0,
          1) :: incHead R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_succ, encLeft_zero_sep1, encLeft_tail_zero_sep0, encRight_tail_zero_sep0,
            encRight_tail_zero_sep1, ← zero_cons_encRight R₁, encRight_eq_zero_cons_tail R₁]
          exact raw_d0_L01 ((1 : Fin 2) >> encLeft L₁) (encRight R₁).tail
        exact ⟨cfg_ER ((0, 0) :: L₁) ((0, 1) :: incHead R₁), hs,
          ⟨.ER, (0, 0) :: L₁, (0, 1) :: incHead R₁, rfl⟩⟩
      · rw [hb1]
        have hs : (cfg_ER ((1, 1) :: L₁) ((0, 1) :: R₁)) [target_tm]⊢⁺ cfg_ER ((0, 0) :: L₁) ((0,
          1) :: (0, 0) :: R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_succ, encLeft_zero_sep1, encLeft_tail_zero_sep0, encRight_tail_zero_sep1,
            encRight_tail_zero_sep1, encRight_zero_sep0, encRight_eq_zero_cons_tail R₁]
          exact raw_d0_b1_L01 ((1 : Fin 2) >> encLeft L₁) (encRight R₁).tail
        exact ⟨cfg_ER ((0, 0) :: L₁) ((0, 1) :: (0, 0) :: R₁), hs,
          ⟨.ER, (0, 0) :: L₁, (0, 1) :: (0, 0) :: R₁, rfl⟩⟩
  · rcases mod2_cases b with hb0 | hb1
    · rw [hb0]
      exact ⟨cfg_ER ((a, bL) :: L₁) ((1, 0) :: incHead R₁),
        er_d0_peel2_sep0_step a bL L₁ R₁, ⟨.ER, (a, bL) :: L₁, (1, 0) :: incHead R₁, rfl⟩⟩
    · rw [hb1]
      exact ⟨cfg_ER ((a, bL) :: L₁) ((1, 0) :: (0, 0) :: R₁),
        er_d0_peel2_sep1_step a bL L₁ R₁, ⟨.ER, (a, bL) :: L₁, (1, 0) :: (0, 0) :: R₁, rfl⟩⟩

private theorem mode_ER_nil_R_nonhalting (L : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ER L []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  have hsafe : ReachesRetSafe (encLeft L).tail (cfg_ER L []) := by
    refine ⟨Ret1_1 (encLeft L).tail [], ?_, [], Or.inr (Or.inr (Or.inl rfl))⟩
    simpa [cfg_ER, Ret1_1, encRight] using raw_base_five_zeros (encLeft L).tail default
  exact reachesRetSafe_closes_ER_nonhalting L hsafe

private theorem mode_ER_ge5_R_nonhalting (L : List (ℕ × ℕ)) (d' b : ℕ) (R₁ : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ER L ((d' + 5, b) :: R₁)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  have hsafe : ReachesRetSafe (encLeft L).tail (cfg_ER L ((d' + 5, b) :: R₁)) := by
    refine ⟨Ret1_1 (encLeft L).tail ((d' + 1, b % 2) :: R₁), ?_,
            (d' + 1, b % 2) :: R₁, Or.inr (Or.inr (Or.inl rfl))⟩
    unfold cfg_ER Ret1_1
    rw [encRight_tail_succ (d' + 4), encRight_mod2 (d' + 4) b R₁,
        encRight_succ (d' + 3), encRight_succ (d' + 2), encRight_succ (d' + 1), encRight_succ d',
        encRight_eq_zero_cons_tail ((d', b % 2) :: R₁)]
    exact raw_base_five_zeros (encLeft L).tail (encRight ((d', b % 2) :: R₁)).tail
  exact reachesRetSafe_closes_ER_nonhalting L hsafe

private def normStack2 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: xs => (a, b % 2) :: normStack2 xs

private theorem encLeft_normStack2 (L : List (ℕ × ℕ)) :
    encLeft (normStack2 L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons hd L' ih =>
    rcases hd with ⟨a, b⟩
    simp only [normStack2, encLeft_cons, Nat.mod_mod, ih]

private theorem encRight_normStack2 (R : List (ℕ × ℕ)) :
    encRight (normStack2 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons hd R' ih =>
    rcases hd with ⟨d, b⟩
    simp only [normStack2, encRight_cons, Nat.mod_mod, ih]

private theorem normStack2_valid (xs : List (ℕ × ℕ)) :
    ∀ p ∈ normStack2 xs, p.2 < 2 := by
  induction xs with
  | nil => intro p hp; cases hp
  | cons hd xs' ih =>
    rcases hd with ⟨a, b⟩
    intro p hp
    simp only [normStack2, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact Nat.mod_lt b (by decide)
    · exact ih p hp'

private def ValidStack791 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ (m : StackMode) (L R : List (ℕ × ℕ)),
    cfg = evalStackCfg m L R ∧
    (∀ p ∈ L, p.2 < 2) ∧ (∀ p ∈ R, p.2 < 2)

private theorem validStack791_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack791 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_iff_validStack791 (cfg : Cfg (Fin 2) (Fin 6)) :
    IsInStackSystem cfg ↔ ValidStack791 cfg := by
  constructor
  · rintro ⟨m, L, R, rfl⟩
    refine ⟨m, normStack2 L, normStack2 R, ?_, normStack2_valid L, normStack2_valid R⟩
    cases m with
    | ER =>
      dsimp only [evalStackCfg, cfg_ER]
      rw [encLeft_normStack2, encRight_normStack2]
    | ER_Step =>
      dsimp only [evalStackCfg]
      rw [encLeft_normStack2, encRight_normStack2]
  · exact validStack791_subset cfg

private theorem init_reaches_validStack791 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack791 cfg₀ := by
  refine ⟨cfg_ER [(0, 0)] [(0, 1)], ?_, ⟨.ER, [(0, 0)], [(0, 1)], rfl, by decide, by decide⟩⟩
  have h := init_step_9 default default
  unfold cfg_ER
  rw [encLeft_tail_zero_sep0, encRight_tail_zero_sep1]
  rw [init_nil]
  simpa [encLeft, encRight] using h

private theorem validStack791_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack791 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack791 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hplus, hsys | hhalt⟩ := stack_system_closed cfg (validStack791_subset cfg h)
  · exact ⟨cfg', hplus, Or.inl ((isInStackSystem_iff_validStack791 cfg').mp hsys)⟩
  · exact ⟨cfg', hplus, Or.inr hhalt⟩

/-! ### Section 7B: Sub-Alphabet Non-Halting Shields, Turnarounds, and Halting Counterexamples -/

private theorem reachesRetSafe_stepPlus {W : ListBlank (Fin 2)} {cfg₁ cfg₂ : Cfg (Fin 2) (Fin 6)}
    (h1 : cfg₁ [target_tm]⊢⁺ cfg₂) (h2 : ReachesRetSafe W cfg₂) :
    ReachesRetSafe W cfg₁ := by
  rcases h2 with ⟨cfg', hplus, hret⟩
  exact ⟨cfg', stepPlus_trans h1 hplus, hret⟩

private theorem unwind_01_safe {W : ListBlank (Fin 2)} {cfg : Cfg (Fin 2) (Fin 6)}
    (h : ReachesRetSafe ((0 : Fin 2) >> (1 : Fin 2) >> W) cfg) :
    ReachesRetSafe W cfg := by
  rcases h with ⟨cfg', hplus, R', h0 | h10 | h11 | h2⟩
  · subst h0
    have hs : (Ret0_1 ((0 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret0_1 W ((0,
      0) :: R') := by
      unfold Ret0_1
      rw [encRight_zero_sep0, encRight_eq_zero_cons_tail R']
      exact raw_u01_Ret0_1 W (encRight R').tail
    exact ⟨Ret0_1 W ((0, 0) :: R'), stepPlus_trans hplus hs, (0, 0) :: R', Or.inl rfl⟩
  · subst h10
    have hs : (Ret1_0 ((0 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_0 W ((0,
      0) :: R') := by
      unfold Ret1_0
      rw [encRight_zero_sep0, encRight_eq_zero_cons_tail R']
      exact raw_u01_Ret1_0 W (encRight R').tail
    exact ⟨Ret1_0 W ((0, 0) :: R'), stepPlus_trans hplus hs, (0, 0) :: R', Or.inr (Or.inl rfl)⟩
  · subst h11
    have hs : (Ret1_1 ((0 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_0 W ((0,
      1) :: R') := by
      unfold Ret1_1 Ret1_0
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u01_Ret1_1 W (encRight R').tail
    exact ⟨Ret1_0 W ((0, 1) :: R'), stepPlus_trans hplus hs, (0, 1) :: R', Or.inr (Or.inl rfl)⟩
  · subst h2
    have hs : (Ret2_1 ((0 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_1 W ((0,
      0) :: incHead R') := by
      unfold Ret2_1 Ret1_1
      rw [encRight_zero_sep0, ← zero_cons_encRight R', encRight_eq_zero_cons_tail R']
      exact raw_u01_Ret2_1 W (encRight R').tail
    exact ⟨Ret1_1 W ((0, 0) :: incHead R'), stepPlus_trans hplus hs,
      (0, 0) :: incHead R', Or.inr (Or.inr (Or.inl rfl))⟩

private theorem unwind_111_safe {W : ListBlank (Fin 2)} {cfg : Cfg (Fin 2) (Fin 6)}
    (h : ReachesRetSafe ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) cfg) :
    ReachesRetSafe W cfg := by
  rcases h with ⟨cfg', hplus, R', h0 | h10 | h11 | h2⟩
  · subst h0
    have hs : (Ret0_1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret0_1 W
      ((0, 1) :: R') := by
      unfold Ret0_1
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret0_1 W (encRight R').tail
    exact ⟨Ret0_1 W ((0, 1) :: R'), stepPlus_trans hplus hs, (0, 1) :: R', Or.inl rfl⟩
  · subst h10
    have hs : (Ret1_0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_1 W
      ((0, 0) :: R') := by
      unfold Ret1_0 Ret1_1
      rw [encRight_zero_sep0, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret1_0 W (encRight R').tail
    exact ⟨Ret1_1 W ((0, 0) :: R'), stepPlus_trans hplus hs,
      (0, 0) :: R', Or.inr (Or.inr (Or.inl rfl))⟩
  · subst h11
    have hs : (Ret1_1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_1 W
      ((0, 1) :: R') := by
      unfold Ret1_1
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret1_1 W (encRight R').tail
    exact ⟨Ret1_1 W ((0, 1) :: R'), stepPlus_trans hplus hs,
      (0, 1) :: R', Or.inr (Or.inr (Or.inl rfl))⟩
  · subst h2
    have hs : (Ret2_1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret2_1 W
      ((0, 1) :: R') := by
      unfold Ret2_1
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret2_1 W (encRight R').tail
    exact ⟨Ret2_1 W ((0, 1) :: R'), stepPlus_trans hplus hs,
      (0, 1) :: R', Or.inr (Or.inr (Or.inr rfl))⟩

private theorem unwind_11_safe {W : ListBlank (Fin 2)} {cfg : Cfg (Fin 2) (Fin 6)}
    (h : ReachesRetSafe ((1 : Fin 2) >> (1 : Fin 2) >> W) cfg) :
    ReachesRetSafe W cfg := by
  rcases h with ⟨cfg', hplus, R', h0 | h10 | h11 | h2⟩
  · subst h0
    exact ⟨Ret2_1 W R', hplus, R', Or.inr (Or.inr (Or.inr rfl))⟩
  · subst h10
    have hs : (Ret1_0 ((1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret0_1 W ((0,
      0) :: R') := by
      unfold Ret1_0 Ret0_1
      rw [encRight_zero_sep0, encRight_eq_zero_cons_tail R']
      exact raw_u11_Ret1_0 W (encRight R').tail
    exact ⟨Ret0_1 W ((0, 0) :: R'), stepPlus_trans hplus hs, (0, 0) :: R', Or.inl rfl⟩
  · subst h11
    have hs : (Ret1_1 ((1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret0_1 W ((0,
      1) :: R') := by
      unfold Ret1_1 Ret0_1
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret0_1 W (encRight R').tail
    exact ⟨Ret0_1 W ((0, 1) :: R'), stepPlus_trans hplus hs, (0, 1) :: R', Or.inl rfl⟩
  · subst h2
    have hs : (Ret2_1 ((1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_1 W ((0,
      1) :: R') := by
      unfold Ret2_1 Ret1_1
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret1_1 W (encRight R').tail
    exact ⟨Ret1_1 W ((0, 1) :: R'), stepPlus_trans hplus hs,
      (0, 1) :: R', Or.inr (Or.inr (Or.inl rfl))⟩

/-- Right-stack sub-alphabet shield excluding inner run length `3` (outer head `4`). -/
private def NoThreeR (R : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ R, p.1 ≠ 3

/-- Safe right-stack bounce under `NoThreeR R`: never encounters the `1RB_0LE_---` halt
  transition. -/
private theorem bounce_R_safe (R : List (ℕ × ℕ)) (hR : NoThreeR R) (W : ListBlank (Fin 2)) :
    ReachesRetSafe W (W {{E}}> encRight R) := by
  induction R generalizing W with
  | nil =>
    have hs : (W {{E}}> encRight []) [target_tm]⊢⁺ Ret1_1 W [] := by
      simpa [Ret1_1, encRight] using raw_base_five_zeros W default
    exact ⟨Ret1_1 W [], hs, [], Or.inr (Or.inr (Or.inl rfl))⟩
  | cons hd R₁ ih =>
    rcases hd with ⟨d, b⟩
    have hd_ne : d ≠ 3 := hR (d, b) (List.mem_cons.mpr (Or.inl rfl))
    have hR₁ : NoThreeR R₁ := fun p hp => hR p (List.mem_cons.mpr (Or.inr hp))
    rw [encRight_mod2]
    rcases d with _ | _ | _ | _ | d'
    · rcases mod2_cases b with hb0 | hb1
      · rw [hb0, encRight_zero_sep0]
        exact unwind_01_safe (reachesRetSafe_stepPlus (raw_step_0_0 W (encRight R₁))
          (ih hR₁ ((0 : Fin 2) >> (1 : Fin 2) >> W)))
      · rw [hb1]
        have hs : (W {{E}}> encRight ((0, 1) :: R₁)) [target_tm]⊢⁺ Ret0_1 W (incHead R₁) := by
          unfold Ret0_1
          rw [encRight_zero_sep1, ← zero_cons_encRight R₁, encRight_eq_zero_cons_tail R₁]
          exact raw_base_0_1 W (encRight R₁).tail
        exact ⟨Ret0_1 W (incHead R₁), hs, incHead R₁, Or.inl rfl⟩
    · rcases mod2_cases b with hb0 | hb1
      · rw [hb0, encRight_succ, encRight_zero_sep0]
        exact unwind_111_safe (reachesRetSafe_stepPlus (raw_step_1_0 W (encRight R₁))
          (ih hR₁ ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W)))
      · rw [hb1]
        have hs : (W {{E}}> encRight ((1, 1) :: R₁)) [target_tm]⊢⁺ Ret0_1 W ((0, 0) :: R₁) := by
          unfold Ret0_1
          rw [encRight_succ, encRight_zero_sep1, encRight_zero_sep0, encRight_eq_zero_cons_tail R₁]
          exact raw_base_1_1 W (encRight R₁).tail
        exact ⟨Ret0_1 W ((0, 0) :: R₁), hs, (0, 0) :: R₁, Or.inl rfl⟩
    · rcases mod2_cases b with hb0 | hb1
      · rw [hb0, encRight_succ, encRight_succ, encRight_zero_sep0]
        exact unwind_11_safe (unwind_01_safe (reachesRetSafe_stepPlus (raw_step_2_0 W (encRight R₁))
          (ih hR₁ ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W))))
      · rw [hb1]
        have hs : (W {{E}}> encRight ((2, 1) :: R₁)) [target_tm]⊢⁺ Ret2_1 W (incHead R₁) := by
          unfold Ret2_1
          rw [encRight_succ, encRight_succ, encRight_zero_sep1, ← zero_cons_encRight R₁,
            encRight_eq_zero_cons_tail R₁]
          exact raw_base_2_1 W (encRight R₁).tail
        exact ⟨Ret2_1 W (incHead R₁), hs, incHead R₁, Or.inr (Or.inr (Or.inr rfl))⟩
    · exact absurd rfl hd_ne
    · have hs : (W {{E}}> encRight ((d' + 4, b % 2) :: R₁)) [target_tm]⊢⁺ Ret1_1 W ((d' + 1,
        b % 2) :: R₁) := by
        unfold Ret1_1
        rw [encRight_succ (d' + 3), encRight_succ (d' + 2), encRight_succ (d' + 1),
          encRight_succ d',
          encRight_eq_zero_cons_tail ((d', b % 2) :: R₁)]
        exact raw_base_five_zeros W (encRight ((d', b % 2) :: R₁)).tail
      exact ⟨Ret1_1 W ((d' + 1, b % 2) :: R₁), hs,
        (d' + 1, b % 2) :: R₁, Or.inr (Or.inr (Or.inl rfl))⟩

/-- Non-halting right-stack shield in mode `ER`: when `d₀ ≠ 3` and `NoThreeR R₁`,
`cfg_ER L ((d₀ + 1, b) :: R₁)` exits the inner bounce without halting into `ValidStack791`. -/
private theorem mode_ER_noThree_tail_nonhalting (L : List (ℕ × ℕ)) (d₀ b : ℕ) (R₁ : List (ℕ × ℕ))
    (hd₀ : d₀ ≠ 3) (hR₁ : NoThreeR R₁) :
    ∃ cfg', ((cfg_ER L ((d₀ + 1, b) :: R₁)) [target_tm]⊢⁺ cfg') ∧ ValidStack791 cfg' := by
  have heq : cfg_ER L ((d₀ + 1, b) :: R₁) = ((encLeft L).tail {{E}}> encRight ((d₀, b) :: R₁)) := by
    unfold cfg_ER; rw [encRight_tail_succ]
  have hR : NoThreeR ((d₀, b) :: R₁) := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hd₀
    · exact hR₁ p hp'
  have hsafe : ReachesRetSafe (encLeft L).tail (cfg_ER L ((d₀ + 1, b) :: R₁)) := by
    rw [heq]
    exact bounce_R_safe ((d₀, b) :: R₁) hR (encLeft L).tail
  obtain ⟨cfg', hstep, hsys⟩ := reachesRetSafe_closes_ER_nonhalting L hsafe
  exact ⟨cfg', hstep, (isInStackSystem_iff_validStack791 cfg').mp hsys⟩

/-- Non-halting odd-separator shield in mode `ER`: when the head right-stack item has `b = 1`
and `d₀ < 3` (head run length `1, 2, 3`), the right scan returns immediately into `ValidStack791`
regardless of the tail `R₁`. -/
private theorem mode_ER_sep1_le3_nonhalting (L : List (ℕ × ℕ)) (d₀ : ℕ) (R₁ : List (ℕ × ℕ))
    (hd₀ : d₀ < 3) :
    ∃ cfg', ((cfg_ER L ((d₀ + 1, 1) :: R₁)) [target_tm]⊢⁺ cfg') ∧ ValidStack791 cfg' := by
  have heq : cfg_ER L ((d₀ + 1, 1) :: R₁) = ((encLeft L).tail {{E}}> encRight ((d₀, 1) :: R₁)) := by
    unfold cfg_ER; rw [encRight_tail_succ]
  have hsafe : ReachesRetSafe (encLeft L).tail (cfg_ER L ((d₀ + 1, 1) :: R₁)) := by
    rw [heq]
    rcases d₀ with _ | _ | _ | d'
    · have hs : ((encLeft L).tail {{E}}> encRight ((0, 1) :: R₁)) [target_tm]⊢⁺
          Ret0_1 (encLeft L).tail (incHead R₁) := by
        unfold Ret0_1
        rw [encRight_zero_sep1, ← zero_cons_encRight R₁, encRight_eq_zero_cons_tail R₁]
        exact raw_base_0_1 (encLeft L).tail (encRight R₁).tail
      exact ⟨Ret0_1 (encLeft L).tail (incHead R₁), hs, incHead R₁, Or.inl rfl⟩
    · have hs : ((encLeft L).tail {{E}}> encRight ((1, 1) :: R₁)) [target_tm]⊢⁺
          Ret0_1 (encLeft L).tail ((0, 0) :: R₁) := by
        unfold Ret0_1
        rw [encRight_succ, encRight_zero_sep1, encRight_zero_sep0, encRight_eq_zero_cons_tail R₁]
        exact raw_base_1_1 (encLeft L).tail (encRight R₁).tail
      exact ⟨Ret0_1 (encLeft L).tail ((0, 0) :: R₁), hs, (0, 0) :: R₁, Or.inl rfl⟩
    · have hs : ((encLeft L).tail {{E}}> encRight ((2, 1) :: R₁)) [target_tm]⊢⁺
          Ret2_1 (encLeft L).tail (incHead R₁) := by
        unfold Ret2_1
        rw [encRight_succ, encRight_succ, encRight_zero_sep1, ← zero_cons_encRight R₁,
          encRight_eq_zero_cons_tail R₁]
        exact raw_base_2_1 (encLeft L).tail (encRight R₁).tail
      exact ⟨Ret2_1 (encLeft L).tail (incHead R₁), hs,
        incHead R₁, Or.inr (Or.inr (Or.inr rfl))⟩
    · omega
  obtain ⟨cfg', hstep, hsys⟩ := reachesRetSafe_closes_ER_nonhalting L hsafe
  exact ⟨cfg', hstep, (isInStackSystem_iff_validStack791 cfg').mp hsys⟩

/-- Explicit halting branch in mode `ER`: when the head right-stack item has run length `4`
(`d₀ = 3`), the right scan hits `1RB_0LE_---` in 4 TM steps via `raw_halt_3`. -/
private theorem mode_ER_four_halts (L : List (ℕ × ℕ)) (b : ℕ) (R₁ : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ER L ((4, b) :: R₁)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have heq : cfg_ER L ((4, b) :: R₁) = ((encLeft L).tail {{E}}> encRight ((3, b % 2) :: R₁)) := by
    unfold cfg_ER; rw [encRight_tail_succ 3, encRight_mod2]
  rw [heq]
  rcases mod2_cases b with hb0 | hb1
  · rw [hb0, encRight_succ, encRight_succ, encRight_succ, encRight_zero_sep0]
    exact ⟨_, raw_halt_3 (encLeft L).tail (encRight R₁), isNone_step_D_one _ _⟩
  · rw [hb1, encRight_succ, encRight_succ, encRight_succ, encRight_zero_sep1]
    exact ⟨_, raw_halt_3 (encLeft L).tail ((1 : Fin 2) >> encRight R₁), isNone_step_D_one _ _⟩

/-- Explicit halting counterexample inside `ValidStack791` with head run length `4` on `R`. -/
private theorem counterexample_validStack_ER_four_halts (R₁ : List (ℕ × ℕ)) (hR₁ : ∀ p ∈ R₁,
  p.2 < 2) :
    ValidStack791 (cfg_ER [] ((4, 0) :: R₁)) ∧
      ∃ cfg', ((cfg_ER [] ((4, 0) :: R₁)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨.ER, [], (4, 0) :: R₁, rfl, by decide, ?_⟩, mode_ER_four_halts [] 0 R₁⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp'
  · decide
  · exact hR₁ p hp'

/-- Multi-step halting preimage inside `ValidStack791` starting from a configuration satisfying
`NoThreeR`:
`cfg_ER [] ((0, 0) :: (2, 0) :: R₁)` increments `(2, 0)` to `(3, 0)` via `incHead`, reaching
`cfg_ER [] ((1, 0) :: (3, 0) :: R₁)`,
  whose subsequent right-stack bounce recurses into `(3, 0)` and halts. -/
private theorem counterexample_validStack_ER_00_30_halts (R₁ : List (ℕ × ℕ)) (hR₁ : ∀ p ∈ R₁,
  p.2 < 2) :
    ValidStack791 (cfg_ER [] ((0, 0) :: (2, 0) :: R₁)) ∧
      ∃ cfg', ((cfg_ER [] ((0, 0) :: (2, 0) :: R₁)) [target_tm]⊢⁺ cfg') ∧
        (step target_tm cfg').isNone := by
  refine ⟨⟨.ER, [], (0, 0) :: (2, 0) :: R₁, rfl, by decide, ?_⟩, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp1
    · decide
    · rcases List.mem_cons.mp hp1 with rfl | hp2
      · decide
      · exact hR₁ p hp2
  · have hs1 : (cfg_ER [] ((0, 0) :: (2, 0) :: R₁)) [target_tm]⊢⁺
        cfg_ER [] ((1, 0) :: incHead ((2, 0) :: R₁)) := by
      unfold cfg_ER
      rw [encRight_tail_zero_sep0, encRight_tail_succ, encRight_zero_sep0,
        ← zero_cons_encRight ((2, 0) :: R₁), encRight_eq_zero_cons_tail ((2, 0) :: R₁)]
      simpa using raw_d0_L00 default (encRight ((2, 0) :: R₁)).tail
    have hs2 : (cfg_ER [] ((1, 0) :: (3, 0) :: R₁)) [target_tm]⊢⁺
        (((0 : Fin 2) >> (1 : Fin 2) >> (encLeft []).tail) {{E}}>
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight R₁))
            := by
      unfold cfg_ER
      rw [encRight_tail_succ 0, encRight_zero_sep0,
        encRight_succ 2, encRight_succ 1, encRight_succ 0, encRight_zero_sep0]
      exact raw_step_0_0 (encLeft []).tail _
    have hs3 := raw_halt_3 ((0 : Fin 2) >> (1 : Fin 2) >> (encLeft []).tail) (encRight R₁)
    exact ⟨_, stepPlus_trans (stepPlus_trans hs1 hs2) hs3, isNone_step_D_one _ _⟩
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
  refine Or.inr ⟨.ER, .ER_Step, (1, 0), id, id, fun _ => le_rfl, ?_⟩
  intro z L R
  dsimp only [evalStackCfg, cfg_ER]
  rw [encRight_tail_succ, encRight_zero_sep0]
  exact raw_step_0_0 (encLeft L).tail (encRight (z :: R))

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
    ⟨StackMode, (0 : Fin 2), (1 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inr ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LAHHH_1RF0LD
