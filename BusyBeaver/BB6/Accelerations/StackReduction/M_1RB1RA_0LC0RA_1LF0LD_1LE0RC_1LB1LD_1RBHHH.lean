/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---`

Formal `HasStackReduction` proof for `1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---`,
a 4-mode (`BL`, `BB`, `AR`, `AB`) `(1, 2)`-separator pair-stack (`dSym = 1, sSym = 0`)
using the conserved slot budget and reverse-lexicographic `lexVal` termination proof,
mirrored E1 sibling of `1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RBHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 5, 1 => none

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack

private def A : Fin 6 := 4
private def B : Fin 6 := 1
private def C : Fin 6 := 2
private def D : Fin 6 := 5
private def E : Fin 6 := 0
private def F : Fin 6 := 3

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

private theorem stepPlus_stepPlus {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ}
    (h₁ : c₁ [M]⊢⁺ c₂) (h₂ : c₂ [M]⊢⁺ c₃) : c₁ [M]⊢⁺ c₃ :=
  stepPlus_stepStar_stepPlus h₁ (stepPlus_stepStar h₂)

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
private theorem list_pow_add (l : List Γ) (n m : Nat) : l^(n + m) = l^n ++ l^m :=
  BusyBeaver.list_pow_add l n m

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+ (([1] : List (Fin 2)) ^ (1 * d + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * a + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)

private def enc1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: R => (([1] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> enc1 R)

@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem enc1_nil : enc1 [] = default := rfl
@[simp] private theorem enc1_cons (a : ℕ) (R : List ℕ) :
    enc1 (a :: R) = (([1] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> enc1 R) := rfl

private theorem encRight_cons_even (a b : ℕ) (L : List (ℕ × ℕ)) (hb : b % 2 = 0) :
    encRight ((a, b) :: L) = (([1] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> encRight L) := by
  simp only [encRight, hb, Nat.add_zero, Nat.one_mul]
  rfl

private theorem encRight_cons_odd (a b : ℕ) (L : List (ℕ × ℕ)) (hb : b % 2 = 1) :
    encRight ((a,
      b) :: L) = (([1] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> (0 : Fin 2) >> encRight L) :=
        by
  simp only [encRight, hb, Nat.one_mul]
  rfl

private theorem encLeft_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((d, b) :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> encLeft R) := by
  simp only [encLeft, Nat.mod_one, Nat.add_zero, Nat.one_mul]
  rfl

private theorem encLeft_eq_enc1 (R : List (ℕ × ℕ)) : encLeft R = enc1 (R.map Prod.fst) := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    rw [encLeft_cons, List.map_cons, enc1_cons, ih]

@[simp] private theorem encRight_cons_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encRight ((a, b) :: L)).head = (1 : Fin 2) := by
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · rw [encRight_cons_even a b L hb]; simp
  · rw [encRight_cons_odd a b L hb]; simp

@[simp] private theorem cons_one_encRight_tail (a b : ℕ) (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> (encRight ((a, b) :: L)).tail = encRight ((a, b) :: L) := by
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · rw [encRight_cons_even a b L hb]; simp
  · rw [encRight_cons_odd a b L hb]; simp

@[simp] private theorem encLeft_cons_head (d b : ℕ) (R : List (ℕ × ℕ)) :
    (encLeft ((d, b) :: R)).head = (1 : Fin 2) := by
  rw [encLeft_cons]; simp

@[simp] private theorem cons_one_encLeft_tail (d b : ℕ) (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> (encLeft ((d, b) :: R)).tail = encLeft ((d, b) :: R) := by
  rw [encLeft_cons]; simp

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail,
    encRight_nil, encLeft_nil, enc1_nil, encRight_cons_head, cons_one_encRight_tail,
    encLeft_cons_head, cons_one_encLeft_tail, multiStep_zero]
  try rfl))

local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail,
    encRight_cons_head, cons_one_encRight_tail, encLeft_cons_head, cons_one_encLeft_tail]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
    zero_cons_default, default_head, default_tail,
    encRight_cons_head, cons_one_encRight_tail, encLeft_cons_head, cons_one_encLeft_tail]))

local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

private theorem encRight_succ_even (a b : ℕ) (L : List (ℕ × ℕ)) (hb : b % 2 = 0) :
    encRight ((a + 1, b) :: L) = (1 : Fin 2) >> encRight ((a, b) :: L) := by
  rw [encRight_cons_even (a + 1) b L hb, encRight_cons_even a b L hb]
  simp

private theorem encRight_succ_odd (a b : ℕ) (L : List (ℕ × ℕ)) (hb : b % 2 = 1) :
    encRight ((a + 1, b) :: L) = (1 : Fin 2) >> encRight ((a, b) :: L) := by
  rw [encRight_cons_odd (a + 1) b L hb, encRight_cons_odd a b L hb]
  simp

private theorem encRight_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a + 1, b) :: L) = (1 : Fin 2) >> encRight ((a, b) :: L) := by
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · exact encRight_succ_even a b L hb
  · exact encRight_succ_odd a b L hb

private theorem encRight_zero_zero (L : List (ℕ × ℕ)) :
    encRight ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encRight L := by
  rw [encRight_cons_even 0 0 L rfl]; simp

private theorem encRight_zero_one (L : List (ℕ × ℕ)) :
    encRight ((0, 1) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight L := by
  rw [encRight_cons_odd 0 1 L rfl]; simp

private theorem encRight_bumpHead (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight L = encRight (bumpHead L) := by
  cases L with
  | nil =>
    rw [bumpHead, encRight_zero_zero, encRight_nil, zero_cons_default]
  | cons p xs =>
    rcases p with ⟨a, b⟩
    rw [bumpHead, encRight_succ]

private theorem cyc_L_E_1_11_11_1 (k : ℕ) (l r : ListBlank (Fin 2)) :
    (r {{E}}> (([1] : List (Fin 2)) ^ k +> l)) [target_tm]⊢*
    (((([1] : List (Fin 2)) ^ k) +> r) {{E}}> l) := by
  induction k generalizing l r with
  | zero =>
    finish
  | succ k ih =>
    simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]
    have h1 : (r {{E}}> ((1 : Fin 2) >> (([1] : List (Fin 2)) ^ k +> l))) [target_tm]⊢⁺
        (((1 : Fin 2) >> r) {{E}}> (([1] : List (Fin 2)) ^ k +> l)) := by
      execute 1
    have h2 := ih l ((1 : Fin 2) >> r)
    have h3 : (([1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> r) =
        (([1] : List (Fin 2)) ^ (k + 1)) +> r := by
      rw [list_pow_add, listblank_append_right_assoc]
      rfl
    rw [h3] at h2
    exact stepPlus_stepStar (stepPlus_stepStar_stepPlus h1 h2)

private theorem step_BL_even (a b : ℕ) (hb : b % 2 = 0) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (Z {{B}}> (encRight ((a, b) :: L))) [target_tm]⊢⁺
    (((([1] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> Z)) {{B}}> (encRight L)) := by
  rw [encRight_cons_even a b L hb]
  simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]
  have h1 : (Z {{B}}> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a) +>
    ((0 : Fin 2) >> encRight L)))) [target_tm]⊢⁺
      (((0 : Fin 2) >> Z) {{E}}> (((([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encRight L)))) :=
        by
    execute 1
  have h2 := cyc_L_E_1_11_11_1 a ((0 : Fin 2) >> encRight L) ((0 : Fin 2) >> Z)
  have h3 : (((([1] : List (Fin 2)) ^ a) +>
    ((0 : Fin 2) >> Z)) {{E}}> ((0 : Fin 2) >> encRight L)) [target_tm]⊢⁺
      (((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> Z))) {{B}}> (encRight L)) :=
        by
    execute 1
  exact stepPlus_stepPlus (stepPlus_stepStar_stepPlus h1 h2) h3

private theorem step_BL_odd (a b : ℕ) (hb : b % 2 = 1) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (Z {{B}}> (encRight ((a, b) :: L))) [target_tm]⊢⁺
    ⟨some B, ⟨0, (([1] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> Z), encRight L⟩⟩ := by
  rw [encRight_cons_odd a b L hb]
  simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]
  have h1 : (Z {{B}}> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a) +>
    ((0 : Fin 2) >> (0 : Fin 2) >> encRight L)))) [target_tm]⊢⁺
      (((0 : Fin 2) >> Z) {{E}}> (((([1] : List (Fin 2)) ^ a) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> encRight L)))) := by
    execute 1
  have h2 := cyc_L_E_1_11_11_1 a ((0 : Fin 2) >> (0 : Fin 2) >> encRight L) ((0 : Fin 2) >> Z)
  have h3 : (((([1] : List (Fin 2)) ^ a) +>
    ((0 : Fin 2) >> Z)) {{E}}> ((0 : Fin 2) >> (0 : Fin 2) >> encRight L)) [target_tm]⊢⁺
      ⟨some B,
        ⟨0, (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> Z)), encRight L⟩⟩ := by
    execute 1
  exact stepPlus_stepPlus (stepPlus_stepStar_stepPlus h1 h2) h3

private theorem step_BB_zero (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    ⟨some B, ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> Z, encRight L⟩⟩ [target_tm]⊢⁺
    (Z <{{A}} (encRight ((0, 1) :: L))) := by
  rw [encRight_zero_one]
  execute 3

private theorem step_BB_succ (d : ℕ) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    ⟨some B, ⟨0, (([1] : List (Fin 2)) ^ (d + 2)) +> ((0 : Fin 2) >> Z), encRight L⟩⟩ [target_tm]⊢⁺
    (((([1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> Z)) {{B}}> (encRight ((0, 0) :: L))) := by
  rw [encRight_zero_zero]
  simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]
  execute 5

private theorem step_AR_zero (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (0 : Fin 2) >> Z) <{{A}} (encRight L)) [target_tm]⊢⁺
    (Z <{{A}} (encRight (bumpHead (bumpHead L)))) := by
  rw [← encRight_bumpHead, ← encRight_bumpHead]
  execute 2

private theorem step_AR_one (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z) <{{A}} (encRight L)) [target_tm]⊢⁺
    ⟨some A, ⟨0, Z, encRight ((0, 0) :: L)⟩⟩ := by
  rw [encRight_zero_zero]
  execute 4

private theorem step_AR_plus2 (d : ℕ) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((([1] : List (Fin 2)) ^ (d + 3)) +> ((0 : Fin 2) >> Z)) <{{A}} (encRight L)) [target_tm]⊢⁺
    (((([1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> Z)) <{{A}} (encRight ((0, 0) :: L))) := by
  rw [encRight_zero_zero]
  simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]
  execute 4

private inductive MItem where
  | zero : MItem
  | run (d : ℕ) : MItem

private def encM (Z : ListBlank (Fin 2)) : List MItem → ListBlank (Fin 2)
  | [] => Z
  | .zero :: M => (0 : Fin 2) >> encM Z M
  | .run d :: M => (([1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> encM Z M)

@[simp] private theorem encM_nil (Z : ListBlank (Fin 2)) : encM Z [] = Z := rfl
@[simp] private theorem encM_cons_zero (Z : ListBlank (Fin 2)) (M : List MItem) :
    encM Z (.zero :: M) = (0 : Fin 2) >> encM Z M := rfl
@[simp] private theorem encM_cons_run (Z : ListBlank (Fin 2)) (d : ℕ) (M : List MItem) :
    encM Z (.run d :: M) = (([1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> encM Z M) := rfl

private theorem encM_append (Z : ListBlank (Fin 2)) (K M : List MItem) :
    encM Z (K ++ M) = encM (encM Z M) K := by
  induction K with
  | nil => rfl
  | cons x K' ih =>
    cases x with
    | zero => simp [ih]
    | run d => simp [ih]

private theorem step_BB_succ_BL (d : ℕ) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    ⟨some B, ⟨0, (([1] : List (Fin 2)) ^ (d + 2)) +> ((0 : Fin 2) >> Z), encRight L⟩⟩ [target_tm]⊢⁺
    (((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d + 1)) +>
      ((0 : Fin 2) >> Z))) {{B}}> (encRight L)) := by
  have h1 := step_BB_succ d L Z
  have h2 := step_BL_even 0 0 rfl L ((([1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> Z))
  simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list, listblank_append_cons,
    listblank_append_nil] at h2
  exact stepPlus_stepPlus h1 h2

private theorem step_EL_even (a b : ℕ) (hb : b % 2 = 0) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> Z) {{E}}> (encRight ((a, b) :: L))) [target_tm]⊢⁺
    (((([1] : List (Fin 2)) ^ (a + 2)) +> ((0 : Fin 2) >> Z)) {{B}}> (encRight L)) := by
  rw [encRight_cons_even a b L hb]
  have h2 := cyc_L_E_1_11_11_1 (a + 1) ((0 : Fin 2) >> encRight L) ((0 : Fin 2) >> Z)
  have h3 : (((([1] : List (Fin 2)) ^ (a + 1)) +>
    ((0 : Fin 2) >> Z)) {{E}}> ((0 : Fin 2) >> encRight L)) [target_tm]⊢⁺
      (((([1] : List (Fin 2)) ^ (a + 2)) +> ((0 : Fin 2) >> Z)) {{B}}> (encRight L)) := by
    change (((([1] : List (Fin 2)) ^ (a + 1)) +>
      ((0 : Fin 2) >> Z)) {{E}}> ((0 : Fin 2) >> encRight L)) [target_tm]⊢⁺
      (((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (a + 1)) +>
        ((0 : Fin 2) >> Z))) {{B}}> (encRight L))
    execute 1
  exact stepStar_stepPlus_stepPlus h2 h3

private theorem step_EL_odd (a b : ℕ) (hb : b % 2 = 1) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> Z) {{E}}> (encRight ((a, b) :: L))) [target_tm]⊢⁺
    ⟨some B, ⟨0, (([1] : List (Fin 2)) ^ (a + 2)) +> ((0 : Fin 2) >> Z), encRight L⟩⟩ := by
  rw [encRight_cons_odd a b L hb]
  have h2 := cyc_L_E_1_11_11_1 (a + 1) ((0 : Fin 2) >> (0 : Fin 2) >> encRight L) ((0 : Fin 2) >> Z)
  have h3 : (((([1] : List (Fin 2)) ^ (a + 1)) +>
    ((0 : Fin 2) >> Z)) {{E}}> ((0 : Fin 2) >> (0 : Fin 2) >> encRight L)) [target_tm]⊢⁺
      ⟨some B, ⟨0, (([1] : List (Fin 2)) ^ (a + 2)) +> ((0 : Fin 2) >> Z), encRight L⟩⟩ := by
    change (((([1] : List (Fin 2)) ^ (a + 1)) +>
      ((0 : Fin 2) >> Z)) {{E}}> ((0 : Fin 2) >> (0 : Fin 2) >> encRight L)) [target_tm]⊢⁺
      ⟨some B,
        ⟨0, (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> Z)), encRight L⟩⟩
    execute 1
  exact stepStar_stepPlus_stepPlus h2 h3

private theorem step_AB_to_EL (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    ⟨some A, ⟨0, (1 : Fin 2) >> Z, encRight L⟩⟩ [target_tm]⊢⁺
    (((0 : Fin 2) >> Z) {{E}}> (encRight (bumpHead L))) := by
  rw [← encRight_bumpHead]
  execute 2

private theorem step_AB_zero (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    ⟨some A, ⟨0, (0 : Fin 2) >> Z, encRight L⟩⟩ [target_tm]⊢⁺
    ⟨some B, ⟨0, Z, encRight (bumpHead L)⟩⟩ := by
  rw [← encRight_bumpHead]
  execute 1

private theorem step_AB_run_zero (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    ⟨some A, ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> Z, encRight L⟩⟩ [target_tm]⊢⁺
    (((0 : Fin 2) >> (0 : Fin 2) >> Z) {{E}}> (encRight (bumpHead L))) :=
  step_AB_to_EL L ((0 : Fin 2) >> Z)

private theorem step_AB_run_succ (d : ℕ) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    ⟨some A, ⟨0, (([1] : List (Fin 2)) ^ (d + 2)) +> ((0 : Fin 2) >> Z), encRight L⟩⟩ [target_tm]⊢⁺
    (((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d + 1)) +>
      ((0 : Fin 2) >> Z))) {{E}}> (encRight (bumpHead L))) := by
  simpa only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons] using
    step_AB_to_EL L ((([1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> Z))

private theorem step_BB_item_zero (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    ⟨some B, ⟨0, (0 : Fin 2) >> Z, encRight L⟩⟩ [target_tm]⊢⁺
    (Z <{{D}} (encRight ((0, 0) :: L))) := by
  rw [encRight_zero_zero]
  execute 2

private theorem step_AR_two (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((([1] : List (Fin 2)) ^ 3) +> ((0 : Fin 2) >> Z)) <{{A}} (encRight L)) [target_tm]⊢⁺
    (Z <{{A}} (encRight ((2, 0) :: L))) := by
  have h1 := step_AR_plus2 0 L Z
  have h2 := step_AR_zero ((0, 0) :: L) Z
  exact stepPlus_stepPlus h1 h2

private theorem step_DR_zero (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> Z) <{{D}} (encRight L)) [target_tm]⊢⁺
    (((1 : Fin 2) >> Z) {{B}}> (encRight L)) := by
  execute 1

private theorem step_DR_one_isNone (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (step target_tm (((1 : Fin 2) >> Z) <{{D}} (encRight L))).isNone = true := by
  simp [step, target_tm, D]

private def slot_d : ℕ → ℕ
  | 0 => 1
  | d + 1 => d / 2 + 1

private def slotOdd : ℕ → ℕ
  | 0 => 0
  | d + 1 => slot_d d

private def slotM : MItem → ℕ
  | .zero => 1
  | .run d => slot_d d

private def slotsM : List MItem → ℕ
  | [] => 0
  | x :: M => slotM x + slotsM M

@[simp] private theorem slotsM_nil : slotsM [] = 0 := rfl
@[simp] private theorem slotsM_cons (x : MItem) (M : List MItem) : slotsM (x :: M) = slotM x +
  slotsM M := rfl

private def slotsL_rec : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (a, b) :: rest =>
    if b % 2 = 0 then slot_d a + slotsL_rec rest
    else slotOdd a + match rest with
      | [] => 1
      | _ :: _ => 1 + slotsL_rec rest

private theorem slot_d_pos (d : ℕ) : 1 ≤ slot_d d := by
  cases d <;> simp [slot_d]

private theorem slotM_pos (x : MItem) : 1 ≤ slotM x := by
  cases x with
  | zero => decide
  | run d => exact slot_d_pos d

private theorem slot_d_mono (d : ℕ) : slot_d d ≤ slot_d (d + 1) := by
  cases d with
  | zero => decide
  | succ d' => simp [slot_d]; omega

private theorem slot_d_succ_le (d : ℕ) : slot_d (d + 1) ≤ slot_d d + 1 := by
  cases d with
  | zero => decide
  | succ d' => simp [slot_d]; omega

private theorem slot_d_add2_le (d : ℕ) : slot_d (d + 2) ≤ slot_d d + 1 := by
  cases d <;> simp [slot_d]

private theorem slot_d_add3 (d : ℕ) : slot_d (d + 3) = slot_d (d + 1) + 1 := by
  simp [slot_d]

private theorem slotOdd_succ_le (a : ℕ) : slotOdd (a + 1) ≤ slotOdd a + 1 := by
  cases a with
  | zero => simp [slotOdd, slot_d]
  | succ d => simpa [slotOdd] using slot_d_succ_le d

private theorem slotOdd_add2_le (a : ℕ) : slotOdd (a + 2) ≤ slotOdd a + 1 := by
  cases a with
  | zero => simp [slotOdd, slot_d]
  | succ d => simpa [slotOdd] using slot_d_add2_le d

private theorem slotsL_rec_pos (L : List (ℕ × ℕ)) : 1 ≤ slotsL_rec L := by
  cases L with
  | nil => decide
  | cons p rest =>
    rcases p with ⟨a, b⟩
    simp only [slotsL_rec]
    split_ifs
    · have := slot_d_pos a; omega
    · cases rest <;> dsimp <;> omega

private theorem slotsL_rec_cons_even (a b : ℕ) (hb : b % 2 = 0) (L : List (ℕ × ℕ)) :
    slotsL_rec ((a, b) :: L) = slot_d a + slotsL_rec L := by
  simp [slotsL_rec, hb]

private theorem slotsL_rec_cons_odd (a b : ℕ) (hb : b % 2 = 1) (L : List (ℕ × ℕ)) :
    slotsL_rec ((a, b) :: L) = slotOdd a + slotsL_rec ((0, 1) :: L) := by
  simp [slotsL_rec, hb, slotOdd]

private theorem slotsL_rec_zero_one_le (L : List (ℕ × ℕ)) :
    slotsL_rec ((0, 1) :: L) ≤ 1 + slotsL_rec L := by
  cases L <;> simp [slotsL_rec, slotOdd]

private theorem slotsL_rec_zero_one_cons (q : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    slotsL_rec ((0, 1) :: q :: L) = 1 + slotsL_rec (q :: L) := by
  simp [slotsL_rec, slotOdd]

private theorem slotsL_rec_bumpHead_le (L : List (ℕ × ℕ)) :
    slotsL_rec (bumpHead L) ≤ slotsL_rec L + 1 := by
  cases L with
  | nil => decide
  | cons p rest =>
    rcases p with ⟨a, b⟩
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · rw [bumpHead, slotsL_rec_cons_even (a + 1) b hb, slotsL_rec_cons_even a b hb]
      have := slot_d_succ_le a; omega
    · rw [bumpHead, slotsL_rec_cons_odd (a + 1) b hb, slotsL_rec_cons_odd a b hb]
      have := slotOdd_succ_le a; omega

private theorem slotsL_rec_bumpHead2_le (L : List (ℕ × ℕ)) :
    slotsL_rec (bumpHead (bumpHead L)) ≤ slotsL_rec L + 1 := by
  cases L with
  | nil => decide
  | cons p rest =>
    rcases p with ⟨a, b⟩
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · rw [bumpHead, bumpHead, slotsL_rec_cons_even (a + 2) b hb, slotsL_rec_cons_even a b hb]
      have := slot_d_add2_le a; omega
    · rw [bumpHead, bumpHead, slotsL_rec_cons_odd (a + 2) b hb, slotsL_rec_cons_odd a b hb]
      have := slotOdd_add2_le a; omega

private theorem length_le_slotsM (M : List MItem) : M.length ≤ slotsM M := by
  induction M with
  | nil => simp
  | cons x M' ih =>
    simp only [List.length_cons, slotsM_cons]
    have := slotM_pos x
    omega

private def rank1 : MItem → ℕ
  | .zero => 1
  | .run d => d + 2

private theorem rank1_pos (x : MItem) : 1 ≤ rank1 x := by
  cases x <;> simp [rank1]

private theorem rank1_le_slotM (x : MItem) : rank1 x ≤ 2 * slotM x + 2 := by
  cases x with
  | zero => decide
  | run d =>
    cases d with
    | zero => decide
    | succ d' => simp [rank1, slotM, slot_d]; omega

private theorem slotM_le_slotsM_of_mem {z : MItem} {M : List MItem} (hz : z ∈ M) :
    slotM z ≤ slotsM M := by
  induction M with
  | nil => contradiction
  | cons x M' ih =>
    simp only [List.mem_cons] at hz
    simp only [slotsM_cons]
    rcases hz with rfl | hz'
    · omega
    · have := ih hz'; omega

private theorem rank1_lt_base_of_mem {B : ℕ} {M : List MItem} (hB : slotsM M ≤ B)
    {z : MItem} (hz : z ∈ M) : rank1 z < 2 * B + 3 := by
  have h1 := rank1_le_slotM z
  have h2 := slotM_le_slotsM_of_mem hz
  omega

private def revVal (b : ℕ) : ℕ → List MItem → ℕ
  | 0, _ => 0
  | _, [] => 0
  | k + 1, x :: xs => rank1 x * (b ^ k) + revVal b k xs

private def lexVal (B : ℕ) (M : List MItem) : ℕ :=
  revVal (2 * B + 3) B M.reverse

private theorem revVal_lt_pow (b k : ℕ) (hb : 0 < b) (xs : List MItem)
    (hxs : ∀ z ∈ xs, rank1 z < b) : revVal b k xs < b ^ k := by
  induction k generalizing xs with
  | zero =>
    simp [revVal]
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [revVal]
      exact Nat.pos_of_ne_zero (by positivity)
    | cons x xs' =>
      simp only [revVal]
      have hx : rank1 x + 1 ≤ b := hxs x List.mem_cons_self
      have hxs' : ∀ z ∈ xs', rank1 z < b := fun z hz => hxs z (List.mem_cons_of_mem _ hz)
      have h_ih := ih xs' hxs'
      calc rank1 x * b ^ k + revVal b k xs'
        _ < rank1 x * b ^ k + 1 * b ^ k := by omega
        _ = (rank1 x + 1) * b ^ k := by ring
        _ ≤ b * b ^ k := Nat.mul_le_mul_right (b ^ k) hx
        _ = b ^ (k + 1) := by ring

private theorem revVal_append_lt_nil (b k : ℕ) (R_tail : List MItem) (x : MItem) (R_1 : List MItem)
    (hlen : R_tail.length < k) (hb : 0 < b) :
    revVal b k R_tail < revVal b k (R_tail ++ x :: R_1) := by
  induction R_tail generalizing k with
  | nil =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      simp only [List.nil_append, revVal]
      have hpos : 0 < b ^ k' := Nat.pos_of_ne_zero (by positivity)
      have hx := rank1_pos x
      have : 1 * b ^ k' ≤ rank1 x * b ^ k' := Nat.mul_le_mul_right (b ^ k') hx
      omega
  | cons z R_tail' ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      simp only [List.length_cons] at hlen
      simp only [List.cons_append, revVal]
      have h_ih := ih k' (by omega)
      omega

private theorem revVal_append_lt_cons (b k : ℕ) (hb : 0 < b) (R_tail : List MItem) (x x' : MItem)
    (R_1 R_2 : List MItem) (hlen : R_tail.length < k) (hr : rank1 x' < rank1 x)
    (hR2 : ∀ z ∈ R_2, rank1 z < b) :
    revVal b k (R_tail ++ x' :: R_2) < revVal b k (R_tail ++ x :: R_1) := by
  induction R_tail generalizing k with
  | nil =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      simp only [List.nil_append, revVal]
      have h_pow := revVal_lt_pow b k' hb R_2 hR2
      have h_le : (rank1 x' + 1) * b ^ k' ≤ rank1 x * b ^ k' :=
        Nat.mul_le_mul_right (b ^ k') hr
      calc rank1 x' * b ^ k' + revVal b k' R_2
        _ < rank1 x' * b ^ k' + 1 * b ^ k' := by omega
        _ = (rank1 x' + 1) * b ^ k' := by ring
        _ ≤ rank1 x * b ^ k' := h_le
        _ ≤ rank1 x * b ^ k' + revVal b k' R_1 := Nat.le_add_right _ _
  | cons z R_tail' ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      simp only [List.length_cons] at hlen
      simp only [List.cons_append, revVal]
      have h_ih := ih k' (by omega)
      omega

private inductive StackMode where
  | BL : StackMode
  | BB : StackMode
  | AR : StackMode
  | AB : StackMode
  deriving DecidableEq

private def evalStackCfgI : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .BL, L, R => (encLeft R) {{B}}> (encRight L)
  | .BB, L, R => ⟨some B, ⟨0, encLeft R, encRight L⟩⟩
  | .AR, L, R => (encLeft R) <{{A}} (encRight L)
  | .AB, L, R => ⟨some A, ⟨0, encLeft R, encRight L⟩⟩

private def evalStackCfg (m : StackMode) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  evalStackCfgI m R L

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private def Closes (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)

private def ReachableOrCloses (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  IsInStackSystem cfg ∨ (step target_tm cfg).isNone ∨ Closes cfg

private theorem closes_of_stepPlus_roc {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h1 : c₁ [target_tm]⊢⁺ c₂) (h2 : ReachableOrCloses c₂) : Closes c₁ := by
  rcases h2 with hSys | hHalt | ⟨cfg', hStep, hEnd⟩
  · exact ⟨c₂, h1, Or.inl hSys⟩
  · exact ⟨c₂, h1, Or.inr hHalt⟩
  · exact ⟨cfg', stepPlus_stepPlus h1 hStep, hEnd⟩

private theorem closes_of_stepPlus {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h1 : c₁ [target_tm]⊢⁺ c₂) (h2 : Closes c₂) : Closes c₁ :=
  closes_of_stepPlus_roc h1 (Or.inr (Or.inr h2))

private theorem roc_of_closes {c : Cfg (Fin 2) (Fin 6)} (h : Closes c) : ReachableOrCloses c :=
  Or.inr (Or.inr h)

private theorem roc_of_stepPlus_roc {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h1 : c₁ [target_tm]⊢⁺ c₂) (h2 : ReachableOrCloses c₂) : ReachableOrCloses c₁ :=
  roc_of_closes (closes_of_stepPlus_roc h1 h2)

private def cfgBL (R' : List (ℕ × ℕ)) (L : List (ℕ × ℕ)) (M : List MItem) : Cfg (Fin 2) (Fin 6) :=
  (encM (encLeft R') M) {{B}}> (encRight L)

private def cfgBB (R' : List (ℕ × ℕ)) (L : List (ℕ × ℕ)) (M : List MItem) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encM (encLeft R') M, encRight L⟩⟩

private def cfgAR (R' : List (ℕ × ℕ)) (L : List (ℕ × ℕ)) (M : List MItem) : Cfg (Fin 2) (Fin 6) :=
  (encM (encLeft R') M) <{{A}} (encRight L)

private def cfgAB (R' : List (ℕ × ℕ)) (L : List (ℕ × ℕ)) (M : List MItem) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, encM (encLeft R') M, encRight L⟩⟩

private theorem roc_cfgBL_nil (R' L : List (ℕ × ℕ)) : ReachableOrCloses (cfgBL R' L []) :=
  Or.inl ⟨.BL, R', L, rfl⟩

private theorem roc_cfgBB_nil (R' L : List (ℕ × ℕ)) : ReachableOrCloses (cfgBB R' L []) :=
  Or.inl ⟨.BB, R', L, rfl⟩

private theorem roc_cfgAR_nil (R' L : List (ℕ × ℕ)) : ReachableOrCloses (cfgAR R' L []) :=
  Or.inl ⟨.AR, R', L, rfl⟩

private theorem roc_cfgAB_nil (R' L : List (ℕ × ℕ)) : ReachableOrCloses (cfgAB R' L []) :=
  Or.inl ⟨.AB, R', L, rfl⟩

private theorem cfgAR_cons_zero (R' L : List (ℕ × ℕ)) (M : List MItem) :
    cfgAR R' L (.zero :: M) = cfgAB R' L M := by
  simp [cfgAR, cfgAB]

private theorem cfgBL_nil (R' : List (ℕ × ℕ)) (M : List MItem) :
    cfgBL R' [] M = cfgBB R' [] M := by
  simp [cfgBL, cfgBB]

private theorem close_BL_run (R' : List (ℕ × ℕ)) (S : ℕ) (M_base : List MItem)
    (hAR : ∀ K L_out, slotsL_rec L_out + slotsM (K ++ M_base) ≤ S →
      ReachableOrCloses (cfgAR R' L_out (K ++ M_base)))
    (L : List (ℕ × ℕ)) (K : List MItem) (d : ℕ)
    (hB : slotsL_rec L + slotsM ((.run d :: K) ++ M_base) ≤ S) :
    Closes (cfgBL R' L ((.run d :: K) ++ M_base)) := by
  induction L generalizing K d with
  | nil =>
    rw [cfgBL_nil]
    cases d with
    | zero =>
      have h1 : (cfgBB R' [] ((.run 0 :: K) ++ M_base)) [target_tm]⊢⁺ cfgAR R' [(0,
        1)] (K ++ M_base) := by
        simpa [cfgBB, cfgAR, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          listblank_append_cons,
            listblank_append_nil] using step_BB_zero [] (encM (encLeft R') (K ++ M_base))
      apply closes_of_stepPlus_roc h1
      apply hAR K [(0, 1)]
      have h01 : slotsL_rec [(0, 1)] = 1 := rfl
      have hnil : slotsL_rec [] = 1 := rfl
      rw [h01]; rw [hnil] at hB
      simp only [List.cons_append, slotsM_cons, slotM, slot_d] at hB ⊢
      omega
    | succ d' =>
      have h1 := step_BB_succ_BL d' [] (encM (encLeft R') (K ++ M_base))
      have h2 :=
        step_BB_zero [] ((([1] : List (Fin 2)) ^ (d' + 1)) +>
          ((0 : Fin 2) >> encM (encLeft R') (K ++ M_base)))
      have h12 : (cfgBB R' [] ((.run (d' + 1) :: K) ++ M_base)) [target_tm]⊢⁺
          cfgAR R' [(0, 1)] ((.run d' :: K) ++ M_base) := by
        simpa [cfgBB, cfgAR] using stepPlus_stepPlus h1 h2
      apply closes_of_stepPlus_roc h12
      apply hAR (.run d' :: K) [(0, 1)]
      have h01 : slotsL_rec [(0, 1)] = 1 := rfl
      have hnil : slotsL_rec [] = 1 := rfl
      rw [h01]; rw [hnil] at hB
      simp only [List.cons_append, slotsM_cons, slotM] at hB ⊢
      have := slot_d_mono d'
      omega
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · have h1 : (cfgBL R' ((a, b) :: L') ((.run d :: K) ++ M_base)) [target_tm]⊢⁺
          cfgBL R' L' ((.run a :: .run d :: K) ++ M_base) := by
        simpa [cfgBL] using step_BL_even a b hb L' (encM (encLeft R') ((.run d :: K) ++ M_base))
      apply closes_of_stepPlus h1
      apply ih (.run d :: K) a
      rw [slotsL_rec_cons_even a b hb L'] at hB
      simp only [List.cons_append, slotsM_cons, slotM] at hB ⊢
      omega
    · cases a with
      | zero =>
        have h1 := step_BL_odd 0 b hb L' (encM (encLeft R') ((.run d :: K) ++ M_base))
        have h2 := step_BB_zero L' (encM (encLeft R') ((.run d :: K) ++ M_base))
        have h12 : (cfgBL R' ((0, b) :: L') ((.run d :: K) ++ M_base)) [target_tm]⊢⁺
            cfgAR R' ((0, 1) :: L') ((.run d :: K) ++ M_base) := by
          simpa [cfgBL, cfgAR, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
            listblank_append_cons, listblank_append_nil] using stepPlus_stepPlus h1 h2
        apply closes_of_stepPlus_roc h12
        apply hAR (.run d :: K) ((0, 1) :: L')
        rw [slotsL_rec_cons_odd 0 b hb L'] at hB
        simpa [slotOdd] using hB
      | succ a' =>
        cases L' with
        | nil =>
          have h1 := step_BL_odd (a' + 1) b hb [] (encM (encLeft R') ((.run d :: K) ++ M_base))
          have h2 := step_BB_succ_BL a' [] (encM (encLeft R') ((.run d :: K) ++ M_base))
          have h3 :=
            step_BB_zero [] ((([1] : List (Fin 2)) ^ (a' + 1)) +>
              ((0 : Fin 2) >> encM (encLeft R') ((.run d :: K) ++ M_base)))
          have h123 : (cfgBL R' [(a' + 1, b)] ((.run d :: K) ++ M_base)) [target_tm]⊢⁺
              cfgAR R' [(0, 1)] ((.run a' :: .run d :: K) ++ M_base) := by
            simpa [cfgBL, cfgAR] using stepPlus_stepPlus (stepPlus_stepPlus h1 h2) h3
          apply closes_of_stepPlus_roc h123
          apply hAR (.run a' :: .run d :: K) [(0, 1)]
          rw [slotsL_rec_cons_odd (a' + 1) b hb []] at hB
          simp only [slotOdd, List.cons_append, slotsM_cons, slotM] at hB ⊢
          omega
        | cons q L'' =>
          have h1 :=
            step_BL_odd (a' + 1) b hb (q :: L'') (encM (encLeft R') ((.run d :: K) ++ M_base))
          have h2 := step_BB_succ_BL a' (q :: L'') (encM (encLeft R') ((.run d :: K) ++ M_base))
          have h12 : (cfgBL R' ((a' + 1, b) :: q :: L'') ((.run d :: K) ++ M_base)) [target_tm]⊢⁺
              cfgBL R' (q :: L'') ((.run 0 :: .run a' :: .run d :: K) ++ M_base) := by
            simpa [cfgBL, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
              listblank_append_cons, listblank_append_nil] using stepPlus_stepPlus h1 h2
          apply closes_of_stepPlus h12
          apply ih (.run a' :: .run d :: K) 0
          rw [slotsL_rec_cons_odd (a' + 1) b hb (q :: L''), slotsL_rec_zero_one_cons q L''] at hB
          simp only [slotOdd, List.cons_append, slotsM_cons, slotM, slot_d] at hB ⊢
          omega

private theorem close_BL_cons (R' : List (ℕ × ℕ)) (S : ℕ) (M_base : List MItem)
    (hAR : ∀ K L_out, slotsL_rec L_out + slotsM (K ++ M_base) ≤ S →
      ReachableOrCloses (cfgAR R' L_out (K ++ M_base)))
    (a b : ℕ) (L' : List (ℕ × ℕ))
    (hB : slotsL_rec ((a, b) :: L') + slotsM M_base ≤ S) :
    Closes (cfgBL R' ((a, b) :: L') M_base) := by
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · have h1 : (cfgBL R' ((a, b) :: L') M_base) [target_tm]⊢⁺
        cfgBL R' L' ((.run a :: []) ++ M_base) := by
      simpa [cfgBL] using step_BL_even a b hb L' (encM (encLeft R') M_base)
    apply closes_of_stepPlus h1
    apply close_BL_run R' S M_base hAR L' [] a
    rw [slotsL_rec_cons_even a b hb L'] at hB
    simp only [List.cons_append, List.nil_append, slotsM_cons, slotM] at hB ⊢
    omega
  · cases a with
    | zero =>
      have h1 := step_BL_odd 0 b hb L' (encM (encLeft R') M_base)
      have h2 := step_BB_zero L' (encM (encLeft R') M_base)
      have h12 : (cfgBL R' ((0, b) :: L') M_base) [target_tm]⊢⁺
          cfgAR R' ((0, 1) :: L') ([] ++ M_base) := by
        simpa [cfgBL, cfgAR, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          listblank_append_cons, listblank_append_nil] using stepPlus_stepPlus h1 h2
      apply closes_of_stepPlus_roc h12
      apply hAR [] ((0, 1) :: L')
      rw [slotsL_rec_cons_odd 0 b hb L'] at hB
      simpa [slotOdd] using hB
    | succ a' =>
      cases L' with
      | nil =>
        have h1 := step_BL_odd (a' + 1) b hb [] (encM (encLeft R') M_base)
        have h2 := step_BB_succ_BL a' [] (encM (encLeft R') M_base)
        have h3 :=
          step_BB_zero [] ((([1] : List (Fin 2)) ^ (a' + 1)) +>
            ((0 : Fin 2) >> encM (encLeft R') M_base))
        have h123 : (cfgBL R' [(a' + 1, b)] M_base) [target_tm]⊢⁺
            cfgAR R' [(0, 1)] ([.run a'] ++ M_base) := by
          simpa [cfgBL, cfgAR] using stepPlus_stepPlus (stepPlus_stepPlus h1 h2) h3
        apply closes_of_stepPlus_roc h123
        apply hAR [.run a'] [(0, 1)]
        rw [slotsL_rec_cons_odd (a' + 1) b hb []] at hB
        simp only [slotOdd, List.cons_append, List.nil_append, slotsM_cons, slotM] at hB ⊢
        omega
      | cons q L'' =>
        have h1 := step_BL_odd (a' + 1) b hb (q :: L'') (encM (encLeft R') M_base)
        have h2 := step_BB_succ_BL a' (q :: L'') (encM (encLeft R') M_base)
        have h12 : (cfgBL R' ((a' + 1, b) :: q :: L'') M_base) [target_tm]⊢⁺
            cfgBL R' (q :: L'') ((.run 0 :: [.run a']) ++ M_base) := by
          simpa [cfgBL, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
            listblank_append_cons, listblank_append_nil] using stepPlus_stepPlus h1 h2
        apply closes_of_stepPlus h12
        apply close_BL_run R' S M_base hAR (q :: L'') [.run a'] 0
        rw [slotsL_rec_cons_odd (a' + 1) b hb (q :: L''), slotsL_rec_zero_one_cons q L''] at hB
        simp only [slotOdd, List.cons_append, List.nil_append, slotsM_cons, slotM, slot_d] at hB ⊢
        omega

private theorem close_BL_bumpHead (R' : List (ℕ × ℕ)) (S : ℕ) (M_base : List MItem)
    (hAR : ∀ K L_out, slotsL_rec L_out + slotsM (K ++ M_base) ≤ S →
      ReachableOrCloses (cfgAR R' L_out (K ++ M_base)))
    (L : List (ℕ × ℕ))
    (hB : slotsL_rec (bumpHead L) + slotsM M_base ≤ S) :
    Closes (cfgBL R' (bumpHead L) M_base) := by
  cases L with
  | nil => exact close_BL_cons R' S M_base hAR 0 0 [] hB
  | cons p xs =>
    rcases p with ⟨a, b⟩
    exact close_BL_cons R' S M_base hAR (a + 1) b xs hB

private theorem close_EL_cons (R' : List (ℕ × ℕ)) (S : ℕ) (M_base : List MItem)
    (hAR : ∀ K L_out, slotsL_rec L_out + slotsM (K ++ M_base) ≤ S →
      ReachableOrCloses (cfgAR R' L_out (K ++ M_base)))
    (a b : ℕ) (L' : List (ℕ × ℕ))
    (hB : slotsL_rec ((a + 1, b) :: L') + slotsM M_base ≤ S) :
    Closes ((((0 : Fin 2) >> encM (encLeft R') M_base) {{E}}> (encRight ((a, b) :: L')))) := by
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · have h1 : ((((0 : Fin 2) >> encM (encLeft R') M_base) {{E}}> (encRight ((a,
      b) :: L')))) [target_tm]⊢⁺
        cfgBL R' L' ((.run (a + 1) :: []) ++ M_base) := by
      simpa [cfgBL] using step_EL_even a b hb L' (encM (encLeft R') M_base)
    apply closes_of_stepPlus h1
    apply close_BL_run R' S M_base hAR L' [] (a + 1)
    rw [slotsL_rec_cons_even (a + 1) b hb L'] at hB
    simp only [List.cons_append, List.nil_append, slotsM_cons, slotM] at hB ⊢
    omega
  · cases L' with
    | nil =>
      have h1 := step_EL_odd a b hb [] (encM (encLeft R') M_base)
      have h2 := step_BB_succ_BL a [] (encM (encLeft R') M_base)
      have h3 :=
        step_BB_zero [] ((([1] : List (Fin 2)) ^ (a + 1)) +>
          ((0 : Fin 2) >> encM (encLeft R') M_base))
      have h123 : ((((0 : Fin 2) >> encM (encLeft R') M_base) {{E}}> (encRight [(a,
        b)]))) [target_tm]⊢⁺
          cfgAR R' [(0, 1)] ([.run a] ++ M_base) := by
        simpa [cfgAR] using stepPlus_stepPlus (stepPlus_stepPlus h1 h2) h3
      apply closes_of_stepPlus_roc h123
      apply hAR [.run a] [(0, 1)]
      rw [slotsL_rec_cons_odd (a + 1) b hb []] at hB
      simp only [slotOdd, List.cons_append, List.nil_append, slotsM_cons, slotM] at hB ⊢
      omega
    | cons q L'' =>
      have h1 := step_EL_odd a b hb (q :: L'') (encM (encLeft R') M_base)
      have h2 := step_BB_succ_BL a (q :: L'') (encM (encLeft R') M_base)
      have h12 : ((((0 : Fin 2) >> encM (encLeft R') M_base) {{E}}> (encRight ((a,
        b) :: q :: L'')))) [target_tm]⊢⁺
          cfgBL R' (q :: L'') ((.run 0 :: [.run a]) ++ M_base) := by
        simpa [cfgBL, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          listblank_append_cons, listblank_append_nil] using stepPlus_stepPlus h1 h2
      apply closes_of_stepPlus h12
      apply close_BL_run R' S M_base hAR (q :: L'') [.run a] 0
      rw [slotsL_rec_cons_odd (a + 1) b hb (q :: L''), slotsL_rec_zero_one_cons q L''] at hB
      simp only [slotOdd, List.cons_append, List.nil_append, slotsM_cons, slotM, slot_d] at hB ⊢
      omega

private theorem close_EL_bumpHead (R' : List (ℕ × ℕ)) (S : ℕ) (M_base : List MItem)
    (hAR : ∀ K L_out, slotsL_rec L_out + slotsM (K ++ M_base) ≤ S →
      ReachableOrCloses (cfgAR R' L_out (K ++ M_base)))
    (L : List (ℕ × ℕ))
    (hB : slotsL_rec (bumpHead (bumpHead L)) + slotsM M_base ≤ S) :
    Closes ((((0 : Fin 2) >> encM (encLeft R') M_base) {{E}}> (encRight (bumpHead L)))) := by
  cases L with
  | nil => exact close_EL_cons R' S M_base hAR 0 0 [] hB
  | cons p xs =>
    rcases p with ⟨a, b⟩
    exact close_EL_cons R' S M_base hAR (a + 1) b xs hB

private theorem lexVal_lt_of_drop1 (B : ℕ) (L : List (ℕ × ℕ)) (x : MItem) (M' : List MItem)
    (hB : slotsL_rec L + slotsM (x :: M') ≤ B) :
    lexVal B M' < lexVal B (x :: M') := by
  unfold lexVal
  rw [List.reverse_cons]
  apply revVal_append_lt_nil (2 * B + 3) B M'.reverse x []
  · rw [List.length_reverse]
    have h1 := slotsL_rec_pos L
    have h2 := slotM_pos x
    have h3 := length_le_slotsM M'
    simp only [slotsM_cons] at hB
    omega
  · omega

private theorem lexVal_lt_of_dec1 (B : ℕ) (L : List (ℕ × ℕ)) (x x' : MItem) (M' : List MItem)
    (hB : slotsL_rec L + slotsM (x :: M') ≤ B) (hr : rank1 x' < rank1 x) :
    lexVal B (x' :: M') < lexVal B (x :: M') := by
  unfold lexVal
  rw [List.reverse_cons, List.reverse_cons]
  apply revVal_append_lt_cons (2 * B + 3) B (by omega) M'.reverse x x' [] []
  · rw [List.length_reverse]
    have h1 := slotsL_rec_pos L
    have h2 := slotM_pos x
    have h3 := length_le_slotsM M'
    simp only [slotsM_cons] at hB
    omega
  · exact hr
  · intro z hz; contradiction

private theorem reverse_append_cons (K : List MItem) (x' : MItem) (M'' : List MItem) :
    (K ++ x' :: M'').reverse = M''.reverse ++ (x' :: K.reverse) := by
  have h1 : K ++ x' :: M'' = (K ++ [x']) ++ M'' := by simp
  rw [h1, List.reverse_append, List.reverse_append, List.reverse_singleton, List.singleton_append]

private theorem lexVal_lt_of_prefix_dec1 (B : ℕ) (L_0 L_out : List (ℕ × ℕ)) (y x x' : MItem)
    (K M'' : List MItem) (hB0 : slotsL_rec L_0 + slotsM (y :: x :: M'') ≤ B)
    (hK : slotsL_rec L_out + slotsM (K ++ x' :: M'') ≤ B) (hr : rank1 x' < rank1 x) :
    lexVal B (K ++ x' :: M'') < lexVal B (y :: x :: M'') := by
  unfold lexVal
  rw [reverse_append_cons K x' M'']
  have hrev : (y :: x :: M'').reverse = M''.reverse ++ (x :: [y]) := by
    simp [List.reverse_cons, List.append_assoc]
  rw [hrev]
  apply revVal_append_lt_cons (2 * B + 3) B (by omega) M''.reverse x x' [y] K.reverse
  · rw [List.length_reverse]
    have h1 := slotsL_rec_pos L_0
    have h2 := slotM_pos y
    have h3 := slotM_pos x
    have h4 := length_le_slotsM M''
    simp only [slotsM_cons] at hB0
    omega
  · exact hr
  · intro z hz
    rw [List.mem_reverse] at hz
    have hz' : z ∈ K ++ x' :: M'' := List.mem_append_left (x' :: M'') hz
    exact rank1_lt_base_of_mem (by omega) hz'

private theorem lexVal_lt_of_prefix_dec2 (B : ℕ) (L_0 L_out : List (ℕ × ℕ)) (y w x x' : MItem)
    (K M''' : List MItem) (hB0 : slotsL_rec L_0 + slotsM (y :: w :: x :: M''') ≤ B)
    (hK : slotsL_rec L_out + slotsM (K ++ x' :: M''') ≤ B) (hr : rank1 x' < rank1 x) :
    lexVal B (K ++ x' :: M''') < lexVal B (y :: w :: x :: M''') := by
  unfold lexVal
  rw [reverse_append_cons K x' M''']
  have hrev : (y :: w :: x :: M''').reverse = M'''.reverse ++ (x :: [w, y]) := by
    simp [List.reverse_cons, List.append_assoc]
  rw [hrev]
  apply revVal_append_lt_cons (2 * B + 3) B (by omega) M'''.reverse x x' [w, y] K.reverse
  · rw [List.length_reverse]
    have h1 := slotsL_rec_pos L_0
    have h2 := slotM_pos y
    have h3 := slotM_pos w
    have h4 := slotM_pos x
    have h5 := length_le_slotsM M'''
    simp only [slotsM_cons] at hB0
    omega
  · exact hr
  · intro z hz
    rw [List.mem_reverse] at hz
    have hz' : z ∈ K ++ x' :: M''' := List.mem_append_left (x' :: M''') hz
    exact rank1_lt_base_of_mem (by omega) hz'

private theorem close_BB_zero_item (R' : List (ℕ × ℕ)) (S : ℕ)
    (ihB : ∀ L_out M_out, slotsL_rec L_out + slotsM M_out ≤ S →
      ReachableOrCloses (cfgAR R' L_out M_out))
    (L : List (ℕ × ℕ)) (M' : List MItem)
    (hB : slotsL_rec L + slotsM (.zero :: M') ≤ S) :
    Closes (cfgBB R' L (.zero :: M')) := by
  have h1 : (cfgBB R' L (.zero :: M')) [target_tm]⊢⁺
      ((encM (encLeft R') M') <{{D}} (encRight ((0, 0) :: L))) := by
    simpa [cfgBB] using step_BB_item_zero L (encM (encLeft R') M')
  cases M' with
  | nil =>
    cases R' with
    | nil =>
      have h2 : ((default <{{D}} (encRight ((0, 0) :: L)))) [target_tm]⊢⁺
          evalStackCfgI .BL ((0, 0) :: L) [(0, 0)] := by
        have h2' := step_DR_zero ((0, 0) :: L) ((0 : Fin 2) >> default)
        simpa [evalStackCfgI, encLeft_cons, pow_succ_list, pow_zero_list,
          cons_append_list, nil_append_list, listblank_append_cons, listblank_append_nil,
          zero_cons_default] using h2'
      exact ⟨_, stepPlus_stepPlus h1 h2, Or.inl ⟨.BL, [(0, 0)], ((0, 0) :: L), rfl⟩⟩
    | cons p R'' =>
      rcases p with ⟨d, b⟩
      refine ⟨_, h1, Or.inr ?_⟩
      rw [encM_nil, encLeft_cons]
      simpa [pow_succ_list, cons_append_list, listblank_append_cons] using
        step_DR_one_isNone ((0,
          0) :: L) ((([1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> encLeft R''))
  | cons x M'' =>
    cases x with
    | run d =>
      refine ⟨_, h1, Or.inr ?_⟩
      simpa [encM_cons_run, pow_succ_list, cons_append_list, listblank_append_cons] using
        step_DR_one_isNone ((0,
          0) :: L) ((([1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> encM (encLeft R') M''))
    | zero =>
      have h2 := step_DR_zero ((0, 0) :: L) (encM (encLeft R') M'')
      have h12 : (cfgBB R' L (.zero :: .zero :: M'')) [target_tm]⊢⁺
          (((1 : Fin 2) >> encM (encLeft R') M'') {{B}}> (encRight ((0, 0) :: L))) :=
        stepPlus_stepPlus h1 h2
      cases M'' with
      | nil =>
        cases R' with
        | nil =>
          have heq : (((1 : Fin 2) >> encM (encLeft []) []) {{B}}> (encRight ((0, 0) :: L))) =
              evalStackCfgI .BL ((0, 0) :: L) [(0, 0)] := by
            simp [evalStackCfgI, encLeft_cons]
          rw [heq] at h12
          exact ⟨_, h12, Or.inl ⟨.BL, [(0, 0)], ((0, 0) :: L), rfl⟩⟩
        | cons p R'' =>
          rcases p with ⟨d, b⟩
          have heq : (((1 : Fin 2) >> encM (encLeft ((d, b) :: R'')) []) {{B}}> (encRight ((0,
            0) :: L))) =
              evalStackCfgI .BL ((0, 0) :: L) ((d + 1, b) :: R'') := by
            simp [evalStackCfgI, encLeft_cons]
          rw [heq] at h12
          exact ⟨_, h12, Or.inl ⟨.BL, ((d + 1, b) :: R''), ((0, 0) :: L), rfl⟩⟩
      | cons z M''' =>
        cases z with
        | zero =>
          have heq : (((1 : Fin 2) >> encM (encLeft R') (.zero :: M''')) {{B}}> (encRight ((0,
            0) :: L))) =
              cfgBL R' ((0, 0) :: L) (.run 0 :: M''') := by
            simp [cfgBL]
          rw [heq] at h12
          apply closes_of_stepPlus h12
          apply close_BL_cons R' S (.run 0 :: M''') (fun K L_out hK =>
            ihB L_out (K ++ .run 0 :: M''') hK) 0 0 L
          rw [slotsL_rec_cons_even 0 0 rfl L]
          simp only [slotsM_cons, slotM, slot_d] at hB ⊢
          omega
        | run d =>
          have heq : (((1 : Fin 2) >> encM (encLeft R') (.run d :: M''')) {{B}}> (encRight ((0,
            0) :: L))) =
              cfgBL R' ((0, 0) :: L) (.run (d + 1) :: M''') := by
            simp [cfgBL]
          rw [heq] at h12
          apply closes_of_stepPlus h12
          apply close_BL_cons R' S (.run (d + 1) :: M''') (fun K L_out hK =>
            ihB L_out (K ++ .run (d + 1) :: M''') hK) 0 0 L
          rw [slotsL_rec_cons_even 0 0 rfl L]
          have h0 : slot_d 0 = 1 := rfl
          rw [h0]
          have hd := slot_d_succ_le d
          simp only [slotsM_cons, slotM] at hB ⊢
          omega

private theorem close_AB_after (R' : List (ℕ × ℕ)) (S : ℕ)
    (ihB' : ∀ L_out M_out, slotsL_rec L_out + slotsM M_out ≤ S →
      ReachableOrCloses (cfgAR R' L_out M_out))
    (V : ℕ)
    (ihV : ∀ L_out M_out, slotsL_rec L_out + slotsM M_out ≤ S + 1 →
      lexVal (S + 1) M_out ≤ V → ReachableOrCloses (cfgAR R' L_out M_out))
    (y : MItem) (L_0 L_1 : List (ℕ × ℕ)) (M_1 : List MItem)
    (hB0 : slotsL_rec L_0 + slotsM (y :: M_1) ≤ S + 1)
    (hB1 : slotsL_rec (bumpHead L_1) + slotsM M_1 ≤ S + 1)
    (hB2 : slotsL_rec (bumpHead (bumpHead L_1)) + slotsM M_1 ≤ S + 1)
    (hV : lexVal (S + 1) (y :: M_1) ≤ V + 1) :
    ReachableOrCloses (cfgAB R' L_1 M_1) := by
  cases M_1 with
  | nil => exact roc_cfgAB_nil R' L_1
  | cons x M'' =>
    cases x with
    | run d =>
      cases d with
      | zero =>
        have h1 : (cfgAB R' L_1 (.run 0 :: M'')) [target_tm]⊢⁺
            (((0 : Fin 2) >> encM (encLeft R') (.zero :: M'')) {{E}}> (encRight (bumpHead L_1))) :=
              by
          simpa [cfgAB, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
            listblank_append_cons, listblank_append_nil] using
            step_AB_run_zero L_1 (encM (encLeft R') M'')
        apply roc_of_closes (closes_of_stepPlus h1 ?_)
        refine close_EL_bumpHead R' (S + 1) (.zero :: M'') ?_ L_1 ?_
        · intro K L_out hK
          have hlt := lexVal_lt_of_prefix_dec1 (S + 1) L_0 L_out y (.run 0) .zero K M'' hB0 hK
            (by decide)
          exact ihV L_out (K ++ .zero :: M'') hK (by omega)
        · simpa [slotsM_cons, slotM, slot_d] using hB2
      | succ d' =>
        have h1 : (cfgAB R' L_1 (.run (d' + 1) :: M'')) [target_tm]⊢⁺
            (((0 : Fin 2) >> encM (encLeft R') (.run d' :: M'')) {{E}}> (encRight (bumpHead L_1)))
              := by
          simpa [cfgAB] using step_AB_run_succ d' L_1 (encM (encLeft R') M'')
        apply roc_of_closes (closes_of_stepPlus h1 ?_)
        refine close_EL_bumpHead R' (S + 1) (.run d' :: M'') ?_ L_1 ?_
        · intro K L_out hK
          have hlt :=
            lexVal_lt_of_prefix_dec1 (S + 1) L_0 L_out y (.run (d' + 1)) (.run d') K M'' hB0 hK
              (by simp [rank1])
          exact ihV L_out (K ++ .run d' :: M'') hK (by omega)
        · simp only [slotsM_cons, slotM] at hB2 ⊢
          have := slot_d_mono d'
          omega
    | zero =>
      have h1 : (cfgAB R' L_1 (.zero :: M'')) [target_tm]⊢⁺
           cfgBB R' (bumpHead L_1) M'' := by
        simpa [cfgAB, cfgBB] using step_AB_zero L_1 (encM (encLeft R') M'')
      apply roc_of_stepPlus_roc h1
      have hB_bb : slotsL_rec (bumpHead L_1) + slotsM M'' ≤ S := by
        simp only [slotsM_cons, slotM] at hB1; omega
      cases M'' with
      | nil => exact roc_cfgBB_nil R' (bumpHead L_1)
      | cons w M''' =>
        cases w with
        | zero =>
          exact roc_of_closes (close_BB_zero_item R' S ihB' (bumpHead L_1) M''' hB_bb)
        | run d =>
          cases d with
          | zero =>
            have h2 : (cfgBB R' (bumpHead L_1) (.run 0 :: M''')) [target_tm]⊢⁺
                cfgAR R' ((0, 1) :: bumpHead L_1) M''' := by
              simpa [cfgBB, cfgAR, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
                listblank_append_cons, listblank_append_nil] using
                step_BB_zero (bumpHead L_1) (encM (encLeft R') M''')
            apply roc_of_stepPlus_roc h2
            apply ihB' ((0, 1) :: bumpHead L_1) M'''
            have hzo := slotsL_rec_zero_one_le (bumpHead L_1)
            simp only [slotsM_cons, slotM, slot_d] at hB_bb
            omega
          | succ d' =>
            have h2 : (cfgBB R' (bumpHead L_1) (.run (d' + 1) :: M''')) [target_tm]⊢⁺
                cfgBL R' ((0, 0) :: bumpHead L_1) (.run d' :: M''') := by
              simpa [cfgBB, cfgBL] using step_BB_succ d' (bumpHead L_1) (encM (encLeft R') M''')
            apply roc_of_closes (closes_of_stepPlus h2 ?_)
            refine close_BL_cons R' (S + 1) (.run d' :: M''') ?_ 0 0 (bumpHead L_1) ?_
            · intro K L_out hK
              have hlt :=
                lexVal_lt_of_prefix_dec2 (S + 1) L_0 L_out y .zero (.run (d' + 1)) (.run d') K M'''
                  hB0 hK (by simp [rank1])
              exact ihV L_out (K ++ .run d' :: M''') hK (by omega)
            · rw [slotsL_rec_cons_even 0 0 rfl (bumpHead L_1)]
              have h0 : slot_d 0 = 1 := rfl
              rw [h0]
              have hd := slot_d_mono d'
              simp only [slotsM_cons, slotM] at hB_bb ⊢
              omega

private theorem close_AR_B (R' : List (ℕ × ℕ)) (S : ℕ) :
    ∀ V L M, slotsL_rec L + slotsM M ≤ S → lexVal S M ≤ V →
      ReachableOrCloses (cfgAR R' L M) := by
  induction S with
  | zero =>
    intro V L M hB _
    have := slotsL_rec_pos L
    omega
  | succ S ihB =>
    have ihB' : ∀ L_out M_out, slotsL_rec L_out + slotsM M_out ≤ S →
        ReachableOrCloses (cfgAR R' L_out M_out) :=
      fun L_out M_out h => ihB (lexVal S M_out) L_out M_out h (le_refl _)
    intro V
    induction V with
    | zero =>
      intro L M hB hV
      cases M with
      | nil => exact roc_cfgAR_nil R' L
      | cons x M' =>
        have := lexVal_lt_of_drop1 (S + 1) L x M' hB
        omega
    | succ V ihV =>
      intro L M hB hV
      cases M with
      | nil => exact roc_cfgAR_nil R' L
      | cons x M' =>
        cases x with
        | zero =>
          rw [cfgAR_cons_zero]
          have h1 := slotsL_rec_bumpHead_le L
          have h2 := slotsL_rec_bumpHead2_le L
          simp only [slotsM_cons, slotM] at hB
          exact close_AB_after R' S ihB' V ihV .zero L L M' hB (by omega) (by omega) hV
        | run d =>
          rcases d with _ | _ | _ | d'
          · -- d = 0
            have h1 : (cfgAR R' L (.run 0 :: M')) [target_tm]⊢⁺
                cfgAR R' (bumpHead (bumpHead L)) M' := by
              simpa [cfgAR, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
                listblank_append_cons, listblank_append_nil] using
                step_AR_zero L (encM (encLeft R') M')
            apply roc_of_stepPlus_roc h1
            have hlt := lexVal_lt_of_drop1 (S + 1) L (.run 0) M' hB
            have hb2 := slotsL_rec_bumpHead2_le L
            simp only [slotsM_cons, slotM, slot_d] at hB
            exact ihV (bumpHead (bumpHead L)) M' (by omega) (by omega)
          · -- d = 1
            have h1 : (cfgAR R' L (.run (0 + 1) :: M')) [target_tm]⊢⁺
                cfgAB R' ((0, 0) :: L) M' := by
              simpa [cfgAR, cfgAB, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
                listblank_append_cons, listblank_append_nil] using
                step_AR_one L (encM (encLeft R') M')
            apply roc_of_stepPlus_roc h1
            have hb1 : slotsL_rec (bumpHead ((0, 0) :: L)) = 1 + slotsL_rec L :=
              slotsL_rec_cons_even 1 0 rfl L
            have hb2 : slotsL_rec (bumpHead (bumpHead ((0, 0) :: L))) = 1 + slotsL_rec L :=
              slotsL_rec_cons_even 2 0 rfl L
            have hB' : slotsL_rec L + (1 + slotsM M') ≤ S + 1 := by
              simpa [slotsM_cons, slotM, slot_d] using hB
            exact close_AB_after R' S ihB' V ihV (.run (0 + 1)) L ((0, 0) :: L) M' hB
              (by omega) (by omega) hV
          · -- d = 2
            have h1 : (cfgAR R' L (.run (0 + 1 + 1) :: M')) [target_tm]⊢⁺
                cfgAR R' ((2, 0) :: L) M' := by
              simpa [cfgAR] using step_AR_two L (encM (encLeft R') M')
            apply roc_of_stepPlus_roc h1
            have hlt := lexVal_lt_of_drop1 (S + 1) L (.run (0 + 1 + 1)) M' hB
            have hb2 : slotsL_rec ((2, 0) :: L) = 1 + slotsL_rec L :=
              slotsL_rec_cons_even 2 0 rfl L
            have hB' : slotsL_rec L + (1 + slotsM M') ≤ S + 1 := by
              simpa [slotsM_cons, slotM, slot_d] using hB
            exact ihV ((2, 0) :: L) M' (by omega) (by omega)
          · -- d = d' + 3
            have h1 : (cfgAR R' L (.run (d' + 1 + 1 + 1) :: M')) [target_tm]⊢⁺
                cfgAR R' ((0, 0) :: L) (.run (d' + 1) :: M') := by
              simpa [cfgAR] using step_AR_plus2 (d' + 1) L (encM (encLeft R') M')
            apply roc_of_stepPlus_roc h1
            have hlt := lexVal_lt_of_dec1 (S + 1) L (.run (d' + 1 + 1 + 1)) (.run (d' + 1)) M' hB
              (by simp [rank1])
            have hb0 : slotsL_rec ((0, 0) :: L) = 1 + slotsL_rec L :=
              slotsL_rec_cons_even 0 0 rfl L
            have hd3 : slot_d (d' + 1 + 1 + 1) = slot_d (d' + 1) + 1 := slot_d_add3 d'
            simp only [slotsM_cons, slotM] at hB
            rw [hd3] at hB
            exact ihV ((0, 0) :: L) (.run (d' + 1) :: M') (by simp only [slotsM_cons, slotM]; omega)
              (by omega)

private theorem roc_AR (R' L : List (ℕ × ℕ)) (M : List MItem) :
    ReachableOrCloses (cfgAR R' L M) :=
  close_AR_B R' (slotsL_rec L + slotsM M) (lexVal (slotsL_rec L + slotsM M) M) L M (le_refl _)
    (le_refl _)

private theorem closes_BL_run_any (R' L : List (ℕ × ℕ)) (d : ℕ) (M_base : List MItem) :
    Closes (cfgBL R' L (.run d :: M_base)) :=
  close_BL_run R' (slotsL_rec L + slotsM ((.run d :: []) ++ M_base)) M_base
    (fun K L_out _ => roc_AR R' L_out (K ++ M_base)) L [] d (le_refl _)

private theorem closes_BL_cons_any (R' : List (ℕ × ℕ)) (a b : ℕ) (L' : List (ℕ × ℕ)) (M_base : List
  MItem) :
    Closes (cfgBL R' ((a, b) :: L') M_base) :=
  close_BL_cons R' (slotsL_rec ((a, b) :: L') + slotsM M_base) M_base
    (fun K L_out _ => roc_AR R' L_out (K ++ M_base)) a b L' (le_refl _)

private theorem closes_BL_bumpHead_any (R' L : List (ℕ × ℕ)) (M_base : List MItem) :
    Closes (cfgBL R' (bumpHead L) M_base) :=
  close_BL_bumpHead R' (slotsL_rec (bumpHead L) + slotsM M_base) M_base
    (fun K L_out _ => roc_AR R' L_out (K ++ M_base)) L (le_refl _)

private theorem closes_EL_bumpHead_any (R' L : List (ℕ × ℕ)) (M_base : List MItem) :
    Closes ((((0 : Fin 2) >> encM (encLeft R') M_base) {{E}}> (encRight (bumpHead L)))) :=
  close_EL_bumpHead R' (slotsL_rec (bumpHead (bumpHead L)) + slotsM M_base) M_base
    (fun K L_out _ => roc_AR R' L_out (K ++ M_base)) L (le_refl _)

private theorem closes_BB_any (L R : List (ℕ × ℕ)) : Closes (evalStackCfgI .BB L R) := by
  cases R with
  | nil =>
    have heq : evalStackCfgI .BB L [] = cfgBB [] L [.zero] := by
      simp [evalStackCfgI, cfgBB]
    rw [heq]
    exact close_BB_zero_item [] (slotsL_rec L + slotsM [.zero])
      (fun L_out M_out _ => roc_AR [] L_out M_out) L [] (le_refl _)
  | cons p R' =>
    rcases p with ⟨d, b⟩
    have heq : evalStackCfgI .BB L ((d, b) :: R') = cfgBB R' L [.run d] := by
      simp [evalStackCfgI, cfgBB, encLeft_cons]
    rw [heq]
    cases d with
    | zero =>
      have h1 : (cfgBB R' L [.run 0]) [target_tm]⊢⁺ cfgAR R' ((0, 1) :: L) [] := by
        simpa [cfgBB, cfgAR, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          listblank_append_cons, listblank_append_nil] using step_BB_zero L (encLeft R')
      exact closes_of_stepPlus_roc h1 (roc_AR R' ((0, 1) :: L) [])
    | succ d' =>
      have h1 : (cfgBB R' L [.run (d' + 1)]) [target_tm]⊢⁺ cfgBL R' ((0, 0) :: L) [.run d'] := by
        simpa [cfgBB, cfgBL] using step_BB_succ d' L (encLeft R')
      exact closes_of_stepPlus h1 (closes_BL_run_any R' ((0, 0) :: L) d' [])

private theorem closes_AB_any (L R : List (ℕ × ℕ)) : Closes (evalStackCfgI .AB L R) := by
  cases R with
  | nil =>
    have h1 : (evalStackCfgI .AB L []) [target_tm]⊢⁺ evalStackCfgI .BB (bumpHead L) [] := by
      simpa [evalStackCfgI, zero_cons_default] using step_AB_zero L default
    exact ⟨_, h1, Or.inl ⟨.BB, [], bumpHead L, rfl⟩⟩
  | cons p R' =>
    rcases p with ⟨d, b⟩
    have heq : evalStackCfgI .AB L ((d, b) :: R') = cfgAB R' L [.run d] := by
      simp [evalStackCfgI, cfgAB, encLeft_cons]
    rw [heq]
    cases d with
    | zero =>
      have h1 : (cfgAB R' L [.run 0]) [target_tm]⊢⁺
          (((0 : Fin 2) >> encM (encLeft R') [.zero]) {{E}}> (encRight (bumpHead L))) := by
        simpa [cfgAB, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          listblank_append_cons, listblank_append_nil] using step_AB_run_zero L (encLeft R')
      exact closes_of_stepPlus h1 (closes_EL_bumpHead_any R' L [.zero])
    | succ d' =>
      have h1 : (cfgAB R' L [.run (d' + 1)]) [target_tm]⊢⁺
          (((0 : Fin 2) >> encM (encLeft R') [.run d']) {{E}}> (encRight (bumpHead L))) := by
        simpa [cfgAB] using step_AB_run_succ d' L (encLeft R')
      exact closes_of_stepPlus h1 (closes_EL_bumpHead_any R' L [.run d'])

private theorem closes_AR_any (L R : List (ℕ × ℕ)) : Closes (evalStackCfgI .AR L R) := by
  cases R with
  | nil =>
    have heq : evalStackCfgI .AR L [] = evalStackCfgI .AB L [] := rfl
    rw [heq]
    exact closes_AB_any L []
  | cons p R' =>
    rcases p with ⟨d, b⟩
    have heq : evalStackCfgI .AR L ((d, b) :: R') = cfgAR R' L [.run d] := by
      simp [evalStackCfgI, cfgAR, encLeft_cons]
    rw [heq]
    rcases d with _ | _ | d'
    · have h1 : (cfgAR R' L [.run 0]) [target_tm]⊢⁺ cfgAR R' (bumpHead (bumpHead L)) [] := by
        simpa [cfgAR, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          listblank_append_cons, listblank_append_nil] using step_AR_zero L (encLeft R')
      exact closes_of_stepPlus_roc h1 (roc_AR R' (bumpHead (bumpHead L)) [])
    · have h1 : (cfgAR R' L [.run 1]) [target_tm]⊢⁺ cfgAB R' ((0, 0) :: L) [] := by
        simpa [cfgAR, cfgAB, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          listblank_append_cons, listblank_append_nil] using step_AR_one L (encLeft R')
      exact closes_of_stepPlus_roc h1 (roc_cfgAB_nil R' ((0, 0) :: L))
    · have h1 : (cfgAR R' L [.run (d' + 2)]) [target_tm]⊢⁺ cfgAR R' ((0, 0) :: L) [.run d'] := by
        simpa [cfgAR] using step_AR_plus2 d' L (encLeft R')
      exact closes_of_stepPlus_roc h1 (roc_AR R' ((0, 0) :: L) [.run d'])

private theorem closes_BL_any (L R : List (ℕ × ℕ)) : Closes (evalStackCfgI .BL L R) := by
  cases R with
  | nil =>
    cases L with
    | nil =>
      have heq : evalStackCfgI .BL [] [] = evalStackCfgI .BB [] [] := rfl
      rw [heq]
      exact closes_BB_any [] []
    | cons p L' =>
      rcases p with ⟨a, b⟩
      have heq : evalStackCfgI .BL ((a, b) :: L') [] = cfgBL [] ((a, b) :: L') [] := rfl
      rw [heq]
      exact closes_BL_cons_any [] a b L' []
  | cons p R' =>
    rcases p with ⟨d, b⟩
    have heq : evalStackCfgI .BL L ((d, b) :: R') = cfgBL R' L [.run d] := by
      simp [evalStackCfgI, cfgBL, encLeft_cons]
    rw [heq]
    exact closes_BL_run_any R' L d []

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | BL => exact closes_BL_any R L
  | BB => exact closes_BB_any R L
  | AR => exact closes_AR_any R L
  | AB => exact closes_AB_any R L

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ((init []) [target_tm]⊢⁺ evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.BL, [(0, 0)], [(0, 0), (1, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  rw [init_nil, evalStackCfg, evalStackCfgI]
  rw [encLeft_cons, encLeft_nil,
      encRight_zero_zero, encRight_succ 0 0 [], encRight_zero_zero, encRight_nil]
  simp only [pow_succ_list, pow_zero_list, zero_cons_default]
  execute 8

private def nonEncTape : ListBlank (Fin 2) :=
  (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = (1 : Fin 2) ∧ ∀ L : List (ℕ × ℕ), encRight L ≠ t := by
  refine ⟨nonEncTape, rfl, fun L h => ?_⟩
  rcases L with _ | ⟨⟨_ | a, b⟩, _ | ⟨p, L'⟩⟩
  · have h0 : (encRight []).head = nonEncTape.head := congrArg ListBlank.head h
    revert h0; decide
  · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · rw [encRight_cons_even 0 b [] hb] at h
      have h4 : ((([1] : List (Fin 2)) ^ 1) +>
        ((0 : Fin 2) >> encRight [])).tail.tail.tail.tail.head =
          nonEncTape.tail.tail.tail.tail.head :=
        congrArg (fun t => t.tail.tail.tail.tail.head) h
      revert h4; decide
    · rw [encRight_cons_odd 0 b [] hb] at h
      have h4 : ((([1] : List (Fin 2)) ^ 1) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> encRight [])).tail.tail.tail.tail.head =
          nonEncTape.tail.tail.tail.tail.head :=
        congrArg (fun t => t.tail.tail.tail.tail.head) h
      revert h4; decide
  · rcases p with ⟨a2, b2⟩
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · rw [encRight_cons_even 0 b ((a2, b2) :: L') hb] at h
      have h2 : ((([1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> encRight ((a2,
        b2) :: L'))).tail.tail.head =
          nonEncTape.tail.tail.head :=
        congrArg (fun t => t.tail.tail.head) h
      simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
        listblank_append_cons, listblank_append_nil, Turing.ListBlank.tail_cons,
        Turing.ListBlank.head_cons, encRight_cons_head, nonEncTape] at h2
      revert h2; decide
    · rw [encRight_cons_odd 0 b ((a2, b2) :: L') hb] at h
      have h3 : ((([1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> (0 : Fin 2) >> encRight ((a2,
        b2) :: L'))).tail.tail.tail.head =
          nonEncTape.tail.tail.tail.head :=
        congrArg (fun t => t.tail.tail.tail.head) h
      simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
        listblank_append_cons, listblank_append_nil, Turing.ListBlank.tail_cons,
        Turing.ListBlank.head_cons, encRight_cons_head, nonEncTape] at h3
      revert h3; decide
  · have h1 : (encRight ((a + 1, b) :: [])).tail.head = nonEncTape.tail.head :=
      congrArg (fun t => t.tail.head) h
    rw [encRight_succ] at h1
    simp only [Turing.ListBlank.tail_cons, encRight_cons_head, nonEncTape,
      Turing.ListBlank.head_cons] at h1
    revert h1; decide
  · have h1 : (encRight ((a + 1, b) :: p :: L')).tail.head = nonEncTape.tail.head :=
      congrArg (fun t => t.tail.head) h
    rw [encRight_succ] at h1
    simp only [Turing.ListBlank.tail_cons, encRight_cons_head, nonEncTape,
      Turing.ListBlank.head_cons] at h1
    revert h1; decide

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = (1 : Fin 2) ∧ ∀ R : List (ℕ × ℕ), encLeft R ≠ t := by
  refine ⟨nonEncTape, rfl, fun R h => ?_⟩
  rcases R with _ | ⟨⟨_ | d, b⟩, _ | ⟨⟨d2, b2⟩, R'⟩⟩
  · have h0 : (encLeft []).head = nonEncTape.head := congrArg ListBlank.head h
    revert h0; decide
  · rw [encLeft_cons 0 b []] at h
    have h4 : ((([1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> encLeft [])).tail.tail.tail.tail.head =
        nonEncTape.tail.tail.tail.tail.head :=
      congrArg (fun t => t.tail.tail.tail.tail.head) h
    revert h4; decide
  · rw [encLeft_cons 0 b ((d2, b2) :: R')] at h
    have h2 : ((([1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> encLeft ((d2,
      b2) :: R'))).tail.tail.head =
        nonEncTape.tail.tail.head :=
      congrArg (fun t => t.tail.tail.head) h
    simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
      listblank_append_cons, listblank_append_nil, Turing.ListBlank.tail_cons,
      Turing.ListBlank.head_cons, encLeft_cons_head, nonEncTape] at h2
    revert h2; decide
  · rw [encLeft_cons (d + 1) b []] at h
    have h1 : ((([1] : List (Fin 2)) ^ (d + 2)) +> ((0 : Fin 2) >> encLeft [])).tail.head =
        nonEncTape.tail.head :=
      congrArg (fun t => t.tail.head) h
    simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons,
      Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, nonEncTape] at h1
    revert h1; decide
  · rw [encLeft_cons (d + 1) b ((d2, b2) :: R')] at h
    have h1 : ((([1] : List (Fin 2)) ^ (d + 2)) +> ((0 : Fin 2) >> encLeft ((d2,
      b2) :: R'))).tail.head =
        nonEncTape.tail.head :=
      congrArg (fun t => t.tail.head) h
    simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons,
      Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, nonEncTape] at h1
    revert h1; decide

private theorem audit_block_encoding :
    ∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ a b L, encLeft ((a, b) :: L) =
        (encLeft L <+ (([(0 : Fin 2)] : List (Fin 2)) ^ (sepL + b % maxSepL))) <+
          (([(1 : Fin 2)] : List (Fin 2)) ^ (strideL * a + offsetL))) ∧
      (∀ d b R, encRight ((d, b) :: R) =
        (([(1 : Fin 2)] : List (Fin 2)) ^ (strideR * d + offsetR)) +>
          ((([(0 : Fin 2)] : List (Fin 2)) ^ (sepR + b % maxSepR)) +> encRight R)) := by
  refine ⟨1, 1, 1, 1, 1, 1, 1, 2,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro a b L; rfl
  · intro d b R; rfl

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.BL, .BB, .AR, .AB], by decide, ?_⟩
  intro m; cases m with
  | BL => exact List.Mem.head _
  | BB => exact List.Mem.tail _ (List.Mem.head _)
  | AR => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | AB => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | BL => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | BB => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | AR => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | AB => exact ⟨A, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

-- ============================================================================
-- Multi-Step Contractions, Non-Halting Mode Closures, and ValidStack274 Shield
-- ============================================================================

private theorem cfgAR_drain_run0_steps (k : ℕ) :
    ∀ (R' L : List (ℕ × ℕ)) (M : List MItem),
      (cfgAR R' L (List.replicate k (.run 0) ++ M)) [target_tm]⊢*
        cfgAR R' ((fun l => bumpHead (bumpHead l))^[k] L) M := by
  induction k with
  | zero =>
    intro R' L M
    exact ⟨0, rfl⟩
  | succ k ih =>
    intro R' L M
    simp only [List.replicate_succ, List.cons_append, Function.iterate_succ_apply]
    have h1 : (cfgAR R' L (.run 0 :: (List.replicate k (.run 0) ++ M))) [target_tm]⊢⁺
        cfgAR R' (bumpHead (bumpHead L)) (List.replicate k (.run 0) ++ M) := by
      simpa [cfgAR, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
        listblank_append_cons, listblank_append_nil] using
        step_AR_zero L (encM (encLeft R') (List.replicate k (.run 0) ++ M))
    exact stepStar_trans (stepPlus_stepStar h1) (ih R' (bumpHead (bumpHead L)) M)

private theorem cfgAR_peel2_run_steps (k : ℕ) :
    ∀ (R' L : List (ℕ × ℕ)) (d : ℕ) (M : List MItem),
      (cfgAR R' L (.run (d + 2 * k) :: M)) [target_tm]⊢*
        cfgAR R' ((fun l => (0, 0) :: l)^[k] L) (.run d :: M) := by
  induction k with
  | zero =>
    intro R' L d M
    exact ⟨0, rfl⟩
  | succ k ih =>
    intro R' L d M
    have hd : d + 2 * (k + 1) = (d + 2 * k) + 2 := by omega
    rw [hd, Function.iterate_succ_apply]
    have h1 : (cfgAR R' L (.run ((d + 2 * k) + 2) :: M)) [target_tm]⊢⁺
        cfgAR R' ((0, 0) :: L) (.run (d + 2 * k) :: M) := by
      simpa [cfgAR] using step_AR_plus2 (d + 2 * k) L (encM (encLeft R') M)
    exact stepStar_trans (stepPlus_stepStar h1) (ih R' ((0, 0) :: L) d M)

private theorem replicate_append_cons {α : Type*} (k : ℕ) (x : α) (L : List α) :
    List.replicate k x ++ (x :: L) = x :: (List.replicate k x ++ L) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private theorem cfgBL_drain_even_steps (k : ℕ) (a : ℕ) :
    ∀ (R' L_rest : List (ℕ × ℕ)) (M : List MItem),
      (cfgBL R' (List.replicate k (a, 0) ++ L_rest) M) [target_tm]⊢*
        cfgBL R' L_rest (List.replicate k (.run a) ++ M) := by
  induction k with
  | zero =>
    intro R' L_rest M
    exact ⟨0, rfl⟩
  | succ k ih =>
    intro R' L_rest M
    simp only [List.replicate_succ, List.cons_append]
    have h1 : (cfgBL R' ((a, 0) :: (List.replicate k (a, 0) ++ L_rest)) M) [target_tm]⊢⁺
        cfgBL R' (List.replicate k (a, 0) ++ L_rest) (.run a :: M) := by
      simpa [cfgBL] using
        step_BL_even a 0 rfl (List.replicate k (a, 0) ++ L_rest) (encM (encLeft R') M)
    have h2 := ih R' L_rest (.run a :: M)
    rw [replicate_append_cons] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

private theorem mode_AB_nil_nonhalting (R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .AB [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .BB [] (bumpHead R), ?_, ⟨.BB, [], bumpHead R, rfl⟩⟩
  simpa [evalStackCfg, evalStackCfgI, zero_cons_default] using step_AB_zero R default

private theorem mode_AR_nil_nonhalting (R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .AR [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' :=
  mode_AB_nil_nonhalting R

private theorem mode_AR_head_zero_nonhalting (L' R : List (ℕ × ℕ)) (b : ℕ) :
    ∃ cfg', ((evalStackCfg .AR ((0, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .AR L' (bumpHead (bumpHead R)), ?_, ⟨.AR, L', bumpHead (bumpHead R), rfl⟩⟩
  have h1 : (cfgAR L' R [.run 0]) [target_tm]⊢⁺ cfgAR L' (bumpHead (bumpHead R)) [] := by
    simpa [cfgAR, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
      listblank_append_cons, listblank_append_nil] using step_AR_zero R (encLeft L')
  simpa [evalStackCfg, evalStackCfgI, cfgAR, encLeft_cons] using h1

private theorem mode_AR_head_one_nonhalting (L' R : List (ℕ × ℕ)) (b : ℕ) :
    ∃ cfg', ((evalStackCfg .AR ((1, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .AB L' ((0, 0) :: R), ?_, ⟨.AB, L', (0, 0) :: R, rfl⟩⟩
  have h1 : (cfgAR L' R [.run 1]) [target_tm]⊢⁺ cfgAB L' ((0, 0) :: R) [] := by
    simpa [cfgAR, cfgAB, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
      listblank_append_cons, listblank_append_nil] using step_AR_one R (encLeft L')
  simpa [evalStackCfg, evalStackCfgI, cfgAR, cfgAB, encLeft_cons] using h1

private theorem mode_AR_head_add2_nonhalting (L' R : List (ℕ × ℕ)) (d b : ℕ) :
    ∃ cfg', ((evalStackCfg .AR ((d + 2, b) :: L') R) [target_tm]⊢⁺ cfg') ∧
      IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .AR ((d, 0) :: L') ((0, 0) :: R), ?_, ⟨.AR, (d, 0) :: L', (0, 0) :: R, rfl⟩⟩
  have h1 : (cfgAR L' R [.run (d + 2)]) [target_tm]⊢⁺ cfgAR L' ((0, 0) :: R) [.run d] := by
    simpa [cfgAR] using step_AR_plus2 d R (encLeft L')
  simpa [evalStackCfg, evalStackCfgI, cfgAR, encLeft_cons] using h1

private theorem mode_BB_head_zero_nonhalting (L' R : List (ℕ × ℕ)) (b : ℕ) :
    ∃ cfg', ((evalStackCfg .BB ((0, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .AR L' ((0, 1) :: R), ?_, ⟨.AR, L', (0, 1) :: R, rfl⟩⟩
  have h1 : (cfgBB L' R [.run 0]) [target_tm]⊢⁺ cfgAR L' ((0, 1) :: R) [] := by
    simpa [cfgBB, cfgAR, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
      listblank_append_cons, listblank_append_nil] using step_BB_zero R (encLeft L')
  simpa [evalStackCfg, evalStackCfgI, cfgBB, cfgAR, encLeft_cons] using h1

private theorem mode_BB_head_succ_nonhalting (L' R : List (ℕ × ℕ)) (d b : ℕ) :
    ∃ cfg', ((evalStackCfg .BB ((d + 1, b) :: L') R) [target_tm]⊢⁺ cfg') ∧
      IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .BL ((d, 0) :: L') ((0, 0) :: R), ?_, ⟨.BL, (d, 0) :: L', (0, 0) :: R, rfl⟩⟩
  have h1 : (cfgBB L' R [.run (d + 1)]) [target_tm]⊢⁺ cfgBL L' ((0, 0) :: R) [.run d] := by
    simpa [cfgBB, cfgBL] using step_BB_succ d R (encLeft L')
  simpa [evalStackCfg, evalStackCfgI, cfgBB, cfgBL, encLeft_cons] using h1

private theorem mode_BL_head_even_nonhalting (a b : ℕ) (hb : b % 2 = 0) (L R' : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .BL L ((a, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .BL ((a, 0) :: L) R', ?_, ⟨.BL, (a, 0) :: L, R', rfl⟩⟩
  simpa [evalStackCfg, evalStackCfgI, encLeft_cons] using step_BL_even a b hb R' (encLeft L)

private theorem mode_BL_head_odd_nonhalting (a b : ℕ) (hb : b % 2 = 1) (L R' : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .BL L ((a, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .BB ((a, 0) :: L) R', ?_, ⟨.BB, (a, 0) :: L, R', rfl⟩⟩
  simpa [evalStackCfg, evalStackCfgI, encLeft_cons] using step_BL_odd a b hb R' (encLeft L)

private theorem mode_BB_nil_nonhalting (R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .BB [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .BL [(0, 0)] ((0, 0) :: R), ?_, ⟨.BL, [(0, 0)], (0, 0) :: R, rfl⟩⟩
  have h1 : (evalStackCfg .BB [] R) [target_tm]⊢⁺ (default <{{D}} (encRight ((0, 0) :: R))) := by
    simpa [evalStackCfg, evalStackCfgI, zero_cons_default] using step_BB_item_zero R default
  have h2 : ((default <{{D}} (encRight ((0, 0) :: R)))) [target_tm]⊢⁺
      evalStackCfg .BL [(0, 0)] ((0, 0) :: R) := by
    simpa [evalStackCfg, evalStackCfgI, encLeft_cons, pow_succ_list, pow_zero_list,
      cons_append_list, nil_append_list, listblank_append_cons, listblank_append_nil,
      zero_cons_default] using step_DR_zero ((0, 0) :: R) ((0 : Fin 2) >> default)
  exact stepPlus_stepPlus h1 h2

private theorem mode_BB_all_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .BB L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨_ | d, b⟩, L'⟩
  · exact mode_BB_nil_nonhalting R
  · exact mode_BB_head_zero_nonhalting L' R b
  · exact mode_BB_head_succ_nonhalting L' R d b

private theorem mode_BL_nil_nonhalting (L : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .BL L []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' :=
  mode_BB_all_nonhalting L []

private theorem mode_BL_all_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .BL L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · exact mode_BL_nil_nonhalting L
  · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · exact mode_BL_head_even_nonhalting a b hb L R'
    · exact mode_BL_head_odd_nonhalting a b hb L R'

private theorem mode_AR_all_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .AR L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨_ | _ | d, b⟩, L'⟩
  · exact mode_AR_nil_nonhalting R
  · exact mode_AR_head_zero_nonhalting L' R b
  · exact mode_AR_head_one_nonhalting L' R b
  · exact mode_AR_head_add2_nonhalting L' R d b

private theorem mode_AB_head_succ_nil_R_nonhalting (L' : List (ℕ × ℕ)) (d b_L : ℕ) :
    ∃ cfg', ((evalStackCfg .AB ((d + 1, b_L) :: L') []) [target_tm]⊢⁺ cfg') ∧
      IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .BL ((1, 0) :: (d, 0) :: L') [], ?_,
    ⟨.BL, (1, 0) :: (d, 0) :: L', [], rfl⟩⟩
  have h1 : (evalStackCfg .AB ((d + 1, b_L) :: L') []) [target_tm]⊢⁺
      (((0 : Fin 2) >> encLeft ((d, 0) :: L')) {{E}}> (encRight [(0, 0)])) := by
    simpa [evalStackCfg, evalStackCfgI, encLeft_cons, bumpHead] using
      step_AB_run_succ d [] (encLeft L')
  have h2 : ((((0 : Fin 2) >> encLeft ((d, 0) :: L')) {{E}}> (encRight [(0, 0)]))) [target_tm]⊢⁺
      evalStackCfg .BL ((1, 0) :: (d, 0) :: L') [] := by
    simpa [evalStackCfg, evalStackCfgI, encLeft_cons] using
      step_EL_even 0 0 rfl [] (encLeft ((d, 0) :: L'))
  exact stepPlus_stepPlus h1 h2

private theorem mode_AB_head_succ_even_nonhalting (a b_R : ℕ) (hb : b_R % 2 = 0)
    (L' R' : List (ℕ × ℕ)) (d b_L : ℕ) :
    ∃ cfg', ((evalStackCfg .AB ((d + 1, b_L) :: L') ((a, b_R) :: R')) [target_tm]⊢⁺ cfg') ∧
      IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .BL ((a + 2, 0) :: (d, 0) :: L') R', ?_,
    ⟨.BL, (a + 2, 0) :: (d, 0) :: L', R', rfl⟩⟩
  have h1 : (evalStackCfg .AB ((d + 1, b_L) :: L') ((a, b_R) :: R')) [target_tm]⊢⁺
      (((0 : Fin 2) >> encLeft ((d, 0) :: L')) {{E}}> (encRight ((a + 1, b_R) :: R'))) := by
    simpa [evalStackCfg, evalStackCfgI, encLeft_cons, bumpHead] using
      step_AB_run_succ d ((a, b_R) :: R') (encLeft L')
  have h2 : ((((0 : Fin 2) >> encLeft ((d, 0) :: L')) {{E}}> (encRight ((a + 1,
    b_R) :: R')))) [target_tm]⊢⁺
      evalStackCfg .BL ((a + 2, 0) :: (d, 0) :: L') R' := by
    simpa [evalStackCfg, evalStackCfgI, encLeft_cons] using
      step_EL_even (a + 1) b_R hb R' (encLeft ((d, 0) :: L'))
  exact stepPlus_stepPlus h1 h2

private theorem mode_AB_head_succ_odd_nonhalting (a b_R : ℕ) (hb : b_R % 2 = 1)
    (L' R' : List (ℕ × ℕ)) (d b_L : ℕ) :
    ∃ cfg', ((evalStackCfg .AB ((d + 1, b_L) :: L') ((a, b_R) :: R')) [target_tm]⊢⁺ cfg') ∧
      IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .BB ((a + 2, 0) :: (d, 0) :: L') R', ?_,
    ⟨.BB, (a + 2, 0) :: (d, 0) :: L', R', rfl⟩⟩
  have h1 : (evalStackCfg .AB ((d + 1, b_L) :: L') ((a, b_R) :: R')) [target_tm]⊢⁺
      (((0 : Fin 2) >> encLeft ((d, 0) :: L')) {{E}}> (encRight ((a + 1, b_R) :: R'))) := by
    simpa [evalStackCfg, evalStackCfgI, encLeft_cons, bumpHead] using
      step_AB_run_succ d ((a, b_R) :: R') (encLeft L')
  have h2 : ((((0 : Fin 2) >> encLeft ((d, 0) :: L')) {{E}}> (encRight ((a + 1,
    b_R) :: R')))) [target_tm]⊢⁺
      evalStackCfg .BB ((a + 2, 0) :: (d, 0) :: L') R' := by
    simpa [evalStackCfg, evalStackCfgI, encLeft_cons] using
      step_EL_odd (a + 1) b_R hb R' (encLeft ((d, 0) :: L'))
  exact stepPlus_stepPlus h1 h2

private theorem mode_AB_head_succ_all_nonhalting (L' R : List (ℕ × ℕ)) (d b_L : ℕ) :
    ∃ cfg', ((evalStackCfg .AB ((d + 1, b_L) :: L') R) [target_tm]⊢⁺ cfg') ∧
      IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨a, b_R⟩, R'⟩
  · exact mode_AB_head_succ_nil_R_nonhalting L' d b_L
  · rcases Nat.mod_two_eq_zero_or_one b_R with hb | hb
    · exact mode_AB_head_succ_even_nonhalting a b_R hb L' R' d b_L
    · exact mode_AB_head_succ_odd_nonhalting a b_R hb L' R' d b_L

private theorem mode_AB_head_zero_nil_R_nonhalting (L' : List (ℕ × ℕ)) (b_L : ℕ) :
    ∃ cfg', ((evalStackCfg .AB ((0, b_L) :: L') []) [target_tm]⊢⁺ cfg') ∧
      IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .AB L' [(2, 1)], ?_, ⟨.AB, L', [(2, 1)], rfl⟩⟩
  have h1 : (evalStackCfg .AB ((0, b_L) :: L') []) [target_tm]⊢⁺
      (((0 : Fin 2) >> (0 : Fin 2) >> encLeft L') {{E}}> (encRight [(0, 0)])) := by
    simpa [evalStackCfg, evalStackCfgI, encLeft_cons, pow_succ_list, pow_zero_list,
      cons_append_list, nil_append_list, listblank_append_cons, listblank_append_nil,
      bumpHead] using step_AB_run_zero [] (encLeft L')
  have h2 : ((((0 : Fin 2) >> (0 : Fin 2) >> encLeft L') {{E}}> (encRight [(0, 0)]))) [target_tm]⊢⁺
      ⟨some B,
        ⟨0, (([1] : List (Fin 2)) ^ 2) +> ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L'),
          encRight []⟩⟩ := by
    simpa using step_EL_even 0 0 rfl [] ((0 : Fin 2) >> encLeft L')
  have h3 := step_BB_succ_BL 0 [] ((0 : Fin 2) >> encLeft L')
  have h4 :=
    step_BB_zero [] ((([1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L'))
  have h5 : ((((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L') <{{A}} (encRight [(0,
    1)]))) [target_tm]⊢⁺
      evalStackCfg .AB L' [(2, 1)] := by
    simpa [evalStackCfg, evalStackCfgI,
      bumpHead] using step_AR_zero [(0, 1)] ((0 : Fin 2) >> encLeft L')
  have h34 :
    ⟨some B,
      ⟨0, (([1] : List (Fin 2)) ^ 2) +> ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L'),
        encRight []⟩⟩ [target_tm]⊢⁺
      (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L') <{{A}} (encRight [(0, 1)])) := by
    simpa [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
      listblank_append_cons, listblank_append_nil] using stepPlus_stepPlus h3 h4
  exact stepPlus_stepPlus (stepPlus_stepPlus (stepPlus_stepPlus h1 h2) h34) h5

private theorem cfgBB_zero_cons_halts (R : List (ℕ × ℕ)) (d b : ℕ) (L'' : List (ℕ × ℕ)) :
    ∃ cfg', ((cfgBB ((d, b) :: L'') R [.zero]) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨(encLeft ((d, b) :: L'')) <{{D}} (encRight ((0, 0) :: R)), ?_, ?_⟩
  · simpa [cfgBB] using step_BB_item_zero R (encLeft ((d, b) :: L''))
  · rw [encLeft_cons]
    simpa [pow_succ_list, cons_append_list, listblank_append_cons] using
      step_DR_one_isNone ((0, 0) :: R) ((([1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> encLeft L''))

private theorem cfgAB_zero_zero_cons_halts (R : List (ℕ × ℕ)) (d b : ℕ) (L'' : List (ℕ × ℕ)) :
    ∃ cfg', ((cfgAB ((d, b) :: L'') R [.zero, .zero]) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  have h1 : (cfgAB ((d, b) :: L'') R [.zero, .zero]) [target_tm]⊢⁺
      cfgBB ((d, b) :: L'') (bumpHead R) [.zero] := by
    simpa [cfgAB, cfgBB] using step_AB_zero R ((0 : Fin 2) >> encLeft ((d, b) :: L''))
  obtain ⟨cfg', h2, hhalt⟩ := cfgBB_zero_cons_halts (bumpHead R) d b L''
  exact ⟨cfg', stepPlus_stepPlus h1 h2, hhalt⟩

private theorem cfgAR_one_zero_zero_cons_halts (R : List (ℕ × ℕ)) (d b : ℕ) (L'' : List (ℕ × ℕ)) :
    ∃ cfg', ((cfgAR ((d, b) :: L'') R [.run 1, .zero, .zero]) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  have h1 : (cfgAR ((d, b) :: L'') R [.run 1, .zero, .zero]) [target_tm]⊢⁺
      cfgAB ((d, b) :: L'') ((0, 0) :: R) [.zero, .zero] := by
    simpa [cfgAR, cfgAB, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
      listblank_append_cons, listblank_append_nil] using
      step_AR_one R ((0 : Fin 2) >> (0 : Fin 2) >> encLeft ((d, b) :: L''))
  obtain ⟨cfg', h2, hhalt⟩ := cfgAB_zero_zero_cons_halts ((0, 0) :: R) d b L''
  exact ⟨cfg', stepPlus_stepPlus h1 h2, hhalt⟩

private def ValidStack274 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R ∧ (L ≠ [] ∨ R ≠ [])

private theorem validStack274_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack274 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem step_empty_to_validStack274 (m : StackMode) :
    ∃ cfg', ((evalStackCfg m [] []) [target_tm]⊢⁺ cfg') ∧ ValidStack274 cfg' := by
  cases m with
  | AB =>
    refine ⟨evalStackCfg .BB [] [(0, 0)], ?_, ⟨.BB, [], [(0, 0)], rfl, Or.inr (by simp)⟩⟩
    simpa [evalStackCfg, evalStackCfgI, zero_cons_default, bumpHead] using step_AB_zero [] default
  | AR =>
    refine ⟨evalStackCfg .BB [] [(0, 0)], ?_, ⟨.BB, [], [(0, 0)], rfl, Or.inr (by simp)⟩⟩
    simpa [evalStackCfg, evalStackCfgI, zero_cons_default, bumpHead] using step_AB_zero [] default
  | BB =>
    refine ⟨evalStackCfg .BL [(0, 0)] [(0, 0)], ?_, ⟨.BL, [(0, 0)], [(0, 0)], rfl, Or.inl
      (by simp)⟩⟩
    have h1 : (evalStackCfg .BB [] []) [target_tm]⊢⁺ (default <{{D}} (encRight [(0, 0)])) := by
      simpa [evalStackCfg, evalStackCfgI, zero_cons_default] using step_BB_item_zero [] default
    have h2 : ((default <{{D}} (encRight [(0, 0)]))) [target_tm]⊢⁺
        evalStackCfg .BL [(0, 0)] [(0, 0)] := by
      simpa [evalStackCfg, evalStackCfgI, encLeft_cons, pow_succ_list, pow_zero_list,
        cons_append_list, nil_append_list, listblank_append_cons, listblank_append_nil,
        zero_cons_default] using step_DR_zero [(0, 0)] ((0 : Fin 2) >> default)
    exact stepPlus_stepPlus h1 h2
  | BL =>
    refine ⟨evalStackCfg .BL [(0, 0)] [(0, 0)], ?_, ⟨.BL, [(0, 0)], [(0, 0)], rfl, Or.inl
      (by simp)⟩⟩
    have h1 : (evalStackCfg .BL [] []) [target_tm]⊢⁺ (default <{{D}} (encRight [(0, 0)])) := by
      simpa [evalStackCfg, evalStackCfgI, zero_cons_default] using step_BB_item_zero [] default
    have h2 : ((default <{{D}} (encRight [(0, 0)]))) [target_tm]⊢⁺
        evalStackCfg .BL [(0, 0)] [(0, 0)] := by
      simpa [evalStackCfg, evalStackCfgI, encLeft_cons, pow_succ_list, pow_zero_list,
        cons_append_list, nil_append_list, listblank_append_cons, listblank_append_nil,
        zero_cons_default] using step_DR_zero [(0, 0)] ((0 : Fin 2) >> default)
    exact stepPlus_stepPlus h1 h2

private theorem init_reaches_validStack274 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack274 cfg₀ := by
  refine ⟨evalStackCfg .BB [] (bumpHead (bumpHead [])), ?_,
    ⟨.BB, [], bumpHead (bumpHead []), rfl, Or.inr (by decide)⟩⟩
  rw [init_nil, evalStackCfg, evalStackCfgI, ← encRight_bumpHead, ← encRight_bumpHead, encRight_nil,
    encLeft_nil]
  execute 5

private theorem validStack274_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack274 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (ValidStack274 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg₁, hstep₁, hnext₁⟩ := stack_system_closed cfg (validStack274_subset cfg h)
  rcases hnext₁ with ⟨m', L', R', rfl⟩ | hhalt
  · cases L' with
    | nil =>
      cases R' with
      | nil =>
        obtain ⟨cfg₂, hstep₂, hvalid₂⟩ := step_empty_to_validStack274 m'
        exact ⟨cfg₂, stepPlus_stepPlus hstep₁ hstep₂, Or.inl hvalid₂⟩
      | cons p R'' =>
        exact ⟨evalStackCfg m' [] (p :: R''), hstep₁, Or.inl ⟨m', [], p :: R'', rfl, Or.inr
          (by simp)⟩⟩
    | cons p L'' =>
      exact ⟨evalStackCfg m' (p :: L'') R', hstep₁, Or.inl ⟨m', p :: L'', R', rfl, Or.inl
        (by simp)⟩⟩
  · exact ⟨cfg₁, hstep₁, Or.inr hhalt⟩

private theorem stack_transfer :
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        (evalStackCfg m (x :: z :: L) R) [target_tm]⊢⁺ (evalStackCfg m' (g z :: L) (f R))) ∨
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        (evalStackCfg m L (x :: z :: R)) [target_tm]⊢⁺ (evalStackCfg m' (f L) (g z :: R))) := by
  refine Or.inr ⟨.BL, .BL, (0, 0), id, (fun L => (0, 0) :: L), by intro s; simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg, evalStackCfgI, id_eq]
  simpa [encLeft_cons] using step_BL_even 0 0 rfl (z :: R) (encLeft L)
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
    ⟨StackMode, (1 : Fin 2), (0 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩, rfl, rfl, encLeft_cons_head, encRight_cons_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RBHHH
