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
# Busy Beaver Machine `1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB` — `has_stack_reduction` (`HasStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RE_1LC0RA_HHH1LD_1LA0LF_0LB0LC_1RB0LB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => none
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.left)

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
    (h₁ : c₁ [M]⊢^{n} c₂) (h₂ : c₂ [M]⊢^{m} c₃) :
    c₁ [M]⊢^{n+m} c₃ := by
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
@[simp] lemma init_nil : (init ([] : List (Fin 2))) = ⟨some A, ⟨0, default, default⟩⟩ := rfl


def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
      (([1] : List (Fin 2)) ^ (1 * a + 1))

/-- Right stack encoding (`maxSepR = 3`, `sepR = 1`, `strideR = 1`, `offsetR = 1`). -/
def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
      ((([0] : List (Fin 2)) ^ (1 + b % 3)) +> encRight R)

@[simp] lemma encLeft_nil : encLeft [] = default := rfl
@[simp] lemma encRight_nil : encRight [] = default := rfl

lemma mod_three_cases (c : ℕ) : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega

lemma encLeft_cons_even (a b : ℕ) (L : List (ℕ × ℕ)) (hb : b % 2 = 0) :
    encLeft ((a, b) :: L) = ((0 : Fin 2) >> encLeft L) <+ (([1] : List (Fin 2)) ^ (a + 1)) := by
  simp [encLeft, hb, ListBlank.append]

lemma encLeft_cons_odd (a b : ℕ) (L : List (ℕ × ℕ)) (hb : b % 2 = 1) :
    encLeft ((a, b) :: L) = ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L) <+ (([1] : List (Fin 2)) ^ (a + 1)) := by
  simp [encLeft, hb, ListBlank.append]

lemma encLeft_singleton (a b : ℕ) :
    encLeft [(a, b)] = default <+ (([1] : List (Fin 2)) ^ (a + 1)) := by
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · rw [encLeft_cons_even a b [] hb, encLeft_nil, zero_cons_default]
  · rw [encLeft_cons_odd a b [] hb, encLeft_nil, zero_cons_default, zero_cons_default]

lemma encLeft_cons_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  have h1 : 1 * (a + 1) = 1 + 1 * a := by omega
  dsimp [encLeft]
  rw [h1, list_pow_add]
  rfl

lemma encRight_cons_mod0 (d c : ℕ) (R : List (ℕ × ℕ)) (hc : c % 3 = 0) :
    encRight ((d, c) :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> encRight R) := by
  simp [encRight, hc, ListBlank.append]

lemma encRight_cons_mod1 (d c : ℕ) (R : List (ℕ × ℕ)) (hc : c % 3 = 1) :
    encRight ((d, c) :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> (0 : Fin 2) >> encRight R) := by
  simp [encRight, hc, ListBlank.append]

lemma encRight_cons_mod2 (d c : ℕ) (R : List (ℕ × ℕ)) (hc : c % 3 = 2) :
    encRight ((d, c) :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R) := by
  simp [encRight, hc, ListBlank.append]

lemma encRight_singleton (d c : ℕ) :
    encRight [(d, c)] = (([1] : List (Fin 2)) ^ (d + 1)) +> default := by
  rcases mod_three_cases c with hc | hc | hc
  · rw [encRight_cons_mod0 d c [] hc, encRight_nil, zero_cons_default]
  · rw [encRight_cons_mod1 d c [] hc, encRight_nil, zero_cons_default, zero_cons_default]
  · rw [encRight_cons_mod2 d c [] hc, encRight_nil, zero_cons_default, zero_cons_default, zero_cons_default]

lemma encRight_cons_succ (d c : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, c) :: R) = (1 : Fin 2) >> encRight ((d, c) :: R) := by
  have h1 : 1 * (d + 1) = 1 + 1 * d := by omega
  dsimp [encRight]
  rw [h1, list_pow_add]
  rfl

def bumpHeadL : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (a, b) :: L => (a + 1, b) :: L

@[simp] lemma encLeft_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHeadL L) := by
  cases L with
  | nil => simp [bumpHeadL, encLeft, ListBlank.append]
  | cons p L' =>
    rcases p with ⟨a, b⟩
    dsimp [bumpHeadL]
    exact (encLeft_cons_succ a b L').symm

def bump2 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(1, 0)]
  | (d, c) :: R => (d + 2, c) :: R

lemma encRight_bump2 (R : List (ℕ × ℕ)) :
    encRight (bump2 R) = (1 : Fin 2) >> (1 : Fin 2) >> encRight R := by
  cases R with
  | nil =>
    dsimp [bump2]
    rw [encRight_singleton 1 0]
    rfl
  | cons p R' =>
    rcases p with ⟨d, c⟩
    dsimp [bump2]
    rw [encRight_cons_succ (d + 1) c R', encRight_cons_succ d c R']

def push01 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (a, b) :: L => (0, 1) :: (a, b) :: L

lemma encLeft_push01 (L : List (ℕ × ℕ)) :
    encLeft (push01 L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := by
  cases L with
  | nil =>
    dsimp [push01]
    rw [encLeft_singleton 0 0]
    simp [HPow.hPow, List.replicate, List.flatten, ListBlank.append]
  | cons p L' =>
    rcases p with ⟨a, b⟩
    dsimp [push01]
    rw [encLeft_cons_odd 0 1 _ rfl]
    rfl

def prepend00 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | k + 1, L => (0, 0) :: prepend00 k L

@[simp] lemma prepend00_zero (L : List (ℕ × ℕ)) : prepend00 0 L = L := rfl
@[simp] lemma prepend00_succ (k : ℕ) (L : List (ℕ × ℕ)) : prepend00 (k + 1) L = (0, 0) :: prepend00 k L := rfl

lemma push01_prepend00_push01 (k : ℕ) (L : List (ℕ × ℕ)) :
    (0, 1) :: prepend00 k (push01 L) = push01 (prepend00 k (push01 L)) := by
  cases k <;> cases L <;> rfl

macro "finish" : tactic => `(tactic| (refine ⟨0, ?_⟩; simp only [zero_cons_default, encLeft_nil, encRight_nil, encLeft_cons_one, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, multiStep_zero]; try rfl))
macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons, default_head]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
    zero_cons_default, default_head, default_tail]))
macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

inductive StackMode
  | D0

def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .D0, L, R => ⟨some D, ⟨0, encLeft L, encRight R⟩⟩

def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

def cfgB0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft L, encRight R⟩⟩

def cfgB00 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft L, (0 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩

def cfgBR (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{B}}> (encRight R)

lemma isNone_step_C_zero (l r : ListBlank (Fin 2)) :
    (step target_tm ⟨some C, ⟨0, l, r⟩⟩).isNone = true := by
  simp [step, target_tm, C]

lemma encLeft_zero_zero (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := by
  rw [encLeft_cons_even 0 0 L rfl]
  rfl

lemma encRight_zero_zero (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := by
  rw [encRight_cons_mod0 0 0 R rfl]
  rfl

/-- `D0` on `(0, 0)^k ++ L` shifts `(0, 0)^k` to `[1, 0]^k` on the right in `4k` steps. -/
lemma d_shift_00 (k : ℕ) (L : List (ℕ × ℕ)) (r : ListBlank (Fin 2)) :
    (⟨some D, ⟨0, encLeft (prepend00 k L), r⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢*
    (⟨some D, ⟨0, encLeft L, (([1, 0] : List (Fin 2)) ^ k) +> r⟩⟩ : Cfg (Fin 2) (Fin 6)) := by
  induction k generalizing r with
  | zero =>
    dsimp [prepend00, HPow.hPow, List.replicate, List.flatten]
    exact ⟨0, rfl⟩
  | succ k ih =>
    rw [prepend00_succ, encLeft_zero_zero]
    have h1 : (⟨some D, ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> encLeft (prepend00 k L), r⟩⟩ : Cfg (Fin 2) (Fin 6))
        [target_tm]⊢⁺
        (⟨some D, ⟨0, encLeft (prepend00 k L), (([1, 0] : List (Fin 2)) ^ 1) +> r⟩⟩ : Cfg (Fin 2) (Fin 6)) := by
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
      execute 4
    refine stepStar_trans (stepPlus_stepStar h1) ?_
    have h2 := ih ((([1, 0] : List (Fin 2)) ^ 1) +> r)
    have h_pow : (([1, 0] : List (Fin 2)) ^ k) +> ((([1, 0] : List (Fin 2)) ^ 1) +> r) =
        (([1, 0] : List (Fin 2)) ^ (k + 1)) +> r := by
      rw [← listblank_append_right_assoc, ← list_pow_add]
    rw [h_pow] at h2
    exact h2

/-- `D0` on `push01 L_rest` bounces in 11 steps to `{{B}}>` with `push01 (bumpHeadL L_rest)`. -/
lemma d_bounce_push01 (L_rest : List (ℕ × ℕ)) (r : ListBlank (Fin 2)) :
    (⟨some D, ⟨0, encLeft (push01 L_rest), r⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    ((encLeft (push01 (bumpHeadL L_rest))) {{B}}> r) := by
  rw [encLeft_push01 L_rest, encLeft_push01 (bumpHeadL L_rest), ← encLeft_cons_one L_rest]
  execute 11

/-- `{{B}}>` shifts `[1, 0]^k` from right to `(0, 0)^k` on the left in `2k` steps. -/
lemma b_shift_10 (k : ℕ) (L : List (ℕ × ℕ)) (r : ListBlank (Fin 2)) :
    ((encLeft L) {{B}}> ((([1, 0] : List (Fin 2)) ^ k) +> r)) [target_tm]⊢*
    ((encLeft (prepend00 k L)) {{B}}> r) := by
  induction k generalizing L r with
  | zero =>
    dsimp [prepend00, HPow.hPow, List.replicate, List.flatten]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_pow : ([1, 0] : List (Fin 2)) ^ (k + 1) =
        ([1, 0] : List (Fin 2)) ^ 1 ++ ([1, 0] : List (Fin 2)) ^ k := by
      have h_split : k + 1 = 1 + k := by omega
      rw [h_split, list_pow_add]
    rw [h_pow, listblank_append_right_assoc]
    have h1 : ((encLeft L) {{B}}> ((([1, 0] : List (Fin 2)) ^ 1) +> ((([1, 0] : List (Fin 2)) ^ k) +> r)))
        [target_tm]⊢⁺
        ((encLeft ((0, 0) :: L)) {{B}}> ((([1, 0] : List (Fin 2)) ^ k) +> r)) := by
      rw [encLeft_zero_zero L]
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
      execute 2
    refine stepStar_trans (stepPlus_stepStar h1) ?_
    have h2 := ih ((0, 0) :: L) r
    have h_prep : ∀ m s, prepend00 m ((0, 0) :: s) = (0, 0) :: prepend00 m s := by
      intro m s
      induction m with
      | zero => rfl
      | succ m ihm => simp [prepend00, ihm]
    rw [h_prep k L] at h2
    exact h2

/-- `cfgB0 L R` and `cfgB00 L R` reach `D0` or halt in `⊢⁺` (by strong induction on `L.length`). -/
lemma b0_and_b00_reaches_d0_len (n : ℕ) :
    (∀ (L R : List (ℕ × ℕ)), L.length ≤ n →
      ∃ cfg', ((cfgB0 L R) [target_tm]⊢⁺ cfg') ∧
              (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)) ∧
    (∀ (L R : List (ℕ × ℕ)), L.length ≤ n →
      ∃ cfg', ((cfgB00 L R) [target_tm]⊢⁺ cfg') ∧
              (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    constructor
    · -- cfgB0 L R
      intro L R hlen
      rcases L with _ | ⟨⟨a, b⟩, L'⟩
      · -- L = [] -> HALT in 1 step
        have h_halt : (cfgB0 [] R) [target_tm]⊢⁺ ⟨some C, ⟨0, default, (1 : Fin 2) >> encRight R⟩⟩ := by
          dsimp [cfgB0]
          execute 1
        exact ⟨_, h_halt, Or.inr (isNone_step_C_zero _ _)⟩
      · rcases a with _ | _ | _ | _ | a'
        · -- a = 0
          rcases L' with _ | ⟨⟨a2, b2⟩, L''⟩
          · refine ⟨evalStackCfg .D0 [] (bump2 R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
            dsimp [cfgB0, evalStackCfg]
            rw [encLeft_singleton 0 b, encRight_bump2 R]
            dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
            execute 2
          · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
            · refine ⟨evalStackCfg .D0 ((a2, b2) :: L'') (bump2 R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
              dsimp [cfgB0, evalStackCfg]
              rw [encLeft_cons_even 0 b _ hb, encRight_bump2 R]
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 2
            · refine ⟨evalStackCfg .D0 ((a2 + 1, b2) :: L'') ((0, 0) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
              dsimp [cfgB0, evalStackCfg]
              rw [encLeft_cons_odd 0 b _ hb, encLeft_cons_succ a2 b2 L'', encRight_zero_zero R]
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 8
        · -- a = 1
          rcases L' with _ | ⟨⟨a2, b2⟩, L''⟩
          · refine ⟨evalStackCfg .D0 [] (bump2 (bump2 R)), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
            dsimp [cfgB0, evalStackCfg]
            rw [encLeft_singleton 1 b, encRight_bump2 (bump2 R), encRight_bump2 R]
            dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
            execute 6
          · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
            · have h_step : (cfgB0 ((1, b) :: (a2, b2) :: L'') R) [target_tm]⊢⁺
                  cfgB0 ((a2 + 1, b2) :: L'') (bump2 R) := by
                dsimp [cfgB0]
                rw [encLeft_cons_even 1 b _ hb, encLeft_cons_succ a2 b2 L'', encRight_bump2 R]
                dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
                execute 4
              have h_lt : ((a2 + 1, b2) :: L'').length < n := by simp at hlen ⊢; omega
              rcases (ih ((a2 + 1, b2) :: L'').length h_lt).1 ((a2 + 1, b2) :: L'') (bump2 R) (le_refl _) with ⟨cfg', h_next, h_res⟩
              exact ⟨cfg', stepPlus_trans h_step h_next, h_res⟩
            · refine ⟨evalStackCfg .D0 ((a2, b2) :: L'') (bump2 (bump2 R)), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
              dsimp [cfgB0, evalStackCfg]
              rw [encLeft_cons_odd 1 b _ hb, encRight_bump2 (bump2 R), encRight_bump2 R]
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 6
        · -- a = 2
          rcases L' with _ | ⟨⟨a2, b2⟩, L''⟩
          · have h_halt : (cfgB0 [(2, b)] R) [target_tm]⊢⁺
                ⟨some C, ⟨0, default,
                  (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R⟩⟩ := by
              dsimp [cfgB0]
              rw [encLeft_singleton 2 b]
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 5
            exact ⟨_, h_halt, Or.inr (isNone_step_C_zero _ _)⟩
          · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
            · have h_step : (cfgB0 ((2, b) :: (a2, b2) :: L'') R) [target_tm]⊢⁺
                  cfgB00 ((a2, b2) :: L'') (bump2 R) := by
                dsimp [cfgB0, cfgB00]
                rw [encLeft_cons_even 2 b _ hb, encRight_bump2 R]
                dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
                execute 4
              have h_lt : ((a2, b2) :: L'').length < n := by simp at hlen ⊢; omega
              rcases (ih ((a2, b2) :: L'').length h_lt).2 ((a2, b2) :: L'') (bump2 R) (le_refl _) with ⟨cfg', h_next, h_res⟩
              exact ⟨cfg', stepPlus_trans h_step h_next, h_res⟩
            · have h_halt : (cfgB0 ((2, b) :: (a2, b2) :: L'') R) [target_tm]⊢⁺
                  ⟨some C, ⟨0, encLeft ((a2, b2) :: L''),
                    (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R⟩⟩ := by
                dsimp [cfgB0]
                rw [encLeft_cons_odd 2 b _ hb]
                dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
                execute 5
              exact ⟨_, h_halt, Or.inr (isNone_step_C_zero _ _)⟩
        · -- a = 3
          rcases L' with _ | ⟨⟨a2, b2⟩, L''⟩
          · refine ⟨evalStackCfg .D0 [] (bump2 (bump2 R)), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
            dsimp [cfgB0, evalStackCfg]
            rw [encLeft_singleton 3 b, encRight_bump2 (bump2 R), encRight_bump2 R]
            dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
            execute 8
          · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
            · refine ⟨evalStackCfg .D0 ((a2 + 1, b2) :: L'') ((0, 0) :: bump2 R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
              dsimp [cfgB0, evalStackCfg]
              rw [encLeft_cons_even 3 b _ hb, encLeft_cons_succ a2 b2 L'', encRight_zero_zero (bump2 R), encRight_bump2 R]
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 14
            · refine ⟨evalStackCfg .D0 ((0, 0) :: (a2, b2) :: L'') ((0, 0) :: bump2 R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
              dsimp [cfgB0, evalStackCfg]
              rw [encLeft_cons_odd 3 b _ hb, encLeft_zero_zero ((a2, b2) :: L''), encRight_zero_zero (bump2 R), encRight_bump2 R]
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 14
        · -- a = a' + 4
          refine ⟨evalStackCfg .D0 ((a', b) :: L') (bump2 (bump2 R)), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
          dsimp [cfgB0, evalStackCfg]
          rw [encLeft_cons_succ (a' + 3) b L', encLeft_cons_succ (a' + 2) b L',
              encLeft_cons_succ (a' + 1) b L', encLeft_cons_succ a' b L',
              encRight_bump2 (bump2 R), encRight_bump2 R]
          execute 8
    · -- cfgB00 L R
      intro L R hlen
      rcases L with _ | ⟨⟨a, b⟩, L'⟩
      · -- L = [] -> HALT in 1 step
        have h_halt : (cfgB00 [] R) [target_tm]⊢⁺
            ⟨some C, ⟨0, default, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩ := by
          dsimp [cfgB00]
          execute 1
        exact ⟨_, h_halt, Or.inr (isNone_step_C_zero _ _)⟩
      · rcases a with _ | _ | _ | _ | a'
        · -- a = 0
          rcases L' with _ | ⟨⟨a2, b2⟩, L''⟩
          · refine ⟨evalStackCfg .D0 [] ((1, 1) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
            dsimp [cfgB00, evalStackCfg]
            rw [encLeft_singleton 0 b, encRight_cons_mod1 1 1 R rfl]
            dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
            execute 2
          · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
            · refine ⟨evalStackCfg .D0 ((a2, b2) :: L'') ((1, 1) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
              dsimp [cfgB00, evalStackCfg]
              rw [encLeft_cons_even 0 b _ hb, encRight_cons_mod1 1 1 R rfl]
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 2
            · refine ⟨evalStackCfg .D0 ((a2 + 1, b2) :: L'') ((0, 2) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
              dsimp [cfgB00, evalStackCfg]
              rw [encLeft_cons_odd 0 b _ hb, encLeft_cons_succ a2 b2 L'', encRight_cons_mod2 0 2 R rfl]
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 8
        · -- a = 1
          rcases L' with _ | ⟨⟨a2, b2⟩, L''⟩
          · refine ⟨evalStackCfg .D0 [] ((3, 1) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
            dsimp [cfgB00, evalStackCfg]
            rw [encLeft_singleton 1 b, encRight_cons_mod1 3 1 R rfl]
            dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
            execute 6
          · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
            · have h_step : (cfgB00 ((1, b) :: (a2, b2) :: L'') R) [target_tm]⊢⁺
                  cfgB0 ((a2 + 1, b2) :: L'') ((1, 1) :: R) := by
                dsimp [cfgB00, cfgB0]
                rw [encLeft_cons_even 1 b _ hb, encLeft_cons_succ a2 b2 L'', encRight_cons_mod1 1 1 R rfl]
                dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
                execute 4
              have h_lt : ((a2 + 1, b2) :: L'').length < n := by simp at hlen ⊢; omega
              rcases (ih ((a2 + 1, b2) :: L'').length h_lt).1 ((a2 + 1, b2) :: L'') ((1, 1) :: R) (le_refl _) with ⟨cfg', h_next, h_res⟩
              exact ⟨cfg', stepPlus_trans h_step h_next, h_res⟩
            · refine ⟨evalStackCfg .D0 ((a2, b2) :: L'') ((3, 1) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
              dsimp [cfgB00, evalStackCfg]
              rw [encLeft_cons_odd 1 b _ hb, encRight_cons_mod1 3 1 R rfl]
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 6
        · -- a = 2
          rcases L' with _ | ⟨⟨a2, b2⟩, L''⟩
          · have h_halt : (cfgB00 [(2, b)] R) [target_tm]⊢⁺
                ⟨some C, ⟨0, default,
                  (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩ := by
              dsimp [cfgB00]
              rw [encLeft_singleton 2 b]
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 5
            exact ⟨_, h_halt, Or.inr (isNone_step_C_zero _ _)⟩
          · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
            · have h_step : (cfgB00 ((2, b) :: (a2, b2) :: L'') R) [target_tm]⊢⁺
                  cfgB00 ((a2, b2) :: L'') ((1, 1) :: R) := by
                dsimp [cfgB00]
                rw [encLeft_cons_even 2 b _ hb, encRight_cons_mod1 1 1 R rfl]
                dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
                execute 4
              have h_lt : ((a2, b2) :: L'').length < n := by simp at hlen ⊢; omega
              rcases (ih ((a2, b2) :: L'').length h_lt).2 ((a2, b2) :: L'') ((1, 1) :: R) (le_refl _) with ⟨cfg', h_next, h_res⟩
              exact ⟨cfg', stepPlus_trans h_step h_next, h_res⟩
            · have h_halt : (cfgB00 ((2, b) :: (a2, b2) :: L'') R) [target_tm]⊢⁺
                  ⟨some C, ⟨0, encLeft ((a2, b2) :: L''),
                    (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩ := by
                dsimp [cfgB00]
                rw [encLeft_cons_odd 2 b _ hb]
                dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
                execute 5
              exact ⟨_, h_halt, Or.inr (isNone_step_C_zero _ _)⟩
        · -- a = 3
          rcases L' with _ | ⟨⟨a2, b2⟩, L''⟩
          · refine ⟨evalStackCfg .D0 [] ((3, 1) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
            dsimp [cfgB00, evalStackCfg]
            rw [encLeft_singleton 3 b, encRight_cons_mod1 3 1 R rfl]
            dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
            execute 8
          · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
            · refine ⟨evalStackCfg .D0 ((a2 + 1, b2) :: L'') ((0, 0) :: (1, 1) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
              dsimp [cfgB00, evalStackCfg]
              rw [encLeft_cons_even 3 b _ hb, encLeft_cons_succ a2 b2 L'',
                  encRight_zero_zero ((1, 1) :: R), encRight_cons_mod1 1 1 R rfl]
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 14
            · refine ⟨evalStackCfg .D0 ((0, 0) :: (a2, b2) :: L'') ((0, 0) :: (1, 1) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
              dsimp [cfgB00, evalStackCfg]
              rw [encLeft_cons_odd 3 b _ hb, encLeft_zero_zero ((a2, b2) :: L''),
                  encRight_zero_zero ((1, 1) :: R), encRight_cons_mod1 1 1 R rfl]
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 14
        · -- a = a' + 4
          refine ⟨evalStackCfg .D0 ((a', b) :: L') ((3, 1) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
          dsimp [cfgB00, evalStackCfg]
          rw [encLeft_cons_succ (a' + 3) b L', encLeft_cons_succ (a' + 2) b L',
              encLeft_cons_succ (a' + 1) b L', encLeft_cons_succ a' b L',
              encRight_cons_mod1 3 1 R rfl]
          dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
          execute 8

lemma b0_reaches_d0 (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfgB0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) :=
  (b0_and_b00_reaches_d0_len L.length).1 L R (le_refl _)

lemma b00_reaches_d0 (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfgB00 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) :=
  (b0_and_b00_reaches_d0_len L.length).2 L R (le_refl _)

/-- `cfgBR (prepend00 k (push01 L_rest)) ((d1, c1) :: R')` reaches `D0` or halts in `⊢⁺`. -/
lemma br_reaches_d0_len (n : ℕ) : ∀ (R : List (ℕ × ℕ)), R.length ≤ n → ∀ (k : ℕ) (L_rest : List (ℕ × ℕ)) (d1 c1 : ℕ),
    R ≠ [] → R = (d1, c1) :: R.tail →
    ∃ cfg', ((cfgBR (prepend00 k (push01 L_rest)) R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R hlen k L_rest d1 c1 _ hR
    rcases R with _ | ⟨_, R'⟩
    · contradiction
    · injection hR with hp hR'
      subst hp
      dsimp at hR'
      set L := prepend00 k (push01 L_rest) with hL_def
      rcases d1 with _ | _ | _ | d1'
      · -- d1 = 0
        rcases R' with _ | ⟨⟨d2, c2⟩, R''⟩
        · -- R' = [] -> cfgB0 ((0, 0) :: L) [] in 2 steps
          have h_step : (cfgBR L [(0, c1)]) [target_tm]⊢⁺ cfgB0 ((0, 0) :: L) [] := by
            dsimp [cfgBR, cfgB0]
            rw [encRight_singleton 0 c1, encLeft_zero_zero L]
            dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
            execute 2
          rcases b0_reaches_d0 ((0, 0) :: L) [] with ⟨cfg', h_next, h_res⟩
          exact ⟨cfg', stepPlus_trans h_step h_next, h_res⟩
        · rcases mod_three_cases c1 with hc1 | hc1 | hc1
          · -- c1 % 3 = 0 -> cfgBR (prepend00 (k + 1) (push01 L_rest)) ((d2, c2) :: R'') in 2 steps
            have h_step : (cfgBR L ((0, c1) :: (d2, c2) :: R'')) [target_tm]⊢⁺
                cfgBR (prepend00 (k + 1) (push01 L_rest)) ((d2, c2) :: R'') := by
              dsimp [cfgBR]
              rw [encRight_cons_mod0 0 c1 _ hc1, ← hL_def, encLeft_zero_zero L]
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 2
            have h_lt : ((d2, c2) :: R'').length < n := by simp at hlen ⊢; omega
            rcases ih ((d2, c2) :: R'').length h_lt ((d2, c2) :: R'') (le_refl _) (k + 1) L_rest d2 c2 (by simp) rfl with ⟨cfg', h_next, h_res⟩
            exact ⟨cfg', stepPlus_trans h_step h_next, h_res⟩
          · -- c1 % 3 = 1 -> cfgB0 ((0, 0) :: L) ((d2, c2) :: R'') in 2 steps
            have h_step : (cfgBR L ((0, c1) :: (d2, c2) :: R'')) [target_tm]⊢⁺
                cfgB0 ((0, 0) :: L) ((d2, c2) :: R'') := by
              dsimp [cfgBR, cfgB0]
              rw [encRight_cons_mod1 0 c1 _ hc1, encLeft_zero_zero L]
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 2
            rcases b0_reaches_d0 ((0, 0) :: L) ((d2, c2) :: R'') with ⟨cfg', h_next, h_res⟩
            exact ⟨cfg', stepPlus_trans h_step h_next, h_res⟩
          · -- c1 % 3 = 2 -> D0 L ((1, 0) :: (d2, c2) :: R'') in 4 steps
            refine ⟨evalStackCfg .D0 L ((1, 0) :: (d2, c2) :: R''), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
            dsimp [cfgBR, evalStackCfg]
            rw [encRight_cons_mod2 0 c1 _ hc1, encRight_cons_mod0 1 0 _ rfl]
            dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
            execute 4
      · -- d1 = 1
        rcases R' with _ | ⟨⟨d2, c2⟩, R''⟩
        · -- R' = [] -> cfgB0 ((0, 1) :: L) [] in 5 steps
          have h_step : (cfgBR L [(1, c1)]) [target_tm]⊢⁺ cfgB0 ((0, 1) :: L) [] := by
            dsimp [cfgBR, cfgB0]
            rw [encRight_singleton 1 c1, encLeft_cons_odd 0 1 L rfl]
            dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
            execute 5
          rcases b0_reaches_d0 ((0, 1) :: L) [] with ⟨cfg', h_next, h_res⟩
          exact ⟨cfg', stepPlus_trans h_step h_next, h_res⟩
        · rcases mod_three_cases c1 with hc1 | hc1 | hc1
          · -- c1 % 3 = 0 -> cfgBR (prepend00 0 (push01 L)) ((d2, c2) :: R'') in 5 steps
            have h_step : (cfgBR L ((1, c1) :: (d2, c2) :: R'')) [target_tm]⊢⁺
                cfgBR (prepend00 0 (push01 L)) ((d2, c2) :: R'') := by
              dsimp [cfgBR, prepend00]
              rw [hL_def, ← push01_prepend00_push01 k L_rest, ← hL_def]
              rw [encRight_cons_mod0 1 c1 _ hc1, encLeft_cons_odd 0 1 L rfl]
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 5
            have h_lt : ((d2, c2) :: R'').length < n := by simp at hlen ⊢; omega
            rcases ih ((d2, c2) :: R'').length h_lt ((d2, c2) :: R'') (le_refl _) 0 L d2 c2 (by simp) rfl with ⟨cfg', h_next, h_res⟩
            exact ⟨cfg', stepPlus_trans h_step h_next, h_res⟩
          · -- c1 % 3 = 1 -> cfgB0 ((0, 1) :: L) ((d2, c2) :: R'') in 5 steps
            have h_step : (cfgBR L ((1, c1) :: (d2, c2) :: R'')) [target_tm]⊢⁺
                cfgB0 ((0, 1) :: L) ((d2, c2) :: R'') := by
              dsimp [cfgBR, cfgB0]
              rw [encRight_cons_mod1 1 c1 _ hc1, encLeft_cons_odd 0 1 L rfl]
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 5
            rcases b0_reaches_d0 ((0, 1) :: L) ((d2, c2) :: R'') with ⟨cfg', h_next, h_res⟩
            exact ⟨cfg', stepPlus_trans h_step h_next, h_res⟩
          · -- c1 % 3 = 2 -> D0 (bumpHeadL L) ((0, 1) :: (d2, c2) :: R'') in 13 steps
            refine ⟨evalStackCfg .D0 (bumpHeadL L) ((0, 1) :: (d2, c2) :: R''), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
            dsimp [cfgBR, evalStackCfg]
            rw [encRight_cons_mod2 1 c1 _ hc1, encRight_cons_mod1 0 1 _ rfl, ← encLeft_cons_one L]
            dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
            execute 13
      · -- d1 = 2
        rcases R' with _ | ⟨⟨d2, c2⟩, R''⟩
        · -- R' = [] -> D0 L [(0, 0)] in 4 steps
          refine ⟨evalStackCfg .D0 L [(0, 0)], ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
          dsimp [cfgBR, evalStackCfg]
          rw [encRight_singleton 2 c1, encRight_singleton 0 0]
          dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
          execute 4
        · rcases mod_three_cases c1 with hc1 | hc1 | hc1
          · -- c1 % 3 = 0 -> D0 L ((0, 1) :: (d2, c2) :: R'') in 4 steps
            refine ⟨evalStackCfg .D0 L ((0, 1) :: (d2, c2) :: R''), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
            dsimp [cfgBR, evalStackCfg]
            rw [encRight_cons_mod0 2 c1 _ hc1, encRight_cons_mod1 0 1 _ rfl]
            dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
            execute 4
          · -- c1 % 3 = 1 -> D0 L ((0, 2) :: (d2, c2) :: R'') in 4 steps
            refine ⟨evalStackCfg .D0 L ((0, 2) :: (d2, c2) :: R''), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
            dsimp [cfgBR, evalStackCfg]
            rw [encRight_cons_mod1 2 c1 _ hc1, encRight_cons_mod2 0 2 _ rfl]
            dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
            execute 4
          · -- c1 % 3 = 2 -> D0 (prepend00 k (push01 (bumpHeadL L_rest))) ((1, 1) :: (d2, c2) :: R'')
            refine ⟨evalStackCfg .D0 (prepend00 k (push01 (bumpHeadL L_rest))) ((1, 1) :: (d2, c2) :: R''), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
            dsimp [cfgBR, evalStackCfg]
            rw [encRight_cons_mod2 2 c1 _ hc1, encRight_cons_mod1 1 1 _ rfl, hL_def]
            set r_tail := (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight ((d2, c2) :: R'')
            have h1 : ((encLeft (prepend00 k (push01 L_rest))) {{B}}>
                ((([1] : List (Fin 2)) ^ 3) +> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight ((d2, c2) :: R''))))
                [target_tm]⊢⁺
                (⟨some D, ⟨0, encLeft (prepend00 k (push01 L_rest)), r_tail⟩⟩ : Cfg (Fin 2) (Fin 6)) := by
              dsimp [r_tail, HPow.hPow, List.replicate, List.flatten]
              execute 4
            have h2 := d_shift_00 k (push01 L_rest) r_tail
            have h3 := d_bounce_push01 L_rest ((([1, 0] : List (Fin 2)) ^ k) +> r_tail)
            have h4 := b_shift_10 k (push01 (bumpHeadL L_rest)) r_tail
            have h5 : ((encLeft (prepend00 k (push01 (bumpHeadL L_rest)))) {{B}}> r_tail) [target_tm]⊢⁺
                (⟨some D, ⟨0, encLeft (prepend00 k (push01 (bumpHeadL L_rest))),
                  (([1] : List (Fin 2)) ^ 2) +> ((0 : Fin 2) >> (0 : Fin 2) >> encRight ((d2, c2) :: R''))⟩⟩ : Cfg (Fin 2) (Fin 6)) := by
              dsimp [r_tail, HPow.hPow, List.replicate, List.flatten]
              execute 4
            exact stepPlus_trans (stepPlus_stepStar_stepPlus h1 h2) (stepPlus_trans (stepPlus_stepStar_stepPlus h3 h4) h5)
      · -- d1 = d1' + 3 -> D0 L ((0, 0) :: (d1', c1) :: R') in 4 steps
        refine ⟨evalStackCfg .D0 L ((0, 0) :: (d1', c1) :: R'), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
        dsimp [cfgBR, evalStackCfg]
        rw [encRight_cons_succ (d1' + 2) c1 R', encRight_cons_succ (d1' + 1) c1 R',
            encRight_cons_succ d1' c1 R', encRight_zero_zero ((d1', c1) :: R')]
        execute 4

lemma br_reaches_d0 (L_rest : List (ℕ × ℕ)) (d1 c1 : ℕ) (R' : List (ℕ × ℕ)) :
    ∃ cfg', ((cfgBR (push01 L_rest) ((d1, c1) :: R')) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) :=
  br_reaches_d0_len ((d1, c1) :: R').length ((d1, c1) :: R') (le_refl _) 0 L_rest d1 c1 (by simp) rfl

lemma rule_d0 (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .D0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · -- L = []
    rcases R with _ | ⟨⟨d1, c1⟩, R'⟩
    · -- R = [] -> D0 [(0, 0)] [(1, 0)] in 6 steps
      refine ⟨evalStackCfg .D0 [(0, 0)] [(1, 0)], ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
      dsimp [evalStackCfg]
      rw [encLeft_singleton 0 0, encRight_singleton 1 0]
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
      execute 6
    · -- R = (d1, c1) :: R' -> cfgBR (push01 []) ((d1 + 1, c1) :: R') in 2 steps
      have h_step : (evalStackCfg .D0 [] ((d1, c1) :: R')) [target_tm]⊢⁺
          cfgBR (push01 []) ((d1 + 1, c1) :: R') := by
        dsimp [evalStackCfg, cfgBR, push01]
        rw [encLeft_singleton 0 0, encRight_cons_succ d1 c1 R']
        dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
        execute 2
      rcases br_reaches_d0 [] (d1 + 1) c1 R' with ⟨cfg', h_next, h_res⟩
      exact ⟨cfg', stepPlus_trans h_step h_next, h_res⟩
  · rcases a with _ | _ | _ | _ | a'
    · -- a = 0
      rcases L' with _ | ⟨⟨a2, b2⟩, L''⟩
      · -- L = [(0, b)] -> D0 [] ((0, 0) :: R) in 4 steps
        refine ⟨evalStackCfg .D0 [] ((0, 0) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
        dsimp [evalStackCfg]
        rw [encLeft_singleton 0 b, encRight_zero_zero R]
        dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
        execute 4
      · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
        · -- b % 2 = 0 -> D0 ((a2, b2) :: L'') ((0, 0) :: R) in 4 steps
          refine ⟨evalStackCfg .D0 ((a2, b2) :: L'') ((0, 0) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
          dsimp [evalStackCfg]
          rw [encLeft_cons_even 0 b _ hb, encRight_zero_zero R]
          dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
          execute 4
        · -- b % 2 = 1
          rcases R with _ | ⟨⟨d1, c1⟩, R'⟩
          · -- R = [] -> cfgB0 ((0, 1) :: (a2 + 1, b2) :: L'') [] in 11 steps
            have h_step : (evalStackCfg .D0 ((0, b) :: (a2, b2) :: L'') []) [target_tm]⊢⁺
                cfgB0 ((0, 1) :: (a2 + 1, b2) :: L'') [] := by
              dsimp [evalStackCfg, cfgB0]
              rw [encLeft_cons_odd 0 b _ hb, encLeft_cons_odd 0 1 _ rfl, encLeft_cons_succ a2 b2 L'']
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 11
            rcases b0_reaches_d0 ((0, 1) :: (a2 + 1, b2) :: L'') [] with ⟨cfg', h_next, h_res⟩
            exact ⟨cfg', stepPlus_trans h_step h_next, h_res⟩
          · -- R = (d1, c1) :: R' -> cfgBR (push01 ((a2 + 1, b2) :: L'')) ((d1, c1) :: R') in 11 steps
            have h_step : (evalStackCfg .D0 ((0, b) :: (a2, b2) :: L'') ((d1, c1) :: R')) [target_tm]⊢⁺
                cfgBR (push01 ((a2 + 1, b2) :: L'')) ((d1, c1) :: R') := by
              dsimp [evalStackCfg, cfgBR, push01]
              rw [encLeft_cons_odd 0 b _ hb, encLeft_cons_odd 0 1 _ rfl, encLeft_cons_succ a2 b2 L'']
              dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
              execute 11
            rcases br_reaches_d0 ((a2 + 1, b2) :: L'') d1 c1 R' with ⟨cfg', h_next, h_res⟩
            exact ⟨cfg', stepPlus_trans h_step h_next, h_res⟩
    · -- a = 1
      rcases L' with _ | ⟨⟨a2, b2⟩, L''⟩
      · -- L = [(1, b)] -> D0 [] ((2, 0) :: R) in 8 steps
        refine ⟨evalStackCfg .D0 [] ((2, 0) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
        dsimp [evalStackCfg]
        rw [encLeft_singleton 1 b, encRight_cons_mod0 2 0 R rfl]
        dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
        execute 8
      · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
        · -- b % 2 = 0 -> cfgB0 ((a2 + 1, b2) :: L'') ((0, 0) :: R) in 6 steps
          have h_step : (evalStackCfg .D0 ((1, b) :: (a2, b2) :: L'') R) [target_tm]⊢⁺
              cfgB0 ((a2 + 1, b2) :: L'') ((0, 0) :: R) := by
            dsimp [evalStackCfg, cfgB0]
            rw [encLeft_cons_even 1 b _ hb, encLeft_cons_succ a2 b2 L'', encRight_zero_zero R]
            dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
            execute 6
          rcases b0_reaches_d0 ((a2 + 1, b2) :: L'') ((0, 0) :: R) with ⟨cfg', h_next, h_res⟩
          exact ⟨cfg', stepPlus_trans h_step h_next, h_res⟩
        · -- b % 2 = 1 -> D0 ((a2, b2) :: L'') ((2, 0) :: R) in 8 steps
          refine ⟨evalStackCfg .D0 ((a2, b2) :: L'') ((2, 0) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
          dsimp [evalStackCfg]
          rw [encLeft_cons_odd 1 b _ hb, encRight_cons_mod0 2 0 R rfl]
          dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
          execute 8
    · -- a = 2
      rcases L' with _ | ⟨⟨a2, b2⟩, L''⟩
      · -- L = [(2, b)] -> HALT in 7 steps
        have h_halt : (evalStackCfg .D0 [(2, b)] R) [target_tm]⊢⁺
            ⟨some C, ⟨0, default,
              (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩ := by
          dsimp [evalStackCfg]
          rw [encLeft_singleton 2 b]
          dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
          execute 7
        exact ⟨_, h_halt, Or.inr (isNone_step_C_zero _ _)⟩
      · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
        · -- b % 2 = 0 -> cfgB00 ((a2, b2) :: L'') ((0, 0) :: R) in 6 steps
          have h_step : (evalStackCfg .D0 ((2, b) :: (a2, b2) :: L'') R) [target_tm]⊢⁺
              cfgB00 ((a2, b2) :: L'') ((0, 0) :: R) := by
            dsimp [evalStackCfg, cfgB00]
            rw [encLeft_cons_even 2 b _ hb, encRight_zero_zero R]
            dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
            execute 6
          rcases b00_reaches_d0 ((a2, b2) :: L'') ((0, 0) :: R) with ⟨cfg', h_next, h_res⟩
          exact ⟨cfg', stepPlus_trans h_step h_next, h_res⟩
        · -- b % 2 = 1 -> HALT in 7 steps
          have h_halt : (evalStackCfg .D0 ((2, b) :: (a2, b2) :: L'') R) [target_tm]⊢⁺
              ⟨some C, ⟨0, encLeft ((a2, b2) :: L''),
                (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩ := by
            dsimp [evalStackCfg]
            rw [encLeft_cons_odd 2 b _ hb]
            dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
            execute 7
          exact ⟨_, h_halt, Or.inr (isNone_step_C_zero _ _)⟩
    · -- a = 3
      rcases L' with _ | ⟨⟨a2, b2⟩, L''⟩
      · -- L = [(3, b)] -> D0 [] ((2, 0) :: R) in 10 steps
        refine ⟨evalStackCfg .D0 [] ((2, 0) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
        dsimp [evalStackCfg]
        rw [encLeft_singleton 3 b, encRight_cons_mod0 2 0 R rfl]
        dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
        execute 10
      · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
        · -- b % 2 = 0 -> D0 ((a2 + 1, b2) :: L'') ((0, 0) :: (0, 0) :: R) in 16 steps
          refine ⟨evalStackCfg .D0 ((a2 + 1, b2) :: L'') ((0, 0) :: (0, 0) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
          dsimp [evalStackCfg]
          rw [encLeft_cons_even 3 b _ hb, encLeft_cons_succ a2 b2 L'', encRight_zero_zero ((0, 0) :: R), encRight_zero_zero R]
          dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
          execute 16
        · -- b % 2 = 1 -> D0 ((0, 0) :: (a2, b2) :: L'') ((0, 0) :: (0, 0) :: R) in 16 steps
          refine ⟨evalStackCfg .D0 ((0, 0) :: (a2, b2) :: L'') ((0, 0) :: (0, 0) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
          dsimp [evalStackCfg]
          rw [encLeft_cons_odd 3 b _ hb, encLeft_zero_zero ((a2, b2) :: L''), encRight_zero_zero ((0, 0) :: R), encRight_zero_zero R]
          dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
          execute 16
    · -- a = a' + 4 -> D0 ((a', b) :: L') ((2, 0) :: R) in 10 steps
      refine ⟨evalStackCfg .D0 ((a', b) :: L') ((2, 0) :: R), ?_, Or.inl ⟨.D0, _, _, rfl⟩⟩
      dsimp [evalStackCfg]
      rw [encLeft_cons_succ (a' + 3) b L', encLeft_cons_succ (a' + 2) b L',
          encLeft_cons_succ (a' + 1) b L', encLeft_cons_succ a' b L',
          encRight_cons_mod0 2 0 R rfl]
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
      execute 10

theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | D0 => exact rule_d0 L R

theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.D0, [(0, 1), (0, 0)], [(1, 0)], ?_, by decide, ⟨(1, 0), by simp, le_rfl⟩⟩
  rw [init_nil]
  dsimp [evalStackCfg]
  rw [encLeft_cons_odd 0 1 [(0, 0)] rfl, encLeft_singleton 0 0, encRight_singleton 1 0]
  dsimp [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append,
    zero_cons_default]
  execute 24

theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = (1 : Fin 2) := by
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · rw [encLeft_cons_even a b L hb, Nat.add_comm a 1, list_pow_add, listblank_append_right_assoc]
    simp [HPow.hPow, List.replicate, List.flatten]
  · rw [encLeft_cons_odd a b L hb, Nat.add_comm a 1, list_pow_add, listblank_append_right_assoc]
    simp [HPow.hPow, List.replicate, List.flatten]

private theorem encLeft_eq_cons_one (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = (1 : Fin 2) >> (encLeft ((a, b) :: L)).tail := by
  have h := Turing.ListBlank.cons_head_tail (encLeft ((a, b) :: L))
  rw [audit_encLeft_head] at h
  exact h.symm

theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((d, b) :: R)).head = (1 : Fin 2) := by
  dsimp [encRight]
  exact Turing.ListBlank.head_cons 1 _

private theorem encRight_eq_cons_one (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = (1 : Fin 2) >> (encRight ((d, b) :: R)).tail := by
  have h := Turing.ListBlank.cons_head_tail (encRight ((d, b) :: R))
  rw [audit_encRight_head] at h
  exact h.symm

theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = (1 : Fin 2) ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨a, b⟩, _ | ⟨⟨a2, b2⟩, L'⟩⟩
  · have h1 := congrArg ListBlank.head h
    simp at h1
  · rcases a with _ | a'
    · have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
      rw [encLeft_singleton 0 b] at h1
      simp [HPow.hPow, List.replicate, List.flatten] at h1
    · have h1 := congrArg (fun s => s.tail.head) h
      rw [encLeft_cons_succ a' b [], encLeft_eq_cons_one a' b []] at h1
      simp at h1
  · rcases a with _ | a'
    · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · have h1 := congrArg (fun s => s.tail.tail.head) h
        rw [encLeft_cons_even 0 b _ hb, encLeft_eq_cons_one a2 b2 L'] at h1
        simp [HPow.hPow, List.replicate, List.flatten] at h1
      · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
        rw [encLeft_cons_odd 0 b _ hb, encLeft_eq_cons_one a2 b2 L'] at h1
        simp [HPow.hPow, List.replicate, List.flatten] at h1
    · have h1 := congrArg (fun s => s.tail.head) h
      rw [encLeft_cons_succ a' b _, encLeft_eq_cons_one a' b _] at h1
      simp at h1

theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = (1 : Fin 2) ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨d, b⟩, _ | ⟨⟨d2, b2⟩, R'⟩⟩
  · have h1 := congrArg ListBlank.head h
    simp at h1
  · rcases d with _ | d'
    · have h1 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
      rw [encRight_singleton 0 b] at h1
      simp [HPow.hPow, List.replicate, List.flatten] at h1
    · have h1 := congrArg (fun s => s.tail.head) h
      rw [encRight_cons_succ d' b [], encRight_eq_cons_one d' b []] at h1
      simp at h1
  · rcases d with _ | d'
    · rcases mod_three_cases b with hb | hb | hb
      · have h1 := congrArg (fun s => s.tail.tail.head) h
        rw [encRight_cons_mod0 0 b _ hb, encRight_eq_cons_one d2 b2 R'] at h1
        simp [HPow.hPow, List.replicate, List.flatten] at h1
      · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
        rw [encRight_cons_mod1 0 b _ hb, encRight_eq_cons_one d2 b2 R'] at h1
        simp [HPow.hPow, List.replicate, List.flatten] at h1
      · have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        rw [encRight_cons_mod2 0 b _ hb, encRight_eq_cons_one d2 b2 R'] at h1
        simp [HPow.hPow, List.replicate, List.flatten] at h1
    · have h1 := congrArg (fun s => s.tail.head) h
      rw [encRight_cons_succ d' b _, encRight_eq_cons_one d' b _] at h1
      simp at h1

theorem audit_block_encoding :
    ∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ a b L, encLeft ((a, b) :: L) =
        (encLeft L <+ (([0] : List (Fin 2)) ^ (sepL + b % maxSepL))) <+
          (([1] : List (Fin 2)) ^ (strideL * a + offsetL))) ∧
      (∀ d b R, encRight ((d, b) :: R) =
        (([1] : List (Fin 2)) ^ (strideR * d + offsetR)) +>
          ((([0] : List (Fin 2)) ^ (sepR + b % maxSepR)) +> encRight R)) := by
  exact ⟨1, 1, 1, 2, 1, 1, 1, 3,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem audit_modes_finite :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.D0], by decide, ?_⟩
  intro m; cases m; simp

theorem audit_modes_valid : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m; cases m with
  | D0 => exact ⟨D, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

-- ============================================================================
-- Wave 17: Multi-Block Contractions, Non-Halting Closures, and ValidStack346
-- ============================================================================

lemma d0_zero_sep0_step (a2 b2 : ℕ) (L R : List (ℕ × ℕ)) :
    (evalStackCfg .D0 ((0, 0) :: (a2, b2) :: L) R) [target_tm]⊢⁺
      evalStackCfg .D0 ((a2, b2) :: L) ((0, 0) :: R) := by
  dsimp [evalStackCfg]
  rw [encLeft_cons_even 0 0 _ rfl, encRight_zero_zero R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
  execute 4

lemma d0_zero_sep0_sweep (k : ℕ) (a2 b2 : ℕ) (L R : List (ℕ × ℕ)) :
    (evalStackCfg .D0 (List.replicate k (0, 0) ++ (a2, b2) :: L) R) [target_tm]⊢*
      evalStackCfg .D0 ((a2, b2) :: L) (List.replicate k (0, 0) ++ R) := by
  induction k generalizing a2 b2 L R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    rcases k with _ | k'
    · simp only [List.replicate_zero, List.nil_append]
      exact stepPlus_stepStar (d0_zero_sep0_step a2 b2 L R)
    · simp only [List.replicate_succ, List.cons_append]
      have h1 := stepPlus_stepStar (d0_zero_sep0_step 0 0 (List.replicate k' (0, 0) ++ (a2, b2) :: L) R)
      have h2 := ih a2 b2 L ((0, 0) :: R)
      simp only [List.replicate_succ, List.cons_append] at h2
      have h3 := stepStar_trans h1 h2
      have h_eq : List.replicate k' (0, 0) ++ (0, 0) :: R = (0, 0) :: List.replicate k' (0, 0) ++ R := by
        clear h1 h2 h3 ih
        induction k' with
        | zero => rfl
        | succ m ihm => simp only [List.replicate_succ, List.cons_append, ihm]
      rw [h_eq] at h3
      exact h3

lemma d0_one_sep1_step (a2 b2 : ℕ) (L R : List (ℕ × ℕ)) :
    (evalStackCfg .D0 ((1, 1) :: (a2, b2) :: L) R) [target_tm]⊢⁺
      evalStackCfg .D0 ((a2, b2) :: L) ((2, 0) :: R) := by
  dsimp [evalStackCfg]
  rw [encLeft_cons_odd 1 1 _ rfl, encRight_cons_mod0 2 0 R rfl]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
  execute 8

lemma d0_one_sep1_sweep (k : ℕ) (a2 b2 : ℕ) (L R : List (ℕ × ℕ)) :
    (evalStackCfg .D0 (List.replicate k (1, 1) ++ (a2, b2) :: L) R) [target_tm]⊢*
      evalStackCfg .D0 ((a2, b2) :: L) (List.replicate k (2, 0) ++ R) := by
  induction k generalizing a2 b2 L R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    rcases k with _ | k'
    · simp only [List.replicate_zero, List.nil_append]
      exact stepPlus_stepStar (d0_one_sep1_step a2 b2 L R)
    · simp only [List.replicate_succ, List.cons_append]
      have h1 := stepPlus_stepStar (d0_one_sep1_step 1 1 (List.replicate k' (1, 1) ++ (a2, b2) :: L) R)
      have h2 := ih a2 b2 L ((2, 0) :: R)
      simp only [List.replicate_succ, List.cons_append] at h2
      have h3 := stepStar_trans h1 h2
      have h_eq : List.replicate k' (2, 0) ++ (2, 0) :: R = (2, 0) :: List.replicate k' (2, 0) ++ R := by
        clear h1 h2 h3 ih
        induction k' with
        | zero => rfl
        | succ m ihm => simp only [List.replicate_succ, List.cons_append, ihm]
      rw [h_eq] at h3
      exact h3

lemma d0_peel4_step (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (evalStackCfg .D0 ((a + 4, b) :: L) R) [target_tm]⊢⁺
      evalStackCfg .D0 ((a, b) :: L) ((2, 0) :: R) := by
  dsimp [evalStackCfg]
  rw [encLeft_cons_succ (a + 3) b L, encLeft_cons_succ (a + 2) b L,
      encLeft_cons_succ (a + 1) b L, encLeft_cons_succ a b L,
      encRight_cons_mod0 2 0 R rfl]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
  execute 10

lemma d0_peel4_loop (k a b : ℕ) (L R : List (ℕ × ℕ)) :
    (evalStackCfg .D0 ((a + 4 * k, b) :: L) R) [target_tm]⊢*
      evalStackCfg .D0 ((a, b) :: L) (List.replicate k (2, 0) ++ R) := by
  induction k generalizing a R with
  | zero => simp
  | succ k ih =>
    have h_arith : a + 4 * (k + 1) = (a + 4) + 4 * k := by omega
    rw [h_arith]
    have h1 := ih (a + 4) R
    have h2 := stepPlus_stepStar (d0_peel4_step a b L (List.replicate k (2, 0) ++ R))
    simpa [List.replicate_succ, List.cons_append] using stepStar_trans h1 h2

lemma d0_nil_nil_nonhalting :
    ∃ cfg', ((evalStackCfg .D0 [] []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .D0 [(0, 0)] [(1, 0)], ?_, ⟨.D0, [(0, 0)], [(1, 0)], rfl⟩⟩
  dsimp [evalStackCfg]
  rw [encLeft_singleton 0 0, encRight_singleton 1 0]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
  execute 6

lemma d0_zero_singleton_nonhalting (b : ℕ) (R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .D0 [(0, b)] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .D0 [] ((0, 0) :: R), ?_, ⟨.D0, [], (0, 0) :: R, rfl⟩⟩
  dsimp [evalStackCfg]
  rw [encLeft_singleton 0 b, encRight_zero_zero R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
  execute 4

lemma d0_zero_sep0_nonhalting (b a2 b2 : ℕ) (L'' R : List (ℕ × ℕ)) (hb : b % 2 = 0) :
    ∃ cfg', ((evalStackCfg .D0 ((0, b) :: (a2, b2) :: L'') R) [target_tm]⊢⁺ cfg') ∧
            IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .D0 ((a2, b2) :: L'') ((0, 0) :: R), ?_, ⟨.D0, (a2, b2) :: L'', (0, 0) :: R, rfl⟩⟩
  dsimp [evalStackCfg]
  rw [encLeft_cons_even 0 b _ hb, encRight_zero_zero R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
  execute 4

lemma d0_one_singleton_nonhalting (b : ℕ) (R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .D0 [(1, b)] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .D0 [] ((2, 0) :: R), ?_, ⟨.D0, [], (2, 0) :: R, rfl⟩⟩
  dsimp [evalStackCfg]
  rw [encLeft_singleton 1 b, encRight_cons_mod0 2 0 R rfl]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
  execute 8

lemma d0_one_sep1_nonhalting (b a2 b2 : ℕ) (L'' R : List (ℕ × ℕ)) (hb : b % 2 = 1) :
    ∃ cfg', ((evalStackCfg .D0 ((1, b) :: (a2, b2) :: L'') R) [target_tm]⊢⁺ cfg') ∧
            IsInStackSystem cfg' := by
  refine ⟨evalStackCfg .D0 ((a2, b2) :: L'') ((2, 0) :: R), ?_, ⟨.D0, (a2, b2) :: L'', (2, 0) :: R, rfl⟩⟩
  dsimp [evalStackCfg]
  rw [encLeft_cons_odd 1 b _ hb, encRight_cons_mod0 2 0 R rfl]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
  execute 8

lemma d0_three_nonhalting (b : ℕ) (L' R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .D0 ((3, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L' with _ | ⟨⟨a2, b2⟩, L''⟩
  · refine ⟨evalStackCfg .D0 [] ((2, 0) :: R), ?_, ⟨.D0, [], (2, 0) :: R, rfl⟩⟩
    dsimp [evalStackCfg]
    rw [encLeft_singleton 3 b, encRight_cons_mod0 2 0 R rfl]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
    execute 10
  · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · refine ⟨evalStackCfg .D0 ((a2 + 1, b2) :: L'') ((0, 0) :: (0, 0) :: R), ?_,
        ⟨.D0, (a2 + 1, b2) :: L'', (0, 0) :: (0, 0) :: R, rfl⟩⟩
      dsimp [evalStackCfg]
      rw [encLeft_cons_even 3 b _ hb, encLeft_cons_succ a2 b2 L'',
          encRight_zero_zero ((0, 0) :: R), encRight_zero_zero R]
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
      execute 16
    · refine ⟨evalStackCfg .D0 ((0, 0) :: (a2, b2) :: L'') ((0, 0) :: (0, 0) :: R), ?_,
        ⟨.D0, (0, 0) :: (a2, b2) :: L'', (0, 0) :: (0, 0) :: R, rfl⟩⟩
      dsimp [evalStackCfg]
      rw [encLeft_cons_odd 3 b _ hb, encLeft_zero_zero ((a2, b2) :: L''),
          encRight_zero_zero ((0, 0) :: R), encRight_zero_zero R]
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
      execute 16

lemma d0_ge4_nonhalting (a b : ℕ) (L' R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .D0 ((a + 4, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' :=
  ⟨evalStackCfg .D0 ((a, b) :: L') ((2, 0) :: R), d0_peel4_step a b L' R, ⟨.D0, _, _, rfl⟩⟩

def normStackL2 (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  S.map (fun p => (p.1, p.2 % 2))

lemma encLeft_normStackL2 (L : List (ℕ × ℕ)) :
    encLeft (normStackL2 L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    change (encLeft (normStackL2 L') <+ (([0] : List (Fin 2)) ^ (1 + (b % 2) % 2))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) =
      (encLeft L' <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1))
    rw [ih, Nat.mod_mod]

def normStackR3 (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  S.map (fun p => (p.1, p.2 % 3))

lemma encRight_normStackR3 (R : List (ℕ × ℕ)) :
    encRight (normStackR3 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    change (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + (b % 3) % 3)) +> encRight (normStackR3 R')) =
      (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 3)) +> encRight R')
    rw [ih, Nat.mod_mod]

def ValidStack346 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R,
    (∀ p ∈ L, p.2 < 2) ∧
    (∀ p ∈ R, p.2 < 3) ∧
    cfg = evalStackCfg m L R

lemma validStack346_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack346 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, _, _, rfl⟩
  exact ⟨m, L, R, rfl⟩

lemma isInStackSystem_iff_validStack346 (cfg : Cfg (Fin 2) (Fin 6)) :
    IsInStackSystem cfg ↔ ValidStack346 cfg := by
  constructor
  · rintro ⟨m, L, R, rfl⟩
    refine ⟨m, normStackL2 L, normStackR3 R, ?_, ?_, ?_⟩
    · intro p hp
      rw [normStackL2, List.mem_map] at hp
      rcases hp with ⟨q, _, rfl⟩
      exact Nat.mod_lt q.2 (by decide)
    · intro p hp
      rw [normStackR3, List.mem_map] at hp
      rcases hp with ⟨q, _, rfl⟩
      exact Nat.mod_lt q.2 (by decide)
    · cases m; dsimp [evalStackCfg]; rw [encLeft_normStackL2, encRight_normStackR3]
  · exact validStack346_subset cfg

theorem init_reaches_validStack346 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack346 cfg₀ := by
  rcases init_reaches_stack_system with ⟨m_g, L_g, R_g, h_reach, _, _⟩
  exact ⟨evalStackCfg m_g L_g R_g, h_reach, (isInStackSystem_iff_validStack346 _).mp ⟨m_g, L_g, R_g, rfl⟩⟩

theorem validStack346_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack346 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack346 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases stack_system_closed cfg (validStack346_subset cfg h) with ⟨cfg', h_step, h_res⟩
  refine ⟨cfg', h_step, ?_⟩
  rcases h_res with h_in | h_halt
  · exact Or.inl ((isInStackSystem_iff_validStack346 cfg').mp h_in)
  · exact Or.inr h_halt

-- ============================================================================
-- Section 7B: Safe B0/B00 Turnarounds & Constructive Halting Counterexamples
-- ============================================================================

/-- Safe `cfgB0` singleton turnaround for `a = 0`: steps in 2 steps to `D0 [] (bump2 R)` in `ValidStack346`. -/
theorem cfgB0_zero_singleton_valid346 (b : ℕ) (R : List (ℕ × ℕ)) :
    ((cfgB0 [(0, b)] R) [target_tm]⊢⁺ evalStackCfg .D0 [] (bump2 R)) ∧
    ValidStack346 (evalStackCfg .D0 [] (bump2 R)) := by
  refine ⟨?_, (isInStackSystem_iff_validStack346 _).mp ⟨.D0, [], bump2 R, rfl⟩⟩
  dsimp [cfgB0, evalStackCfg]
  rw [encLeft_singleton 0 b, encRight_bump2 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
  execute 2

/-- Safe `cfgB00` singleton turnaround for `a = 0`: steps in 2 steps to `D0 [] ((1, 1) :: R)` in `ValidStack346`. -/
theorem cfgB00_zero_singleton_valid346 (b : ℕ) (R : List (ℕ × ℕ)) :
    ((cfgB00 [(0, b)] R) [target_tm]⊢⁺ evalStackCfg .D0 [] ((1, 1) :: R)) ∧
    ValidStack346 (evalStackCfg .D0 [] ((1, 1) :: R)) := by
  refine ⟨?_, (isInStackSystem_iff_validStack346 _).mp ⟨.D0, [], (1, 1) :: R, rfl⟩⟩
  dsimp [cfgB00, evalStackCfg]
  rw [encLeft_singleton 0 b, encRight_cons_mod1 1 1 R rfl]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
  execute 2

/-- Constructive halting counterexample in `ValidStack346` at `D0 [(2, b)] R` (7 steps). -/
theorem counterexample_validStack346_D0_two_singleton_halts (b : ℕ) (R : List (ℕ × ℕ)) :
    ValidStack346 (evalStackCfg .D0 [(2, b)] R) ∧
    ∃ cfg', ((evalStackCfg .D0 [(2, b)] R) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  have h_halt : (evalStackCfg .D0 [(2, b)] R) [target_tm]⊢⁺
      ⟨some C, ⟨0, default,
        (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩ := by
    dsimp [evalStackCfg]
    rw [encLeft_singleton 2 b]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
    execute 7
  exact ⟨(isInStackSystem_iff_validStack346 _).mp ⟨.D0, [(2, b)], R, rfl⟩,
    _, h_halt, isNone_step_C_zero _ _⟩

/-- Constructive halting counterexample in `ValidStack346` at `D0 ((2, 1) :: (a2, b2) :: L'') R` (7 steps). -/
theorem counterexample_validStack346_D0_two_odd_cons_halts (a2 b2 : ℕ) (L'' R : List (ℕ × ℕ)) :
    ValidStack346 (evalStackCfg .D0 ((2, 1) :: (a2, b2) :: L'') R) ∧
    ∃ cfg', ((evalStackCfg .D0 ((2, 1) :: (a2, b2) :: L'') R) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  have h_halt : (evalStackCfg .D0 ((2, 1) :: (a2, b2) :: L'') R) [target_tm]⊢⁺
      ⟨some C, ⟨0, encLeft ((a2, b2) :: L''),
        (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩ := by
    dsimp [evalStackCfg]
    rw [encLeft_cons_odd 2 1 _ rfl]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
    execute 7
  exact ⟨(isInStackSystem_iff_validStack346 _).mp ⟨.D0, (2, 1) :: (a2, b2) :: L'', R, rfl⟩,
    _, h_halt, isNone_step_C_zero _ _⟩

/-- Constructive halting counterexample in `ValidStack346` at `D0 [(2, 0), (2, b2)] R` via `cfgB00` (11 steps). -/
theorem counterexample_validStack346_D0_two_even_b00_halts (b2 : ℕ) (R : List (ℕ × ℕ)) :
    ValidStack346 (evalStackCfg .D0 [(2, 0), (2, b2)] R) ∧
    ∃ cfg', ((evalStackCfg .D0 [(2, 0), (2, b2)] R) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  have h1 : (evalStackCfg .D0 [(2, 0), (2, b2)] R) [target_tm]⊢⁺
      cfgB00 [(2, b2)] ((0, 0) :: R) := by
    dsimp [evalStackCfg, cfgB00]
    rw [encLeft_cons_even 2 0 _ rfl, encRight_zero_zero R]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
    execute 6
  have h2 : (cfgB00 [(2, b2)] ((0, 0) :: R)) [target_tm]⊢⁺
      ⟨some C, ⟨0, default,
        (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        (0 : Fin 2) >> (0 : Fin 2) >> encRight ((0, 0) :: R)⟩⟩ := by
    dsimp [cfgB00]
    rw [encLeft_singleton 2 b2]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil, List.append]
    execute 5
  exact ⟨(isInStackSystem_iff_validStack346 _).mp ⟨.D0, [(2, 0), (2, b2)], R, rfl⟩,
    _, stepPlus_trans h1 h2, isNone_step_C_zero _ _⟩

/-- Constructive 2-macro-step halting preimage in `ValidStack346` at `D0 [(6, b)] R` (17 steps via `D0 [(2, b)]`). -/
theorem counterexample_validStack346_D0_six_singleton_halts (b : ℕ) (R : List (ℕ × ℕ)) :
    ValidStack346 (evalStackCfg .D0 [(6, b)] R) ∧
    ∃ cfg', ((evalStackCfg .D0 [(6, b)] R) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  have h1 := d0_peel4_step 2 b [] R
  obtain ⟨_, cfg', h2, hhalt⟩ :=
    counterexample_validStack346_D0_two_singleton_halts b ((2, 0) :: R)
  exact ⟨(isInStackSystem_iff_validStack346 _).mp ⟨.D0, [(6, b)], R, rfl⟩,
    cfg', stepPlus_trans h1 h2, hhalt⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

theorem stack_transfer :
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R))) := by
  refine Or.inl ⟨.D0, .D0, (0, 0), id, ((0, 0) :: ·), fun s => Nat.le_succ s.length, ?_⟩
  intro z L R
  exact d0_zero_sep0_step z.1 z.2 L R

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

private theorem has_stack_reduction_tm : HasStackReduction target_tm :=
  ⟨StackMode, (1 : Fin 2), (0 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
   Or.inl ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
   audit_encLeft_not_surjective, audit_encRight_not_surjective,
   audit_block_encoding, audit_modes_finite, audit_modes_valid,
   fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
   init_reaches_stack_system, stack_transfer, stack_system_closed⟩


/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- `1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB` admits a verified `HasStackReduction`. -/
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ has_stack_reduction_tm

end BusyBeaver.M_1RB1RE_1LC0RA_HHH1LD_1LA0LF_0LB0LC_1RB0LB
