/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF`

Formal `HasStackReduction` proof for `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF`,
a 2-mode (`B`, `C`) asymmetric `(4, 1)`-separator pair-stack (`dSym = 1, sSym = 0`)
combining a `b % 4` left-separator shield with mod-3 inner countdown transitions.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LAHHH_0RB0LF

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => none
  | 5, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 5, Stmt.write 0 Dir.left)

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
  ⟨some A, ⟨0, default, default⟩⟩ := rfl

omit [Inhabited Γ] in
@[simp]
private theorem list_pow_add (l : List Γ) (n m : Nat) : l^(n + m) = l^n ++ l^m :=
  BusyBeaver.list_pow_add l n m

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 4))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 4))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R) := rfl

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

private def cfg_B (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_C (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft L, encRight R⟩⟩

private inductive StackMode
  | B
  | C

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .B, L, R => cfg_B L R
  | .C, L, R => cfg_C L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

@[simp] private theorem bumpHead_nil : bumpHead [] = [(0, 0)] := rfl
@[simp] private theorem bumpHead_cons (a b : ℕ) (L : List (ℕ × ℕ)) : bumpHead ((a,
  b) :: L) = (a + 1, b) :: L := rfl

private theorem zero_pow_append_default (n : ℕ) : (([0] : List (Fin 2)) ^ n) +> default = default :=
  by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ n) +> default) = default
    rw [ih, zero_cons_default]

private theorem encLeft_zero (b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((0,
      b) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b % 4)) +> encLeft L) := by
  simp only [encLeft_cons, Nat.mul_zero, Nat.zero_add]
  rw [Nat.add_comm 1 (b % 4)]
  rfl

private theorem encLeft_zero_nil (b : ℕ) : encLeft ((0, b) :: []) = (1 : Fin 2) >> default := by
  rw [encLeft_zero, encLeft_nil, zero_pow_append_default, zero_cons_default]

private theorem encLeft_zero_0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl
private theorem encLeft_zero_1 (L : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl
private theorem encLeft_zero_2 (L : List (ℕ × ℕ)) :
    encLeft ((0,
      2) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl
private theorem encLeft_zero_3 (L : List (ℕ × ℕ)) :
    encLeft ((0,
      3) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft
        L := rfl

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem one_cons_encLeft (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead]
  · exact (encLeft_succ a b L').symm

private theorem encLeft_pow (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) =
      (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a) +>
        ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b % 4)) +> encLeft L))) := by
  induction a with
  | zero => exact encLeft_zero b L
  | succ a ih =>
    rw [encLeft_succ, ih]
    rfl

private theorem encRight_zero (b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((0, b) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := by
  simp [encRight_cons, Nat.mod_one]

private theorem encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (1 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem one_cons_encRight (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bumpHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [bumpHead]
  · exact (encRight_succ d b R').symm

private theorem encRight_pow (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> encRight R)) := by
  induction d with
  | zero => exact encRight_zero b R
  | succ d ih =>
    rw [encRight_succ, ih]
    rfl

private theorem one_pow_append_one_cons (n : ℕ) (Z : ListBlank (Fin 2)) :
    ((([1] : List (Fin 2)) ^ n) +> ((1 : Fin 2) >> Z)) =
      (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ n) +> Z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ n) +> ((1 : Fin 2) >> Z)) =
      (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ n) +> Z)
    rw [ih]

private theorem one_pow_cons_encRight (n b : ℕ) (R : List (ℕ × ℕ)) :
    ((([1] : List (Fin 2)) ^ n) +> ((1 : Fin 2) >> (0 : Fin 2) >> encRight R)) =
      encRight ((n, b) :: R) := by
  rw [one_pow_append_one_cons, encRight_pow]

private theorem left_cfg_cons (q : Fin 6) (x : Fin 2) (l r : ListBlank (Fin 2)) :
    ((x >> l) <{{q}} r) = ⟨some q, ⟨x, l, r⟩⟩ := by
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]


private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) : (encLeft ((a,
  b) :: L)).head = 1 := by
  rw [encLeft_pow]
  exact Turing.ListBlank.head_cons 1 _

private theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) : (encRight ((d,
  b) :: R)).head = 1 := by
  rw [encRight_pow]
  exact Turing.ListBlank.head_cons 1 _

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 :
      Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
    · rw [encLeft_zero_nil] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.tail.tail.tail.head) h
      simp at h1
    · rcases mod4_cases b with hb | hb | hb | hb
      · rw [encLeft_zero, hb] at h
        have h1 := congrArg (fun s => s.tail.tail.head) h
        simp only [pow_zero_list, listblank_append_nil, Turing.ListBlank.tail_cons,
          Turing.ListBlank.head_cons, audit_encLeft_head] at h1
        contradiction
      · rw [encLeft_zero, hb] at h
        have h1 := congrArg (fun s => s.tail.tail.tail.head) h
        simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          listblank_append_cons, listblank_append_nil,
          Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encLeft_head] at h1
        contradiction
      · rw [encLeft_zero, hb] at h
        have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          listblank_append_cons, listblank_append_nil,
          Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encLeft_head] at h1
        contradiction
      · rw [encLeft_zero, hb] at h
        have h1 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
        simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          listblank_append_cons, listblank_append_nil,
          Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encLeft_head] at h1
        contradiction
  · rw [encLeft_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encLeft_head] at h1
    contradiction

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_zero] at h
    rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
    · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp at h1
    · have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encRight_head] at h1
      contradiction
  · rw [encRight_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encRight_head] at h1
    contradiction

private theorem b_shift_one (l r : ListBlank (Fin 2)) :
    (⟨some B, ⟨0, l, (1 : Fin 2) >> r⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    ⟨some B, ⟨0, (1 : Fin 2) >> l, r⟩⟩ := by
  execute 3

private theorem b_shift_right (k : ℕ) : ∀ (l r : ListBlank (Fin 2)),
    (⟨some B, ⟨0, l, (([1] : List (Fin 2)) ^ k) +> r⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢*
    ⟨some B, ⟨0, (([1] : List (Fin 2)) ^ k) +> l, r⟩⟩ := by
  induction k with
  | zero =>
    intro l r
    exact ⟨0, rfl⟩
  | succ k ih =>
    intro l r
    have hpowR : ((([1] : List (Fin 2)) ^ (k + 1)) +>
      r) = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> r) := rfl
    have hpowL : ((([1] : List (Fin 2)) ^ (k + 1)) +> l) = ((([1] : List (Fin 2)) ^ k) +>
      ((1 : Fin 2) >> l)) := by
      rw [list_pow_add ([1] : List (Fin 2)) k 1, listblank_append_right_assoc]
      rfl
    rw [hpowR, hpowL]
    exact stepStar_trans (stepPlus_stepStar (b_shift_one l _)) (ih ((1 : Fin 2) >> l) r)

private theorem d_walk_one (l r : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> l) <{{D}} r) [target_tm]⊢⁺
    (l <{{D}} ((1 : Fin 2) >> r)) := by
  execute 1

private theorem d_walk_left (k : ℕ) : ∀ (l r : ListBlank (Fin 2)),
    ((((([1] : List (Fin 2)) ^ k) +> l) <{{D}} r) : Cfg (Fin 2) (Fin 6)) [target_tm]⊢*
    (l <{{D}} ((([1] : List (Fin 2)) ^ k) +> r)) := by
  induction k with
  | zero =>
    intro l r
    exact ⟨0, rfl⟩
  | succ k ih =>
    intro l r
    have hpowL : ((([1] : List (Fin 2)) ^ (k + 1)) +>
      l) = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> l) := rfl
    have hpowR : ((([1] : List (Fin 2)) ^ (k + 1)) +> r) = ((([1] : List (Fin 2)) ^ k) +>
      ((1 : Fin 2) >> r)) := by
      rw [list_pow_add ([1] : List (Fin 2)) k 1, listblank_append_right_assoc]
      rfl
    rw [hpowL, hpowR]
    exact stepStar_trans (stepPlus_stepStar (d_walk_one _ r)) (ih l ((1 : Fin 2) >> r))

private theorem close_B (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_B L R) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | d, bR⟩, R'⟩
  · rcases L with _ | ⟨⟨a, b⟩, L'⟩
    · refine ⟨cfg_C [] [], ?_, Or.inl ⟨.C, [], [], rfl⟩⟩
      unfold cfg_B cfg_C; execute 1
    · refine ⟨cfg_C ((a, b) :: L') [(0, 0)], ?_, Or.inl ⟨.C, (a, b) :: L', [(0, 0)], rfl⟩⟩
      unfold cfg_B cfg_C
      rw [encLeft_pow a b L', encRight_zero 0 []]
      execute 2
  · rcases R' with _ | ⟨⟨d2, bR2⟩, R''⟩
    · refine ⟨cfg_B (bumpHead L) [], ?_, Or.inl ⟨.B, bumpHead L, [], rfl⟩⟩
      unfold cfg_B
      rw [encRight_zero bR [], ← one_cons_encLeft]
      execute 3
    · refine
        ⟨cfg_C (bumpHead L) ((d2 + 1, bR2) :: R''), ?_, Or.inl
          ⟨.C, bumpHead L, (d2 + 1, bR2) :: R'', rfl⟩⟩
      unfold cfg_B cfg_C
      rw [encRight_zero bR ((d2, bR2) :: R''), encRight_succ d2 bR2 R'', ← one_cons_encLeft]
      execute 5
  · refine ⟨cfg_B (bumpHead L) ((d, bR) :: R'), ?_, Or.inl ⟨.B, bumpHead L, (d, bR) :: R', rfl⟩⟩
    unfold cfg_B
    rw [encRight_succ d bR R', encRight_pow d bR R', ← one_cons_encLeft]
    execute 3

private theorem close_B1_pos (L_base : List (ℕ × ℕ)) (a : ℕ) (R_rest : List (ℕ × ℕ)) :
    ∃ cfg',
      ((⟨some B,
        ⟨1, encLeft L_base,
          (0 : Fin 2) >> encRight ((a + 1,
            0) :: R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases a with _ | _ | k
  · -- a = 0 (a_top = 1)
    rcases R_rest with _ | ⟨⟨d, bR⟩, R'⟩
    · refine ⟨cfg_C L_base [(3, 0)], ?_, Or.inl ⟨.C, L_base, [(3, 0)], rfl⟩⟩
      unfold cfg_C
      rw [encRight_succ 0 0 [], encRight_zero 0 [], encRight_succ 2 0 [], encRight_succ 1 0 [],
        encRight_succ 0 0 [], encRight_zero 0 []]
      execute 10
    · refine ⟨cfg_C L_base ((d + 4, bR) :: R'), ?_, Or.inl ⟨.C, L_base, (d + 4, bR) :: R', rfl⟩⟩
      unfold cfg_C
      rw [encRight_succ 0 0 ((d, bR) :: R'), encRight_zero 0 ((d, bR) :: R'),
        encRight_succ (d + 3) bR R', encRight_succ (d + 2) bR R', encRight_succ (d + 1) bR R',
          encRight_succ d bR R']
      execute 10
  · -- a = 1 (a_top = 2)
    rcases R_rest with _ | ⟨⟨d, bR⟩, R'⟩
    · refine ⟨cfg_C ((0, 2) :: L_base) [(0, 0)], ?_, Or.inl ⟨.C, (0, 2) :: L_base, [(0, 0)], rfl⟩⟩
      unfold cfg_C
      rw [encRight_succ 1 0 [], encRight_succ 0 0 [], encRight_zero 0 [], encLeft_zero_2 L_base]
      execute 10
    · refine
        ⟨cfg_C ((0, 2) :: L_base) ((d + 1, bR) :: R'), ?_, Or.inl
          ⟨.C, (0, 2) :: L_base, (d + 1, bR) :: R', rfl⟩⟩
      unfold cfg_C
      rw [encRight_succ 1 0 ((d, bR) :: R'), encRight_succ 0 0 ((d, bR) :: R'),
        encRight_zero 0 ((d, bR) :: R'),
        encLeft_zero_2 L_base, encRight_succ d bR R']
      execute 10
  · -- a = k + 2 (a_top = k + 3)
    refine
      ⟨cfg_B ((0, 2) :: L_base) ((k, 0) :: R_rest), ?_, Or.inl
        ⟨.B, (0, 2) :: L_base, (k, 0) :: R_rest, rfl⟩⟩
    unfold cfg_B
    rw [encRight_succ (k + 2) 0 R_rest, encRight_succ (k + 1) 0 R_rest, encRight_succ k 0 R_rest,
      encLeft_zero_2 L_base]
    execute 8

private theorem step_B1_k4_start (W U : ListBlank (Fin 2)) :
    (⟨some B,
      ⟨1, W,
        (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> U⟩⟩ : Cfg (Fin
          2) (Fin 6)) [target_tm]⊢⁺
    ⟨some B,
      ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> W, U⟩⟩ := by
  execute 7

private theorem step_B1_k4_mid (X_L Z : ListBlank (Fin 2)) :
    (⟨some B,
      ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> X_L, (0 : Fin 2) >> Z⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    (X_L <{{D}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Z)) := by
  execute 5

private theorem step_B1_k4_end (W V : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> W) <{{D}} V)
      [target_tm]⊢⁺
    ⟨some B, ⟨1, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> W, (0 : Fin 2) >> V⟩⟩ := by
  execute 3

private theorem close_B1_zero_cons (R' : List (ℕ × ℕ)) : ∀ (L_base : List (ℕ × ℕ)) (d bR : ℕ),
    ∃ cfg',
      ((⟨some B,
        ⟨1, encLeft L_base,
          (0 : Fin 2) >> encRight ((0, 0) :: (d + 1,
            bR) :: R')⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  induction R' with
  | nil =>
    intro L_base d bR
    rcases d with _ | _ | _ | k
    · -- d = 0: (1, bR) :: []
      refine ⟨cfg_C L_base [(5, 0)], ?_, Or.inl ⟨.C, L_base, [(5, 0)], rfl⟩⟩
      unfold cfg_C
      rw [encRight_zero 0 [(1, bR)], encRight_succ 0 bR [], encRight_zero bR [],
        encRight_succ 4 0 [], encRight_succ 3 0 [], encRight_succ 2 0 [], encRight_succ 1 0 [],
          encRight_succ 0 0 [], encRight_zero 0 []]
      execute 14
    · -- d = 1: (2, bR) :: []
      refine ⟨cfg_B ((0, 3) :: L_base) [(1, 0)], ?_, Or.inl ⟨.B, (0, 3) :: L_base, [(1, 0)], rfl⟩⟩
      unfold cfg_B
      rw [encRight_zero 0 [(2, bR)], encRight_succ 1 bR [], encRight_succ 0 bR [],
        encRight_zero bR [],
        encLeft_zero_3 L_base, encRight_succ 0 0 [], encRight_zero 0 []]
      execute 15
    · -- d = 2: (3, bR) :: []
      refine ⟨cfg_C ((0, 1) :: L_base) [(5, 0)], ?_, Or.inl ⟨.C, (0, 1) :: L_base, [(5, 0)], rfl⟩⟩
      unfold cfg_C
      rw [encRight_zero 0 [(3, bR)], encRight_succ 2 bR [], encRight_succ 1 bR [],
        encRight_succ 0 bR [], encRight_zero bR [],
        encLeft_zero_1 L_base,
        encRight_succ 4 0 [], encRight_succ 3 0 [], encRight_succ 2 0 [], encRight_succ 1 0 [],
          encRight_succ 0 0 [], encRight_zero 0 []]
      execute 35
    · -- d = k + 3: (k + 4, bR) :: []
      have hstart : (0 : Fin 2) >> encRight ((0, 0) :: (k + 4, bR) :: []) =
          (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List
            (Fin 2)) ^ (k + 3)) +> ((0 : Fin 2) >> encRight [])) := by
        rw [encRight_zero 0 ((k + 4, bR) :: []), encRight_succ (k + 3) bR [],
          encRight_pow (k + 3) bR []]
      rw [hstart]
      have h1 :=
        step_B1_k4_start (encLeft L_base) ((([1] : List (Fin 2)) ^ (k + 3)) +>
          ((0 : Fin 2) >> encRight []))
      have h2 :=
        b_shift_right (k + 3) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin
          2) >> encLeft L_base) ((0 : Fin 2) >> encRight [])
      have hpow1 : ∀ W : ListBlank (Fin 2),
        ((([1] : List (Fin 2)) ^ (k + 3)) +>
          W) = (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (k + 1)) +> W) := by
        intro W
        have hk : k + 3 = 2 + (k + 1) := by omega
        rw [hk, list_pow_add, listblank_append_right_assoc]; rfl
      rw [hpow1] at h2
      have h3 :=
        step_B1_k4_mid ((([1] : List (Fin 2)) ^ (k + 1)) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft
            L_base)) (encRight [])
      have h4 :=
        d_walk_left (k + 1) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin
          2) >> encLeft L_base)
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight [])
      have h5 :=
        step_B1_k4_end (encLeft L_base) ((([1] : List (Fin 2)) ^ (k + 1)) +>
          ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight []))
      have hendL : (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L_base = encLeft ((0,
        1) :: L_base) := rfl
      have hendR : ((([1] : List (Fin 2)) ^ (k + 1)) +>
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight [])) =
          encRight ((k + 1, 0) :: [(1, 0)]) := by
        rw [← one_pow_cons_encRight (k + 1) 0 [(1, 0)], encRight_succ 0 0 [], encRight_zero 0 [],
          encRight_nil, zero_cons_default]
      rw [hendR] at h4
      rw [hendL, hendR] at h5
      have h15 : (⟨some B,
        ⟨1, encLeft L_base,
          (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List
            (Fin 2)) ^ (k + 3)) +>
              ((0 : Fin 2) >> encRight []))⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
          ⟨some B,
            ⟨1, encLeft ((0, 1) :: L_base), (0 : Fin 2) >> encRight ((k + 1, 0) :: [(1, 0)])⟩⟩ :=
        stepPlus_trans (stepPlus_stepStar_stepPlus h1 h2) (stepPlus_trans
          (stepPlus_stepStar_stepPlus h3 h4) h5)
      obtain ⟨cfg', h6, hsys⟩ := close_B1_pos ((0, 1) :: L_base) k [(1, 0)]
      exact ⟨cfg', stepPlus_trans h15 h6, hsys⟩
  | cons hd R'' ih =>
    rcases hd with ⟨d2, bR2⟩
    intro L_base d bR
    rcases d with _ | _ | _ | k
    · -- d = 0: (1, bR) :: (d2, bR2) :: R''
      refine
        ⟨cfg_C L_base ((d2 + 6, bR2) :: R''), ?_, Or.inl ⟨.C, L_base, (d2 + 6, bR2) :: R'', rfl⟩⟩
      unfold cfg_C
      rw [encRight_zero 0 ((1, bR) :: (d2, bR2) :: R''), encRight_succ 0 bR ((d2, bR2) :: R''),
        encRight_zero bR ((d2, bR2) :: R''),
        encRight_succ (d2 + 5) bR2 R'', encRight_succ (d2 + 4) bR2 R'',
          encRight_succ (d2 + 3) bR2 R'',
        encRight_succ (d2 + 2) bR2 R'', encRight_succ (d2 + 1) bR2 R'', encRight_succ d2 bR2 R'']
      execute 14
    · -- d = 1: (2, bR) :: (d2, bR2) :: R''
      refine
        ⟨cfg_B ((0, 3) :: L_base) ((d2 + 2, bR2) :: R''), ?_, Or.inl
          ⟨.B, (0, 3) :: L_base, (d2 + 2, bR2) :: R'', rfl⟩⟩
      unfold cfg_B
      rw [encRight_zero 0 ((2, bR) :: (d2, bR2) :: R''), encRight_succ 1 bR ((d2, bR2) :: R''),
        encRight_succ 0 bR ((d2, bR2) :: R''), encRight_zero bR ((d2, bR2) :: R''),
        encLeft_zero_3 L_base, encRight_succ (d2 + 1) bR2 R'', encRight_succ d2 bR2 R'']
      execute 15
    · -- d = 2: (3, bR) :: (d2, bR2) :: R''
      have h21 : (⟨some B,
        ⟨1, encLeft L_base,
          (0 : Fin 2) >> encRight ((0, 0) :: (3, bR) :: (d2,
            bR2) :: R'')⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
          ⟨some B,
            ⟨1, encLeft ((0, 1) :: L_base),
              (0 : Fin 2) >> encRight ((0, 0) :: (d2 + 2, bR2) :: R'')⟩⟩ := by
        rw [encRight_zero 0 ((3, bR) :: (d2, bR2) :: R''), encRight_succ 2 bR ((d2, bR2) :: R''),
          encRight_succ 1 bR ((d2, bR2) :: R''),
          encRight_succ 0 bR ((d2, bR2) :: R''), encRight_zero bR ((d2, bR2) :: R''),
          encLeft_zero_1 L_base, encRight_zero 0 ((d2 + 2, bR2) :: R''),
          encRight_succ (d2 + 1) bR2 R'', encRight_succ d2 bR2 R'']
        execute 21
      obtain ⟨cfg', hrest, hsys⟩ := ih ((0, 1) :: L_base) (d2 + 1) bR2
      exact ⟨cfg', stepPlus_trans h21 hrest, hsys⟩
    · -- d = k + 3: (k + 4, bR) :: (d2, bR2) :: R''
      let R' := (d2, bR2) :: R''
      have hstart : (0 : Fin 2) >> encRight ((0, 0) :: (k + 4, bR) :: R') =
          (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List
            (Fin 2)) ^ (k + 3)) +> ((0 : Fin 2) >> encRight R')) := by
        rw [encRight_zero 0 ((k + 4, bR) :: R'), encRight_succ (k + 3) bR R',
          encRight_pow (k + 3) bR R']
      rw [hstart]
      have h1 :=
        step_B1_k4_start (encLeft L_base) ((([1] : List (Fin 2)) ^ (k + 3)) +>
          ((0 : Fin 2) >> encRight R'))
      have h2 :=
        b_shift_right (k + 3) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin
          2) >> encLeft L_base) ((0 : Fin 2) >> encRight R')
      have hpow1 : ∀ W : ListBlank (Fin 2),
        ((([1] : List (Fin 2)) ^ (k + 3)) +>
          W) = (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (k + 1)) +> W) := by
        intro W
        have hk : k + 3 = 2 + (k + 1) := by omega
        rw [hk, list_pow_add, listblank_append_right_assoc]; rfl
      rw [hpow1] at h2
      have h3 :=
        step_B1_k4_mid ((([1] : List (Fin 2)) ^ (k + 1)) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft
            L_base)) (encRight R')
      have h4 :=
        d_walk_left (k + 1) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin
          2) >> encLeft L_base)
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R')
      have h5 :=
        step_B1_k4_end (encLeft L_base) ((([1] : List (Fin 2)) ^ (k + 1)) +>
          ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R'))
      have hendL : (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L_base = encLeft ((0,
        1) :: L_base) := rfl
      have hendR : ((([1] : List (Fin 2)) ^ (k + 1)) +>
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R')) =
          encRight ((k + 1, 0) :: (d2 + 2, bR2) :: R'') := by
        change ((([1] : List (Fin 2)) ^ (k + 1)) +>
          ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight ((d2,
            bR2) :: R''))) =
          encRight ((k + 1, 0) :: (d2 + 2, bR2) :: R'')
        rw [← encRight_succ d2 bR2 R'', ← encRight_succ (d2 + 1) bR2 R'']
        exact one_pow_cons_encRight (k + 1) 0 ((d2 + 2, bR2) :: R'')
      rw [hendR] at h4
      rw [hendL, hendR] at h5
      have h15 : (⟨some B,
        ⟨1, encLeft L_base,
          (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List
            (Fin 2)) ^ (k + 3)) +>
              ((0 : Fin 2) >> encRight R'))⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
          ⟨some B,
            ⟨1, encLeft ((0, 1) :: L_base),
              (0 : Fin 2) >> encRight ((k + 1, 0) :: (d2 + 2, bR2) :: R'')⟩⟩ :=
        stepPlus_trans (stepPlus_stepStar_stepPlus h1 h2) (stepPlus_trans
          (stepPlus_stepStar_stepPlus h3 h4) h5)
      obtain ⟨cfg', h6, hsys⟩ := close_B1_pos ((0, 1) :: L_base) k ((d2 + 2, bR2) :: R'')
      exact ⟨cfg', stepPlus_trans h15 h6, hsys⟩

private def ValidRRest (R_rest : List (ℕ × ℕ)) : Prop :=
  R_rest = [(0, 0)] ∨ ∃ d bR R', R_rest = (d + 1, bR) :: R'

private theorem validRRest_bumpHead (R : List (ℕ × ℕ)) : ValidRRest (bumpHead R) := by
  rcases R with _ | ⟨⟨d, bR⟩, R'⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨d, bR, R', rfl⟩

private theorem close_B1 (L_base : List (ℕ × ℕ)) (a_top : ℕ) (R_rest : List (ℕ × ℕ))
    (hR : a_top = 0 → ValidRRest R_rest) :
    ∃ cfg',
      ((⟨some B,
        ⟨1, encLeft L_base,
          (0 : Fin 2) >> encRight ((a_top,
            0) :: R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases a_top with _ | a
  · rcases hR rfl with rfl | ⟨d, bR, R', rfl⟩
    · refine ⟨cfg_C L_base [(6, 0)], ?_, Or.inl ⟨.C, L_base, [(6, 0)], rfl⟩⟩
      unfold cfg_C
      rw [encRight_zero 0 [(0, 0)], encRight_zero 0 [],
        encRight_succ 5 0 [], encRight_succ 4 0 [], encRight_succ 3 0 [],
        encRight_succ 2 0 [], encRight_succ 1 0 [], encRight_succ 0 0 [], encRight_zero 0 []]
      execute 14
    · exact close_B1_zero_cons R' L_base d bR
  · exact close_B1_pos L_base a R_rest

private theorem step_D_turnaround (W V : ListBlank (Fin 2)) :
    (⟨some D, ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> W, V⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    ⟨some B, ⟨1, (1 : Fin 2) >> W, (0 : Fin 2) >> V⟩⟩ := by
  execute 3

private theorem step_D_k1_start (X2 Z : ListBlank (Fin 2)) :
    (⟨some D, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> X2, Z⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    (X2 <{{D}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 3

private theorem close_D (L' : List (ℕ × ℕ)) : ∀ (b : ℕ) (a_top : ℕ) (R_rest : List (ℕ × ℕ)),
    (a_top = 0 → ValidRRest R_rest) →
    ∃ cfg',
      ((⟨some D,
        ⟨0, ((([0] : List (Fin 2)) ^ (b % 4)) +> encLeft L'),
          encRight ((a_top, 0) :: R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  induction L' with
  | nil =>
    intro b a_top R_rest hR
    rw [encLeft_nil, zero_pow_append_default]
    have h1 : (⟨some D,
      ⟨0, (default : ListBlank (Fin 2)),
        encRight ((a_top, 0) :: R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
        ⟨some B, ⟨1, encLeft [(0, 0)], (0 : Fin 2) >> encRight ((a_top, 0) :: R_rest)⟩⟩ := by
      rw [encLeft_zero_nil 0]
      execute 3
    obtain ⟨cfg', h2, hsys⟩ := close_B1 [(0, 0)] a_top R_rest hR
    exact ⟨cfg', stepPlus_trans h1 h2, hsys⟩
  | cons hd L'' ih =>
    rcases hd with ⟨a2, b2⟩
    intro b a_top R_rest hR
    rcases mod4_cases b with hb | hb | hb | hb
    · -- b % 4 = 0 (s_len = 1): HALTS in 1 step ( reaches E1, where step = none)
      rw [hb]
      simp only [pow_zero_list, listblank_append_nil]
      refine
        ⟨⟨some E,
          ⟨1, ((([1] : List (Fin 2)) ^ a2) +>
            ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b2 % 4)) +> encLeft L''))),
              (0 : Fin 2) >> encRight ((a_top, 0) :: R_rest)⟩⟩, ?_, Or.inr rfl⟩
      rw [encLeft_pow a2 b2 L'']
      execute 1
    · -- b % 4 = 1 (s_len = 2): steps across 00 and (a2, b2) to L''
      rw [hb]
      have hL : ((([0] : List (Fin 2)) ^ 1) +> encLeft ((a2, b2) :: L'')) =
          (0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a2) +>
            ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b2 % 4)) +> encLeft L''))) := by
        rw [encLeft_pow a2 b2 L'']; rfl
      rw [hL]
      have h1 :=
        step_D_k1_start ((([1] : List (Fin 2)) ^ a2) +>
          ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b2 % 4)) +> encLeft L'')))
        (encRight ((a_top, 0) :: R_rest))
      have h2 := d_walk_left a2 ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b2 % 4)) +> encLeft L''))
        ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight ((a_top, 0) :: R_rest))
      have hR_new : ((([1] : List (Fin 2)) ^ a2) +>
        ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight ((a_top, 0) :: R_rest))) =
          encRight ((a2 + 1, 0) :: (a_top, 0) :: R_rest) := by
        rw [one_pow_append_one_cons, one_pow_cons_encRight a2 0 ((a_top, 0) :: R_rest),
          ← encRight_succ]
      rw [hR_new, left_cfg_cons] at h2
      have h12 : (⟨some D,
        ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a2) +>
          ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b2 % 4)) +> encLeft L''))),
            encRight ((a_top, 0) :: R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
          ⟨some D,
            ⟨0, ((([0] : List (Fin 2)) ^ (b2 % 4)) +> encLeft L''),
              encRight ((a2 + 1, 0) :: (a_top, 0) :: R_rest)⟩⟩ :=
        stepPlus_stepStar_stepPlus h1 h2
      obtain ⟨cfg', h3, hsys⟩ := ih b2 (a2 + 1) ((a_top, 0) :: R_rest) (fun h => by omega)
      exact ⟨cfg', stepPlus_trans h12 h3, hsys⟩
    · -- b % 4 = 2 (s_len = 3): turnaround to L_base = (a2 + 1, b2) :: L''
      rw [hb]
      have hL : ((([0] : List (Fin 2)) ^ 2) +> encLeft ((a2, b2) :: L'')) =
          (0 : Fin 2) >> (0 : Fin 2) >> encLeft ((a2, b2) :: L'') := rfl
      rw [hL]
      have h1 := step_D_turnaround (encLeft ((a2, b2) :: L'')) (encRight ((a_top, 0) :: R_rest))
      rw [← encLeft_succ a2 b2 L''] at h1
      obtain ⟨cfg', h2, hsys⟩ := close_B1 ((a2 + 1, b2) :: L'') a_top R_rest hR
      exact ⟨cfg', stepPlus_trans h1 h2, hsys⟩
    · -- b % 4 = 3 (s_len = 4): turnaround to L_base = (0, 0) :: (a2, b2) :: L''
      rw [hb]
      have hL : ((([0] : List (Fin 2)) ^ 3) +> encLeft ((a2, b2) :: L'')) =
          (0 : Fin 2) >> (0 : Fin 2) >> ((0 : Fin 2) >> encLeft ((a2, b2) :: L'')) := rfl
      rw [hL]
      have h1 := step_D_turnaround ((0 : Fin 2) >> encLeft ((a2, b2) :: L'')) (encRight ((a_top,
        0) :: R_rest))
      have hL0 : (1 : Fin 2) >> (0 : Fin 2) >> encLeft ((a2, b2) :: L'') = encLeft ((0, 0) :: (a2,
        b2) :: L'') := rfl
      rw [hL0] at h1
      obtain ⟨cfg', h2, hsys⟩ := close_B1 ((0, 0) :: (a2, b2) :: L'') a_top R_rest hR
      exact ⟨cfg', stepPlus_trans h1 h2, hsys⟩

private theorem step_C_succ_start (X Y : ListBlank (Fin 2)) :
    (⟨some C, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> X, Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    (X <{{D}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Y)) := by
  execute 3

private theorem close_C (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C L R) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · -- L = []
    refine ⟨cfg_C [] (bumpHead R), ?_, Or.inl ⟨.C, [], bumpHead R, rfl⟩⟩
    unfold cfg_C
    rw [← one_cons_encRight]
    execute 1
  · -- L = (0, b) :: L'
    rcases L' with _ | ⟨⟨a2, b2⟩, L''⟩
    · refine ⟨cfg_B [(0, 0)] (bumpHead R), ?_, Or.inl ⟨.B, [(0, 0)], bumpHead R, rfl⟩⟩
      unfold cfg_C cfg_B
      rw [encLeft_zero_nil b, encLeft_zero_nil 0, ← one_cons_encRight]
      execute 3
    · rcases mod4_cases b with hb | hb | hb | hb
      · refine
          ⟨cfg_B ((a2 + 1, b2) :: L'') (bumpHead R), ?_, Or.inl
            ⟨.B, (a2 + 1, b2) :: L'', bumpHead R, rfl⟩⟩
        unfold cfg_C cfg_B
        rw [encLeft_zero b ((a2, b2) :: L''), hb, encLeft_succ a2 b2 L'', encLeft_pow a2 b2 L'',
          ← one_cons_encRight]
        execute 3
      · refine
          ⟨cfg_B ((0, 0) :: (a2, b2) :: L'') (bumpHead R), ?_, Or.inl
            ⟨.B, (0, 0) :: (a2, b2) :: L'', bumpHead R, rfl⟩⟩
        unfold cfg_C cfg_B
        rw [encLeft_zero b ((a2, b2) :: L''), hb, encLeft_zero_0 ((a2, b2) :: L''),
          ← one_cons_encRight]
        execute 3
      · refine
          ⟨cfg_B ((0, 1) :: (a2, b2) :: L'') (bumpHead R), ?_, Or.inl
            ⟨.B, (0, 1) :: (a2, b2) :: L'', bumpHead R, rfl⟩⟩
        unfold cfg_C cfg_B
        rw [encLeft_zero b ((a2, b2) :: L''), hb, encLeft_zero_1 ((a2, b2) :: L''),
          ← one_cons_encRight]
        execute 3
      · refine
          ⟨cfg_B ((0, 2) :: (a2, b2) :: L'') (bumpHead R), ?_, Or.inl
            ⟨.B, (0, 2) :: (a2, b2) :: L'', bumpHead R, rfl⟩⟩
        unfold cfg_C cfg_B
        rw [encLeft_zero b ((a2, b2) :: L''), hb, encLeft_zero_2 ((a2, b2) :: L''),
          ← one_cons_encRight]
        execute 3
  · -- L = (a + 1, b) :: L'
    have hL : encLeft ((a + 1, b) :: L') =
        (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a) +>
          ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b % 4)) +> encLeft L'))) := by
      rw [encLeft_succ a b L', encLeft_pow a b L']
    unfold cfg_C
    rw [hL]
    have h1 :=
      step_C_succ_start ((([1] : List (Fin 2)) ^ a) +>
        ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b % 4)) +> encLeft L'))) (encRight R)
    have h2 :=
      d_walk_left a ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b % 4)) +>
        encLeft L')) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight R)
    have hR : ((([1] : List (Fin 2)) ^ a) +>
      ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight R)) =
        encRight ((a, 0) :: bumpHead R) := by
      rw [one_cons_encRight R]
      exact one_pow_cons_encRight a 0 (bumpHead R)
    rw [hR, left_cfg_cons] at h2
    have h12 : (⟨some C,
      ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a) +>
        ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b % 4)) +> encLeft L'))),
          encRight R⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
        ⟨some D,
          ⟨0, ((([0] : List (Fin 2)) ^ (b % 4)) +> encLeft L'), encRight ((a, 0) :: bumpHead R)⟩⟩ :=
      stepPlus_stepStar_stepPlus h1 h2
    obtain ⟨cfg', h3, hsys⟩ := close_D L' b a (bumpHead R) (fun _ => validRRest_bumpHead R)
    exact ⟨cfg', stepPlus_trans h12 h3, hsys⟩

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | B => exact close_B L R
  | C => exact close_C L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.B, [(0, 2), (0, 0)], [(3, 0), (1, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_B
  rw [encLeft_zero_2 [(0, 0)], encLeft_zero_nil 0, encRight_succ 2 0 [(1, 0)],
    encRight_succ 1 0 [(1, 0)], encRight_succ 0 0 [(1, 0)], encRight_zero 0 [(1, 0)],
      encRight_succ 0 0 [], encRight_zero 0 [], encRight_nil, zero_cons_default]
  execute 77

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
  refine Or.inl ⟨.C, .B, (0, 0), fun z => (z.1 + 1, z.2), bumpHead, ?_, ?_⟩
  · intro s; rcases s with _ | ⟨⟨_, _⟩, _⟩ <;> simp [bumpHead]
  · intro ⟨a2, b2⟩ L R
    dsimp only [evalStackCfg]
    unfold cfg_C cfg_B
    rw [encLeft_zero_0 ((a2, b2) :: L), encLeft_succ a2 b2 L, encLeft_pow a2 b2 L,
      ← one_cons_encRight]
    execute 3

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
  refine ⟨1, 1, 1, 4, 1, 1, 1, 1,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro a b L; rfl
  · intro d b R; rfl

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.B, .C], by decide, ?_⟩
  intro m; cases m with
  | B => exact List.Mem.head _
  | C => exact List.Mem.tail _ (List.Mem.head _)

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | B => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | C => exact ⟨C, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

-- ============================================================================
-- Section 7: Separator-Shield Invariant, Mode Non-Halting & Mod-3 Odometer
-- ============================================================================

/-- Inductive predicate stating that every non-bottom element `(a, b)` of `L` has `b % 4 ≠ 0`. -/
private inductive NoNonBottomSepZero : List (ℕ × ℕ) → Prop where
  | nil : NoNonBottomSepZero []
  | singleton (p : ℕ × ℕ) : NoNonBottomSepZero [p]
  | cons {a b : ℕ} {p2 : ℕ × ℕ} {L' : List (ℕ × ℕ)} (hb : b % 4 ≠ 0)
      (hL : NoNonBottomSepZero (p2 :: L')) :
      NoNonBottomSepZero ((a, b) :: p2 :: L')

private theorem noNonBottomSepZero_bumpHead {L : List (ℕ × ℕ)} (hL : NoNonBottomSepZero L) :
    NoNonBottomSepZero (bumpHead L) := by
  cases hL with
  | nil => exact NoNonBottomSepZero.singleton (0, 0)
  | singleton p =>
    rcases p with ⟨a, b⟩
    exact NoNonBottomSepZero.singleton (a + 1, b)
  | cons hb hL' =>
    exact NoNonBottomSepZero.cons hb hL'

private theorem noNonBottomSepZero_cons_of_ne {a b : ℕ} {L : List (ℕ × ℕ)}
    (hb : b % 4 ≠ 0) (hL : NoNonBottomSepZero L) :
    NoNonBottomSepZero ((a, b) :: L) := by
  cases hL with
  | nil => exact NoNonBottomSepZero.singleton (a, b)
  | singleton p => exact NoNonBottomSepZero.cons hb (NoNonBottomSepZero.singleton p)
  | cons hb' hL' => exact NoNonBottomSepZero.cons hb (NoNonBottomSepZero.cons hb' hL')

private theorem noNonBottomSepZero_cons_iff {a b : ℕ} {L : List (ℕ × ℕ)} :
    NoNonBottomSepZero ((a, b) :: L) ↔ (L ≠ [] → b % 4 ≠ 0) ∧ NoNonBottomSepZero L := by
  constructor
  · intro h
    cases h with
    | singleton _ =>
      exact ⟨fun hne => False.elim (hne rfl), NoNonBottomSepZero.nil⟩
    | cons hb hL' =>
      exact ⟨fun _ => hb, hL'⟩
  · rintro ⟨hb, hL⟩
    cases hL with
    | nil => exact NoNonBottomSepZero.singleton (a, b)
    | singleton p =>
      exact NoNonBottomSepZero.cons (hb (List.cons_ne_nil p [])) (NoNonBottomSepZero.singleton p)
    | cons hb' hL' =>
      exact NoNonBottomSepZero.cons (hb (List.cons_ne_nil _ _)) (NoNonBottomSepZero.cons hb' hL')

/-- Structural separator-shield invariant for Holdout ``:
 `L ≠ []`, every non-bottom element of `L` has `b % 4 ≠ 0`, and `R ≠ []` in Mode `.C`. -/
private def Inv341 (m : StackMode) (L R : List (ℕ × ℕ)) : Prop :=
  L ≠ [] ∧ NoNonBottomSepZero L ∧ (m = .C → R ≠ [])

private theorem init_reaches_inv341 :
    ∃ m L R, ((init []) [target_tm]⊢⁺ evalStackCfg m L R) ∧ Inv341 m L R := by
  refine
    ⟨.B, [(0, 0)], [], ?_, List.cons_ne_nil _ _, NoNonBottomSepZero.singleton (0, 0), fun h => by
      cases h⟩
  dsimp only [evalStackCfg]
  unfold cfg_B
  rw [encLeft_zero_nil]
  execute 1

/-- Mode `.B` is 100% halt-free and preserves `NoNonBottomSepZero L`. -/
private theorem mode_B_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ m' L' R', ((cfg_B L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧
      (NoNonBottomSepZero L → NoNonBottomSepZero L') := by
  rcases R with _ | ⟨⟨_ | d, bR⟩, R'⟩
  · rcases L with _ | ⟨⟨a, b⟩, L'⟩
    · refine ⟨.C, [], [], ?_, fun h => h⟩
      dsimp only [evalStackCfg]; unfold cfg_B cfg_C; execute 1
    · refine ⟨.C, (a, b) :: L', [(0, 0)], ?_, fun h => h⟩
      dsimp only [evalStackCfg]; unfold cfg_B cfg_C
      rw [encLeft_pow a b L', encRight_zero 0 []]
      execute 2
  · rcases R' with _ | ⟨⟨d2, bR2⟩, R''⟩
    · refine ⟨.B, bumpHead L, [], ?_, noNonBottomSepZero_bumpHead⟩
      dsimp only [evalStackCfg]; unfold cfg_B
      rw [encRight_zero bR [], ← one_cons_encLeft]
      execute 3
    · refine ⟨.C, bumpHead L, (d2 + 1, bR2) :: R'', ?_, noNonBottomSepZero_bumpHead⟩
      dsimp only [evalStackCfg]; unfold cfg_B cfg_C
      rw [encRight_zero bR ((d2, bR2) :: R''), encRight_succ d2 bR2 R'', ← one_cons_encLeft]
      execute 5
  · refine ⟨.B, bumpHead L, (d, bR) :: R', ?_, noNonBottomSepZero_bumpHead⟩
    dsimp only [evalStackCfg]; unfold cfg_B
    rw [encRight_succ d bR R', encRight_pow d bR R', ← one_cons_encLeft]
    execute 3

/-- Single-step right-to-left counter transfer in Mode `.B`:
 `cfg_B ((a, b) :: L) ((d + 1, bR) :: R) ⊢⁺ cfg_B ((a + 1, b) :: L) ((d, bR) :: R)`. -/
private theorem b_drain_step (L R : List (ℕ × ℕ)) (a b d bR : ℕ) :
    (cfg_B ((a, b) :: L) ((d + 1, bR) :: R)) [target_tm]⊢⁺
    (cfg_B ((a + 1, b) :: L) ((d, bR) :: R)) := by
  unfold cfg_B
  rw [encRight_succ d bR R, encRight_pow d bR R, encLeft_succ a b L]
  execute 3

/-- Multi-step right-to-left counter drain in Mode `.B`:
 `cfg_B ((a, b) :: L) ((d + k, bR) :: R) ⊢* cfg_B ((a + k, b) :: L) ((d, bR) :: R)`. -/
private theorem b_drain_loop (L R : List (ℕ × ℕ)) (a b d bR k : ℕ) :
    (cfg_B ((a, b) :: L) ((d + k, bR) :: R)) [target_tm]⊢*
    (cfg_B ((a + k, b) :: L) ((d, bR) :: R)) := by
  induction k generalizing a d with
  | zero =>
    exact ⟨0, rfl⟩
  | succ k ih =>
    have hd : d + (k + 1) = (d + 1) + k := by omega
    rw [hd]
    exact stepStar_trans (ih a (d + 1)) (stepPlus_stepStar (b_drain_step L R (a + k) b d bR))

/-- Full drain of a singleton right block `[(d, bR)]` in Mode `.B` to Mode `.C`:
 `cfg_B ((a, b) :: L) [(d, bR)] ⊢⁺ cfg_C ((a + d + 1, b) :: L) [(0, 0)]`. -/
private theorem b_drain_to_C_empty (L : List (ℕ × ℕ)) (a b d bR : ℕ) :
    (cfg_B ((a, b) :: L) [(d, bR)]) [target_tm]⊢⁺
    (cfg_C ((a + d + 1, b) :: L) [(0, 0)]) := by
  have h_loop : (cfg_B ((a, b) :: L) [(d, bR)]) [target_tm]⊢*
      (cfg_B ((a + d, b) :: L) [(0, bR)]) := by
    simpa using b_drain_loop L [] a b 0 bR d
  have h_zero : (cfg_B ((a + d, b) :: L) [(0, bR)]) [target_tm]⊢⁺
      (cfg_B ((a + d + 1, b) :: L) []) := by
    unfold cfg_B
    rw [encRight_zero bR [], encLeft_succ (a + d) b L]
    execute 3
  have h_nil : (cfg_B ((a + d + 1, b) :: L) []) [target_tm]⊢⁺
      (cfg_C ((a + d + 1, b) :: L) [(0, 0)]) := by
    unfold cfg_B cfg_C
    rw [encLeft_pow (a + d + 1) b L, encRight_zero 0 []]
    execute 2
  exact stepStar_stepPlus_stepPlus h_loop (stepPlus_trans h_zero h_nil)

/-- Full drain of the head right block `(d, bR)` onto `(d2, bR2) :: R` in Mode `.B` to Mode `.C`:
 `cfg_B ((a, b) :: L) ((d, bR) :: (d2, bR2) :: R) ⊢⁺ cfg_C ((a + d + 1, b) :: L) ((d2 + 1,
   bR2) :: R)`. -/
private theorem b_drain_to_C_cons (L R : List (ℕ × ℕ)) (a b d bR d2 bR2 : ℕ) :
    (cfg_B ((a, b) :: L) ((d, bR) :: (d2, bR2) :: R)) [target_tm]⊢⁺
    (cfg_C ((a + d + 1, b) :: L) ((d2 + 1, bR2) :: R)) := by
  have h_loop : (cfg_B ((a, b) :: L) ((d, bR) :: (d2, bR2) :: R)) [target_tm]⊢*
      (cfg_B ((a + d, b) :: L) ((0, bR) :: (d2, bR2) :: R)) := by
    simpa using b_drain_loop L ((d2, bR2) :: R) a b 0 bR d
  have h_zero : (cfg_B ((a + d, b) :: L) ((0, bR) :: (d2, bR2) :: R)) [target_tm]⊢⁺
      (cfg_C ((a + d + 1, b) :: L) ((d2 + 1, bR2) :: R)) := by
    unfold cfg_B cfg_C
    rw [encRight_zero bR ((d2, bR2) :: R), encRight_succ d2 bR2 R, encLeft_succ (a + d) b L]
    execute 5
  exact stepStar_stepPlus_stepPlus h_loop h_zero

/-- `close_B1_pos` is 100% halt-free and preserves `NoNonBottomSepZero`. -/
private theorem close_B1_pos_safe (L_base : List (ℕ × ℕ)) (a : ℕ) (R_rest : List (ℕ × ℕ)) :
    ∃ m' L' R',
      ((⟨some B,
        ⟨1, encLeft L_base, (0 : Fin 2) >> encRight ((a + 1, 0) :: R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6))
        [target_tm]⊢⁺ evalStackCfg m' L' R') ∧
      (NoNonBottomSepZero L_base → NoNonBottomSepZero L') := by
  rcases a with _ | _ | k
  · rcases R_rest with _ | ⟨⟨d, bR⟩, R'⟩
    · refine ⟨.C, L_base, [(3, 0)], ?_, fun h => h⟩
      dsimp only [evalStackCfg]; unfold cfg_C
      rw [encRight_succ 0 0 [], encRight_zero 0 [], encRight_succ 2 0 [], encRight_succ 1 0 [],
        encRight_succ 0 0 [], encRight_zero 0 []]
      execute 10
    · refine ⟨.C, L_base, (d + 4, bR) :: R', ?_, fun h => h⟩
      dsimp only [evalStackCfg]; unfold cfg_C
      rw [encRight_succ 0 0 ((d, bR) :: R'), encRight_zero 0 ((d, bR) :: R'),
        encRight_succ (d + 3) bR R', encRight_succ (d + 2) bR R', encRight_succ (d + 1) bR R',
          encRight_succ d bR R']
      execute 10
  · rcases R_rest with _ | ⟨⟨d, bR⟩, R'⟩
    · refine ⟨.C, (0, 2) :: L_base, [(0, 0)], ?_, noNonBottomSepZero_cons_of_ne (by decide)⟩
      dsimp only [evalStackCfg]; unfold cfg_C
      rw [encRight_succ 1 0 [], encRight_succ 0 0 [], encRight_zero 0 [], encLeft_zero_2 L_base]
      execute 10
    · refine ⟨.C, (0, 2) :: L_base, (d + 1, bR) :: R', ?_, noNonBottomSepZero_cons_of_ne
        (by decide)⟩
      dsimp only [evalStackCfg]; unfold cfg_C
      rw [encRight_succ 1 0 ((d, bR) :: R'), encRight_succ 0 0 ((d, bR) :: R'),
        encRight_zero 0 ((d, bR) :: R'),
        encLeft_zero_2 L_base, encRight_succ d bR R']
      execute 10
  · refine ⟨.B, (0, 2) :: L_base, (k, 0) :: R_rest, ?_, noNonBottomSepZero_cons_of_ne (by decide)⟩
    dsimp only [evalStackCfg]; unfold cfg_B
    rw [encRight_succ (k + 2) 0 R_rest, encRight_succ (k + 1) 0 R_rest, encRight_succ k 0 R_rest,
      encLeft_zero_2 L_base]
    execute 8

/-- `close_B1_zero_cons` is 100% halt-free and preserves `NoNonBottomSepZero`. -/
private theorem close_B1_zero_cons_safe (R' : List (ℕ × ℕ)) : ∀ (L_base : List (ℕ × ℕ)) (d bR : ℕ),
    ∃ m' L' R_out,
      ((⟨some B,
        ⟨1, encLeft L_base,
          (0 : Fin 2) >> encRight ((0, 0) :: (d + 1, bR) :: R')⟩⟩ : Cfg (Fin 2) (Fin 6))
        [target_tm]⊢⁺ evalStackCfg m' L' R_out) ∧
      (NoNonBottomSepZero L_base → NoNonBottomSepZero L') := by
  induction R' with
  | nil =>
    intro L_base d bR
    rcases d with _ | _ | _ | k
    · refine ⟨.C, L_base, [(5, 0)], ?_, fun h => h⟩
      dsimp only [evalStackCfg]; unfold cfg_C
      rw [encRight_zero 0 [(1, bR)], encRight_succ 0 bR [], encRight_zero bR [],
        encRight_succ 4 0 [], encRight_succ 3 0 [], encRight_succ 2 0 [], encRight_succ 1 0 [],
          encRight_succ 0 0 [], encRight_zero 0 []]
      execute 14
    · refine ⟨.B, (0, 3) :: L_base, [(1, 0)], ?_, noNonBottomSepZero_cons_of_ne (by decide)⟩
      dsimp only [evalStackCfg]; unfold cfg_B
      rw [encRight_zero 0 [(2, bR)], encRight_succ 1 bR [], encRight_succ 0 bR [],
        encRight_zero bR [],
        encLeft_zero_3 L_base, encRight_succ 0 0 [], encRight_zero 0 []]
      execute 15
    · refine ⟨.C, (0, 1) :: L_base, [(5, 0)], ?_, noNonBottomSepZero_cons_of_ne (by decide)⟩
      dsimp only [evalStackCfg]; unfold cfg_C
      rw [encRight_zero 0 [(3, bR)], encRight_succ 2 bR [], encRight_succ 1 bR [],
        encRight_succ 0 bR [], encRight_zero bR [],
        encLeft_zero_1 L_base,
        encRight_succ 4 0 [], encRight_succ 3 0 [], encRight_succ 2 0 [], encRight_succ 1 0 [],
          encRight_succ 0 0 [], encRight_zero 0 []]
      execute 35
    · have hstart : (0 : Fin 2) >> encRight ((0, 0) :: (k + 4, bR) :: []) =
          (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List
            (Fin 2)) ^ (k + 3)) +> ((0 : Fin 2) >> encRight [])) := by
        rw [encRight_zero 0 ((k + 4, bR) :: []), encRight_succ (k + 3) bR [],
          encRight_pow (k + 3) bR []]
      rw [hstart]
      have h1 :=
        step_B1_k4_start (encLeft L_base) ((([1] : List (Fin 2)) ^ (k + 3)) +>
          ((0 : Fin 2) >> encRight []))
      have h2 :=
        b_shift_right (k + 3) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin
          2) >> encLeft L_base) ((0 : Fin 2) >> encRight [])
      have hpow1 : ∀ W : ListBlank (Fin 2),
        ((([1] : List (Fin 2)) ^ (k + 3)) +>
          W) = (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (k + 1)) +> W) := by
        intro W
        have hk : k + 3 = 2 + (k + 1) := by omega
        rw [hk, list_pow_add, listblank_append_right_assoc]; rfl
      rw [hpow1] at h2
      have h3 :=
        step_B1_k4_mid ((([1] : List (Fin 2)) ^ (k + 1)) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft
            L_base)) (encRight [])
      have h4 :=
        d_walk_left (k + 1) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin
          2) >> encLeft L_base)
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight [])
      have h5 :=
        step_B1_k4_end (encLeft L_base) ((([1] : List (Fin 2)) ^ (k + 1)) +>
          ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight []))
      have hendL : (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L_base = encLeft ((0,
        1) :: L_base) := rfl
      have hendR : ((([1] : List (Fin 2)) ^ (k + 1)) +>
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight [])) =
          encRight ((k + 1, 0) :: [(1, 0)]) := by
        rw [← one_pow_cons_encRight (k + 1) 0 [(1, 0)], encRight_succ 0 0 [], encRight_zero 0 [],
          encRight_nil, zero_cons_default]
      rw [hendR] at h4
      rw [hendL, hendR] at h5
      have h15 : (⟨some B,
        ⟨1, encLeft L_base,
          (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List
            (Fin 2)) ^ (k + 3)) +>
              ((0 : Fin 2) >> encRight []))⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
          ⟨some B,
            ⟨1, encLeft ((0, 1) :: L_base), (0 : Fin 2) >> encRight ((k + 1, 0) :: [(1, 0)])⟩⟩ :=
        stepPlus_trans (stepPlus_stepStar_stepPlus h1 h2) (stepPlus_trans
          (stepPlus_stepStar_stepPlus h3 h4) h5)
      obtain ⟨m', L', R_out, h6, hinv⟩ := close_B1_pos_safe ((0, 1) :: L_base) k [(1, 0)]
      exact ⟨m', L', R_out, stepPlus_trans h15 h6,
        fun hL => hinv (noNonBottomSepZero_cons_of_ne (by decide) hL)⟩
  | cons hd R'' ih =>
    rcases hd with ⟨d2, bR2⟩
    intro L_base d bR
    rcases d with _ | _ | _ | k
    · refine ⟨.C, L_base, (d2 + 6, bR2) :: R'', ?_, fun h => h⟩
      dsimp only [evalStackCfg]; unfold cfg_C
      rw [encRight_zero 0 ((1, bR) :: (d2, bR2) :: R''), encRight_succ 0 bR ((d2, bR2) :: R''),
        encRight_zero bR ((d2, bR2) :: R''),
        encRight_succ (d2 + 5) bR2 R'', encRight_succ (d2 + 4) bR2 R'',
          encRight_succ (d2 + 3) bR2 R'',
        encRight_succ (d2 + 2) bR2 R'', encRight_succ (d2 + 1) bR2 R'', encRight_succ d2 bR2 R'']
      execute 14
    · refine ⟨.B, (0, 3) :: L_base, (d2 + 2, bR2) :: R'', ?_, noNonBottomSepZero_cons_of_ne
        (by decide)⟩
      dsimp only [evalStackCfg]; unfold cfg_B
      rw [encRight_zero 0 ((2, bR) :: (d2, bR2) :: R''), encRight_succ 1 bR ((d2, bR2) :: R''),
        encRight_succ 0 bR ((d2, bR2) :: R''), encRight_zero bR ((d2, bR2) :: R''),
        encLeft_zero_3 L_base, encRight_succ (d2 + 1) bR2 R'', encRight_succ d2 bR2 R'']
      execute 15
    · have h21 : (⟨some B,
        ⟨1, encLeft L_base,
          (0 : Fin 2) >> encRight ((0, 0) :: (3, bR) :: (d2,
            bR2) :: R'')⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
          ⟨some B,
            ⟨1, encLeft ((0, 1) :: L_base),
              (0 : Fin 2) >> encRight ((0, 0) :: (d2 + 2, bR2) :: R'')⟩⟩ := by
        rw [encRight_zero 0 ((3, bR) :: (d2, bR2) :: R''), encRight_succ 2 bR ((d2, bR2) :: R''),
          encRight_succ 1 bR ((d2, bR2) :: R''),
          encRight_succ 0 bR ((d2, bR2) :: R''), encRight_zero bR ((d2, bR2) :: R''),
          encLeft_zero_1 L_base, encRight_zero 0 ((d2 + 2, bR2) :: R''),
          encRight_succ (d2 + 1) bR2 R'', encRight_succ d2 bR2 R'']
        execute 21
      obtain ⟨m', L', R_out, hrest, hinv⟩ := ih ((0, 1) :: L_base) (d2 + 1) bR2
      exact ⟨m', L', R_out, stepPlus_trans h21 hrest,
        fun hL => hinv (noNonBottomSepZero_cons_of_ne (by decide) hL)⟩
    · let R' := (d2, bR2) :: R''
      have hstart : (0 : Fin 2) >> encRight ((0, 0) :: (k + 4, bR) :: R') =
          (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List
            (Fin 2)) ^ (k + 3)) +> ((0 : Fin 2) >> encRight R')) := by
        rw [encRight_zero 0 ((k + 4, bR) :: R'), encRight_succ (k + 3) bR R',
          encRight_pow (k + 3) bR R']
      rw [hstart]
      have h1 :=
        step_B1_k4_start (encLeft L_base) ((([1] : List (Fin 2)) ^ (k + 3)) +>
          ((0 : Fin 2) >> encRight R'))
      have h2 :=
        b_shift_right (k + 3) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin
          2) >> encLeft L_base) ((0 : Fin 2) >> encRight R')
      have hpow1 : ∀ W : ListBlank (Fin 2),
        ((([1] : List (Fin 2)) ^ (k + 3)) +>
          W) = (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (k + 1)) +> W) := by
        intro W
        have hk : k + 3 = 2 + (k + 1) := by omega
        rw [hk, list_pow_add, listblank_append_right_assoc]; rfl
      rw [hpow1] at h2
      have h3 :=
        step_B1_k4_mid ((([1] : List (Fin 2)) ^ (k + 1)) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft
            L_base)) (encRight R')
      have h4 :=
        d_walk_left (k + 1) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin
          2) >> encLeft L_base)
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R')
      have h5 :=
        step_B1_k4_end (encLeft L_base) ((([1] : List (Fin 2)) ^ (k + 1)) +>
          ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R'))
      have hendL : (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L_base = encLeft ((0,
        1) :: L_base) := rfl
      have hendR : ((([1] : List (Fin 2)) ^ (k + 1)) +>
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R')) =
          encRight ((k + 1, 0) :: (d2 + 2, bR2) :: R'') := by
        change ((([1] : List (Fin 2)) ^ (k + 1)) +>
          ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight ((d2,
            bR2) :: R''))) =
          encRight ((k + 1, 0) :: (d2 + 2, bR2) :: R'')
        rw [← encRight_succ d2 bR2 R'', ← encRight_succ (d2 + 1) bR2 R'']
        exact one_pow_cons_encRight (k + 1) 0 ((d2 + 2, bR2) :: R'')
      rw [hendR] at h4
      rw [hendL, hendR] at h5
      have h15 : (⟨some B,
        ⟨1, encLeft L_base,
          (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List
            (Fin 2)) ^ (k + 3)) +>
              ((0 : Fin 2) >> encRight R'))⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
          ⟨some B,
            ⟨1, encLeft ((0, 1) :: L_base),
              (0 : Fin 2) >> encRight ((k + 1, 0) :: (d2 + 2, bR2) :: R'')⟩⟩ :=
        stepPlus_trans (stepPlus_stepStar_stepPlus h1 h2) (stepPlus_trans
          (stepPlus_stepStar_stepPlus h3 h4) h5)
      obtain
        ⟨m', L', R_out, h6, hinv⟩ := close_B1_pos_safe ((0, 1) :: L_base) k ((d2 + 2, bR2) :: R'')
      exact ⟨m', L', R_out, stepPlus_trans h15 h6,
        fun hL => hinv (noNonBottomSepZero_cons_of_ne (by decide) hL)⟩

/-- `close_B1` is 100% halt-free and preserves `NoNonBottomSepZero`. -/
private theorem close_B1_safe (L_base : List (ℕ × ℕ)) (a_top : ℕ) (R_rest : List (ℕ × ℕ))
    (hR : a_top = 0 → ValidRRest R_rest) :
    ∃ m' L' R_out,
      ((⟨some B,
        ⟨1, encLeft L_base, (0 : Fin 2) >> encRight ((a_top, 0) :: R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6))
        [target_tm]⊢⁺ evalStackCfg m' L' R_out) ∧
      (NoNonBottomSepZero L_base → NoNonBottomSepZero L') := by
  rcases a_top with _ | a
  · rcases hR rfl with rfl | ⟨d, bR, R', rfl⟩
    · refine ⟨.C, L_base, [(6, 0)], ?_, fun h => h⟩
      dsimp only [evalStackCfg]; unfold cfg_C
      rw [encRight_zero 0 [(0, 0)], encRight_zero 0 [],
        encRight_succ 5 0 [], encRight_succ 4 0 [], encRight_succ 3 0 [],
        encRight_succ 2 0 [], encRight_succ 1 0 [], encRight_succ 0 0 [], encRight_zero 0 []]
      execute 14
    · exact close_B1_zero_cons_safe R' L_base d bR
  · exact close_B1_pos_safe L_base a R_rest

/-- Whenever `NoNonBottomSepZero ((0, b) :: L')` holds (so `b % 4 ≠ 0` on every non-bottom element),
 the `D`-sweep `close_D` is 100% halt-free and always returns to `IsInStackSystem` in `⊢⁺`. -/
private theorem close_D_safe_of_noNonBottomSepZero (L' : List (ℕ × ℕ)) :
    ∀ (b a_top : ℕ) (R_rest : List (ℕ × ℕ)),
      (a_top = 0 → ValidRRest R_rest) →
      (L' ≠ [] → b % 4 ≠ 0) →
      NoNonBottomSepZero L' →
      ∃ m' L_out R_out,
        ((⟨some D,
          ⟨0, ((([0] : List (Fin 2)) ^ (b % 4)) +> encLeft L'),
            encRight ((a_top, 0) :: R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6))
          [target_tm]⊢⁺ evalStackCfg m' L_out R_out) := by
  induction L' with
  | nil =>
    intro b a_top R_rest hR _ _
    rw [encLeft_nil, zero_pow_append_default]
    have h1 : (⟨some D,
      ⟨0, (default : ListBlank (Fin 2)),
        encRight ((a_top, 0) :: R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
        ⟨some B, ⟨1, encLeft [(0, 0)], (0 : Fin 2) >> encRight ((a_top, 0) :: R_rest)⟩⟩ := by
      rw [encLeft_zero_nil 0]
      execute 3
    obtain ⟨m', L_out, R_out, h2, _⟩ := close_B1_safe [(0, 0)] a_top R_rest hR
    exact ⟨m', L_out, R_out, stepPlus_trans h1 h2⟩
  | cons hd L'' ih =>
    rcases hd with ⟨a2, b2⟩
    intro b a_top R_rest hR hb_ne hL'
    have hb0 : b % 4 ≠ 0 := hb_ne (List.cons_ne_nil (a2, b2) L'')
    obtain ⟨hb2, hL''⟩ := noNonBottomSepZero_cons_iff.mp hL'
    rcases mod4_cases b with hb | hb | hb | hb
    · exact False.elim (hb0 hb)
    · rw [hb]
      have hL : ((([0] : List (Fin 2)) ^ 1) +> encLeft ((a2, b2) :: L'')) =
          (0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a2) +>
            ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b2 % 4)) +> encLeft L''))) := by
        rw [encLeft_pow a2 b2 L'']; rfl
      rw [hL]
      have h1 :=
        step_D_k1_start ((([1] : List (Fin 2)) ^ a2) +>
          ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b2 % 4)) +> encLeft L'')))
        (encRight ((a_top, 0) :: R_rest))
      have h2 := d_walk_left a2 ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b2 % 4)) +> encLeft L''))
        ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight ((a_top, 0) :: R_rest))
      have hR_new : ((([1] : List (Fin 2)) ^ a2) +>
        ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight ((a_top, 0) :: R_rest))) =
          encRight ((a2 + 1, 0) :: (a_top, 0) :: R_rest) := by
        rw [one_pow_append_one_cons, one_pow_cons_encRight a2 0 ((a_top, 0) :: R_rest),
          ← encRight_succ]
      rw [hR_new, left_cfg_cons] at h2
      have h12 : (⟨some D,
        ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a2) +>
          ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b2 % 4)) +> encLeft L''))),
            encRight ((a_top, 0) :: R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
          ⟨some D,
            ⟨0, ((([0] : List (Fin 2)) ^ (b2 % 4)) +> encLeft L''),
              encRight ((a2 + 1, 0) :: (a_top, 0) :: R_rest)⟩⟩ :=
        stepPlus_stepStar_stepPlus h1 h2
      obtain ⟨m', L_out, R_out, h3⟩ := ih b2 (a2 + 1) ((a_top, 0) :: R_rest) (fun h => by
        omega) hb2 hL''
      exact ⟨m', L_out, R_out, stepPlus_trans h12 h3⟩
    · rw [hb]
      have hL : ((([0] : List (Fin 2)) ^ 2) +> encLeft ((a2, b2) :: L'')) =
          (0 : Fin 2) >> (0 : Fin 2) >> encLeft ((a2, b2) :: L'') := rfl
      rw [hL]
      have h1 := step_D_turnaround (encLeft ((a2, b2) :: L'')) (encRight ((a_top, 0) :: R_rest))
      rw [← encLeft_succ a2 b2 L''] at h1
      obtain ⟨m', L_out, R_out, h2, _⟩ := close_B1_safe ((a2 + 1, b2) :: L'') a_top R_rest hR
      exact ⟨m', L_out, R_out, stepPlus_trans h1 h2⟩
    · rw [hb]
      have hL : ((([0] : List (Fin 2)) ^ 3) +> encLeft ((a2, b2) :: L'')) =
          (0 : Fin 2) >> (0 : Fin 2) >> ((0 : Fin 2) >> encLeft ((a2, b2) :: L'')) := rfl
      rw [hL]
      have h1 := step_D_turnaround ((0 : Fin 2) >> encLeft ((a2, b2) :: L'')) (encRight ((a_top,
        0) :: R_rest))
      have hL0 : (1 : Fin 2) >> (0 : Fin 2) >> encLeft ((a2, b2) :: L'') = encLeft ((0, 0) :: (a2,
        b2) :: L'') := rfl
      rw [hL0] at h1
      obtain ⟨m', L_out, R_out, h2, _⟩ := close_B1_safe ((0, 0) :: (a2, b2) :: L'') a_top R_rest hR
      exact ⟨m', L_out, R_out, stepPlus_trans h1 h2⟩

/-- Mode `.C` Non-Halting Theorem under `NoNonBottomSepZero L`:
 every configuration `cfg_C L R` satisfying `NoNonBottomSepZero L` transitions in `⊢⁺`
 to another `IsInStackSystem` configuration without ever halting. -/
private theorem mode_C_nonhalting_of_noNonBottomSepZero (L R : List (ℕ × ℕ))
    (hL : NoNonBottomSepZero L) :
    ∃ m' L' R', (cfg_C L R) [target_tm]⊢⁺ evalStackCfg m' L' R' := by
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · refine ⟨.C, [], bumpHead R, ?_⟩
    dsimp only [evalStackCfg]; unfold cfg_C
    rw [← one_cons_encRight]
    execute 1
  · rcases L' with _ | ⟨⟨a2, b2⟩, L''⟩
    · refine ⟨.B, [(0, 0)], bumpHead R, ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_C cfg_B
      rw [encLeft_zero_nil b, encLeft_zero_nil 0, ← one_cons_encRight]
      execute 3
    · rcases mod4_cases b with hb | hb | hb | hb
      · refine ⟨.B, (a2 + 1, b2) :: L'', bumpHead R, ?_⟩
        dsimp only [evalStackCfg]; unfold cfg_C cfg_B
        rw [encLeft_zero b ((a2, b2) :: L''), hb, encLeft_succ a2 b2 L'', encLeft_pow a2 b2 L'',
          ← one_cons_encRight]
        execute 3
      · refine ⟨.B, (0, 0) :: (a2, b2) :: L'', bumpHead R, ?_⟩
        dsimp only [evalStackCfg]; unfold cfg_C cfg_B
        rw [encLeft_zero b ((a2, b2) :: L''), hb, encLeft_zero_0 ((a2, b2) :: L''),
          ← one_cons_encRight]
        execute 3
      · refine ⟨.B, (0, 1) :: (a2, b2) :: L'', bumpHead R, ?_⟩
        dsimp only [evalStackCfg]; unfold cfg_C cfg_B
        rw [encLeft_zero b ((a2, b2) :: L''), hb, encLeft_zero_1 ((a2, b2) :: L''),
          ← one_cons_encRight]
        execute 3
      · refine ⟨.B, (0, 2) :: (a2, b2) :: L'', bumpHead R, ?_⟩
        dsimp only [evalStackCfg]; unfold cfg_C cfg_B
        rw [encLeft_zero b ((a2, b2) :: L''), hb, encLeft_zero_2 ((a2, b2) :: L''),
          ← one_cons_encRight]
        execute 3
  · obtain ⟨hb, hL'⟩ := noNonBottomSepZero_cons_iff.mp hL
    have hL_enc : encLeft ((a + 1, b) :: L') =
        (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a) +>
          ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b % 4)) +> encLeft L'))) := by
      rw [encLeft_succ a b L', encLeft_pow a b L']
    unfold cfg_C
    rw [hL_enc]
    have h1 :=
      step_C_succ_start ((([1] : List (Fin 2)) ^ a) +>
        ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b % 4)) +> encLeft L'))) (encRight R)
    have h2 :=
      d_walk_left a ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b % 4)) +>
        encLeft L')) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight R)
    have hR : ((([1] : List (Fin 2)) ^ a) +>
      ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight R)) =
        encRight ((a, 0) :: bumpHead R) := by
      rw [one_cons_encRight R]
      exact one_pow_cons_encRight a 0 (bumpHead R)
    rw [hR, left_cfg_cons] at h2
    have h12 : (⟨some C,
      ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a) +>
        ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b % 4)) +> encLeft L'))),
          encRight R⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
        ⟨some D,
          ⟨0, ((([0] : List (Fin 2)) ^ (b % 4)) +> encLeft L'), encRight ((a, 0) :: bumpHead R)⟩⟩ :=
      stepPlus_stepStar_stepPlus h1 h2
    obtain ⟨m', L', R', h3⟩ := close_D_safe_of_noNonBottomSepZero L' b a (bumpHead R)
      (fun _ => validRRest_bumpHead R) hb hL'
    exact ⟨m', L', R', stepPlus_trans h12 h3⟩

/-- Mod-3 Countdown Odometer Step in Mode `.C` (`b = 2` separator head):
 `cfg_C ((a + 4, 2) :: (c, b2) :: L) ((d, bR) :: R) ⊢⁺ cfg_C ((a + 1, 2) :: (c + 1,
   b2) :: L) ((d + 2, bR) :: R)`. -/
private theorem c_sep2_mod3_round_step (L R : List (ℕ × ℕ)) (a c b2 d bR : ℕ) :
    (cfg_C ((a + 4, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺
    (cfg_C ((a + 1, 2) :: (c + 1, b2) :: L) ((d + 2, bR) :: R)) := by
  have h_to_D : (cfg_C ((a + 4, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺
      (⟨some D, ⟨0, ((([0] : List (Fin 2)) ^ 2) +> encLeft ((c, b2) :: L)),
        encRight ((a + 3, 0) :: (d + 1, bR) :: R)⟩⟩ : Cfg (Fin 2) (Fin 6)) := by
    have hL_enc : encLeft ((a + 3 + 1, 2) :: (c, b2) :: L) =
        (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (a + 3)) +>
          ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ 2) +> encLeft ((c, b2) :: L)))) := by
      rw [encLeft_succ (a + 3) 2 ((c, b2) :: L), encLeft_pow (a + 3) 2 ((c, b2) :: L)]
    unfold cfg_C
    rw [hL_enc]
    have h1 := step_C_succ_start
      ((([1] : List (Fin 2)) ^ (a + 3)) +>
        ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ 2) +> encLeft ((c, b2) :: L))))
      (encRight ((d, bR) :: R))
    have h2 := d_walk_left (a + 3)
      ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ 2) +> encLeft ((c, b2) :: L)))
      ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight ((d, bR) :: R))
    have hR : ((([1] : List (Fin 2)) ^ (a + 3)) +>
      ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight ((d, bR) :: R))) =
        encRight ((a + 3, 0) :: (d + 1, bR) :: R) := by
      rw [← encRight_succ d bR R]
      exact one_pow_cons_encRight (a + 3) 0 ((d + 1, bR) :: R)
    rw [hR, left_cfg_cons] at h2
    exact stepPlus_stepStar_stepPlus h1 h2
  have h_turn : (⟨some D, ⟨0, ((([0] : List (Fin 2)) ^ 2) +> encLeft ((c, b2) :: L)),
      encRight ((a + 3, 0) :: (d + 1, bR) :: R)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      ⟨some B,
        ⟨1, encLeft ((c + 1, b2) :: L),
          (0 : Fin 2) >> encRight ((a + 3, 0) :: (d + 1, bR) :: R)⟩⟩ := by
    have h1 := step_D_turnaround (encLeft ((c, b2) :: L)) (encRight ((a + 3, 0) :: (d + 1,
      bR) :: R))
    rw [← encLeft_succ c b2 L] at h1
    exact h1
  have h_b1 : (⟨some B, ⟨1, encLeft ((c + 1, b2) :: L),
      (0 : Fin 2) >> encRight ((a + 3, 0) :: (d + 1,
        bR) :: R)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      (cfg_B ((0, 2) :: (c + 1, b2) :: L) ((a, 0) :: (d + 1, bR) :: R)) := by
    unfold cfg_B
    rw [encRight_succ (a + 2) 0 ((d + 1, bR) :: R), encRight_succ (a + 1) 0 ((d + 1, bR) :: R),
      encRight_succ a 0 ((d + 1, bR) :: R), encLeft_zero_2 ((c + 1, b2) :: L)]
    execute 8
  have h_drain : (cfg_B ((0, 2) :: (c + 1, b2) :: L) ((a, 0) :: (d + 1, bR) :: R)) [target_tm]⊢⁺
      (cfg_C ((a + 1, 2) :: (c + 1, b2) :: L) ((d + 2, bR) :: R)) := by
    simpa [Nat.zero_add] using b_drain_to_C_cons ((c + 1, b2) :: L) R 0 2 a 0 (d + 1) bR
  exact stepPlus_trans (stepPlus_trans h_to_D h_turn) (stepPlus_trans h_b1 h_drain)

/-- Multi-Round Mod-3 Countdown Odometer Loop in Mode `.C` (`b = 2` separator head):
 `cfg_C ((a + 1 + 3 * n, 2) :: (c, b2) :: L) ((d, bR) :: R) ⊢* cfg_C ((a + 1, 2) :: (c + n,
   b2) :: L) ((d + 2 * n, bR) :: R)`. -/
private theorem c_sep2_mod3_round_loop (L R : List (ℕ × ℕ)) (a c b2 d bR n : ℕ) :
    (cfg_C ((a + 1 + 3 * n, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢*
    (cfg_C ((a + 1, 2) :: (c + n, b2) :: L) ((d + 2 * n, bR) :: R)) := by
  induction n generalizing c d with
  | zero =>
    exact ⟨0, rfl⟩
  | succ n ih =>
    have ha : a + 1 + 3 * (n + 1) = (a + 3 * n) + 4 := by omega
    have ha2 : a + 3 * n + 1 = a + 1 + 3 * n := by omega
    have hc : c + (n + 1) = (c + 1) + n := by omega
    have hd : d + 2 * (n + 1) = (d + 2) + 2 * n := by omega
    rw [ha, hc, hd]
    have h_step := c_sep2_mod3_round_step L R (a + 3 * n) c b2 d bR
    rw [ha2] at h_step
    exact stepStar_trans (stepPlus_stepStar h_step) (ih (c + 1) (d + 2))

private theorem audit_stack_nonempty : ∃ cfg, IsInStackSystem cfg :=
  ⟨cfg_B [(0, 0)] [], .B, [(0, 0)], [], rfl⟩

private theorem audit_init_neq_cfg0 : (init ([] : List (Fin 2))) ≠ cfg_B [(0, 0)] [] := by
  intro h
  have hq : (init ([] : List (Fin 2))).q = (cfg_B [(0, 0)] []).q :=
    congrArg Cfg.q h
  revert hq; decide

-- ============================================================================
-- Section 7B: ValidStack341, SafeStack341 Shield & Halting Counterexamples
-- ============================================================================

private def normStackL4_341 (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.map (fun p => (p.1, p.2 % 4))

private def normStackR1_341 (R : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  R.map (fun p => (p.1, 0))

private theorem encLeft_normStackL4_341 (L : List (ℕ × ℕ)) :
    encLeft (normStackL4_341 L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    change encLeft ((a, b % 4) :: normStackL4_341 L') = encLeft ((a, b) :: L')
    simp only [encLeft_cons, Nat.mod_mod, ih]

private theorem encRight_normStackR1_341 (R : List (ℕ × ℕ)) :
    encRight (normStackR1_341 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    change encRight ((d, 0) :: normStackR1_341 R') = encRight ((d, b) :: R')
    simp only [encRight_cons, Nat.mod_one, ih]

private theorem evalStackCfg_norm341 (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m (normStackL4_341 L) (normStackR1_341 R) = evalStackCfg m L R := by
  cases m <;> simp [evalStackCfg, cfg_B, cfg_C, encLeft_normStackL4_341, encRight_normStackR1_341]

/-- Canonical separator stack invariant (`bL < 4`, `bR = 0`) for `IsInStackSystem`. -/
private def ValidStack341 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, (∀ p ∈ L, p.2 < 4) ∧ (∀ p ∈ R, p.2 = 0) ∧ cfg = evalStackCfg m L R

private theorem validStack341_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack341 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, _, _, rfl⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_to_validStack341 (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem
  cfg) :
    ValidStack341 cfg := by
  rcases h with ⟨m, L, R, rfl⟩
  refine ⟨m, normStackL4_341 L, normStackR1_341 R, ?_, ?_, (evalStackCfg_norm341 m L R).symm⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
    exact Nat.mod_lt q.2 (by decide)
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
    rfl

private theorem init_reaches_validStack341 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack341 cfg₀ := by
  obtain ⟨m_g, L_g, R_g, hstep, _, _⟩ := init_reaches_stack_system
  exact ⟨evalStackCfg m_g L_g R_g, hstep,
    isInStackSystem_to_validStack341 (evalStackCfg m_g L_g R_g) ⟨m_g, L_g, R_g, rfl⟩⟩

private theorem validStack341_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack341 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack341 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hstep, hsys | hhalt⟩ := stack_system_closed cfg (validStack341_subset cfg h)
  · exact ⟨cfg', hstep, Or.inl (isInStackSystem_to_validStack341 cfg' hsys)⟩
  · exact ⟨cfg', hstep, Or.inr hhalt⟩

/-- Safe non-halting configuration subset satisfying `Inv341` (`NoNonBottomSepZero L` in `.C`). -/
private def SafeStack341 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R ∧ Inv341 m L R

/-- Every configuration in `SafeStack341` steps in `⊢⁺` to `ValidStack341` without halting. -/
private theorem safeStack341_steps_to_validStack341 (cfg : Cfg (Fin 2) (Fin 6)) (h : SafeStack341
  cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ ValidStack341 cfg' := by
  rcases h with ⟨m, L, R, rfl, _, hsep, _⟩
  cases m with
  | B =>
    obtain ⟨m', L', R', hstep, _⟩ := mode_B_nonhalting L R
    exact ⟨evalStackCfg m' L' R', hstep, isInStackSystem_to_validStack341 _ ⟨m', L', R', rfl⟩⟩
  | C =>
    obtain ⟨m', L', R', hstep⟩ := mode_C_nonhalting_of_noNonBottomSepZero L R hsep
    exact ⟨evalStackCfg m' L' R', hstep, isInStackSystem_to_validStack341 _ ⟨m', L', R', rfl⟩⟩

/-- Constructive halting counterexample in `ValidStack341`: `cfg_C ((1, 0) :: (a2, b2) :: L'') R`
 (violating `NoNonBottomSepZero`) halts in 4 steps via `step_C_succ_start` and `close_D` at `b % 4
   = 0`. -/
private theorem counterexample_validStack341_C_one_s0_cons_halts (a2 b2 : ℕ) (L'' R : List (ℕ × ℕ))
  :
    ValidStack341 (cfg_C ((1, 0) :: (a2, b2) :: L'') R) ∧
    ∃ cfg', ((cfg_C ((1, 0) :: (a2, b2) :: L'') R) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  have h1 : (cfg_C ((1, 0) :: (a2, b2) :: L'') R) [target_tm]⊢⁺
            ⟨some D, ⟨0, encLeft ((a2, b2) :: L''), encRight ((0, 0) :: bumpHead R)⟩⟩ := by
    unfold cfg_C
    rw [encLeft_succ 0 0 ((a2, b2) :: L''), encLeft_zero_0 ((a2, b2) :: L''),
        encRight_zero 0 (bumpHead R), ← one_cons_encRight R]
    execute 3
  have h2 : (⟨some D,
    ⟨0, encLeft ((a2, b2) :: L''), encRight ((0, 0) :: bumpHead R)⟩⟩ : Cfg (Fin 2) (Fin 6))
            [target_tm]⊢⁺
            ⟨some E,
              ⟨1, ((([1] : List (Fin 2)) ^ a2) +>
                ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b2 % 4)) +> encLeft L''))),
              (0 : Fin 2) >> encRight ((0, 0) :: bumpHead R)⟩⟩ := by
    rw [encLeft_pow a2 b2 L'']
    execute 1
  exact ⟨isInStackSystem_to_validStack341 _ ⟨.C, (1, 0) :: (a2, b2) :: L'', R, rfl⟩,
    _, stepPlus_trans h1 h2, rfl⟩

/-- Constructive 3-macro-step halting preimage starting inside `SafeStack341` (`Inv341`):
 `cfg_C [(0, 1), (1, 1)] [(0, 0)]` satisfies `Inv341`, steps in 3 steps to
 `cfg_B [(0, 0), (1, 1)] [(1, 0)]` (escaping `NoNonBottomSepZero`), then drains to
 `cfg_C [(2, 0), (1, 1)] [(0, 0)]`, and halts in 5 steps. -/
private theorem counterexample_safeStack341_escapes_and_halts :
    SafeStack341 (cfg_C [(0, 1), (1, 1)] [(0, 0)]) ∧
    ValidStack341 (cfg_C [(0, 1), (1, 1)] [(0, 0)]) ∧
    ∃ cfg', ((cfg_C [(0, 1), (1, 1)] [(0, 0)]) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  have h_safe : SafeStack341 (cfg_C [(0, 1), (1, 1)] [(0, 0)]) :=
    ⟨.C, [(0, 1), (1, 1)], [(0, 0)], rfl,
      List.cons_ne_nil _ _,
      NoNonBottomSepZero.cons (by decide) (NoNonBottomSepZero.singleton (1, 1)),
      fun _ => List.cons_ne_nil _ _⟩
  have h1 : (cfg_C [(0, 1), (1, 1)] [(0, 0)]) [target_tm]⊢⁺ cfg_B [(0, 0), (1, 1)] [(1, 0)] := by
    unfold cfg_C cfg_B
    rw [encLeft_zero_1 [(1, 1)], encLeft_zero_0 [(1, 1)], encRight_succ 0 0 []]
    execute 3
  have h2 : (cfg_B [(0, 0), (1, 1)] [(1, 0)]) [target_tm]⊢⁺ cfg_C [(2, 0), (1, 1)] [(0, 0)] :=
    b_drain_to_C_empty [(1, 1)] 0 0 1 0
  have h3 : (cfg_C [(2, 0), (1, 1)] [(0, 0)]) [target_tm]⊢⁺
            ⟨some D, ⟨0, encLeft [(1, 1)], encRight ((1, 0) :: [(1, 0)])⟩⟩ := by
    unfold cfg_C
    rw [encLeft_succ 1 0 [(1, 1)], encLeft_succ 0 0 [(1, 1)], encLeft_zero_0 [(1, 1)],
        encRight_succ 0 0 [(1, 0)], encRight_zero 0 [(1, 0)], encRight_succ 0 0 []]
    execute 4
  have h4 : (⟨some D, ⟨0, encLeft [(1, 1)], encRight ((1, 0) :: [(1, 0)])⟩⟩ : Cfg (Fin 2) (Fin 6))
            [target_tm]⊢⁺
            ⟨some E,
              ⟨1, ((([1] : List (Fin 2)) ^ 1) +>
                ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (1 % 4)) +> encLeft []))),
              (0 : Fin 2) >> encRight ((1, 0) :: [(1, 0)])⟩⟩ := by
    rw [encLeft_pow 1 1 []]
    execute 1
  exact ⟨h_safe, isInStackSystem_to_validStack341 _ ⟨.C, [(0, 1), (1, 1)], [(0, 0)], rfl⟩,
    _, stepPlus_trans (stepPlus_trans h1 h2) (stepPlus_trans h3 h4), rfl⟩

-- ============================================================================
-- Section 7C: Complete Mod-3 Odometer Exits (`b = 2`), `b = 3` Transition,
-- and `IsNotHalt` Invariant Reduction
-- ============================================================================

/-- Common entry from `cfg_C ((a + 1, 2) :: (c, b2) :: L) ((d, bR) :: R)` into `B1` after
 walking across `1^{a+2}` and bouncing off the `000` (`b = 2`) separator:
 reaches `⟨some B,
   ⟨1, encLeft ((c + 1, b2) :: L), (0 : Fin 2) >> encRight ((a, 0) :: (d + 1, bR) :: R)⟩⟩`. -/
private theorem c_sep2_succ_to_B1 (L R : List (ℕ × ℕ)) (a c b2 d bR : ℕ) :
    (cfg_C ((a + 1, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺
      (⟨some B, ⟨1, encLeft ((c + 1, b2) :: L),
        (0 : Fin 2) >> encRight ((a, 0) :: (d + 1, bR) :: R)⟩⟩ : Cfg (Fin 2) (Fin 6)) := by
  have h_to_D : (cfg_C ((a + 1, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺
      (⟨some D, ⟨0, ((([0] : List (Fin 2)) ^ 2) +> encLeft ((c, b2) :: L)),
        encRight ((a, 0) :: (d + 1, bR) :: R)⟩⟩ : Cfg (Fin 2) (Fin 6)) := by
    have hL_enc : encLeft ((a + 1, 2) :: (c, b2) :: L) =
        (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a) +>
          ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ 2) +> encLeft ((c, b2) :: L)))) := by
      rw [encLeft_succ a 2 ((c, b2) :: L), encLeft_pow a 2 ((c, b2) :: L)]
    unfold cfg_C
    rw [hL_enc]
    have h1 := step_C_succ_start
      ((([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ 2) +> encLeft ((c,
        b2) :: L))))
      (encRight ((d, bR) :: R))
    have h2 := d_walk_left a
      ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ 2) +> encLeft ((c, b2) :: L)))
      ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight ((d, bR) :: R))
    have hR : ((([1] : List (Fin 2)) ^ a) +>
      ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight ((d, bR) :: R))) =
        encRight ((a, 0) :: (d + 1, bR) :: R) := by
      rw [← encRight_succ d bR R]
      exact one_pow_cons_encRight a 0 ((d + 1, bR) :: R)
    rw [hR, left_cfg_cons] at h2
    exact stepPlus_stepStar_stepPlus h1 h2
  have h_turn : (⟨some D, ⟨0, ((([0] : List (Fin 2)) ^ 2) +> encLeft ((c, b2) :: L)),
      encRight ((a, 0) :: (d + 1, bR) :: R)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      ⟨some B,
        ⟨1, encLeft ((c + 1, b2) :: L), (0 : Fin 2) >> encRight ((a, 0) :: (d + 1, bR) :: R)⟩⟩ := by
    have h1 := step_D_turnaround (encLeft ((c, b2) :: L)) (encRight ((a, 0) :: (d + 1, bR) :: R))
    rw [← encLeft_succ c b2 L] at h1
    exact h1
  exact stepPlus_trans h_to_D h_turn

/-- Terminal exit for `a = 2` (`a ≡ 2 (mod 3)`) in Mode `.C` (`b = 2`):
 pops the `(2, 2)` head segment, increments `c` by `1`, and increments `d` by `5`. -/
private theorem c_sep2_exit_two_step (L R : List (ℕ × ℕ)) (c b2 d bR : ℕ) :
    (cfg_C ((2, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺
      (cfg_C ((c + 1, b2) :: L) ((d + 5, bR) :: R)) := by
  have h1 := c_sep2_succ_to_B1 L R 1 c b2 d bR
  have h2 : (⟨some B, ⟨1, encLeft ((c + 1, b2) :: L),
      (0 : Fin 2) >> encRight ((1, 0) :: (d + 1, bR) :: R)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      (cfg_C ((c + 1, b2) :: L) ((d + 5, bR) :: R)) := by
    unfold cfg_C
    rw [encRight_succ 0 0 ((d + 1, bR) :: R), encRight_zero 0 ((d + 1, bR) :: R),
      encRight_succ (d + 4) bR R, encRight_succ (d + 3) bR R,
      encRight_succ (d + 2) bR R, encRight_succ (d + 1) bR R]
    execute 10
  exact stepPlus_trans h1 h2

/-- Complete multi-round contraction for `a = 3 * n + 2` in Mode `.C` (`b = 2`):
 `cfg_C ((3 * n + 2, 2) :: (c, b2) :: L) ((d, bR) :: R) ⊢⁺ cfg_C ((c + n + 1,
   b2) :: L) ((d + 2 * n + 5, bR) :: R)`. -/
private theorem c_sep2_mod3_two_full (L R : List (ℕ × ℕ)) (c b2 d bR n : ℕ) :
    (cfg_C ((3 * n + 2, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺
      (cfg_C ((c + n + 1, b2) :: L) ((d + 2 * n + 5, bR) :: R)) := by
  have h_loop := c_sep2_mod3_round_loop L R 1 c b2 d bR n
  have ha : 1 + 1 + 3 * n = 3 * n + 2 := by omega
  rw [ha] at h_loop
  exact stepStar_stepPlus_stepPlus h_loop (c_sep2_exit_two_step L R (c + n) b2 (d + 2 * n) bR)

/-- Terminal exit for `a = 3` (`a ≡ 0 (mod 3)`, positive) in Mode `.C` (`b = 2`):
 reduces `(3, 2)` to `(0, 2)`, increments `c` by `1`, and increments `d` by `2`. -/
private theorem c_sep2_exit_three_step (L R : List (ℕ × ℕ)) (c b2 d bR : ℕ) :
    (cfg_C ((3, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺
      (cfg_C ((0, 2) :: (c + 1, b2) :: L) ((d + 2, bR) :: R)) := by
  have h1 := c_sep2_succ_to_B1 L R 2 c b2 d bR
  have h2 : (⟨some B, ⟨1, encLeft ((c + 1, b2) :: L),
      (0 : Fin 2) >> encRight ((2, 0) :: (d + 1, bR) :: R)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      (cfg_C ((0, 2) :: (c + 1, b2) :: L) ((d + 2, bR) :: R)) := by
    unfold cfg_C
    rw [encRight_succ 1 0 ((d + 1, bR) :: R), encRight_succ 0 0 ((d + 1, bR) :: R),
      encRight_zero 0 ((d + 1, bR) :: R), encLeft_zero_2 ((c + 1, b2) :: L),
      encRight_succ (d + 1) bR R]
    execute 10
  exact stepPlus_trans h1 h2

/-- Complete multi-round contraction for `a = 3 * n + 3` in Mode `.C` (`b = 2`):
 `cfg_C ((3 * n + 3, 2) :: (c, b2) :: L) ((d, bR) :: R) ⊢⁺ cfg_C ((0, 2) :: (c + n + 1,
   b2) :: L) ((d + 2 * n + 2, bR) :: R)`. -/
private theorem c_sep2_mod3_three_full (L R : List (ℕ × ℕ)) (c b2 d bR n : ℕ) :
    (cfg_C ((3 * n + 3, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺
      (cfg_C ((0, 2) :: (c + n + 1, b2) :: L) ((d + 2 * n + 2, bR) :: R)) := by
  have h_loop := c_sep2_mod3_round_loop L R 2 c b2 d bR n
  have ha : 2 + 1 + 3 * n = 3 * n + 3 := by omega
  rw [ha] at h_loop
  exact stepStar_stepPlus_stepPlus h_loop (c_sep2_exit_three_step L R (c + n) b2 (d + 2 * n) bR)

/-- Mode `.C` transition on a `b = 3` (`0000`) separator head `(a + 4, 3) :: (c, b2) :: L`:
 inserts `(0, 0)` below `(a + 1, 2)` and increments `d` by `2`. -/
private theorem c_sep3_step_ge4 (L R : List (ℕ × ℕ)) (a c b2 d bR : ℕ) :
    (cfg_C ((a + 4, 3) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺
      (cfg_C ((a + 1, 2) :: (0, 0) :: (c, b2) :: L) ((d + 2, bR) :: R)) := by
  have h_to_D : (cfg_C ((a + 4, 3) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺
      (⟨some D, ⟨0, ((([0] : List (Fin 2)) ^ 3) +> encLeft ((c, b2) :: L)),
        encRight ((a + 3, 0) :: (d + 1, bR) :: R)⟩⟩ : Cfg (Fin 2) (Fin 6)) := by
    have hL_enc : encLeft ((a + 3 + 1, 3) :: (c, b2) :: L) =
        (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (a + 3)) +>
          ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ 3) +> encLeft ((c, b2) :: L)))) := by
      rw [encLeft_succ (a + 3) 3 ((c, b2) :: L), encLeft_pow (a + 3) 3 ((c, b2) :: L)]
    unfold cfg_C
    rw [hL_enc]
    have h1 := step_C_succ_start
      ((([1] : List (Fin 2)) ^ (a + 3)) +>
        ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ 3) +> encLeft ((c, b2) :: L))))
      (encRight ((d, bR) :: R))
    have h2 := d_walk_left (a + 3)
      ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ 3) +> encLeft ((c, b2) :: L)))
      ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight ((d, bR) :: R))
    have hR : ((([1] : List (Fin 2)) ^ (a + 3)) +>
      ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight ((d, bR) :: R))) =
        encRight ((a + 3, 0) :: (d + 1, bR) :: R) := by
      rw [← encRight_succ d bR R]
      exact one_pow_cons_encRight (a + 3) 0 ((d + 1, bR) :: R)
    rw [hR, left_cfg_cons] at h2
    exact stepPlus_stepStar_stepPlus h1 h2
  have h_turn : (⟨some D, ⟨0, ((([0] : List (Fin 2)) ^ 3) +> encLeft ((c, b2) :: L)),
      encRight ((a + 3, 0) :: (d + 1, bR) :: R)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      ⟨some B, ⟨1, encLeft ((0, 0) :: (c, b2) :: L),
        (0 : Fin 2) >> encRight ((a + 3, 0) :: (d + 1, bR) :: R)⟩⟩ := by
    have hL : ((([0] : List (Fin 2)) ^ 3) +> encLeft ((c, b2) :: L)) =
        (0 : Fin 2) >> (0 : Fin 2) >> ((0 : Fin 2) >> encLeft ((c, b2) :: L)) := rfl
    rw [hL]
    have h1 := step_D_turnaround ((0 : Fin 2) >> encLeft ((c, b2) :: L))
      (encRight ((a + 3, 0) :: (d + 1, bR) :: R))
    have hL0 : (1 : Fin 2) >> (0 : Fin 2) >> encLeft ((c, b2) :: L) =
        encLeft ((0, 0) :: (c, b2) :: L) := rfl
    rw [hL0] at h1
    exact h1
  have h_b1 : (⟨some B, ⟨1, encLeft ((0, 0) :: (c, b2) :: L),
      (0 : Fin 2) >> encRight ((a + 3, 0) :: (d + 1,
        bR) :: R)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      (cfg_B ((0, 2) :: (0, 0) :: (c, b2) :: L) ((a, 0) :: (d + 1, bR) :: R)) := by
    unfold cfg_B
    rw [encRight_succ (a + 2) 0 ((d + 1, bR) :: R), encRight_succ (a + 1) 0 ((d + 1, bR) :: R),
      encRight_succ a 0 ((d + 1, bR) :: R), encLeft_zero_2 ((0, 0) :: (c, b2) :: L)]
    execute 8
  have h_drain : (cfg_B ((0, 2) :: (0, 0) :: (c, b2) :: L) ((a, 0) :: (d + 1,
    bR) :: R)) [target_tm]⊢⁺
      (cfg_C ((a + 1, 2) :: (0, 0) :: (c, b2) :: L) ((d + 2, bR) :: R)) := by
    simpa [Nat.zero_add] using b_drain_to_C_cons ((0, 0) :: (c, b2) :: L) R 0 2 a 0 (d + 1) bR
  exact stepPlus_trans (stepPlus_trans h_to_D h_turn) (stepPlus_trans h_b1 h_drain)

/-- Any `⊢⁺`-closed invariant `Inv` initialized at `cfg_B [(0, 0)] []` implies `IsNotHalt
  target_tm`. -/
private theorem is_not_halt_of_safeStack341_invariant (Inv : Cfg (Fin 2) (Fin 6) → Prop)
    (h0 : Inv (cfg_B [(0, 0)] []))
    (hstep : ∀ cfg, Inv cfg → ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ Inv cfg') :
    IsNotHalt target_tm := by
  have hinit : ((init []) [target_tm]⊢⁺ cfg_B [(0, 0)] []) := by
    unfold cfg_B
    rw [encLeft_zero_nil]
    execute 1
  exact IsNotHalt.of_reachesPlus_invariant (stepPlus_stepStar hinit) h0 hstep

/-- Terminal exit for `a = 1` (`a ≡ 1 (mod 3)`) in Mode `.C` (`b = 2`) at singleton right stack
`[(0, bR)]`:
 pops `(1, 2)`, increments `c` by `1`, and produces right stack `[(5, 0)]`. -/
private theorem c_sep2_exit_one_zero_nil_step (L : List (ℕ × ℕ)) (c b2 bR : ℕ) :
    (cfg_C ((1, 2) :: (c, b2) :: L) [(0, bR)]) [target_tm]⊢⁺
      (cfg_C ((c + 1, b2) :: L) [(5, 0)]) := by
  have h1 := c_sep2_succ_to_B1 L [] 0 c b2 0 bR
  have h2 : (⟨some B, ⟨1, encLeft ((c + 1, b2) :: L),
      (0 : Fin 2) >> encRight ((0, 0) :: [(1, bR)])⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      (cfg_C ((c + 1, b2) :: L) [(5, 0)]) := by
    unfold cfg_C
    rw [encRight_zero 0 [(1, bR)], encRight_succ 0 bR [], encRight_zero bR [],
      encRight_succ 4 0 [], encRight_succ 3 0 [], encRight_succ 2 0 [],
      encRight_succ 1 0 [], encRight_succ 0 0 [], encRight_zero 0 []]
    execute 14
  exact stepPlus_trans h1 h2

/-- Terminal exit for `a = 1` (`a ≡ 1 (mod 3)`) in Mode `.C` (`b = 2`) at `((0, bR) :: (d2, bR2) ::
R'')`:
 pops `(1, 2)` and `(0, bR)`, increments `c` by `1`, and increments `d2` by `6`. -/
private theorem c_sep2_exit_one_zero_cons_step (L R'' : List (ℕ × ℕ)) (c b2 bR d2 bR2 : ℕ) :
    (cfg_C ((1, 2) :: (c, b2) :: L) ((0, bR) :: (d2, bR2) :: R'')) [target_tm]⊢⁺
      (cfg_C ((c + 1, b2) :: L) ((d2 + 6, bR2) :: R'')) := by
  have h1 := c_sep2_succ_to_B1 L ((d2, bR2) :: R'') 0 c b2 0 bR
  have h2 : (⟨some B, ⟨1, encLeft ((c + 1, b2) :: L),
      (0 : Fin 2) >> encRight ((0, 0) :: (1, bR) :: (d2,
        bR2) :: R'')⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      (cfg_C ((c + 1, b2) :: L) ((d2 + 6, bR2) :: R'')) := by
    unfold cfg_C
    rw [encRight_zero 0 ((1, bR) :: (d2, bR2) :: R''), encRight_succ 0 bR ((d2, bR2) :: R''),
      encRight_zero bR ((d2, bR2) :: R''),
      encRight_succ (d2 + 5) bR2 R'', encRight_succ (d2 + 4) bR2 R'',
      encRight_succ (d2 + 3) bR2 R'', encRight_succ (d2 + 2) bR2 R'',
      encRight_succ (d2 + 1) bR2 R'', encRight_succ d2 bR2 R'']
    execute 14
  exact stepPlus_trans h1 h2

/-- Terminal exit for `a = 1` (`a ≡ 1 (mod 3)`) in Mode `.C` (`b = 2`) at singleton right stack
`[(1, bR)]`:
 transitions through `cfg_B ((0, 3) :: (c + 1, b2) :: L) [(1, 0)]` and drains into
 `cfg_C ((2, 3) :: (c + 1, b2) :: L) [(0, 0)]`. -/
private theorem c_sep2_exit_one_one_nil_step (L : List (ℕ × ℕ)) (c b2 bR : ℕ) :
    (cfg_C ((1, 2) :: (c, b2) :: L) [(1, bR)]) [target_tm]⊢⁺
      (cfg_C ((2, 3) :: (c + 1, b2) :: L) [(0, 0)]) := by
  have h1 := c_sep2_succ_to_B1 L [] 0 c b2 1 bR
  have h2 : (⟨some B, ⟨1, encLeft ((c + 1, b2) :: L),
      (0 : Fin 2) >> encRight ((0, 0) :: [(2, bR)])⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      (cfg_B ((0, 3) :: (c + 1, b2) :: L) [(1, 0)]) := by
    unfold cfg_B
    rw [encRight_zero 0 [(2, bR)], encRight_succ 1 bR [], encRight_succ 0 bR [],
      encRight_zero bR [],
      encLeft_zero_3 ((c + 1, b2) :: L), encRight_succ 0 0 [], encRight_zero 0 []]
    execute 15
  have h3 : (cfg_B ((0, 3) :: (c + 1, b2) :: L) [(1, 0)]) [target_tm]⊢⁺
      (cfg_C ((2, 3) :: (c + 1, b2) :: L) [(0, 0)]) := by
    simpa [Nat.zero_add] using b_drain_to_C_empty ((c + 1, b2) :: L) 0 3 1 0
  exact stepPlus_trans (stepPlus_trans h1 h2) h3

/-- Terminal exit for `a = 1` (`a ≡ 1 (mod 3)`) in Mode `.C` (`b = 2`) at singleton right stack
`[(2, bR)]`:
 prepends `(0, 1)` onto `(c + 1, b2) :: L` and produces right stack `[(5, 0)]`. -/
private theorem c_sep2_exit_one_two_nil_step (L : List (ℕ × ℕ)) (c b2 bR : ℕ) :
    (cfg_C ((1, 2) :: (c, b2) :: L) [(2, bR)]) [target_tm]⊢⁺
      (cfg_C ((0, 1) :: (c + 1, b2) :: L) [(5, 0)]) := by
  have h1 := c_sep2_succ_to_B1 L [] 0 c b2 2 bR
  have h2 : (⟨some B, ⟨1, encLeft ((c + 1, b2) :: L),
      (0 : Fin 2) >> encRight ((0, 0) :: [(3, bR)])⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      (cfg_C ((0, 1) :: (c + 1, b2) :: L) [(5, 0)]) := by
    unfold cfg_C
    rw [encRight_zero 0 [(3, bR)], encRight_succ 2 bR [], encRight_succ 1 bR [],
      encRight_succ 0 bR [], encRight_zero bR [], encLeft_zero_1 ((c + 1, b2) :: L),
      encRight_succ 4 0 [], encRight_succ 3 0 [], encRight_succ 2 0 [],
      encRight_succ 1 0 [], encRight_succ 0 0 [], encRight_zero 0 []]
    execute 35
  exact stepPlus_trans h1 h2

/-- Complete multi-round contraction and safe closure for `a = 3 * n + 1` in Mode `.C` (`b = 2`):
 for EVERY `L, R : List (ℕ × ℕ)` and `c, b2, d, bR, n : ℕ`,
 `cfg_C ((3 * n + 1, 2) :: (c, b2) :: L) ((d, bR) :: R)` runs `n` odometer rounds and closes
 via `close_B1_zero_cons_safe` into `evalStackCfg m' L' R_out`, preserving `NoNonBottomSepZero`. -/
private theorem c_sep2_mod3_one_safe_full (L R : List (ℕ × ℕ)) (c b2 d bR n : ℕ) :
    ∃ m' L' R_out,
      ((cfg_C ((3 * n + 1, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺
        evalStackCfg m' L' R_out) ∧
      (NoNonBottomSepZero ((c, b2) :: L) → NoNonBottomSepZero L') := by
  have h_loop := c_sep2_mod3_round_loop L R 0 c b2 d bR n
  have ha : 0 + 1 + 3 * n = 3 * n + 1 := by omega
  rw [ha] at h_loop
  have h_to_B1 := c_sep2_succ_to_B1 L R 0 (c + n) b2 (d + 2 * n) bR
  obtain ⟨m', L', R_out, h_close, h_inv⟩ :=
    close_B1_zero_cons_safe R ((c + n + 1, b2) :: L) (d + 2 * n) bR
  refine ⟨m', L', R_out, stepStar_stepPlus_stepPlus h_loop (stepPlus_trans h_to_B1 h_close), ?_⟩
  intro hL
  obtain ⟨hb2, hL'⟩ := noNonBottomSepZero_cons_iff.mp hL
  exact h_inv (noNonBottomSepZero_cons_iff.mpr ⟨hb2, hL'⟩)

/-- Complete multi-round contraction for `a = 3 * n + 5` on a `b = 3` (`0000`) separator head:
 steps via `c_sep3_step_ge4` to `((3 * n + 2, 2) :: (0, 0) :: (c, b2) :: L)` and contracts
 via `c_sep2_mod3_two_full` to `cfg_C ((n + 1, 0) :: (c, b2) :: L) ((d + 2 * n + 7, bR) :: R)`. -/
private theorem c_sep3_mod3_two_full (L R : List (ℕ × ℕ)) (c b2 d bR n : ℕ) :
    (cfg_C ((3 * n + 5, 3) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺
      (cfg_C ((n + 1, 0) :: (c, b2) :: L) ((d + 2 * n + 7, bR) :: R)) := by
  have ha : 3 * n + 5 = (3 * n + 1) + 4 := by omega
  rw [ha]
  have h1 := c_sep3_step_ge4 L R (3 * n + 1) c b2 d bR
  have ha2 : 3 * n + 1 + 1 = 3 * n + 2 := by omega
  rw [ha2] at h1
  have h2 := c_sep2_mod3_two_full ((c, b2) :: L) R 0 0 (d + 2) bR n
  have hd : d + 2 + 2 * n + 5 = d + 2 * n + 7 := by omega
  simp only [Nat.zero_add, hd] at h2
  exact stepPlus_trans h1 h2

/-- Complete multi-round contraction for `a = 3 * n + 6` on a `b = 3` (`0000`) separator head:
 steps via `c_sep3_step_ge4` to `((3 * n + 3, 2) :: (0, 0) :: (c, b2) :: L)` and contracts
 via `c_sep2_mod3_three_full` to `cfg_C ((0, 2) :: (n + 1, 0) :: (c, b2) :: L) ((d + 2 * n + 4,
   bR) :: R)`. -/
private theorem c_sep3_mod3_three_full (L R : List (ℕ × ℕ)) (c b2 d bR n : ℕ) :
    (cfg_C ((3 * n + 6, 3) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺
      (cfg_C ((0, 2) :: (n + 1, 0) :: (c, b2) :: L) ((d + 2 * n + 4, bR) :: R)) := by
  have ha : 3 * n + 6 = (3 * n + 2) + 4 := by omega
  rw [ha]
  have h1 := c_sep3_step_ge4 L R (3 * n + 2) c b2 d bR
  have ha2 : 3 * n + 2 + 1 = 3 * n + 3 := by omega
  rw [ha2] at h1
  have h2 := c_sep2_mod3_three_full ((c, b2) :: L) R 0 0 (d + 2) bR n
  have hd : d + 2 + 2 * n + 2 = d + 2 * n + 4 := by omega
  simp only [Nat.zero_add, hd] at h2
  exact stepPlus_trans h1 h2

/-- From `init []`, the machine reaches `cfg_C [(0, 0)] [(0, 0)]` in 3 TM steps (`⊢⁺`). -/
private theorem init_reaches_C_zero_zero :
    ((init []) [target_tm]⊢⁺ cfg_C [(0, 0)] [(0, 0)]) := by
  have h1 : ((init []) [target_tm]⊢⁺ cfg_B [(0, 0)] []) := by
    unfold cfg_B
    rw [encLeft_zero_nil]
    execute 1
  have h2 : (cfg_B [(0, 0)] []) [target_tm]⊢⁺ cfg_C [(0, 0)] [(0, 0)] := by
    unfold cfg_B cfg_C
    rw [encLeft_pow 0 0 [], encRight_zero 0 []]
    execute 2
  exact stepPlus_trans h1 h2

/-- End-to-end `IsNotHalt target_tm` reduction to a `Mode B` return invariant
 `InvB : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop` initialized at `InvB [(0, 0)] []`. -/
private theorem is_not_halt_of_B_return_invariant
    (InvB : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop)
    (h0 : InvB [(0, 0)] [])
    (hstep : ∀ L R, InvB L R → ∃ L' R', ((cfg_B L R) [target_tm]⊢⁺ cfg_B L' R') ∧ InvB L' R') :
    IsNotHalt target_tm := by
  refine is_not_halt_of_safeStack341_invariant (fun cfg => ∃ L R, InvB L R ∧ cfg = cfg_B L R)
    ⟨[(0, 0)], [], h0, rfl⟩ ?_
  rintro _ ⟨L, R, hLR, rfl⟩
  obtain ⟨L', R', hplus, hLR'⟩ := hstep L R hLR
  exact ⟨cfg_B L' R', hplus, ⟨L', R', hLR', rfl⟩⟩

/-- End-to-end `IsNotHalt target_tm` reduction to a `Mode C` return invariant
 `InvC : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop` initialized at `InvC [(0, 0)] [(0, 0)]`. -/
private theorem is_not_halt_of_C_return_invariant
    (InvC : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop)
    (h0 : InvC [(0, 0)] [(0, 0)])
    (hstep : ∀ L R, InvC L R → ∃ L' R', ((cfg_C L R) [target_tm]⊢⁺ cfg_C L' R') ∧ InvC L' R') :
    IsNotHalt target_tm := by
  refine IsNotHalt.of_reachesPlus_invariant (P := fun cfg => ∃ L R, InvC L R ∧ cfg = cfg_C L R)
    (stepPlus_stepStar init_reaches_C_zero_zero) ⟨[(0, 0)], [(0, 0)], h0, rfl⟩ ?_
  rintro _ ⟨L, R, hLR, rfl⟩
  obtain ⟨L', R', hplus, hLR'⟩ := hstep L R hLR
  exact ⟨cfg_C L' R', hplus, ⟨L', R', hLR', rfl⟩⟩

-- ============================================================================
-- Section 7D: Zero-Head `Mode C -> Mode B -> Mode C` Return Contractions
-- ============================================================================

/-- Zero-head `b = 0` contraction in `Mode C` on a singleton right stack `[(d, bR)]`:
 `cfg_C ((0, 0) :: (c, b2) :: L) [(d, bR)]` steps in 3 steps to
 `cfg_B ((c + 1, b2) :: L) [(d + 1, bR)]` and drains into
 `cfg_C ((c + d + 3, b2) :: L) [(0, 0)]`. -/
private theorem c_sep0_zero_to_C_empty (L : List (ℕ × ℕ)) (c b2 d bR : ℕ) :
    (cfg_C ((0, 0) :: (c, b2) :: L) [(d, bR)]) [target_tm]⊢⁺
      cfg_C ((c + d + 3, b2) :: L) [(0, 0)] := by
  have h1 : (cfg_C ((0, 0) :: (c, b2) :: L) [(d, bR)]) [target_tm]⊢⁺
      cfg_B ((c + 1, b2) :: L) [(d + 1, bR)] := by
    unfold cfg_C cfg_B
    rw [encLeft_zero_0 ((c, b2) :: L), encLeft_succ c b2 L, encLeft_pow c b2 L,
      encRight_succ d bR []]
    execute 3
  have h2 := b_drain_to_C_empty L (c + 1) b2 (d + 1) bR
  have h_eq : c + 1 + (d + 1) + 1 = c + d + 3 := by omega
  rw [h_eq] at h2
  exact stepPlus_trans h1 h2

/-- Zero-head `b = 0` contraction in `Mode C` on `(d, bR) :: (d2, bR2) :: R'`:
 `cfg_C ((0, 0) :: (c, b2) :: L) ((d, bR) :: (d2, bR2) :: R') ⊢⁺
 cfg_C ((c + d + 3, b2) :: L) ((d2 + 1, bR2) :: R')`. -/
private theorem c_sep0_zero_to_C_cons (L R' : List (ℕ × ℕ)) (c b2 d bR d2 bR2 : ℕ) :
    (cfg_C ((0, 0) :: (c, b2) :: L) ((d, bR) :: (d2, bR2) :: R')) [target_tm]⊢⁺
      cfg_C ((c + d + 3, b2) :: L) ((d2 + 1, bR2) :: R') := by
  have h1 : (cfg_C ((0, 0) :: (c, b2) :: L) ((d, bR) :: (d2, bR2) :: R')) [target_tm]⊢⁺
      cfg_B ((c + 1, b2) :: L) ((d + 1, bR) :: (d2, bR2) :: R') := by
    unfold cfg_C cfg_B
    rw [encLeft_zero_0 ((c, b2) :: L), encLeft_succ c b2 L, encLeft_pow c b2 L,
      encRight_succ d bR ((d2, bR2) :: R')]
    execute 3
  have h2 := b_drain_to_C_cons L R' (c + 1) b2 (d + 1) bR d2 bR2
  have h_eq : c + 1 + (d + 1) + 1 = c + d + 3 := by omega
  rw [h_eq] at h2
  exact stepPlus_trans h1 h2

/-- Zero-head `b = 1` contraction in `Mode C` on a singleton right stack `[(d, bR)]`:
 `cfg_C ((0, 1) :: (c, b2) :: L) [(d, bR)] ⊢⁺ cfg_C ((d + 2, 0) :: (c, b2) :: L) [(0, 0)]`. -/
private theorem c_sep1_zero_to_C_empty (L : List (ℕ × ℕ)) (c b2 d bR : ℕ) :
    (cfg_C ((0, 1) :: (c, b2) :: L) [(d, bR)]) [target_tm]⊢⁺
      cfg_C ((d + 2, 0) :: (c, b2) :: L) [(0, 0)] := by
  have h1 : (cfg_C ((0, 1) :: (c, b2) :: L) [(d, bR)]) [target_tm]⊢⁺
      cfg_B ((0, 0) :: (c, b2) :: L) [(d + 1, bR)] := by
    unfold cfg_C cfg_B
    rw [encLeft_zero_1 ((c, b2) :: L), encLeft_zero_0 ((c, b2) :: L), encRight_succ d bR []]
    execute 3
  have h2 := b_drain_to_C_empty ((c, b2) :: L) 0 0 (d + 1) bR
  have h_eq : 0 + (d + 1) + 1 = d + 2 := by omega
  rw [h_eq] at h2
  exact stepPlus_trans h1 h2

/-- Zero-head `b = 1` contraction in `Mode C` on `(d, bR) :: (d2, bR2) :: R'`:
 `cfg_C ((0, 1) :: (c, b2) :: L) ((d, bR) :: (d2, bR2) :: R') ⊢⁺
 cfg_C ((d + 2, 0) :: (c, b2) :: L) ((d2 + 1, bR2) :: R')`. -/
private theorem c_sep1_zero_to_C_cons (L R' : List (ℕ × ℕ)) (c b2 d bR d2 bR2 : ℕ) :
    (cfg_C ((0, 1) :: (c, b2) :: L) ((d, bR) :: (d2, bR2) :: R')) [target_tm]⊢⁺
      cfg_C ((d + 2, 0) :: (c, b2) :: L) ((d2 + 1, bR2) :: R') := by
  have h1 : (cfg_C ((0, 1) :: (c, b2) :: L) ((d, bR) :: (d2, bR2) :: R')) [target_tm]⊢⁺
      cfg_B ((0, 0) :: (c, b2) :: L) ((d + 1, bR) :: (d2, bR2) :: R') := by
    unfold cfg_C cfg_B
    rw [encLeft_zero_1 ((c, b2) :: L), encLeft_zero_0 ((c, b2) :: L),
      encRight_succ d bR ((d2, bR2) :: R')]
    execute 3
  have h2 := b_drain_to_C_cons ((c, b2) :: L) R' 0 0 (d + 1) bR d2 bR2
  have h_eq : 0 + (d + 1) + 1 = d + 2 := by omega
  rw [h_eq] at h2
  exact stepPlus_trans h1 h2

/-- Zero-head `b = 2` contraction in `Mode C` on a singleton right stack `[(d, bR)]`:
 `cfg_C ((0, 2) :: (c, b2) :: L) [(d, bR)] ⊢⁺ cfg_C ((d + 2, 1) :: (c, b2) :: L) [(0, 0)]`. -/
private theorem c_sep2_zero_to_C_empty (L : List (ℕ × ℕ)) (c b2 d bR : ℕ) :
    (cfg_C ((0, 2) :: (c, b2) :: L) [(d, bR)]) [target_tm]⊢⁺
      cfg_C ((d + 2, 1) :: (c, b2) :: L) [(0, 0)] := by
  have h1 : (cfg_C ((0, 2) :: (c, b2) :: L) [(d, bR)]) [target_tm]⊢⁺
      cfg_B ((0, 1) :: (c, b2) :: L) [(d + 1, bR)] := by
    unfold cfg_C cfg_B
    rw [encLeft_zero_2 ((c, b2) :: L), encLeft_zero_1 ((c, b2) :: L), encRight_succ d bR []]
    execute 3
  have h2 := b_drain_to_C_empty ((c, b2) :: L) 0 1 (d + 1) bR
  have h_eq : 0 + (d + 1) + 1 = d + 2 := by omega
  rw [h_eq] at h2
  exact stepPlus_trans h1 h2

/-- Zero-head `b = 2` contraction in `Mode C` on `(d, bR) :: (d2, bR2) :: R'`:
 `cfg_C ((0, 2) :: (c, b2) :: L) ((d, bR) :: (d2, bR2) :: R') ⊢⁺
 cfg_C ((d + 2, 1) :: (c, b2) :: L) ((d2 + 1, bR2) :: R')`. -/
private theorem c_sep2_zero_to_C_cons (L R' : List (ℕ × ℕ)) (c b2 d bR d2 bR2 : ℕ) :
    (cfg_C ((0, 2) :: (c, b2) :: L) ((d, bR) :: (d2, bR2) :: R')) [target_tm]⊢⁺
      cfg_C ((d + 2, 1) :: (c, b2) :: L) ((d2 + 1, bR2) :: R') := by
  have h1 : (cfg_C ((0, 2) :: (c, b2) :: L) ((d, bR) :: (d2, bR2) :: R')) [target_tm]⊢⁺
      cfg_B ((0, 1) :: (c, b2) :: L) ((d + 1, bR) :: (d2, bR2) :: R') := by
    unfold cfg_C cfg_B
    rw [encLeft_zero_2 ((c, b2) :: L), encLeft_zero_1 ((c, b2) :: L),
      encRight_succ d bR ((d2, bR2) :: R')]
    execute 3
  have h2 := b_drain_to_C_cons ((c, b2) :: L) R' 0 1 (d + 1) bR d2 bR2
  have h_eq : 0 + (d + 1) + 1 = d + 2 := by omega
  rw [h_eq] at h2
  exact stepPlus_trans h1 h2

/-- Zero-head `b = 3` contraction in `Mode C` on a singleton right stack `[(d, bR)]`:
 `cfg_C ((0, 3) :: (c, b2) :: L) [(d, bR)] ⊢⁺ cfg_C ((d + 2, 2) :: (c, b2) :: L) [(0, 0)]`. -/
private theorem c_sep3_zero_to_C_empty (L : List (ℕ × ℕ)) (c b2 d bR : ℕ) :
    (cfg_C ((0, 3) :: (c, b2) :: L) [(d, bR)]) [target_tm]⊢⁺
      cfg_C ((d + 2, 2) :: (c, b2) :: L) [(0, 0)] := by
  have h1 : (cfg_C ((0, 3) :: (c, b2) :: L) [(d, bR)]) [target_tm]⊢⁺
      cfg_B ((0, 2) :: (c, b2) :: L) [(d + 1, bR)] := by
    unfold cfg_C cfg_B
    rw [encLeft_zero_3 ((c, b2) :: L), encLeft_zero_2 ((c, b2) :: L), encRight_succ d bR []]
    execute 3
  have h2 := b_drain_to_C_empty ((c, b2) :: L) 0 2 (d + 1) bR
  have h_eq : 0 + (d + 1) + 1 = d + 2 := by omega
  rw [h_eq] at h2
  exact stepPlus_trans h1 h2

/-- Zero-head `b = 3` contraction in `Mode C` on `(d, bR) :: (d2, bR2) :: R'`:
 `cfg_C ((0, 3) :: (c, b2) :: L) ((d, bR) :: (d2, bR2) :: R') ⊢⁺
 cfg_C ((d + 2, 2) :: (c, b2) :: L) ((d2 + 1, bR2) :: R')`. -/
private theorem c_sep3_zero_to_C_cons (L R' : List (ℕ × ℕ)) (c b2 d bR d2 bR2 : ℕ) :
    (cfg_C ((0, 3) :: (c, b2) :: L) ((d, bR) :: (d2, bR2) :: R')) [target_tm]⊢⁺
      cfg_C ((d + 2, 2) :: (c, b2) :: L) ((d2 + 1, bR2) :: R') := by
  have h1 : (cfg_C ((0, 3) :: (c, b2) :: L) ((d, bR) :: (d2, bR2) :: R')) [target_tm]⊢⁺
      cfg_B ((0, 2) :: (c, b2) :: L) ((d + 1, bR) :: (d2, bR2) :: R') := by
    unfold cfg_C cfg_B
    rw [encLeft_zero_3 ((c, b2) :: L), encLeft_zero_2 ((c, b2) :: L),
      encRight_succ d bR ((d2, bR2) :: R')]
    execute 3
  have h2 := b_drain_to_C_cons ((c, b2) :: L) R' 0 2 (d + 1) bR d2 bR2
  have h_eq : 0 + (d + 1) + 1 = d + 2 := by omega
  rw [h_eq] at h2
  exact stepPlus_trans h1 h2

/-- Complete `a = 3 * n + 3` (`b = 2`) contraction and right-to-left drain on a singleton
 right stack `[(d, bR)]`:
 `cfg_C ((3 * n + 3, 2) :: (c, b2) :: L) [(d, bR)] ⊢⁺
 cfg_C ((d + 2 * n + 4, 1) :: (c + n + 1, b2) :: L) [(0, 0)]`. -/
private theorem c_sep2_mod3_three_to_sep1_empty (L : List (ℕ × ℕ)) (c b2 d bR n : ℕ) :
    (cfg_C ((3 * n + 3, 2) :: (c, b2) :: L) [(d, bR)]) [target_tm]⊢⁺
      cfg_C ((d + 2 * n + 4, 1) :: (c + n + 1, b2) :: L) [(0, 0)] := by
  have h1 := c_sep2_mod3_three_full L [] c b2 d bR n
  have h2 := c_sep2_zero_to_C_empty L (c + n + 1) b2 (d + 2 * n + 2) bR
  have hd : d + 2 * n + 2 + 2 = d + 2 * n + 4 := by omega
  rw [hd] at h2
  exact stepPlus_trans h1 h2

/-- Complete `a = 3 * n + 3` (`b = 2`) contraction and right-to-left drain on
 `(d, bR) :: (d2, bR2) :: R'`:
 `cfg_C ((3 * n + 3, 2) :: (c, b2) :: L) ((d, bR) :: (d2, bR2) :: R') ⊢⁺
 cfg_C ((d + 2 * n + 4, 1) :: (c + n + 1, b2) :: L) ((d2 + 1, bR2) :: R')`. -/
private theorem c_sep2_mod3_three_to_sep1_cons (L R' : List (ℕ × ℕ)) (c b2 d bR d2 bR2 n : ℕ) :
    (cfg_C ((3 * n + 3, 2) :: (c, b2) :: L) ((d, bR) :: (d2, bR2) :: R')) [target_tm]⊢⁺
      cfg_C ((d + 2 * n + 4, 1) :: (c + n + 1, b2) :: L) ((d2 + 1, bR2) :: R') := by
  have h1 := c_sep2_mod3_three_full L ((d2, bR2) :: R') c b2 d bR n
  have h2 := c_sep2_zero_to_C_cons L R' (c + n + 1) b2 (d + 2 * n + 2) bR d2 bR2
  have hd : d + 2 * n + 2 + 2 = d + 2 * n + 4 := by omega
  rw [hd] at h2
  exact stepPlus_trans h1 h2

/-- Complete `a = 3 * n + 6` (`b = 3`) contraction and right-to-left drain on a singleton
 right stack `[(d, bR)]`:
 `cfg_C ((3 * n + 6, 3) :: (c, b2) :: L) [(d, bR)] ⊢⁺
 cfg_C ((d + 2 * n + 6, 1) :: (n + 1, 0) :: (c, b2) :: L) [(0, 0)]`. -/
private theorem c_sep3_mod3_three_to_sep1_empty (L : List (ℕ × ℕ)) (c b2 d bR n : ℕ) :
    (cfg_C ((3 * n + 6, 3) :: (c, b2) :: L) [(d, bR)]) [target_tm]⊢⁺
      cfg_C ((d + 2 * n + 6, 1) :: (n + 1, 0) :: (c, b2) :: L) [(0, 0)] := by
  have h1 := c_sep3_mod3_three_full L [] c b2 d bR n
  have h2 := c_sep2_zero_to_C_empty ((c, b2) :: L) (n + 1) 0 (d + 2 * n + 4) bR
  have hd : d + 2 * n + 4 + 2 = d + 2 * n + 6 := by omega
  rw [hd] at h2
  exact stepPlus_trans h1 h2

/-- Complete `a = 3 * n + 6` (`b = 3`) contraction and right-to-left drain on
 `(d, bR) :: (d2, bR2) :: R'`:
 `cfg_C ((3 * n + 6, 3) :: (c, b2) :: L) ((d, bR) :: (d2, bR2) :: R') ⊢⁺
 cfg_C ((d + 2 * n + 6, 1) :: (n + 1, 0) :: (c, b2) :: L) ((d2 + 1, bR2) :: R')`. -/
private theorem c_sep3_mod3_three_to_sep1_cons (L R' : List (ℕ × ℕ)) (c b2 d bR d2 bR2 n : ℕ) :
    (cfg_C ((3 * n + 6, 3) :: (c, b2) :: L) ((d, bR) :: (d2, bR2) :: R')) [target_tm]⊢⁺
      cfg_C ((d + 2 * n + 6, 1) :: (n + 1, 0) :: (c, b2) :: L) ((d2 + 1, bR2) :: R') := by
  have h1 := c_sep3_mod3_three_full L ((d2, bR2) :: R') c b2 d bR n
  have h2 := c_sep2_zero_to_C_cons ((c, b2) :: L) R' (n + 1) 0 (d + 2 * n + 4) bR d2 bR2
  have hd : d + 2 * n + 4 + 2 = d + 2 * n + 6 := by omega
  rw [hd] at h2
  exact stepPlus_trans h1 h2

/-- Complete `b = 3 -> b = 2 -> Mode C` return contraction for `(0, 3) :: (c, b2) :: L`
 with right stack `[(3 * n, bR)]` (`d ≡ 0 (mod 3)`):
 drains `[(3 * n, bR)]` into `((3 * n + 2, 2) :: (c, b2) :: L) [(0, 0)]` and contracts via
 `c_sep2_mod3_two_full` to `cfg_C ((c + n + 1, b2) :: L) [(2 * n + 5, 0)]` (`⊢⁺`). -/
private theorem c_sep3_zero_mod3_zero_to_C_empty (L : List (ℕ × ℕ)) (c b2 bR n : ℕ) :
    (cfg_C ((0, 3) :: (c, b2) :: L) [(3 * n, bR)]) [target_tm]⊢⁺
      cfg_C ((c + n + 1, b2) :: L) [(2 * n + 5, 0)] := by
  have h1 := c_sep3_zero_to_C_empty L c b2 (3 * n) bR
  have h2 := c_sep2_mod3_two_full L [] c b2 0 0 n
  simp only [Nat.zero_add] at h2
  exact stepPlus_trans h1 h2

/-- Complete `b = 3 -> b = 2 -> Mode C` return contraction for `(0, 3) :: (c, b2) :: L`
 with right stack `(3 * n, bR) :: (d2, bR2) :: R'` (`d ≡ 0 (mod 3)`):
 drains `(3 * n, bR)` into `(3 * n + 2, 2)` and contracts via `c_sep2_mod3_two_full`
 to `cfg_C ((c + n + 1, b2) :: L) ((d2 + 2 * n + 6, bR2) :: R')` (`⊢⁺`). -/
private theorem c_sep3_zero_mod3_zero_to_C_cons (L R' : List (ℕ × ℕ)) (c b2 bR d2 bR2 n : ℕ) :
    (cfg_C ((0, 3) :: (c, b2) :: L) ((3 * n, bR) :: (d2, bR2) :: R')) [target_tm]⊢⁺
      cfg_C ((c + n + 1, b2) :: L) ((d2 + 2 * n + 6, bR2) :: R') := by
  have h1 := c_sep3_zero_to_C_cons L R' c b2 (3 * n) bR d2 bR2
  have h2 := c_sep2_mod3_two_full L R' c b2 (d2 + 1) bR2 n
  have hd : d2 + 1 + 2 * n + 5 = d2 + 2 * n + 6 := by omega
  rw [hd] at h2
  exact stepPlus_trans h1 h2

/-- Complete `b = 3 -> b = 2 -> b = 1` contraction for `(0, 3) :: (c, b2) :: L`
 with right stack `[(3 * n + 1, bR)]` (`d ≡ 1 (mod 3)`):
 drains `[(3 * n + 1, bR)]` into `((3 * n + 3, 2) :: (c, b2) :: L) [(0, 0)]` and contracts
 via `c_sep2_mod3_three_to_sep1_empty` to
 `cfg_C ((2 * n + 4, 1) :: (c + n + 1, b2) :: L) [(0, 0)]` (`⊢⁺`). -/
private theorem c_sep3_zero_mod3_one_to_sep1_empty (L : List (ℕ × ℕ)) (c b2 bR n : ℕ) :
    (cfg_C ((0, 3) :: (c, b2) :: L) [(3 * n + 1, bR)]) [target_tm]⊢⁺
      cfg_C ((2 * n + 4, 1) :: (c + n + 1, b2) :: L) [(0, 0)] := by
  have h1 := c_sep3_zero_to_C_empty L c b2 (3 * n + 1) bR
  have hd : 3 * n + 1 + 2 = 3 * n + 3 := by omega
  rw [hd] at h1
  have h2 := c_sep2_mod3_three_to_sep1_empty L c b2 0 0 n
  simp only [Nat.zero_add] at h2
  exact stepPlus_trans h1 h2

/-- Complete `b = 3 -> b = 2` safe closure for `(0, 3) :: (c, b2) :: L`
 with right stack `[(3 * n + 2, bR)]` (`d ≡ 2 (mod 3)`):
 drains `[(3 * n + 2, bR)]` into `((3 * (n + 1) + 1, 2) :: (c, b2) :: L) [(0, 0)]` and closes
 via `c_sep2_mod3_one_safe_full` while preserving `NoNonBottomSepZero`. -/
private theorem c_sep3_zero_mod3_two_safe_empty (L : List (ℕ × ℕ)) (c b2 bR n : ℕ) :
    ∃ m' L' R_out,
      ((cfg_C ((0, 3) :: (c, b2) :: L) [(3 * n + 2, bR)]) [target_tm]⊢⁺
        evalStackCfg m' L' R_out) ∧
      (NoNonBottomSepZero ((c, b2) :: L) → NoNonBottomSepZero L') := by
  have h1 := c_sep3_zero_to_C_empty L c b2 (3 * n + 2) bR
  have hd : 3 * n + 2 + 2 = 3 * (n + 1) + 1 := by omega
  rw [hd] at h1
  obtain ⟨m', L', R_out, h2, hinv⟩ := c_sep2_mod3_one_safe_full L [] c b2 0 0 (n + 1)
  exact ⟨m', L', R_out, stepPlus_trans h1 h2, hinv⟩

/-- Complete `b = 3 -> b = 2` safe closure for `(0, 3) :: (c, b2) :: L`
 with right stack `(3 * n + 2, bR) :: (d2, bR2) :: R'` (`d ≡ 2 (mod 3)`):
 drains `(3 * n + 2, bR)` into `(3 * (n + 1) + 1, 2)` and closes via
 `c_sep2_mod3_one_safe_full` while preserving `NoNonBottomSepZero`. -/
private theorem c_sep3_zero_mod3_two_safe_cons (L R' : List (ℕ × ℕ)) (c b2 bR d2 bR2 n : ℕ) :
    ∃ m' L' R_out,
      ((cfg_C ((0, 3) :: (c, b2) :: L) ((3 * n + 2, bR) :: (d2, bR2) :: R')) [target_tm]⊢⁺
        evalStackCfg m' L' R_out) ∧
      (NoNonBottomSepZero ((c, b2) :: L) → NoNonBottomSepZero L') := by
  have h1 := c_sep3_zero_to_C_cons L R' c b2 (3 * n + 2) bR d2 bR2
  have hd : 3 * n + 2 + 2 = 3 * (n + 1) + 1 := by omega
  rw [hd] at h1
  obtain ⟨m', L', R_out, h2, hinv⟩ := c_sep2_mod3_one_safe_full L R' c b2 (d2 + 1) bR2 (n + 1)
  exact ⟨m', L', R_out, stepPlus_trans h1 h2, hinv⟩
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
    ⟨StackMode, (1 : Fin 2), (0 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LAHHH_0RB0LF
