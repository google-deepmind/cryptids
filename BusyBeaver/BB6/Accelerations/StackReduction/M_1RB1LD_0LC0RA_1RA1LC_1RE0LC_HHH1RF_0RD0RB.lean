/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB`

Formal `HasStackReduction` proof for `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB`,
a 6-mode asymmetric `(2, 1)`-separator two-sided pair-stack (`dSym = 1, sSym = 0`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LD_0LC0RA_1RA1LC_1RE0LC_HHH1RF_0RD0RB

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 0 => none
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.right)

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
@[simp] private theorem init_nil : (init ([] : List (Fin 2))) =
  ⟨some A, ⟨0, default, default⟩⟩ := rfl

omit [Inhabited Γ] in
@[simp]
private theorem list_pow_add (l : List Γ) (n m : Nat) : l^(n + m) = l^n ++ l^m :=
  BusyBeaver.list_pow_add l n m

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R) := rfl


private theorem encLeft_mod2 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 2) :: L) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encLeft_zero_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_zero_sep1 (L : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_one_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_one_sep1 (L : List (ℕ × ℕ)) :
    encLeft ((1,
      1) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_two_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((2,
      0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_two_sep1 (L : List (ℕ × ℕ)) :
    encLeft ((2,
      1) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft
        L := rfl

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_mod1 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = encRight ((d, 0) :: R) := by
  simp only [encRight_cons, Nat.mod_one]

private theorem encRight_zero (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_one (R : List (ℕ × ℕ)) :
    encRight ((1, 0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_two (R : List (ℕ × ℕ)) :
    encRight ((2,
      0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (1 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

@[simp] private theorem encLeft_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead]
  · exact (encLeft_succ a b L').symm

@[simp] private theorem encRight_cons_one (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bumpHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [bumpHead]
  · exact (encRight_succ d b R').symm

@[simp] private theorem encLeft_bumpHead_head (L : List (ℕ × ℕ)) :
    (encLeft (bumpHead L)).head = 1 := by
  rw [← encLeft_cons_one]; exact Turing.ListBlank.head_cons _ _

@[simp] private theorem encLeft_bumpHead_tail (L : List (ℕ × ℕ)) :
    (encLeft (bumpHead L)).tail = encLeft L := by
  rw [← encLeft_cons_one]; exact Turing.ListBlank.tail_cons _ _

@[simp] private theorem encRight_bumpHead_head (R : List (ℕ × ℕ)) :
    (encRight (bumpHead R)).head = 1 := by
  rw [← encRight_cons_one]; exact Turing.ListBlank.head_cons _ _

@[simp] private theorem encRight_bumpHead_tail (R : List (ℕ × ℕ)) :
    (encRight (bumpHead R)).tail = encRight R := by
  rw [← encRight_cons_one]; exact Turing.ListBlank.tail_cons _ _

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, default_head, default_tail, encLeft_nil, encRight_nil,
    encLeft_cons_one, encRight_cons_one, encLeft_bumpHead_head, encLeft_bumpHead_tail,
      encRight_bumpHead_head, encRight_bumpHead_tail, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, multiStep_zero]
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

private def cfg_C0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_F0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_FR (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{F}}> (encRight R)

private def cfg_AL (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{A}} (encRight R)

private def cfg_BR (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{B}}> (encRight R)

private def cfg_CL (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{C}} (encRight R)

private inductive StackMode
  | C0
  | F0
  | FR
  | AL
  | BR
  | CL
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .C0, L, R => cfg_C0 L R
  | .F0, L, R => cfg_F0 L R
  | .FR, L, R => cfg_FR L R
  | .AL, L, R => cfg_AL L R
  | .BR, L, R => cfg_BR L R
  | .CL, L, R => cfg_CL L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- Mode Closure Lemmas
-- ============================================================================

private theorem mode_C0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · refine ⟨cfg_BR (bumpHead (bumpHead L)) [], ?_, Or.inl ⟨.BR, bumpHead (bumpHead L), [], rfl⟩⟩
    unfold cfg_C0 cfg_BR
    execute 2
  · have hmR := encRight_mod1 0 b R'
    rcases L with _ | ⟨⟨_ | a, bL⟩, L'⟩
    · refine ⟨cfg_BR [(1, 0)] ((0, 0) :: R'), ?_, Or.inl ⟨.BR, [(1, 0)], (0, 0) :: R', rfl⟩⟩
      unfold cfg_C0 cfg_BR
      simp only [hmR, encRight_zero, encLeft_one_sep0, encLeft_nil]
      execute 5
    · have hmL := encLeft_mod2 0 bL L'
      rcases mod2_cases bL with hbL | hbL
      · refine
          ⟨cfg_C0 L' ((0, 0) :: (0, 0) :: R'), ?_, Or.inl ⟨.C0, L', (0, 0) :: (0, 0) :: R', rfl⟩⟩
        unfold cfg_C0
        simp only [hmR, hmL, hbL, encLeft_zero_sep0, encRight_zero]
        execute 4
      · refine
          ⟨cfg_BR (bumpHead (bumpHead L')) ((0, 0) :: (0, 0) :: R'), ?_, Or.inl
            ⟨.BR, bumpHead (bumpHead L'), (0, 0) :: (0, 0) :: R', rfl⟩⟩
        unfold cfg_C0 cfg_BR
        simp only [hmR, hmL, hbL, encLeft_zero_sep1, encRight_zero]
        execute 9
    · refine
        ⟨cfg_CL ((a, bL) :: L') ((0, 0) :: (0, 0) :: R'), ?_, Or.inl
          ⟨.CL, (a, bL) :: L', (0, 0) :: (0, 0) :: R', rfl⟩⟩
      unfold cfg_C0 cfg_CL
      simp only [hmR, encLeft_succ a bL L', encRight_zero]
      execute 4
  · refine
      ⟨cfg_AL (bumpHead (bumpHead L)) ((d, b) :: R'), ?_, Or.inl
        ⟨.AL, bumpHead (bumpHead L), (d, b) :: R', rfl⟩⟩
    unfold cfg_C0 cfg_AL
    rw [encRight_succ d b R']
    execute 1

private theorem mode_F0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_F0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · refine ⟨⟨some E, ⟨0, encLeft ((0, 0) :: L), default⟩⟩, ?_, Or.inr rfl⟩
    unfold cfg_F0
    rw [encLeft_zero_sep0]
    execute 2
  · have hmR := encRight_mod1 0 b R'
    refine ⟨cfg_CL (bumpHead L) ((0, 0) :: R'), ?_, Or.inl ⟨.CL, bumpHead L, (0, 0) :: R', rfl⟩⟩
    unfold cfg_F0 cfg_CL
    simp only [hmR, encRight_zero]
    execute 6
  · refine
      ⟨cfg_BR (bumpHead (bumpHead L)) ((d, b) :: R'), ?_, Or.inl
        ⟨.BR, bumpHead (bumpHead L), (d, b) :: R', rfl⟩⟩
    unfold cfg_F0 cfg_BR
    rw [encRight_succ d b R']
    execute 4

private theorem mode_FR_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_FR L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | _ | _ | d, b⟩, R'⟩
  · exact mode_F0_closed L []
  · have hmR := encRight_mod1 0 b R'
    refine ⟨cfg_BR (bumpHead (bumpHead L)) R', ?_, Or.inl ⟨.BR, bumpHead (bumpHead L), R', rfl⟩⟩
    unfold cfg_FR cfg_BR
    simp only [hmR, encRight_zero]
    execute 4
  · have hmR := encRight_mod1 1 b R'
    refine ⟨cfg_BR ((0, 1) :: L) R', ?_, Or.inl ⟨.BR, (0, 1) :: L, R', rfl⟩⟩
    unfold cfg_FR cfg_BR
    simp only [hmR, encRight_one, encLeft_zero_sep1]
    execute 3
  · have hmR := encRight_mod1 2 b R'
    refine ⟨cfg_F0 ((1, 0) :: L) R', ?_, Or.inl ⟨.F0, (1, 0) :: L, R', rfl⟩⟩
    unfold cfg_FR cfg_F0
    simp only [hmR, encRight_two, encLeft_one_sep0]
    execute 5
  · refine ⟨cfg_AL ((0, 1) :: L) ((d, b) :: R'), ?_, Or.inl ⟨.AL, (0, 1) :: L, (d, b) :: R', rfl⟩⟩
    unfold cfg_FR cfg_AL
    rw [encRight_succ (d + 2) b R', encRight_succ (d + 1) b R', encRight_succ d b R',
      encLeft_zero_sep1]
    execute 2

private theorem mode_AL_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AL L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | _ | _ | a, b⟩, L'⟩
  · refine ⟨cfg_BR [(0, 0)] R, ?_, Or.inl ⟨.BR, [(0, 0)], R, rfl⟩⟩
    unfold cfg_AL cfg_BR
    simp only [encLeft_nil, encLeft_zero_sep0]
    execute 1
  · have hmL := encLeft_mod2 0 b L'
    rcases mod2_cases b with hb | hb
    · refine ⟨cfg_FR (bumpHead (bumpHead L')) R, ?_, Or.inl ⟨.FR, bumpHead (bumpHead L'), R, rfl⟩⟩
      unfold cfg_AL cfg_FR
      simp only [hmL, hb, encLeft_zero_sep0]
      execute 3
    · refine ⟨cfg_FR ((1, 0) :: L') R, ?_, Or.inl ⟨.FR, (1, 0) :: L', R, rfl⟩⟩
      unfold cfg_AL cfg_FR
      simp only [hmL, hb, encLeft_zero_sep1, encLeft_one_sep0]
      execute 3
  · have hmL := encLeft_mod2 1 b L'
    rcases mod2_cases b with hb | hb
    · refine
        ⟨cfg_BR (bumpHead (bumpHead L')) (bumpHead R), ?_, Or.inl
          ⟨.BR, bumpHead (bumpHead L'), bumpHead R, rfl⟩⟩
      unfold cfg_AL cfg_BR
      simp only [hmL, hb, encLeft_one_sep0]
      execute 4
    · refine ⟨cfg_BR ((1, 0) :: L') (bumpHead R), ?_, Or.inl ⟨.BR, (1, 0) :: L', bumpHead R, rfl⟩⟩
      unfold cfg_AL cfg_BR
      simp only [hmL, hb, encLeft_one_sep1, encLeft_one_sep0]
      execute 4
  · have hmL := encLeft_mod2 2 b L'
    rcases mod2_cases b with hb | hb
    · refine ⟨cfg_C0 L' ((0, 0) :: bumpHead R), ?_, Or.inl ⟨.C0, L', (0, 0) :: bumpHead R, rfl⟩⟩
      unfold cfg_AL cfg_C0
      simp only [hmL, hb, encLeft_two_sep0, encRight_zero]
      execute 3
    · refine
        ⟨cfg_BR (bumpHead (bumpHead L')) ((0, 0) :: bumpHead R), ?_, Or.inl
          ⟨.BR, bumpHead (bumpHead L'), (0, 0) :: bumpHead R, rfl⟩⟩
      unfold cfg_AL cfg_BR
      simp only [hmL, hb, encLeft_two_sep1, encRight_zero]
      execute 8
  · refine
      ⟨cfg_CL ((a, b) :: L') ((0, 0) :: bumpHead R), ?_, Or.inl
        ⟨.CL, (a, b) :: L', (0, 0) :: bumpHead R, rfl⟩⟩
    unfold cfg_AL cfg_CL
    rw [encLeft_succ (a + 2) b L', encLeft_succ (a + 1) b L', encLeft_succ a b L', encRight_zero]
    execute 3

private theorem mode_BR_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | _ | d, b⟩, R'⟩
  · refine ⟨cfg_CL L [], ?_, Or.inl ⟨.CL, L, [], rfl⟩⟩
    unfold cfg_BR cfg_CL
    execute 1
  · have hmR := encRight_mod1 0 b R'
    refine ⟨cfg_BR ((0, 0) :: L) R', ?_, Or.inl ⟨.BR, (0, 0) :: L, R', rfl⟩⟩
    unfold cfg_BR
    simp only [hmR, encRight_zero, encLeft_zero_sep0]
    execute 2
  · have hmR := encRight_mod1 1 b R'
    refine ⟨cfg_F0 (bumpHead (bumpHead L)) R', ?_, Or.inl ⟨.F0, bumpHead (bumpHead L), R', rfl⟩⟩
    unfold cfg_BR cfg_F0
    simp only [hmR, encRight_one]
    execute 4
  · refine ⟨cfg_AL ((0, 0) :: L) ((d, b) :: R'), ?_, Or.inl ⟨.AL, (0, 0) :: L, (d, b) :: R', rfl⟩⟩
    unfold cfg_BR cfg_AL
    rw [encRight_succ (d + 1) b R', encRight_succ d b R', encLeft_zero_sep0]
    execute 1

private theorem cl_peel_step (L' : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a b : ℕ) :
    ((cfg_CL ((a + 1, b) :: L') R) [target_tm]⊢⁺ cfg_CL ((a, b) :: L') (bumpHead R)) := by
  unfold cfg_CL
  rw [encLeft_succ a b L']
  execute 1

private theorem cl_peel_all (L' : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a b k : ℕ) :
    ((cfg_CL ((a + k, b) :: L') R) [target_tm]⊢* cfg_CL ((a, b) :: L') (bumpHead^[k] R)) := by
  induction k generalizing R with
  | zero =>
    exact ⟨0, rfl⟩
  | succ k ih =>
    have hstep : ((cfg_CL ((a + (k + 1), b) :: L') R) [target_tm]⊢⁺
                  cfg_CL ((a + k, b) :: L') (bumpHead R)) := by
      rw [Nat.add_succ]
      exact cl_peel_step L' R (a + k) b
    have hrest := ih (bumpHead R)
    have hcomb := stepPlus_stepStar (stepPlus_stepStar_stepPlus hstep hrest)
    rw [Function.iterate_succ]
    exact hcomb

private theorem cl_peel_all_step (L' : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a b k : ℕ) :
    ((cfg_CL ((a + k + 1, b) :: L') R) [target_tm]⊢⁺ cfg_CL ((a,
      b) :: L') (bumpHead^[k] (bumpHead R))) := by
  have hstep : ((cfg_CL ((a + (k + 1), b) :: L') R) [target_tm]⊢⁺
                cfg_CL ((a + k, b) :: L') (bumpHead R)) := by
    rw [Nat.add_succ]
    exact cl_peel_step L' R (a + k) b
  have hrest := cl_peel_all L' (bumpHead R) a b k
  exact stepPlus_stepStar_stepPlus hstep hrest

private theorem mode_CL_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CL L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · exact mode_C0_closed [] R
  · have hmL := encLeft_mod2 0 b L'
    rcases mod2_cases b with hb | hb
    · refine ⟨cfg_C0 L' (bumpHead R), ?_, Or.inl ⟨.C0, L', bumpHead R, rfl⟩⟩
      unfold cfg_CL cfg_C0
      simp only [hmL, hb, encLeft_zero_sep0]
      execute 1
    · refine ⟨cfg_AL ((1, 0) :: L') R, ?_, Or.inl ⟨.AL, (1, 0) :: L', R, rfl⟩⟩
      unfold cfg_CL cfg_AL
      simp only [hmL, hb, encLeft_zero_sep1, encLeft_one_sep0]
      execute 2
  · refine
      ⟨cfg_CL ((a, b) :: L') (bumpHead R), cl_peel_all_step L' R a b 0, Or.inl
        ⟨.CL, (a, b) :: L', bumpHead R, rfl⟩⟩

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | C0 => exact mode_C0_closed L R
  | F0 => exact mode_F0_closed L R
  | FR => exact mode_FR_closed L R
  | AL => exact mode_AL_closed L R
  | BR => exact mode_BR_closed L R
  | CL => exact mode_CL_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.AL, [(1, 0)], [(0, 0), (0, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_AL
  rw [encLeft_one_sep0, encLeft_nil, zero_cons_default, encRight_zero, encRight_zero, encRight_nil,
    zero_cons_default]
  execute 18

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
  refine Or.inl ⟨.AL, .FR, (0, 0), fun z => (z.1 + 2, z.2), id, fun _ => Nat.le_refl _, ?_⟩
  intro ⟨a, b⟩ L R
  dsimp only [evalStackCfg, id]
  have h : ((a + 2, b) :: L) = bumpHead (bumpHead ((a, b) :: L)) := rfl
  rw [h]
  unfold cfg_AL cfg_FR
  simp only [encLeft_zero_sep0]
  execute 3

-- ============================================================================
-- Audit Obligations for `HasStackReduction`
-- ============================================================================

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 := by
  simp only [encLeft_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((d, b) :: R)).head = 1 := by
  simp only [encRight_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encLeft_zero_sep0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' L''] at h1; contradiction
    · rw [hb1, encLeft_zero_sep1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' L''] at h1; contradiction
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
  · rw [encRight_mod1, encRight_zero] at h
    have h1 := congrArg (fun s => s.tail.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
    rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
    · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
      simp at h2
    · rw [audit_encRight_head d' b' R''] at h1; contradiction
  · rw [encRight_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encRight_head] at h1
    contradiction

private theorem valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | C0 => exact ⟨C, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | F0 => exact ⟨F, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | FR => exact ⟨F, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | AL => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | BR => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | CL => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

-- ============================================================================
-- Section 7B: Step-Closed Right-Separator Invariant, Halt-Free Modes & Contractions
-- ============================================================================

private def AllRightSepZero : List (ℕ × ℕ) → Prop
  | [] => True
  | (_, b) :: R => b = 0 ∧ AllRightSepZero R

private theorem bumpHead_preserves_allRightSepZero (R : List (ℕ × ℕ)) (hR : AllRightSepZero R) :
    AllRightSepZero (bumpHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · exact ⟨rfl, trivial⟩
  · exact hR

/-- Step-closed invariant for ``. -/
private def Inv5 (_m : StackMode) (_L R : List (ℕ × ℕ)) : Prop :=
  AllRightSepZero R

private theorem init_reaches_inv5 :
    ((init []) [target_tm]⊢⁺ evalStackCfg .BR [(0, 0)] []) ∧ Inv5 .BR [(0, 0)] [] := by
  refine ⟨?_, trivial⟩
  rw [init_nil]
  dsimp only [evalStackCfg]
  unfold cfg_BR
  rw [encLeft_zero_sep0, encLeft_nil, zero_cons_default, encRight_nil]
  execute 1

/-- Mode `C0` is 100% halt-free and preserves `Inv5`. -/
private theorem mode_C0_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv5 .C0 L R) :
    ∃ m' L' R', ((cfg_C0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv5 m' L' R' := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · refine ⟨.BR, bumpHead (bumpHead L), [], ?_, trivial⟩
    dsimp only [evalStackCfg]
    unfold cfg_C0 cfg_BR
    execute 2
  · obtain ⟨_, hR'⟩ := hInv
    have hmR := encRight_mod1 0 b R'
    rcases L with _ | ⟨⟨_ | a, bL⟩, L'⟩
    · refine ⟨.BR, [(1, 0)], (0, 0) :: R', ?_, ⟨rfl, hR'⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_C0 cfg_BR
      simp only [hmR, encRight_zero, encLeft_one_sep0, encLeft_nil]
      execute 5
    · have hmL := encLeft_mod2 0 bL L'
      rcases mod2_cases bL with hbL | hbL
      · refine ⟨.C0, L', (0, 0) :: (0, 0) :: R', ?_, ⟨rfl, rfl, hR'⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_C0
        simp only [hmR, hmL, hbL, encLeft_zero_sep0, encRight_zero]
        execute 4
      · refine ⟨.BR, bumpHead (bumpHead L'), (0, 0) :: (0, 0) :: R', ?_, ⟨rfl, rfl, hR'⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_C0 cfg_BR
        simp only [hmR, hmL, hbL, encLeft_zero_sep1, encRight_zero]
        execute 9
    · refine ⟨.CL, (a, bL) :: L', (0, 0) :: (0, 0) :: R', ?_, ⟨rfl, rfl, hR'⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_C0 cfg_CL
      simp only [hmR, encLeft_succ a bL L', encRight_zero]
      execute 4
  · obtain ⟨hb, hR'⟩ := hInv
    refine ⟨.AL, bumpHead (bumpHead L), (d, b) :: R', ?_, ⟨hb, hR'⟩⟩
    dsimp only [evalStackCfg]
    unfold cfg_C0 cfg_AL
    rw [encRight_succ d b R']
    execute 1

/-- Mode `AL` is 100% halt-free and preserves `Inv5`. -/
private theorem mode_AL_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv5 .AL L R) :
    ∃ m' L' R', ((cfg_AL L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv5 m' L' R' := by
  rcases L with _ | ⟨⟨_ | _ | _ | a, b⟩, L'⟩
  · refine ⟨.BR, [(0, 0)], R, ?_, hInv⟩
    dsimp only [evalStackCfg]
    unfold cfg_AL cfg_BR
    simp only [encLeft_nil, encLeft_zero_sep0]
    execute 1
  · have hmL := encLeft_mod2 0 b L'
    rcases mod2_cases b with hb | hb
    · refine ⟨.FR, bumpHead (bumpHead L'), R, ?_, hInv⟩
      dsimp only [evalStackCfg]
      unfold cfg_AL cfg_FR
      simp only [hmL, hb, encLeft_zero_sep0]
      execute 3
    · refine ⟨.FR, (1, 0) :: L', R, ?_, hInv⟩
      dsimp only [evalStackCfg]
      unfold cfg_AL cfg_FR
      simp only [hmL, hb, encLeft_zero_sep1, encLeft_one_sep0]
      execute 3
  · have hmL := encLeft_mod2 1 b L'
    rcases mod2_cases b with hb | hb
    · refine
        ⟨.BR, bumpHead (bumpHead L'), bumpHead R, ?_, bumpHead_preserves_allRightSepZero R hInv⟩
      dsimp only [evalStackCfg]
      unfold cfg_AL cfg_BR
      simp only [hmL, hb, encLeft_one_sep0]
      execute 4
    · refine ⟨.BR, (1, 0) :: L', bumpHead R, ?_, bumpHead_preserves_allRightSepZero R hInv⟩
      dsimp only [evalStackCfg]
      unfold cfg_AL cfg_BR
      simp only [hmL, hb, encLeft_one_sep1, encLeft_one_sep0]
      execute 4
  · have hmL := encLeft_mod2 2 b L'
    rcases mod2_cases b with hb | hb
    · refine ⟨.C0, L', (0, 0) :: bumpHead R, ?_, ⟨rfl, bumpHead_preserves_allRightSepZero R hInv⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_AL cfg_C0
      simp only [hmL, hb, encLeft_two_sep0, encRight_zero]
      execute 3
    · refine
        ⟨.BR, bumpHead (bumpHead L'), (0, 0) :: bumpHead R, ?_,
          ⟨rfl, bumpHead_preserves_allRightSepZero R hInv⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_AL cfg_BR
      simp only [hmL, hb, encLeft_two_sep1, encRight_zero]
      execute 8
  · refine
      ⟨.CL, (a, b) :: L', (0, 0) :: bumpHead R, ?_,
        ⟨rfl, bumpHead_preserves_allRightSepZero R hInv⟩⟩
    dsimp only [evalStackCfg]
    unfold cfg_AL cfg_CL
    rw [encLeft_succ (a + 2) b L', encLeft_succ (a + 1) b L', encLeft_succ a b L', encRight_zero]
    execute 3

/-- Mode `BR` is 100% halt-free and preserves `Inv5`. -/
private theorem mode_BR_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv5 .BR L R) :
    ∃ m' L' R', ((cfg_BR L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv5 m' L' R' := by
  rcases R with _ | ⟨⟨_ | _ | d, b⟩, R'⟩
  · refine ⟨.CL, L, [], ?_, trivial⟩
    dsimp only [evalStackCfg]
    unfold cfg_BR cfg_CL
    execute 1
  · obtain ⟨_, hR'⟩ := hInv
    have hmR := encRight_mod1 0 b R'
    refine ⟨.BR, (0, 0) :: L, R', ?_, hR'⟩
    dsimp only [evalStackCfg]
    unfold cfg_BR
    simp only [hmR, encRight_zero, encLeft_zero_sep0]
    execute 2
  · obtain ⟨_, hR'⟩ := hInv
    have hmR := encRight_mod1 1 b R'
    refine ⟨.F0, bumpHead (bumpHead L), R', ?_, hR'⟩
    dsimp only [evalStackCfg]
    unfold cfg_BR cfg_F0
    simp only [hmR, encRight_one]
    execute 4
  · obtain ⟨hb, hR'⟩ := hInv
    refine ⟨.AL, (0, 0) :: L, (d, b) :: R', ?_, ⟨hb, hR'⟩⟩
    dsimp only [evalStackCfg]
    unfold cfg_BR cfg_AL
    rw [encRight_succ (d + 1) b R', encRight_succ d b R', encLeft_zero_sep0]
    execute 1

/-- Mode `CL` is 100% halt-free and preserves `Inv5`. -/
private theorem mode_CL_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv5 .CL L R) :
    ∃ m' L' R', ((cfg_CL L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv5 m' L' R' := by
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · exact mode_C0_nonhalting_of_inv [] R hInv
  · have hmL := encLeft_mod2 0 b L'
    rcases mod2_cases b with hb | hb
    · refine ⟨.C0, L', bumpHead R, ?_, bumpHead_preserves_allRightSepZero R hInv⟩
      dsimp only [evalStackCfg]
      unfold cfg_CL cfg_C0
      simp only [hmL, hb, encLeft_zero_sep0]
      execute 1
    · refine ⟨.AL, (1, 0) :: L', R, ?_, hInv⟩
      dsimp only [evalStackCfg]
      unfold cfg_CL cfg_AL
      simp only [hmL, hb, encLeft_zero_sep1, encLeft_one_sep0]
      execute 2
  · refine ⟨.CL, (a, b) :: L', bumpHead R, ?_, bumpHead_preserves_allRightSepZero R hInv⟩
    dsimp only [evalStackCfg]
    unfold cfg_CL
    rw [encLeft_succ a b L']
    execute 1

/-- Mode `F0` is 100% halt-free on any non-empty `R = (d, b) :: R'` and preserves `Inv5`. -/
private theorem mode_F0_cons_nonhalting_of_inv (d b : ℕ) (L R' : List (ℕ × ℕ))
    (hInv : Inv5 .F0 L ((d, b) :: R')) :
    ∃ m' L' R'', ((cfg_F0 L ((d, b) :: R')) [target_tm]⊢⁺ evalStackCfg m' L' R'') ∧
      Inv5 m' L' R'' := by
  obtain ⟨hb, hR'⟩ := hInv
  rcases d with _ | d'
  · have hmR := encRight_mod1 0 b R'
    refine ⟨.CL, bumpHead L, (0, 0) :: R', ?_, ⟨rfl, hR'⟩⟩
    dsimp only [evalStackCfg]
    unfold cfg_F0 cfg_CL
    simp only [hmR, encRight_zero]
    execute 6
  · refine ⟨.BR, bumpHead (bumpHead L), (d', b) :: R', ?_, ⟨hb, hR'⟩⟩
    dsimp only [evalStackCfg]
    unfold cfg_F0 cfg_BR
    rw [encRight_succ d' b R']
    execute 4

/-- Mode `FR` is 100% halt-free on any non-empty `R = (d, b) :: R'` and preserves `Inv5`. -/
private theorem mode_FR_cons_nonhalting_of_inv (d b : ℕ) (L R' : List (ℕ × ℕ))
    (hInv : Inv5 .FR L ((d, b) :: R')) :
    ∃ m' L' R'', ((cfg_FR L ((d, b) :: R')) [target_tm]⊢⁺ evalStackCfg m' L' R'') ∧
      Inv5 m' L' R'' := by
  obtain ⟨hb, hR'⟩ := hInv
  rcases d with _ | _ | _ | d'
  · have hmR := encRight_mod1 0 b R'
    refine ⟨.BR, bumpHead (bumpHead L), R', ?_, hR'⟩
    dsimp only [evalStackCfg]
    unfold cfg_FR cfg_BR
    simp only [hmR, encRight_zero]
    execute 4
  · have hmR := encRight_mod1 1 b R'
    refine ⟨.BR, (0, 1) :: L, R', ?_, hR'⟩
    dsimp only [evalStackCfg]
    unfold cfg_FR cfg_BR
    simp only [hmR, encRight_one, encLeft_zero_sep1]
    execute 3
  · have hmR := encRight_mod1 2 b R'
    refine ⟨.F0, (1, 0) :: L, R', ?_, hR'⟩
    dsimp only [evalStackCfg]
    unfold cfg_FR cfg_F0
    simp only [hmR, encRight_two, encLeft_one_sep0]
    execute 5
  · refine ⟨.AL, (0, 1) :: L, (d', b) :: R', ?_, ⟨hb, hR'⟩⟩
    dsimp only [evalStackCfg]
    unfold cfg_FR cfg_AL
    rw [encRight_succ (d' + 2) b R', encRight_succ (d' + 1) b R', encRight_succ d' b R',
      encLeft_zero_sep1]
    execute 2

/-- Single-step contraction in `CL` for `a + 1 ≥ 1`. -/
private theorem cl_step_contraction (a b : ℕ) (L R : List (ℕ × ℕ)) :
    ((cfg_CL ((a + 1, b) :: L) R) [target_tm]⊢⁺ cfg_CL ((a, b) :: L) (bumpHead R)) := by
  unfold cfg_CL
  rw [encLeft_succ a b L]
  execute 1

/-- 2-step contraction in `CL` for `a + 2 ≥ 2`. -/
private theorem cl_two_steps (a b : ℕ) (L R : List (ℕ × ℕ)) :
    ((cfg_CL ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_CL ((a, b) :: L) (bumpHead (bumpHead R))) :=
  stepPlus_trans (cl_step_contraction (a + 1) b L R) (cl_step_contraction a b L (bumpHead R))

/-- 2-step `AL → CL → CL` contraction for `a + 4 ≥ 4`. -/
private theorem al_cl_two_steps (a b : ℕ) (L R : List (ℕ × ℕ)) :
    ((cfg_AL ((a + 4, b) :: L) R) [target_tm]⊢⁺ cfg_CL ((a, b) :: L) ((1, 0) :: bumpHead R)) := by
  have h1 : ((cfg_AL ((a + 4, b) :: L) R) [target_tm]⊢⁺ cfg_CL ((a + 1, b) :: L) ((0,
    0) :: bumpHead R)) := by
    unfold cfg_AL cfg_CL
    rw [encLeft_succ (a + 3) b L, encLeft_succ (a + 2) b L, encLeft_succ (a + 1) b L, encRight_zero]
    execute 3
  exact stepPlus_trans h1 (cl_step_contraction a b L ((0, 0) :: bumpHead R))

/-- 2-step `BR` zero-drain contraction across two `(0, 0)` blocks on `R`. -/
private theorem br_zero_two_steps (L R : List (ℕ × ℕ)) :
    ((cfg_BR L ((0, 0) :: (0, 0) :: R)) [target_tm]⊢⁺ cfg_BR ((0, 0) :: (0, 0) :: L) R) := by
  have h1 : ((cfg_BR L ((0, 0) :: (0, 0) :: R)) [target_tm]⊢⁺ cfg_BR ((0, 0) :: L) ((0,
    0) :: R)) := by
    unfold cfg_BR
    simp only [encRight_zero, encLeft_zero_sep0]
    execute 2
  have h2 : ((cfg_BR ((0, 0) :: L) ((0, 0) :: R)) [target_tm]⊢⁺ cfg_BR ((0, 0) :: (0,
    0) :: L) R) := by
    unfold cfg_BR
    simp only [encRight_zero, encLeft_zero_sep0]
    execute 2
  exact stepPlus_trans h1 h2

-- ============================================================================
-- Section 7C: Configuration-Level `ValidStack5` & Halting Preimage Theorems
-- ============================================================================

/-- Configuration-level step-closed stack invariant for ``. -/
private def ValidStack5 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, Inv5 m L R ∧ cfg = evalStackCfg m L R

private theorem init_reaches_validStack5 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack5 cfg₀ :=
  ⟨evalStackCfg .BR [(0, 0)] [], init_reaches_inv5.1, ⟨.BR, [(0, 0)], [], init_reaches_inv5.2, rfl⟩⟩

private theorem validStack5_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack5 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack5 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, hInv, rfl⟩
  cases m with
  | C0 =>
    obtain ⟨m', L', R', hstep, hInv'⟩ := mode_C0_nonhalting_of_inv L R hInv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', hInv', rfl⟩⟩
  | AL =>
    obtain ⟨m', L', R', hstep, hInv'⟩ := mode_AL_nonhalting_of_inv L R hInv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', hInv', rfl⟩⟩
  | BR =>
    obtain ⟨m', L', R', hstep, hInv'⟩ := mode_BR_nonhalting_of_inv L R hInv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', hInv', rfl⟩⟩
  | CL =>
    obtain ⟨m', L', R', hstep, hInv'⟩ := mode_CL_nonhalting_of_inv L R hInv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', hInv', rfl⟩⟩
  | F0 =>
    rcases R with _ | ⟨⟨d, b⟩, R'⟩
    · refine ⟨⟨some E, ⟨0, encLeft ((0, 0) :: L), default⟩⟩, ?_, Or.inr rfl⟩
      dsimp only [evalStackCfg]
      unfold cfg_F0
      rw [encLeft_zero_sep0]
      execute 2
    · obtain ⟨m', L', R'', hstep, hInv'⟩ := mode_F0_cons_nonhalting_of_inv d b L R' hInv
      exact ⟨evalStackCfg m' L' R'', hstep, Or.inl ⟨m', L', R'', hInv', rfl⟩⟩
  | FR =>
    rcases R with _ | ⟨⟨d, b⟩, R'⟩
    · refine ⟨⟨some E, ⟨0, encLeft ((0, 0) :: L), default⟩⟩, ?_, Or.inr rfl⟩
      dsimp only [evalStackCfg]
      unfold cfg_FR
      rw [encLeft_zero_sep0]
      execute 2
    · obtain ⟨m', L', R'', hstep, hInv'⟩ := mode_FR_cons_nonhalting_of_inv d b L R' hInv
      exact ⟨evalStackCfg m' L' R'', hstep, Or.inl ⟨m', L', R'', hInv', rfl⟩⟩

/-- Explicit halting `ValidStack5` family in Mode `F0` at `R = []`. -/
private theorem validStack5_halt_F0_nil (L : List (ℕ × ℕ)) :
    ValidStack5 (cfg_F0 L []) ∧
    ∃ cfg_halt, ((cfg_F0 L []) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone := by
  refine ⟨⟨.F0, L, [], trivial, rfl⟩,
    ⟨⟨some E, ⟨0, encLeft ((0, 0) :: L), default⟩⟩, ?_, rfl⟩⟩
  unfold cfg_F0
  rw [encLeft_zero_sep0]
  execute 2

/-- Explicit halting `ValidStack5` family in Mode `FR` at `R = []`. -/
private theorem validStack5_halt_FR_nil (L : List (ℕ × ℕ)) :
    ValidStack5 (cfg_FR L []) ∧
    ∃ cfg_halt, ((cfg_FR L []) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone := by
  refine ⟨⟨.FR, L, [], trivial, rfl⟩,
    ⟨⟨some E, ⟨0, encLeft ((0, 0) :: L), default⟩⟩, ?_, rfl⟩⟩
  unfold cfg_FR
  rw [encLeft_zero_sep0]
  execute 2

/-- Multi-step halting preimage in `ValidStack5`: `cfg_BR L [(1, 0)]` steps to
 `cfg_F0 (bumpHead (bumpHead L)) []` and halts. -/
private theorem validStack5_halt_BR_one_nil (L : List (ℕ × ℕ)) :
    ValidStack5 (cfg_BR L [(1, 0)]) ∧
    ∃ cfg_halt, ((cfg_BR L [(1, 0)]) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  have h1 : (cfg_BR L [(1, 0)]) [target_tm]⊢⁺ cfg_F0 (bumpHead (bumpHead L)) [] := by
    unfold cfg_BR cfg_F0
    simp only [encRight_one]
    execute 4
  obtain ⟨_, cfg_halt, h2, hnone⟩ := validStack5_halt_F0_nil (bumpHead (bumpHead L))
  exact ⟨⟨.BR, L, [(1, 0)], ⟨rfl, trivial⟩, rfl⟩, cfg_halt, stepPlus_trans h1 h2, hnone⟩

/-- Multi-step halting preimage in `ValidStack5`: `cfg_AL ((0, 0) :: L') []` steps to
 `cfg_FR (bumpHead (bumpHead L')) []` and halts. -/
private theorem validStack5_halt_AL_zero_nil (L' : List (ℕ × ℕ)) :
    ValidStack5 (cfg_AL ((0, 0) :: L') []) ∧
    ∃ cfg_halt, ((cfg_AL ((0, 0) :: L') []) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  have h1 : (cfg_AL ((0, 0) :: L') []) [target_tm]⊢⁺ cfg_FR (bumpHead (bumpHead L')) [] := by
    unfold cfg_AL cfg_FR
    simp only [encLeft_zero_sep0]
    execute 3
  obtain ⟨_, cfg_halt, h2, hnone⟩ := validStack5_halt_FR_nil (bumpHead (bumpHead L'))
  exact ⟨⟨.AL, (0, 0) :: L', [], trivial, rfl⟩, cfg_halt, stepPlus_trans h1 h2, hnone⟩

/-- Multi-step halting preimage in `ValidStack5`: `cfg_FR L [(2, 0)]` steps to
 `cfg_F0 ((1, 0) :: L) []` and halts. -/
private theorem validStack5_halt_FR_two_nil (L : List (ℕ × ℕ)) :
    ValidStack5 (cfg_FR L [(2, 0)]) ∧
    ∃ cfg_halt, ((cfg_FR L [(2, 0)]) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  have h1 : (cfg_FR L [(2, 0)]) [target_tm]⊢⁺ cfg_F0 ((1, 0) :: L) [] := by
    unfold cfg_FR cfg_F0
    simp only [encRight_two, encLeft_one_sep0]
    execute 5
  obtain ⟨_, cfg_halt, h2, hnone⟩ := validStack5_halt_F0_nil ((1, 0) :: L)
  exact ⟨⟨.FR, L, [(2, 0)], ⟨rfl, trivial⟩, rfl⟩, cfg_halt, stepPlus_trans h1 h2, hnone⟩

/-- Multi-step halting preimage in `ValidStack5`: `cfg_BR L [(0, 0), (1, 0)]` drains `(0, 0)` to
 `cfg_BR ((0, 0) :: L) [(1, 0)]`, transitions to `cfg_F0`, and halts. -/
private theorem validStack5_halt_BR_zero_one_nil (L : List (ℕ × ℕ)) :
    ValidStack5 (cfg_BR L [(0, 0), (1, 0)]) ∧
    ∃ cfg_halt, ((cfg_BR L [(0, 0), (1, 0)]) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  have h1 : (cfg_BR L [(0, 0), (1, 0)]) [target_tm]⊢⁺ cfg_BR ((0, 0) :: L) [(1, 0)] := by
    unfold cfg_BR
    simp only [encRight_zero, encLeft_zero_sep0]
    execute 2
  obtain ⟨_, cfg_halt, h2, hnone⟩ := validStack5_halt_BR_one_nil ((0, 0) :: L)
  exact ⟨⟨.BR, L, [(0, 0), (1, 0)], ⟨rfl, rfl, trivial⟩, rfl⟩,
    cfg_halt, stepPlus_trans h1 h2, hnone⟩
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩,
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    ⟨1, 1, 1, 2, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.C0, .F0, .FR, .AL, .BR, .CL], by decide, by intro m; cases m <;> decide⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer,
    stack_system_closed⟩

end BusyBeaver.M_1RB1LD_0LC0RA_1RA1LC_1RE0LC_HHH1RF_0RD0RB
