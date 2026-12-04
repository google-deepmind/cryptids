/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC`

Formal `HasStackReduction` proof for `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC`,
a 6-mode symmetric `(2, 2)`-separator pair-stack (`dSym = 1, sSym = 0`) with mod-2/mod-3
sweeps.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_HHH0RC

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 1 Dir.right)
  | 5, 0 => none
  | 5, 1 => some (some 2, Stmt.write 0 Dir.right)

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
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R) := rfl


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

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_mod2 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = encRight ((d, b % 2) :: R) := by
  simp only [encRight_cons, Nat.mod_mod]

private theorem encRight_zero_sep0 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_zero_sep1 (R : List (ℕ × ℕ)) :
    encRight ((0, 1) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_one_sep0 (R : List (ℕ × ℕ)) :
    encRight ((1, 0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_one_sep1 (R : List (ℕ × ℕ)) :
    encRight ((1,
      1) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_two_sep0 (R : List (ℕ × ℕ)) :
    encRight ((2,
      0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_two_sep1 (R : List (ℕ × ℕ)) :
    encRight ((2,
      1) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
        encRight R := rfl

private theorem encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (1 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_cons_simp (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm d 1, list_pow_add, listblank_append_right_assoc]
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

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil, encLeft_cons_one, encRight_cons_one,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, multiStep_zero]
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

private def cfg_A0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_A1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, encLeft L, [0] +> encRight R⟩⟩

private def cfg_B0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_C0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_AL (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{A}} ([0] +> encRight R)

private def cfg_BR (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{B}}> (encRight R)

private inductive StackMode
  | A0
  | A1
  | B0
  | C0
  | AL
  | BR
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .A0, L, R => cfg_A0 L R
  | .A1, L, R => cfg_A1 L R
  | .B0, L, R => cfg_B0 L R
  | .C0, L, R => cfg_C0 L R
  | .AL, L, R => cfg_AL L R
  | .BR, L, R => cfg_BR L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- Mode Closure Lemmas
-- ============================================================================

private theorem mode_A0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_A0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine ⟨cfg_BR (bumpHead L) R, ?_, Or.inl ⟨.BR, bumpHead L, R, rfl⟩⟩
  unfold cfg_A0 cfg_BR
  execute 1

private theorem mode_A1_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_A1 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine ⟨cfg_B0 (bumpHead L) R, ?_, Or.inl ⟨.B0, bumpHead L, R, rfl⟩⟩
  unfold cfg_A1 cfg_B0
  execute 1

private theorem mode_B0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_B0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨cfg_A0 [] (bumpHead R), ?_, Or.inl ⟨.A0, [], bumpHead R, rfl⟩⟩
    unfold cfg_B0 cfg_A0
    execute 1
  · rcases a with _ | ⟨_ | a'⟩
    · have hm := encLeft_mod2 0 b L'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_C0 L' (bumpHead (bumpHead R)), ?_, Or.inl ⟨.C0, L', bumpHead (bumpHead R), rfl⟩⟩
        unfold cfg_B0 cfg_C0
        rw [hm, hb, encLeft_zero_sep0]
        execute 2
      · refine
          ⟨cfg_A0 L' (bumpHead (bumpHead (bumpHead R))), ?_, Or.inl
            ⟨.A0, L', bumpHead (bumpHead (bumpHead R)), rfl⟩⟩
        unfold cfg_B0 cfg_A0
        rw [hm, hb, encLeft_zero_sep1]
        execute 3
    · have hm := encLeft_mod2 1 b L'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_A1 L' (bumpHead (bumpHead R)), ?_, Or.inl ⟨.A1, L', bumpHead (bumpHead R), rfl⟩⟩
        unfold cfg_B0 cfg_A1
        rw [hm, hb, encLeft_one_sep0]
        execute 3
      · refine
          ⟨cfg_B0 ((0, 0) :: L') (bumpHead (bumpHead R)), ?_, Or.inl
            ⟨.B0, (0, 0) :: L', bumpHead (bumpHead R), rfl⟩⟩
        unfold cfg_B0
        rw [hm, hb, encLeft_one_sep1, encLeft_zero_sep0]
        execute 4
    · refine
        ⟨cfg_AL ((a', b) :: L') (bumpHead (bumpHead R)), ?_, Or.inl
          ⟨.AL, (a', b) :: L', bumpHead (bumpHead R), rfl⟩⟩
      unfold cfg_B0 cfg_AL
      rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L']
      execute 3

private theorem mode_C0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨cfg_A0 [] (bumpHead R), ?_, Or.inl ⟨.A0, [], bumpHead R, rfl⟩⟩
    unfold cfg_C0 cfg_A0
    execute 1
  · rcases a with _ | ⟨_ | a'⟩
    · have hm := encLeft_mod2 0 b L'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_C0 L' (bumpHead (bumpHead R)), ?_, Or.inl ⟨.C0, L', bumpHead (bumpHead R), rfl⟩⟩
        unfold cfg_C0
        rw [hm, hb, encLeft_zero_sep0]
        execute 2
      · refine
          ⟨cfg_A0 L' (bumpHead (bumpHead (bumpHead R))), ?_, Or.inl
            ⟨.A0, L', bumpHead (bumpHead (bumpHead R)), rfl⟩⟩
        unfold cfg_C0 cfg_A0
        rw [hm, hb, encLeft_zero_sep1]
        execute 3
    · have hm := encLeft_mod2 1 b L'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_A1 L' (bumpHead (bumpHead R)), ?_, Or.inl ⟨.A1, L', bumpHead (bumpHead R), rfl⟩⟩
        unfold cfg_C0 cfg_A1
        rw [hm, hb, encLeft_one_sep0]
        execute 3
      · refine
          ⟨cfg_B0 ((0, 0) :: L') (bumpHead (bumpHead R)), ?_, Or.inl
            ⟨.B0, (0, 0) :: L', bumpHead (bumpHead R), rfl⟩⟩
        unfold cfg_C0 cfg_B0
        rw [hm, hb, encLeft_one_sep1, encLeft_zero_sep0]
        execute 4
    · refine
        ⟨cfg_AL ((a', b) :: L') (bumpHead (bumpHead R)), ?_, Or.inl
          ⟨.AL, (a', b) :: L', bumpHead (bumpHead R), rfl⟩⟩
      unfold cfg_C0 cfg_AL
      rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L']
      execute 3

private def pushZero (R : List (ℕ × ℕ)) : List (ℕ × ℕ) := (0, 0) :: R

private theorem al_peel_step (L' : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a' b : ℕ) :
    ((cfg_AL ((a' + 1 + 1, b) :: L') R) [target_tm]⊢⁺ cfg_AL ((a', b) :: L') (pushZero R)) := by
  unfold cfg_AL pushZero
  rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encRight_zero_sep0]
  execute 2

private theorem al_peel_all (L' : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a' b k : ℕ) :
    ((cfg_AL ((a' + 2 * k, b) :: L') R) [target_tm]⊢* cfg_AL ((a', b) :: L') (pushZero^[k] R)) := by
  induction k generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have hstep : ((cfg_AL ((a' + 2 * (k + 1), b) :: L') R) [target_tm]⊢⁺
                  cfg_AL ((a' + 2 * k, b) :: L') (pushZero R)) := by
      have h1 : a' + 2 * (k + 1) = (a' + 2 * k) + 1 + 1 := by omega
      rw [h1]
      exact al_peel_step L' R (a' + 2 * k) b
    have hrest := ih (pushZero R)
    have hcomb := stepPlus_stepStar (stepPlus_stepStar_stepPlus hstep hrest)
    rw [Function.iterate_succ]
    exact hcomb

private theorem al_peel_all_step (L' : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a' b k : ℕ) :
    ((cfg_AL ((a' + 2 * (k + 1), b) :: L') R) [target_tm]⊢⁺ cfg_AL ((a',
      b) :: L') (pushZero^[k] (pushZero R))) := by
  have hstep : ((cfg_AL ((a' + 2 * (k + 1), b) :: L') R) [target_tm]⊢⁺
                cfg_AL ((a' + 2 * k, b) :: L') (pushZero R)) := by
    have h1 : a' + 2 * (k + 1) = (a' + 2 * k) + 1 + 1 := by omega
    rw [h1]
    exact al_peel_step L' R (a' + 2 * k) b
  have hrest := al_peel_all L' (pushZero R) a' b k
  exact stepPlus_stepStar_stepPlus hstep hrest

private theorem mode_AL_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AL L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨cfg_B0 [(0, 0)] R, ?_, Or.inl ⟨.B0, [(0, 0)], R, rfl⟩⟩
    unfold cfg_AL cfg_B0
    rw [encLeft_zero_sep0]
    execute 1
  · rcases a with _ | ⟨_ | a'⟩
    · have hm := encLeft_mod2 0 b L'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_C0 L' ((0, 0) :: R), ?_, Or.inl ⟨.C0, L', (0, 0) :: R, rfl⟩⟩
        unfold cfg_AL cfg_C0
        rw [hm, hb, encLeft_zero_sep0, encRight_zero_sep0]
        execute 1
      · refine ⟨cfg_A0 L' ((1, 0) :: R), ?_, Or.inl ⟨.A0, L', (1, 0) :: R, rfl⟩⟩
        unfold cfg_AL cfg_A0
        rw [hm, hb, encLeft_zero_sep1, encRight_one_sep0]
        execute 2
    · have hm := encLeft_mod2 1 b L'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_A1 L' ((0, 0) :: R), ?_, Or.inl ⟨.A1, L', (0, 0) :: R, rfl⟩⟩
        unfold cfg_AL cfg_A1
        rw [hm, hb, encLeft_one_sep0, encRight_zero_sep0]
        execute 2
      · refine
          ⟨cfg_B0 ((0, 0) :: L') ((0, 0) :: R), ?_, Or.inl ⟨.B0, (0, 0) :: L', (0, 0) :: R, rfl⟩⟩
        unfold cfg_AL cfg_B0
        rw [hm, hb, encLeft_one_sep1, encLeft_zero_sep0, encRight_zero_sep0]
        execute 3
    · refine
        ⟨cfg_AL ((a', b) :: L') ((0, 0) :: R), al_peel_all_step L' R a' b 0, Or.inl
          ⟨.AL, (a', b) :: L', (0, 0) :: R, rfl⟩⟩

private theorem mode_BR_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · exact mode_B0_closed L []
  · rcases d with _ | ⟨_ | ⟨_ | d'⟩⟩
    · have hm := encRight_mod2 0 b R'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_BR ((0, 0) :: L) R', ?_, Or.inl ⟨.BR, (0, 0) :: L, R', rfl⟩⟩
        unfold cfg_BR
        rw [hm, hb, encRight_zero_sep0, encLeft_zero_sep0]
        execute 4
      · refine ⟨cfg_B0 ((0, 0) :: L) R', ?_, Or.inl ⟨.B0, (0, 0) :: L, R', rfl⟩⟩
        unfold cfg_BR cfg_B0
        rw [hm, hb, encRight_zero_sep1, encLeft_zero_sep0]
        execute 4
    · have hm := encRight_mod2 1 b R'
      rcases mod2_cases b with hb | hb
      · rcases R' with _ | ⟨⟨d2, b2⟩, R2⟩
        · refine
            ⟨⟨some F,
              ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> encLeft (bumpHead L), default⟩⟩, ?_, Or.inr rfl⟩
          unfold cfg_BR
          rw [hm, hb, encRight_one_sep0, encRight_nil]
          execute 3
        · rcases d2 with _ | d2'
          · have hm2 := encRight_mod2 0 b2 R2
            rcases mod2_cases b2 with hb2 | hb2
            · refine
                ⟨cfg_BR ((0, 1) :: bumpHead L) (bumpHead R2), ?_, Or.inl
                  ⟨.BR, (0, 1) :: bumpHead L, bumpHead R2, rfl⟩⟩
              unfold cfg_BR
              rw [hm, hb, encRight_one_sep0, hm2, hb2, encRight_zero_sep0, encLeft_zero_sep1,
                ← encRight_cons_one R2]
              simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
              execute 6
            · refine
                ⟨cfg_BR ((0, 1) :: bumpHead L) ((0, 0) :: R2), ?_, Or.inl
                  ⟨.BR, (0, 1) :: bumpHead L, (0, 0) :: R2, rfl⟩⟩
              unfold cfg_BR
              rw [hm, hb, encRight_one_sep0, hm2, hb2, encRight_zero_sep1, encLeft_zero_sep1,
                encRight_zero_sep0]
              execute 6
          · refine
              ⟨cfg_A0 (bumpHead L) ((d2' + 2, b2) :: R2), ?_, Or.inl
                ⟨.A0, bumpHead L, (d2' + 2, b2) :: R2, rfl⟩⟩
            unfold cfg_BR cfg_A0
            rw [hm, hb, encRight_one_sep0, encRight_succ (d2' + 1) b2 R2, encRight_succ d2' b2 R2,
              encRight_cons_simp d2' b2 R2]
            execute 9
      · refine
          ⟨⟨some F,
            ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> encLeft (bumpHead L), encRight R'⟩⟩, ?_, Or.inr rfl⟩
        unfold cfg_BR
        rw [hm, hb, encRight_one_sep1]
        execute 3
    · have hm := encRight_mod2 2 b R'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_B0 ((0, 0) :: bumpHead L) R', ?_, Or.inl ⟨.B0, (0, 0) :: bumpHead L, R', rfl⟩⟩
        unfold cfg_BR cfg_B0
        rw [hm, hb, encRight_two_sep0, encLeft_zero_sep0]
        execute 3
      · refine ⟨cfg_C0 (bumpHead L) ((1, 0) :: R'), ?_, Or.inl ⟨.C0, bumpHead L, (1, 0) :: R', rfl⟩⟩
        unfold cfg_BR cfg_C0
        rw [hm, hb, encRight_two_sep1, encRight_one_sep0]
        execute 5
    · refine
        ⟨cfg_BR ((0, 0) :: bumpHead L) ((d', b) :: R'), ?_, Or.inl
          ⟨.BR, (0, 0) :: bumpHead L, (d', b) :: R', rfl⟩⟩
      unfold cfg_BR
      rw [encRight_succ (d' + 2) b R', encRight_succ (d' + 1) b R', encRight_succ d' b R',
        encLeft_zero_sep0]
      execute 3

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | A0 => exact mode_A0_closed L R
  | A1 => exact mode_A1_closed L R
  | B0 => exact mode_B0_closed L R
  | C0 => exact mode_C0_closed L R
  | AL => exact mode_AL_closed L R
  | BR => exact mode_BR_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.BR, [(0, 0), (1, 0)], [(3, 0)], ?_, by decide, ⟨(3, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_BR
  rw [encLeft_zero_sep0, encLeft_one_sep0, encLeft_nil, zero_cons_default, encRight_succ 2 0 [],
    encRight_two_sep0, encRight_nil, zero_cons_default]
  execute 21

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
  refine Or.inl ⟨.B0, .C0, (0, 0), id, fun R => bumpHead (bumpHead R), ?_, ?_⟩
  · intro s; rcases s with _ | ⟨⟨_, _⟩, _⟩ <;> simp [bumpHead]
  · intro z L R
    dsimp only [evalStackCfg, id]
    unfold cfg_B0 cfg_C0
    rw [encLeft_zero_sep0]
    execute 2

-- ============================================================================
-- Tier 5D: Step-Closed Right-Stack Separator Invariant (`Inv681`),
-- Dead-Branch & Halting-Branch Elimination, and Multi-Step Contractions
-- ============================================================================

private def AllRightSepZero (R : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ R, p.2 % 2 = 0

private theorem allRightSepZero_nil : AllRightSepZero [] := by
  intro p hp; cases hp

private theorem allRightSepZero_cons {d b : ℕ} {R : List (ℕ × ℕ)}
    (hb : b % 2 = 0) (hR : AllRightSepZero R) :
    AllRightSepZero ((d, b) :: R) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp'
  · exact hb
  · exact hR p hp'

private theorem allRightSepZero_head {d b : ℕ} {R : List (ℕ × ℕ)}
    (h : AllRightSepZero ((d, b) :: R)) : b % 2 = 0 :=
  h (d, b) (List.Mem.head _)

private theorem allRightSepZero_tail {d b : ℕ} {R : List (ℕ × ℕ)}
    (h : AllRightSepZero ((d, b) :: R)) : AllRightSepZero R :=
  fun p hp => h p (List.Mem.tail _ hp)

private theorem allRightSepZero_bumpHead {R : List (ℕ × ℕ)}
    (h : AllRightSepZero R) : AllRightSepZero (bumpHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · exact allRightSepZero_cons rfl allRightSepZero_nil
  · exact allRightSepZero_cons (allRightSepZero_head h) (allRightSepZero_tail h)

/-- Step-closed invariant for ``: all right-stack entries have `b % 2 = 0`
 across all 6 canonical modes. -/
private def Inv681 (_ : StackMode) (_ R : List (ℕ × ℕ)) : Prop :=
  AllRightSepZero R

private theorem init_reaches_inv681 :
    ∃ m L R, ((init []) [target_tm]⊢⁺ evalStackCfg m L R) ∧ Inv681 m L R := by
  refine ⟨.B0, [(0, 0)], [], ?_, allRightSepZero_nil⟩
  rw [init_nil]
  dsimp only [evalStackCfg]; unfold cfg_B0
  rw [encLeft_zero_sep0, encLeft_nil, zero_cons_default, encRight_nil]
  execute 1

private theorem mode_A0_nonhalting_of_inv (L R : List (ℕ × ℕ)) (h : Inv681 .A0 L R) :
    ∃ m' L' R', ((cfg_A0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv681 m' L' R' := by
  refine ⟨.BR, bumpHead L, R, ?_, h⟩
  dsimp only [evalStackCfg]; unfold cfg_A0 cfg_BR
  execute 1

private theorem mode_A1_nonhalting_of_inv (L R : List (ℕ × ℕ)) (h : Inv681 .A1 L R) :
    ∃ m' L' R', ((cfg_A1 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv681 m' L' R' := by
  refine ⟨.B0, bumpHead L, R, ?_, h⟩
  dsimp only [evalStackCfg]; unfold cfg_A1 cfg_B0
  execute 1

private theorem mode_B0_nonhalting_of_inv (L R : List (ℕ × ℕ)) (h : Inv681 .B0 L R) :
    ∃ m' L' R', ((cfg_B0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv681 m' L' R' := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨.A0, [], bumpHead R, ?_, allRightSepZero_bumpHead h⟩
    dsimp only [evalStackCfg]; unfold cfg_B0 cfg_A0
    execute 1
  · rcases a with _ | ⟨_ | a'⟩
    · have hm := encLeft_mod2 0 b L'
      rcases mod2_cases b with hb | hb
      · refine
          ⟨.C0, L', bumpHead (bumpHead R),
            ?_, allRightSepZero_bumpHead (allRightSepZero_bumpHead h)⟩
        dsimp only [evalStackCfg]; unfold cfg_B0 cfg_C0
        rw [hm, hb, encLeft_zero_sep0]
        execute 2
      · refine ⟨.A0, L', bumpHead (bumpHead (bumpHead R)), ?_,
            allRightSepZero_bumpHead (allRightSepZero_bumpHead (allRightSepZero_bumpHead h))⟩
        dsimp only [evalStackCfg]; unfold cfg_B0 cfg_A0
        rw [hm, hb, encLeft_zero_sep1]
        execute 3
    · have hm := encLeft_mod2 1 b L'
      rcases mod2_cases b with hb | hb
      · refine
          ⟨.A1, L', bumpHead (bumpHead R),
            ?_, allRightSepZero_bumpHead (allRightSepZero_bumpHead h)⟩
        dsimp only [evalStackCfg]; unfold cfg_B0 cfg_A1
        rw [hm, hb, encLeft_one_sep0]
        execute 3
      · refine ⟨.B0, (0, 0) :: L', bumpHead (bumpHead R), ?_,
            allRightSepZero_bumpHead (allRightSepZero_bumpHead h)⟩
        dsimp only [evalStackCfg]; unfold cfg_B0
        rw [hm, hb, encLeft_one_sep1, encLeft_zero_sep0]
        execute 4
    · refine ⟨.AL, (a', b) :: L', bumpHead (bumpHead R), ?_,
          allRightSepZero_bumpHead (allRightSepZero_bumpHead h)⟩
      dsimp only [evalStackCfg]; unfold cfg_B0 cfg_AL
      rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L']
      execute 3

private theorem mode_C0_nonhalting_of_inv (L R : List (ℕ × ℕ)) (h : Inv681 .C0 L R) :
    ∃ m' L' R', ((cfg_C0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv681 m' L' R' := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨.A0, [], bumpHead R, ?_, allRightSepZero_bumpHead h⟩
    dsimp only [evalStackCfg]; unfold cfg_C0 cfg_A0
    execute 1
  · rcases a with _ | ⟨_ | a'⟩
    · have hm := encLeft_mod2 0 b L'
      rcases mod2_cases b with hb | hb
      · refine
          ⟨.C0, L', bumpHead (bumpHead R),
            ?_, allRightSepZero_bumpHead (allRightSepZero_bumpHead h)⟩
        dsimp only [evalStackCfg]; unfold cfg_C0
        rw [hm, hb, encLeft_zero_sep0]
        execute 2
      · refine ⟨.A0, L', bumpHead (bumpHead (bumpHead R)), ?_,
            allRightSepZero_bumpHead (allRightSepZero_bumpHead (allRightSepZero_bumpHead h))⟩
        dsimp only [evalStackCfg]; unfold cfg_C0 cfg_A0
        rw [hm, hb, encLeft_zero_sep1]
        execute 3
    · have hm := encLeft_mod2 1 b L'
      rcases mod2_cases b with hb | hb
      · refine
          ⟨.A1, L', bumpHead (bumpHead R),
            ?_, allRightSepZero_bumpHead (allRightSepZero_bumpHead h)⟩
        dsimp only [evalStackCfg]; unfold cfg_C0 cfg_A1
        rw [hm, hb, encLeft_one_sep0]
        execute 3
      · refine ⟨.B0, (0, 0) :: L', bumpHead (bumpHead R), ?_,
            allRightSepZero_bumpHead (allRightSepZero_bumpHead h)⟩
        dsimp only [evalStackCfg]; unfold cfg_C0 cfg_B0
        rw [hm, hb, encLeft_one_sep1, encLeft_zero_sep0]
        execute 4
    · refine ⟨.AL, (a', b) :: L', bumpHead (bumpHead R), ?_,
          allRightSepZero_bumpHead (allRightSepZero_bumpHead h)⟩
      dsimp only [evalStackCfg]; unfold cfg_C0 cfg_AL
      rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L']
      execute 3

private theorem mode_AL_nonhalting_of_inv (L R : List (ℕ × ℕ)) (h : Inv681 .AL L R) :
    ∃ m' L' R', ((cfg_AL L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv681 m' L' R' := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨.B0, [(0, 0)], R, ?_, h⟩
    dsimp only [evalStackCfg]; unfold cfg_AL cfg_B0
    rw [encLeft_zero_sep0]
    execute 1
  · rcases a with _ | ⟨_ | a'⟩
    · have hm := encLeft_mod2 0 b L'
      rcases mod2_cases b with hb | hb
      · refine ⟨.C0, L', (0, 0) :: R, ?_, allRightSepZero_cons rfl h⟩
        dsimp only [evalStackCfg]; unfold cfg_AL cfg_C0
        rw [hm, hb, encLeft_zero_sep0, encRight_zero_sep0]
        execute 1
      · refine ⟨.A0, L', (1, 0) :: R, ?_, allRightSepZero_cons rfl h⟩
        dsimp only [evalStackCfg]; unfold cfg_AL cfg_A0
        rw [hm, hb, encLeft_zero_sep1, encRight_one_sep0]
        execute 2
    · have hm := encLeft_mod2 1 b L'
      rcases mod2_cases b with hb | hb
      · refine ⟨.A1, L', (0, 0) :: R, ?_, allRightSepZero_cons rfl h⟩
        dsimp only [evalStackCfg]; unfold cfg_AL cfg_A1
        rw [hm, hb, encLeft_one_sep0, encRight_zero_sep0]
        execute 2
      · refine ⟨.B0, (0, 0) :: L', (0, 0) :: R, ?_, allRightSepZero_cons rfl h⟩
        dsimp only [evalStackCfg]; unfold cfg_AL cfg_B0
        rw [hm, hb, encLeft_one_sep1, encLeft_zero_sep0, encRight_zero_sep0]
        execute 3
    · refine ⟨.AL, (a', b) :: L', (0, 0) :: R, ?_, allRightSepZero_cons rfl h⟩
      dsimp only [evalStackCfg]; unfold cfg_AL
      rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encRight_zero_sep0]
      execute 2

/-- Under `Inv681`, every `b % 2 = 1` branch on `R` in `mode_BR` (including the halting
 branch `R = (1, b) :: R'` with `b % 2 = 1`) is unreachable, leaving `R = [(1, b)]`
 (`b % 2 = 0`) as the sole halting exit in the entire machine. -/
private theorem mode_BR_step_of_inv (L R : List (ℕ × ℕ)) (h : Inv681 .BR L R) :
    (∃ m' L' R', ((cfg_BR L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv681 m' L' R') ∨
    (∃ b, b % 2 = 0 ∧ R = [(1, b)]) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · exact Or.inl (mode_B0_nonhalting_of_inv L [] h)
  · have hb : b % 2 = 0 := allRightSepZero_head h
    have hR' : AllRightSepZero R' := allRightSepZero_tail h
    rcases d with _ | ⟨_ | ⟨_ | d'⟩⟩
    · refine Or.inl ⟨.BR, (0, 0) :: L, R', ?_, hR'⟩
      dsimp only [evalStackCfg]; unfold cfg_BR
      rw [encRight_mod2 0 b R', hb, encRight_zero_sep0, encLeft_zero_sep0]
      execute 4
    · rcases R' with _ | ⟨⟨d2, b2⟩, R2⟩
      · exact Or.inr ⟨b, hb, rfl⟩
      · have hb2 : b2 % 2 = 0 := allRightSepZero_head hR'
        have hR2 : AllRightSepZero R2 := allRightSepZero_tail hR'
        rcases d2 with _ | d2'
        · refine Or.inl ⟨.BR, (0, 1) :: bumpHead L, bumpHead R2, ?_, allRightSepZero_bumpHead hR2⟩
          dsimp only [evalStackCfg]; unfold cfg_BR
          rw [encRight_mod2 1 b ((0, b2) :: R2), hb, encRight_one_sep0,
              encRight_mod2 0 b2 R2, hb2, encRight_zero_sep0, encLeft_zero_sep1,
                ← encRight_cons_one R2]
          simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
          execute 6
        · refine Or.inl ⟨.A0, bumpHead L, (d2' + 2, b2) :: R2, ?_, allRightSepZero_cons hb2 hR2⟩
          dsimp only [evalStackCfg]; unfold cfg_BR cfg_A0
          rw [encRight_mod2 1 b ((d2' + 1, b2) :: R2), hb, encRight_one_sep0,
              encRight_succ (d2' + 1) b2 R2, encRight_succ d2' b2 R2, encRight_cons_simp d2' b2 R2]
          execute 9
    · refine Or.inl ⟨.B0, (0, 0) :: bumpHead L, R', ?_, hR'⟩
      dsimp only [evalStackCfg]; unfold cfg_BR cfg_B0
      rw [encRight_mod2 2 b R', hb, encRight_two_sep0, encLeft_zero_sep0]
      execute 3
    · refine Or.inl ⟨.BR, (0, 0) :: bumpHead L, (d', b) :: R', ?_, allRightSepZero_cons hb hR'⟩
      dsimp only [evalStackCfg]; unfold cfg_BR
      rw [encRight_succ (d' + 2) b R', encRight_succ (d' + 1) b R', encRight_succ d' b R',
        encLeft_zero_sep0]
      execute 3

private theorem al_mod2_step (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_AL ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_AL ((a, b) :: L) ((0, 0) :: R) := by
  unfold cfg_AL
  rw [encLeft_succ (a + 1) b L, encLeft_succ a b L, encRight_zero_sep0]
  execute 2

private theorem al_mod2_two_steps (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_AL ((a + 4, b) :: L) R) [target_tm]⊢⁺ cfg_AL ((a, b) :: L) ((0, 0) :: (0, 0) :: R) :=
  stepPlus_trans (al_mod2_step (a + 2) b L R) (al_mod2_step a b L ((0, 0) :: R))

private theorem br_mod3_step (d b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_BR L ((d + 3, b) :: R)) [target_tm]⊢⁺ cfg_BR ((0, 0) :: bumpHead L) ((d, b) :: R) := by
  unfold cfg_BR
  rw [encRight_succ (d + 2) b R, encRight_succ (d + 1) b R, encRight_succ d b R, encLeft_zero_sep0]
  execute 3

private theorem br_mod3_two_steps (d b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_BR L ((d + 6, b) :: R)) [target_tm]⊢⁺
    cfg_BR ((0, 0) :: (1, 0) :: bumpHead L) ((d, b) :: R) :=
  stepPlus_trans (br_mod3_step (d + 3) b L R) (br_mod3_step d b ((0, 0) :: bumpHead L) R)

private theorem c0_zero_sep0_step (L R : List (ℕ × ℕ)) :
    (cfg_C0 ((0, 0) :: L) R) [target_tm]⊢⁺ cfg_C0 L (bumpHead (bumpHead R)) := by
  unfold cfg_C0
  rw [encLeft_zero_sep0]
  execute 2

private theorem c0_zero_sep0_two_steps (L R : List (ℕ × ℕ)) :
    (cfg_C0 ((0, 0) :: (0, 0) :: L) R) [target_tm]⊢⁺
    cfg_C0 L (bumpHead (bumpHead (bumpHead (bumpHead R)))) :=
  stepPlus_trans (c0_zero_sep0_step ((0, 0) :: L) R) (c0_zero_sep0_step L (bumpHead (bumpHead R)))

-- ============================================================================
-- Section 7B: Step-Closed `ValidStack681` Subsystem, Safe Shields & Halting Preimages
-- ============================================================================

/-- Configuration-level validity predicate `ValidStack681`: the configuration belongs to
`IsInStackSystem` and satisfies the step-closed right-separator invariant `Inv681`
(`AllRightSepZero R`). -/
private def ValidStack681 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R ∧ Inv681 m L R

private theorem validStack681_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack681 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem init_reaches_validStack681 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack681 cfg₀ := by
  obtain ⟨m, L, R, hstep, hinv⟩ := init_reaches_inv681
  exact ⟨evalStackCfg m L R, hstep, m, L, R, rfl, hinv⟩

/-- Boundary non-halting shield for Mode `BR`: the right stack `R` is not a singleton
with digit `1` (`∀ b, R ≠ [(1, b)]`). -/
private def SafeBR681 (R : List (ℕ × ℕ)) : Prop :=
  ∀ b, R ≠ [(1, b)]

/-- Under `Inv681 .BR L R` and `SafeBR681 R`, Mode `BR` is 100% halt-free and steps to a
`ValidStack681` configuration. -/
private theorem mode_BR_safe_nonhalting (L R : List (ℕ × ℕ))
    (hinv : Inv681 .BR L R) (hsafe : SafeBR681 R) :
    ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧ ValidStack681 cfg' := by
  rcases mode_BR_step_of_inv L R hinv with ⟨m', L', R', hstep, hinv'⟩ | ⟨b, _, hR⟩
  · exact ⟨evalStackCfg m' L' R', hstep, m', L', R', rfl, hinv'⟩
  · exact False.elim (hsafe b hR)

/-- Constructive halting counterexample 1 for `ValidStack681`:
`cfg_BR L [(1, 0)]` satisfies `ValidStack681` (`AllRightSepZero [(1, 0)]`),
  yet halts in 3 TM steps. -/
private theorem validStack681_halt_BR_one_singleton (L : List (ℕ × ℕ)) :
    ValidStack681 (cfg_BR L [(1, 0)]) ∧
    ∃ cfg', ((cfg_BR L [(1, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨.BR, L, [(1, 0)], rfl, allRightSepZero_cons rfl allRightSepZero_nil⟩,
    ⟨some F, ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> encLeft (bumpHead L), default⟩⟩, ?_, rfl⟩
  unfold cfg_BR
  rw [encRight_one_sep0, encRight_nil]
  execute 3

/-- `ValidStack681` is step-closed across all 6 stack modes: every `ValidStack681`
configuration either steps in `≥ 1` steps to another `ValidStack681` configuration or
halts (exclusively at `cfg_BR L [(1, b)]` with `b % 2 = 0`). -/
private theorem validStack681_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack681 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack681 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl, hinv⟩
  cases m with
  | A0 =>
    obtain ⟨m', L', R', hstep, hinv'⟩ := mode_A0_nonhalting_of_inv L R hinv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', rfl, hinv'⟩⟩
  | A1 =>
    obtain ⟨m', L', R', hstep, hinv'⟩ := mode_A1_nonhalting_of_inv L R hinv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', rfl, hinv'⟩⟩
  | B0 =>
    obtain ⟨m', L', R', hstep, hinv'⟩ := mode_B0_nonhalting_of_inv L R hinv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', rfl, hinv'⟩⟩
  | C0 =>
    obtain ⟨m', L', R', hstep, hinv'⟩ := mode_C0_nonhalting_of_inv L R hinv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', rfl, hinv'⟩⟩
  | AL =>
    obtain ⟨m', L', R', hstep, hinv'⟩ := mode_AL_nonhalting_of_inv L R hinv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', rfl, hinv'⟩⟩
  | BR =>
    rcases mode_BR_step_of_inv L R hinv with ⟨m', L', R', hstep, hinv'⟩ | ⟨b, hb, rfl⟩
    · exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', rfl, hinv'⟩⟩
    · refine ⟨⟨some F, ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> encLeft (bumpHead L), default⟩⟩,
        ?_, Or.inr rfl⟩
      dsimp only [evalStackCfg]; unfold cfg_BR
      rw [encRight_mod2 1 b [], hb, encRight_one_sep0, encRight_nil]
      execute 3

/-- Constructive halting preimage 2 for `ValidStack681`:
`cfg_A0 L [(1, 0)]` satisfies `ValidStack681`, steps in 1 TM step to
`cfg_BR (bumpHead L) [(1, 0)]`, and halts in 4 TM steps total. -/
private theorem validStack681_halt_A0_one_singleton (L : List (ℕ × ℕ)) :
    ValidStack681 (cfg_A0 L [(1, 0)]) ∧
    ∃ cfg', ((cfg_A0 L [(1, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have h1 : (cfg_A0 L [(1, 0)]) [target_tm]⊢⁺ cfg_BR (bumpHead L) [(1, 0)] := by
    unfold cfg_A0 cfg_BR; execute 1
  obtain ⟨_, cfg', h2, hhalt⟩ := validStack681_halt_BR_one_singleton (bumpHead L)
  exact ⟨⟨.A0, L, [(1, 0)], rfl, allRightSepZero_cons rfl allRightSepZero_nil⟩,
    cfg', stepPlus_trans h1 h2, hhalt⟩

/-- Constructive halting preimage 3 for `ValidStack681`:
`cfg_AL ((0, 1) :: L') []` satisfies `ValidStack681`, steps in 2 TM steps to
`cfg_A0 L' [(1, 0)]`, and halts in 6 TM steps total. -/
private theorem validStack681_halt_AL_zero_sep1_nil (L' : List (ℕ × ℕ)) :
    ValidStack681 (cfg_AL ((0, 1) :: L') []) ∧
    ∃ cfg', ((cfg_AL ((0, 1) :: L') []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have h1 : (cfg_AL ((0, 1) :: L') []) [target_tm]⊢⁺ cfg_A0 L' [(1, 0)] := by
    unfold cfg_AL cfg_A0
    rw [encLeft_zero_sep1, encRight_one_sep0]
    execute 2
  obtain ⟨_, cfg', h2, hhalt⟩ := validStack681_halt_A0_one_singleton L'
  exact ⟨⟨.AL, (0, 1) :: L', [], rfl, allRightSepZero_nil⟩, cfg', stepPlus_trans h1 h2, hhalt⟩

/-- Constructive halting preimage 4 for `ValidStack681`:
`cfg_B0 [] [(0, 0)]` satisfies `ValidStack681`, steps in 1 TM step to `cfg_A0 [] [(1, 0)]`,
and halts in 5 TM steps total. -/
private theorem validStack681_halt_B0_nil_zero_singleton :
    ValidStack681 (cfg_B0 [] [(0, 0)]) ∧
    ∃ cfg', ((cfg_B0 [] [(0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have h1 : (cfg_B0 [] [(0, 0)]) [target_tm]⊢⁺ cfg_A0 [] [(1, 0)] := by
    unfold cfg_B0 cfg_A0; execute 1
  obtain ⟨_, cfg', h2, hhalt⟩ := validStack681_halt_A0_one_singleton []
  exact ⟨⟨.B0, [], [(0, 0)], rfl, allRightSepZero_cons rfl allRightSepZero_nil⟩,
    cfg', stepPlus_trans h1 h2, hhalt⟩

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
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encRight_zero_sep0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head d' b' R''] at h1; contradiction
    · rw [hb1, encRight_zero_sep1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head d' b' R''] at h1; contradiction
  · rw [encRight_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encRight_head] at h1
    contradiction

private theorem valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | A0 => exact ⟨A, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | A1 => exact ⟨A, .id [], .id [0], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | B0 => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | C0 => exact ⟨C, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | AL => exact ⟨A, .id [], .id [0], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | BR => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩,
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    ⟨1, 1, 1, 2, 1, 1, 1, 2, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.A0, .A1, .B0, .C0, .AL, .BR], by decide, by intro m; cases m <;> decide⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer,
    stack_system_closed⟩

end BusyBeaver.M_1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_HHH0RC
