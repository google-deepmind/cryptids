/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC`

Formal `HasStackReduction` proof for `1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC`,
a 6-mode asymmetric `(3, 2)`-separator pair-stack (`dSym = 1, sSym = 0`) with mod-3
separator sweeps.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_HHH1RC

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 2, Stmt.write 1 Dir.right)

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
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 3))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 3))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R) := rfl


private theorem encLeft_mod3 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 3) :: L) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encLeft_zero_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_zero_sep1 (L : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_zero_sep2 (L : List (ℕ × ℕ)) :
    encLeft ((0,
      2) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_one_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_one_sep1 (L : List (ℕ × ℕ)) :
    encLeft ((1,
      1) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_one_sep2 (L : List (ℕ × ℕ)) :
    encLeft ((1,
      2) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft
        L := rfl

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_cons_simp (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 3)) +> encLeft L)) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm a 1, list_pow_add, listblank_append_right_assoc]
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

private def cfg_B0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_C0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_D0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_AL1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, [0] +> encLeft L, encRight R⟩⟩

private def cfg_DL (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{D}} (encRight R)

private inductive StackMode
  | A0
  | B0
  | C0
  | D0
  | AL1
  | DL
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .A0, L, R => cfg_A0 L R
  | .B0, L, R => cfg_B0 L R
  | .C0, L, R => cfg_C0 L R
  | .D0, L, R => cfg_D0 L R
  | .AL1, L, R => cfg_AL1 L R
  | .DL, L, R => cfg_DL L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- Helper & Mode Closure Lemmas
-- ============================================================================

private theorem f_chain (R : List (ℕ × ℕ)) :
    ∀ (Z : ListBlank (Fin 2)) (L' : List (ℕ × ℕ)),
      (1 : Fin 2) >> Z = encLeft L' →
      ∃ cfg', ((Z {{F}}> (encRight R)) [target_tm]⊢* cfg') ∧
              (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  induction R with
  | nil =>
    intro Z L' _
    refine ⟨⟨some F, ⟨0, Z, default⟩⟩, ⟨0, rfl⟩, Or.inr rfl⟩
  | cons hd R' ih =>
    rcases hd with ⟨d, b⟩
    intro Z L' hZ
    rcases d with _ | ⟨_ | d'⟩
    · have hm := encRight_mod2 0 b R'
      rcases mod2_cases b with hb0 | hb1
      · refine ⟨cfg_C0 L' R', ?_, Or.inl ⟨.C0, L', R', rfl⟩⟩
        unfold cfg_C0
        rw [hm, hb0, encRight_zero_sep0, ← hZ]
        exact stepPlus_stepStar (by execute 1)
      · refine ⟨cfg_DL L' ((0, 0) :: R'), ?_, Or.inl ⟨.DL, L', (0, 0) :: R', rfl⟩⟩
        unfold cfg_DL
        rw [hm, hb1, encRight_zero_sep1, encRight_zero_sep0, ← hZ]
        exact stepPlus_stepStar (by execute 2)
    · have hm := encRight_mod2 1 b R'
      rcases mod2_cases b with hb0 | hb1
      · have h1 : (Z {{F}}> (encRight ((1, b) :: R'))) [target_tm]⊢*
            (((0 : Fin 2) >> (0 : Fin 2) >> encLeft L') {{F}}> (encRight R')) := by
          rw [hm, hb0, encRight_one_sep0, ← hZ]
          exact stepPlus_stepStar (by execute 3)
        obtain ⟨cfg', h2, h3⟩ := ih ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L') ((0, 1) :: L') rfl
        exact ⟨cfg', stepStar_trans h1 h2, h3⟩
      · refine
          ⟨⟨some F, ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> encLeft L', encRight R'⟩⟩, ?_, Or.inr rfl⟩
        rw [hm, hb1, encRight_one_sep1, ← hZ]
        exact stepPlus_stepStar (by execute 3)
    · refine ⟨cfg_A0 L' ((d', b) :: R'), ?_, Or.inl ⟨.A0, L', (d', b) :: R', rfl⟩⟩
      unfold cfg_A0
      rw [encRight_succ (d' + 1) b R', encRight_succ d' b R', encRight_cons_simp d' b R', ← hZ]
      exact stepPlus_stepStar (by execute 3)

private theorem mode_BR_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', (((encLeft L) {{B}}> (encRight R)) [target_tm]⊢* cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | ⟨_ | d'⟩, b⟩, R'⟩
  · exact ⟨cfg_B0 L [], ⟨0, rfl⟩, Or.inl ⟨.B0, L, [], rfl⟩⟩
  · have hm := encRight_mod2 0 b R'
    rcases mod2_cases b with hb0 | hb1
    · refine ⟨cfg_D0 L (bumpHead R'), ?_, Or.inl ⟨.D0, L, bumpHead R', rfl⟩⟩
      unfold cfg_D0
      rw [hm, hb0, encRight_zero_sep0]
      exact stepPlus_stepStar (by execute 2)
    · refine ⟨cfg_D0 L ((0, 0) :: R'), ?_, Or.inl ⟨.D0, L, (0, 0) :: R', rfl⟩⟩
      unfold cfg_D0
      rw [hm, hb1, encRight_zero_sep1, encRight_zero_sep0]
      exact stepPlus_stepStar (by execute 2)
  · have hm := encRight_mod2 1 b R'
    rcases mod2_cases b with hb0 | hb1
    · have h1 : (((encLeft L) {{B}}> (encRight ((1, b) :: R')))) [target_tm]⊢*
          (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L) {{F}}> (encRight R')) := by
        rw [hm, hb0, encRight_one_sep0]
        exact stepPlus_stepStar (by execute 3)
      obtain
        ⟨cfg',
          h2, h3⟩ := f_chain R' ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L) ((0,
            2) :: L) rfl
      exact ⟨cfg', stepStar_trans h1 h2, h3⟩
    · refine
        ⟨⟨some F,
          ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L, encRight R'⟩⟩, ?_, Or.inr rfl⟩
      rw [hm, hb1, encRight_one_sep1]
      exact stepPlus_stepStar (by execute 3)
  · refine ⟨cfg_AL1 L ((d', b) :: R'), ?_, Or.inl ⟨.AL1, L, (d', b) :: R', rfl⟩⟩
    unfold cfg_AL1
    rw [encRight_succ (d' + 1) b R', encRight_succ d' b R', encRight_cons_simp d' b R']
    exact stepPlus_stepStar (by execute 3)

private theorem mode_A0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_A0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  have h1 : (cfg_A0 L R) [target_tm]⊢⁺ ((encLeft (bumpHead L)) {{B}}> (encRight R)) := by
    unfold cfg_A0
    execute 1
  obtain ⟨cfg', h2, h3⟩ := mode_BR_closed (bumpHead L) R
  exact ⟨cfg', stepPlus_stepStar_stepPlus h1 h2, h3⟩

private theorem mode_AL1_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AL1 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  have h1 : (cfg_AL1 L R) [target_tm]⊢⁺ ((encLeft ((0, 0) :: L)) {{B}}> (encRight R)) := by
    unfold cfg_AL1
    rw [encLeft_zero_sep0]
    execute 1
  obtain ⟨cfg', h2, h3⟩ := mode_BR_closed ((0, 0) :: L) R
  exact ⟨cfg', stepPlus_stepStar_stepPlus h1 h2, h3⟩

private theorem mode_B0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_B0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | d', b⟩, R'⟩
  · refine ⟨cfg_C0 (bumpHead L) [], ?_, Or.inl ⟨.C0, bumpHead L, [], rfl⟩⟩
    unfold cfg_B0 cfg_C0
    execute 1
  · have hm := encRight_mod2 0 b R'
    rcases mod2_cases b with hb0 | hb1
    · have h1 : (cfg_B0 L ((0, b) :: R')) [target_tm]⊢⁺
          (((0 : Fin 2) >> (0 : Fin 2) >> encLeft (bumpHead L)) {{F}}> (encRight R')) := by
        unfold cfg_B0
        rw [hm, hb0, encRight_zero_sep0]
        execute 3
      obtain
        ⟨cfg',
          h2, h3⟩ := f_chain R' ((0 : Fin 2) >> (0 : Fin 2) >> encLeft (bumpHead L)) ((0,
            1) :: bumpHead L) rfl
      exact ⟨cfg', stepPlus_stepStar_stepPlus h1 h2, h3⟩
    · refine
        ⟨⟨some F,
          ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> encLeft (bumpHead L), encRight R'⟩⟩, ?_, Or.inr rfl⟩
      unfold cfg_B0
      rw [hm, hb1, encRight_zero_sep1]
      execute 3
  · refine ⟨cfg_A0 (bumpHead L) ((d', b) :: R'), ?_, Or.inl ⟨.A0, bumpHead L, (d', b) :: R', rfl⟩⟩
    unfold cfg_B0 cfg_A0
    rw [encRight_succ d' b R', encRight_cons_simp d' b R']
    execute 3

private theorem mode_C0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine ⟨cfg_DL L (bumpHead R), ?_, Or.inl ⟨.DL, L, bumpHead R, rfl⟩⟩
  unfold cfg_C0 cfg_DL
  execute 1

private theorem mode_D0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_D0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | a', b⟩, L'⟩
  · refine ⟨cfg_C0 [(0, 0)] R, ?_, Or.inl ⟨.C0, [(0, 0)], R, rfl⟩⟩
    unfold cfg_D0 cfg_C0
    rw [encLeft_nil, encLeft_zero_sep0, encLeft_nil]
    execute 2
  · have hm := encLeft_mod3 0 b L'
    rcases mod3_cases b with hb0 | hb1 | hb2
    · refine ⟨cfg_C0 (bumpHead L') (bumpHead R), ?_, Or.inl ⟨.C0, bumpHead L', bumpHead R, rfl⟩⟩
      unfold cfg_D0 cfg_C0
      rw [hm, hb0, encLeft_zero_sep0]
      execute 5
    · refine ⟨cfg_C0 ((0, 0) :: L') (bumpHead R), ?_, Or.inl ⟨.C0, (0, 0) :: L', bumpHead R, rfl⟩⟩
      unfold cfg_D0 cfg_C0
      rw [hm, hb1, encLeft_zero_sep1, encLeft_zero_sep0]
      execute 5
    · refine ⟨cfg_C0 ((0, 1) :: L') (bumpHead R), ?_, Or.inl ⟨.C0, (0, 1) :: L', bumpHead R, rfl⟩⟩
      unfold cfg_D0 cfg_C0
      rw [hm, hb2, encLeft_zero_sep2, encLeft_zero_sep1]
      execute 5
  · refine ⟨cfg_D0 ((a', b) :: L') (bumpHead R), ?_, Or.inl ⟨.D0, (a', b) :: L', bumpHead R, rfl⟩⟩
    unfold cfg_D0
    rw [encLeft_succ a' b L']
    execute 3

private theorem mode_DL_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DL L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | ⟨_ | a'⟩, b⟩, L'⟩
  · refine ⟨cfg_C0 [(0, 0)] R, ?_, Or.inl ⟨.C0, [(0, 0)], R, rfl⟩⟩
    unfold cfg_DL cfg_C0
    rw [encLeft_nil, encLeft_zero_sep0, encLeft_nil]
    execute 2
  · have hm := encLeft_mod3 0 b L'
    rcases mod3_cases b with hb0 | hb1 | hb2
    · refine ⟨cfg_B0 (bumpHead L') R, ?_, Or.inl ⟨.B0, bumpHead L', R, rfl⟩⟩
      unfold cfg_DL cfg_B0
      rw [hm, hb0, encLeft_zero_sep0]
      execute 2
    · refine ⟨cfg_B0 ((0, 0) :: L') R, ?_, Or.inl ⟨.B0, (0, 0) :: L', R, rfl⟩⟩
      unfold cfg_DL cfg_B0
      rw [hm, hb1, encLeft_zero_sep1, encLeft_zero_sep0]
      execute 2
    · refine ⟨cfg_B0 ((0, 1) :: L') R, ?_, Or.inl ⟨.B0, (0, 1) :: L', R, rfl⟩⟩
      unfold cfg_DL cfg_B0
      rw [hm, hb2, encLeft_zero_sep2, encLeft_zero_sep1]
      execute 2
  · have hm := encLeft_mod3 1 b L'
    rcases mod3_cases b with hb0 | hb1 | hb2
    · refine ⟨cfg_D0 L' ((0, 0) :: R), ?_, Or.inl ⟨.D0, L', (0, 0) :: R, rfl⟩⟩
      unfold cfg_DL cfg_D0
      rw [hm, hb0, encLeft_one_sep0, encRight_zero_sep0]
      execute 2
    · refine ⟨cfg_C0 (bumpHead L') ((0, 0) :: R), ?_, Or.inl ⟨.C0, bumpHead L', (0, 0) :: R, rfl⟩⟩
      unfold cfg_DL cfg_C0
      rw [hm, hb1, encLeft_one_sep1, encRight_zero_sep0]
      execute 4
    · refine ⟨cfg_C0 ((0, 0) :: L') ((0, 0) :: R), ?_, Or.inl ⟨.C0, (0, 0) :: L', (0, 0) :: R, rfl⟩⟩
      unfold cfg_DL cfg_C0
      rw [hm, hb2, encLeft_one_sep2, encLeft_zero_sep0, encRight_zero_sep0]
      execute 4
  · refine ⟨cfg_DL ((a', b) :: L') ((0, 0) :: R), ?_, Or.inl ⟨.DL, (a', b) :: L', (0, 0) :: R, rfl⟩⟩
    unfold cfg_DL
    rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encLeft_cons_simp a' b L',
      encRight_zero_sep0]
    execute 2

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | A0 => exact mode_A0_closed L R
  | B0 => exact mode_B0_closed L R
  | C0 => exact mode_C0_closed L R
  | D0 => exact mode_D0_closed L R
  | AL1 => exact mode_AL1_closed L R
  | DL => exact mode_DL_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.DL, [(0, 0)], [(1, 0), (0, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_DL
  rw [encLeft_zero_sep0, encLeft_nil, zero_cons_default, encRight_one_sep0, encRight_zero_sep0,
    encRight_nil, zero_cons_default]
  execute 8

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
  refine Or.inl ⟨.DL, .B0, (0, 0), fun z => (z.1 + 1, z.2), id, fun _ => Nat.le_refl _, ?_⟩
  intro ⟨a, b⟩ L R
  dsimp only [evalStackCfg, id]
  have h : ((a + 1, b) :: L) = bumpHead ((a, b) :: L) := rfl
  rw [h]
  unfold cfg_DL cfg_B0
  rw [encLeft_zero_sep0]
  execute 2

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
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
      default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod3] at h
    rcases mod3_cases b with hb0 | hb1 | hb2
    · rw [hb0, encLeft_zero_sep0] at h
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h1 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
        simp at h1
      · have h1 := congrArg (fun s => s.tail.tail.head) h
        simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encLeft_head] at h1
        contradiction
    · rw [hb1, encLeft_zero_sep1] at h
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h1 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
        simp at h1
      · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
        simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encLeft_head] at h1
        contradiction
    · rw [hb2, encLeft_zero_sep2] at h
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h1 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
        simp at h1
      · have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encLeft_head] at h1
        contradiction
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
  | B0 => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | C0 => exact ⟨C, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | D0 => exact ⟨D, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | AL1 => exact ⟨A, .id [0], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | DL => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

-- ============================================================================
-- Section 7B: Right-Stack Separator Invariant (`b % 2 = 0`) & Halt-Free Modes
-- ============================================================================

/-- Every pair pushed onto `R` across all 6 modes of `` has even separator `b % 2 = 0`!
 Under `AllRightSepZero R`, all three `b % 2 = 1` halting branches in `B0`, `BR`, and `f_chain`
 are 100% unreachable, leaving only `f_chain []` (`R = []`)! -/
private def AllRightSepZero : List (ℕ × ℕ) → Prop
  | [] => True
  | (_, b) :: R => b % 2 = 0 ∧ AllRightSepZero R

private theorem allRightSepZero_bumpHead {R : List (ℕ × ℕ)} (h : AllRightSepZero R) :
    AllRightSepZero (bumpHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · exact ⟨rfl, trivial⟩
  · exact ⟨h.1, h.2⟩

private def Inv507 (_m : StackMode) (_L R : List (ℕ × ℕ)) : Prop :=
  AllRightSepZero R

private theorem init_reaches_inv507 :
    ∃ m L R, ((init []) [target_tm]⊢⁺ evalStackCfg m L R) ∧ Inv507 m L R := by
  refine ⟨.B0, [(0, 0)], [], ?_, trivial⟩
  rw [init_nil]
  dsimp only [evalStackCfg]
  unfold cfg_B0
  rw [encLeft_zero_sep0, encLeft_nil, zero_cons_default, encRight_nil]
  execute 1

/-- Mode `C0` is 100% halt-free and preserves `AllRightSepZero R`. -/
private theorem mode_C0_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hR : AllRightSepZero R) :
    ∃ m' L' R', ((cfg_C0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ AllRightSepZero R' := by
  refine ⟨.DL, L, bumpHead R, ?_, allRightSepZero_bumpHead hR⟩
  dsimp only [evalStackCfg]; unfold cfg_C0 cfg_DL; execute 1

/-- Mode `D0` is 100% halt-free and preserves `AllRightSepZero R`. -/
private theorem mode_D0_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hR : AllRightSepZero R) :
    ∃ m' L' R', ((cfg_D0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ AllRightSepZero R' := by
  rcases L with _ | ⟨⟨_ | a', b⟩, L'⟩
  · refine ⟨.C0, [(0, 0)], R, ?_, hR⟩
    dsimp only [evalStackCfg]; unfold cfg_D0 cfg_C0
    rw [encLeft_nil, encLeft_zero_sep0, encLeft_nil]; execute 2
  · have hm := encLeft_mod3 0 b L'
    rcases mod3_cases b with hb0 | hb1 | hb2
    · refine ⟨.C0, bumpHead L', bumpHead R, ?_, allRightSepZero_bumpHead hR⟩
      dsimp only [evalStackCfg]; unfold cfg_D0 cfg_C0
      rw [hm, hb0, encLeft_zero_sep0]; execute 5
    · refine ⟨.C0, (0, 0) :: L', bumpHead R, ?_, allRightSepZero_bumpHead hR⟩
      dsimp only [evalStackCfg]; unfold cfg_D0 cfg_C0
      rw [hm, hb1, encLeft_zero_sep1, encLeft_zero_sep0]; execute 5
    · refine ⟨.C0, (0, 1) :: L', bumpHead R, ?_, allRightSepZero_bumpHead hR⟩
      dsimp only [evalStackCfg]; unfold cfg_D0 cfg_C0
      rw [hm, hb2, encLeft_zero_sep2, encLeft_zero_sep1]; execute 5
  · refine ⟨.D0, (a', b) :: L', bumpHead R, ?_, allRightSepZero_bumpHead hR⟩
    dsimp only [evalStackCfg]; unfold cfg_D0
    rw [encLeft_succ a' b L']; execute 3

/-- Mode `DL` is 100% halt-free and preserves `AllRightSepZero R`. -/
private theorem mode_DL_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hR : AllRightSepZero R) :
    ∃ m' L' R', ((cfg_DL L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ AllRightSepZero R' := by
  rcases L with _ | ⟨⟨_ | ⟨_ | a'⟩, b⟩, L'⟩
  · refine ⟨.C0, [(0, 0)], R, ?_, hR⟩
    dsimp only [evalStackCfg]; unfold cfg_DL cfg_C0
    rw [encLeft_nil, encLeft_zero_sep0, encLeft_nil]; execute 2
  · have hm := encLeft_mod3 0 b L'
    rcases mod3_cases b with hb0 | hb1 | hb2
    · refine ⟨.B0, bumpHead L', R, ?_, hR⟩
      dsimp only [evalStackCfg]; unfold cfg_DL cfg_B0
      rw [hm, hb0, encLeft_zero_sep0]; execute 2
    · refine ⟨.B0, (0, 0) :: L', R, ?_, hR⟩
      dsimp only [evalStackCfg]; unfold cfg_DL cfg_B0
      rw [hm, hb1, encLeft_zero_sep1, encLeft_zero_sep0]; execute 2
    · refine ⟨.B0, (0, 1) :: L', R, ?_, hR⟩
      dsimp only [evalStackCfg]; unfold cfg_DL cfg_B0
      rw [hm, hb2, encLeft_zero_sep2, encLeft_zero_sep1]; execute 2
  · have hm := encLeft_mod3 1 b L'
    rcases mod3_cases b with hb0 | hb1 | hb2
    · refine ⟨.D0, L', (0, 0) :: R, ?_, ⟨rfl, hR⟩⟩
      dsimp only [evalStackCfg]; unfold cfg_DL cfg_D0
      rw [hm, hb0, encLeft_one_sep0, encRight_zero_sep0]; execute 2
    · refine ⟨.C0, bumpHead L', (0, 0) :: R, ?_, ⟨rfl, hR⟩⟩
      dsimp only [evalStackCfg]; unfold cfg_DL cfg_C0
      rw [hm, hb1, encLeft_one_sep1, encRight_zero_sep0]; execute 4
    · refine ⟨.C0, (0, 0) :: L', (0, 0) :: R, ?_, ⟨rfl, hR⟩⟩
      dsimp only [evalStackCfg]; unfold cfg_DL cfg_C0
      rw [hm, hb2, encLeft_one_sep2, encLeft_zero_sep0, encRight_zero_sep0]; execute 4
  · refine ⟨.DL, (a', b) :: L', (0, 0) :: R, ?_, ⟨rfl, hR⟩⟩
    dsimp only [evalStackCfg]; unfold cfg_DL
    rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encLeft_cons_simp a' b L',
      encRight_zero_sep0]
    execute 2

/-- 1-step `D0` contraction (`a + 1 ↦ a` while incrementing `bumpHead R`). -/
private theorem d0_succ_step (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_D0 ((a + 1, b) :: L) R) [target_tm]⊢⁺ cfg_D0 ((a, b) :: L) (bumpHead R) := by
  unfold cfg_D0; rw [encLeft_succ a b L]; execute 3

/-- 2-step `D0` contraction (`a + 2 ↦ a`). -/
private theorem d0_succ_two_steps (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_D0 ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_D0 ((a, b) :: L) (bumpHead (bumpHead R)) :=
  stepPlus_stepStar_stepPlus (d0_succ_step (a + 1) b L R) (stepPlus_stepStar (d0_succ_step a b L
    (bumpHead R)))

/-- 1-step `DL` mod-2 peel contraction (`a + 2 ↦ a` while pushing `(0, 0)` onto `R`). -/
private theorem dl_ge2_step (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_DL ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_DL ((a, b) :: L) ((0, 0) :: R) := by
  unfold cfg_DL
  rw [encLeft_succ (a + 1) b L, encLeft_succ a b L, encLeft_cons_simp a b L, encRight_zero_sep0]
  execute 2

/-- 2-step `DL` mod-4 peel contraction (`a + 4 ↦ a`). -/
private theorem dl_ge4_two_steps (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_DL ((a + 4, b) :: L) R) [target_tm]⊢⁺ cfg_DL ((a, b) :: L) ((0, 0) :: (0, 0) :: R) :=
  stepPlus_stepStar_stepPlus (dl_ge2_step (a + 2) b L R) (stepPlus_stepStar (dl_ge2_step a b L ((0,
    0) :: R)))

/-- Safe right-stack guard for `A0` / `AL1`: avoids the `d = 1` (`f_chain`) branch. -/
private def SafeA507 (R : List (ℕ × ℕ)) : Prop :=
  R = [] ∨ (∃ b R', R = (0, b) :: R') ∨ (∃ d b R', R = (d + 2, b) :: R')

/-- Under `AllRightSepZero R` and `SafeA507 R`, mode `A0` is halt-free and preserves
  `AllRightSepZero`. -/
private theorem mode_A0_safe_nonhalting_of_inv (L R : List (ℕ × ℕ))
    (hR : AllRightSepZero R) (hsafe : SafeA507 R) :
    ∃ m' L' R', ((cfg_A0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ AllRightSepZero R' := by
  rcases hsafe with rfl | ⟨b, R', rfl⟩ | ⟨d, b, R', rfl⟩
  · refine ⟨.B0, bumpHead L, [], ?_, trivial⟩
    dsimp only [evalStackCfg]; unfold cfg_A0 cfg_B0; execute 1
  · refine ⟨.D0, bumpHead L, bumpHead R', ?_, allRightSepZero_bumpHead hR.2⟩
    have hm := encRight_mod2 0 b R'
    have h1 : (cfg_A0 L ((0, b) :: R')) [target_tm]⊢⁺
        ((encLeft (bumpHead L)) {{B}}> (encRight ((0, b) :: R'))) := by
      unfold cfg_A0; execute 1
    have h2 : (((encLeft (bumpHead L)) {{B}}> (encRight ((0, b) :: R')))) [target_tm]⊢⁺
        cfg_D0 (bumpHead L) (bumpHead R') := by
      unfold cfg_D0; rw [hm, hR.1, encRight_zero_sep0]; execute 2
    exact stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar h2)
  · refine ⟨.AL1, bumpHead L, (d, b) :: R', ?_, ⟨hR.1, hR.2⟩⟩
    have h1 : (cfg_A0 L ((d + 2, b) :: R')) [target_tm]⊢⁺
        ((encLeft (bumpHead L)) {{B}}> (encRight ((d + 2, b) :: R'))) := by
      unfold cfg_A0; execute 1
    have h2 : (((encLeft (bumpHead L)) {{B}}> (encRight ((d + 2, b) :: R')))) [target_tm]⊢⁺
        cfg_AL1 (bumpHead L) ((d, b) :: R') := by
      unfold cfg_AL1
      rw [encRight_succ (d + 1) b R', encRight_succ d b R', encRight_cons_simp d b R']
      execute 3
    exact stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar h2)

/-- Under `AllRightSepZero R` and `SafeA507 R`, mode `AL1` is halt-free and preserves
  `AllRightSepZero`. -/
private theorem mode_AL1_safe_nonhalting_of_inv (L R : List (ℕ × ℕ))
    (hR : AllRightSepZero R) (hsafe : SafeA507 R) :
    ∃ m' L' R', ((cfg_AL1 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ AllRightSepZero R' := by
  rcases hsafe with rfl | ⟨b, R', rfl⟩ | ⟨d, b, R', rfl⟩
  · refine ⟨.B0, (0, 0) :: L, [], ?_, trivial⟩
    dsimp only [evalStackCfg]; unfold cfg_AL1 cfg_B0; rw [encLeft_zero_sep0]; execute 1
  · refine ⟨.D0, (0, 0) :: L, bumpHead R', ?_, allRightSepZero_bumpHead hR.2⟩
    have hm := encRight_mod2 0 b R'
    have h1 : (cfg_AL1 L ((0, b) :: R')) [target_tm]⊢⁺
        ((encLeft ((0, 0) :: L)) {{B}}> (encRight ((0, b) :: R'))) := by
      unfold cfg_AL1; rw [encLeft_zero_sep0]; execute 1
    have h2 : (((encLeft ((0, 0) :: L)) {{B}}> (encRight ((0, b) :: R')))) [target_tm]⊢⁺
        cfg_D0 ((0, 0) :: L) (bumpHead R') := by
      unfold cfg_D0; rw [hm, hR.1, encRight_zero_sep0]; execute 2
    exact stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar h2)
  · refine ⟨.AL1, (0, 0) :: L, (d, b) :: R', ?_, ⟨hR.1, hR.2⟩⟩
    have h1 : (cfg_AL1 L ((d + 2, b) :: R')) [target_tm]⊢⁺
        ((encLeft ((0, 0) :: L)) {{B}}> (encRight ((d + 2, b) :: R'))) := by
      unfold cfg_AL1; rw [encLeft_zero_sep0]; execute 1
    have h2 : (((encLeft ((0, 0) :: L)) {{B}}> (encRight ((d + 2, b) :: R')))) [target_tm]⊢⁺
        cfg_AL1 ((0, 0) :: L) ((d, b) :: R') := by
      unfold cfg_AL1
      rw [encRight_succ (d + 1) b R', encRight_succ d b R', encRight_cons_simp d b R']
      execute 3
    exact stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar h2)

/-- Safe right-stack guard for `B0`: either `R = []`, `R = (d + 1, b) :: R'`, or `R = (0, b0) :: (0,
  b1) :: R'`. -/
private def SafeB0_507 (R : List (ℕ × ℕ)) : Prop :=
  R = [] ∨ (∃ d b R', R = (d + 1, b) :: R') ∨ (∃ b0 b1 R', R = (0, b0) :: (0, b1) :: R')

/-- Under `AllRightSepZero R` and `SafeB0_507 R`, mode `B0` is halt-free and preserves
  `AllRightSepZero`. -/
private theorem mode_B0_safe_nonhalting_of_inv (L R : List (ℕ × ℕ))
    (hR : AllRightSepZero R) (hsafe : SafeB0_507 R) :
    ∃ m' L' R', ((cfg_B0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ AllRightSepZero R' := by
  rcases hsafe with rfl | ⟨d, b, R', rfl⟩ | ⟨b0, b1, R', rfl⟩
  · refine ⟨.C0, bumpHead L, [], ?_, trivial⟩
    dsimp only [evalStackCfg]; unfold cfg_B0 cfg_C0; execute 1
  · refine ⟨.A0, bumpHead L, (d, b) :: R', ?_, ⟨hR.1, hR.2⟩⟩
    dsimp only [evalStackCfg]; unfold cfg_B0 cfg_A0
    rw [encRight_succ d b R', encRight_cons_simp d b R']
    execute 3
  · refine ⟨.C0, (0, 1) :: bumpHead L, R', ?_, hR.2.2⟩
    have hm0 := encRight_mod2 0 b0 ((0, b1) :: R')
    have hm1 := encRight_mod2 0 b1 R'
    have h1 : (cfg_B0 L ((0, b0) :: (0, b1) :: R')) [target_tm]⊢⁺
        (((0 : Fin 2) >> (0 : Fin 2) >> encLeft (bumpHead L)) {{F}}> (encRight ((0, b1) :: R'))) :=
          by
      unfold cfg_B0; rw [hm0, hR.1, encRight_zero_sep0]; execute 3
    have h2 : (((0 : Fin 2) >> (0 : Fin 2) >> encLeft (bumpHead L)) {{F}}> (encRight ((0,
      b1) :: R'))) [target_tm]⊢⁺
        cfg_C0 ((0, 1) :: bumpHead L) R' := by
      unfold cfg_C0; rw [hm1, hR.2.1, encRight_zero_sep0, encLeft_zero_sep1]; execute 1
    exact stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar h2)

/-- 1-step transition from `cfg_C0 L R` into `cfg_DL L (bumpHead R)`. -/
private theorem c0_step (L R : List (ℕ × ℕ)) :
    (cfg_C0 L R) [target_tm]⊢⁺ cfg_DL L (bumpHead R) := by
  unfold cfg_C0 cfg_DL; execute 1

/-- Right-boundary turnaround from `B0` through `C0` into `DL`. -/
private theorem turnaround_B0_nil (L : List (ℕ × ℕ)) :
    (cfg_B0 L []) [target_tm]⊢⁺ cfg_DL (bumpHead L) [(0, 0)] := by
  have h1 : (cfg_B0 L []) [target_tm]⊢⁺ cfg_C0 (bumpHead L) [] := by
    unfold cfg_B0 cfg_C0; execute 1
  exact stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar (c0_step (bumpHead L) []))

/-- Left-boundary turnaround from `D0` on `L = []` through `C0` into `DL`. -/
private theorem turnaround_D0_nil (R : List (ℕ × ℕ)) :
    (cfg_D0 [] R) [target_tm]⊢⁺ cfg_DL [(0, 0)] (bumpHead R) := by
  have h1 : (cfg_D0 [] R) [target_tm]⊢⁺ cfg_C0 [(0, 0)] R := by
    unfold cfg_D0 cfg_C0; rw [encLeft_nil, encLeft_zero_sep0, encLeft_nil]; execute 2
  exact stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar (c0_step [(0, 0)] R))

/-- Constructive halting from `cfg_B0 L [(0, 0)]` in 3 steps (`f_chain []`), satisfying `Inv507`. -/
private theorem mode_B0_singleton_zero_halts (L : List (ℕ × ℕ)) :
    Inv507 .B0 L [(0, 0)] ∧
    ∃ cfg', ((cfg_B0 L [(0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine
    ⟨⟨rfl, trivial⟩,
      ⟨some F, ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> encLeft (bumpHead L), default⟩⟩, ?_, rfl⟩
  unfold cfg_B0
  rw [encRight_zero_sep0, encRight_nil]
  execute 3

/-- Constructive halting from `cfg_A0 L [(1, 0)]` in 4 steps (`f_chain []`), satisfying `Inv507`. -/
private theorem mode_A0_singleton_one_halts (L : List (ℕ × ℕ)) :
    Inv507 .A0 L [(1, 0)] ∧
    ∃ cfg', ((cfg_A0 L [(1, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨rfl, trivial⟩,
    ⟨some F,
      ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft (bumpHead L), default⟩⟩, ?_, rfl⟩
  have h1 : (cfg_A0 L [(1, 0)]) [target_tm]⊢⁺
      ((encLeft (bumpHead L)) {{B}}> (encRight [(1, 0)])) := by
    unfold cfg_A0; execute 1
  have h2 : (((encLeft (bumpHead L)) {{B}}> (encRight [(1, 0)]))) [target_tm]⊢⁺
      ⟨some F,
        ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft (bumpHead L), default⟩⟩ := by
    rw [encRight_one_sep0, encRight_nil]; execute 3
  exact stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar h2)

/-- Preimage counterexample: `cfg_DL [(0, 0)] [(0, 0)]` satisfies `Inv507`, starts in the 100%
1-step
 halt-free mode `DL`, steps to `cfg_B0 [(0, 0)] [(0, 0)]`, and halts. -/
private theorem counterexample_DL_zero_singleton_zero_halts :
    Inv507 .DL [(0, 0)] [(0, 0)] ∧
    ∃ cfg', ((cfg_DL [(0, 0)] [(0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨rfl, trivial⟩, ?_⟩
  have h1 : (cfg_DL [(0, 0)] [(0, 0)]) [target_tm]⊢⁺ cfg_B0 [(0, 0)] [(0, 0)] := by
    unfold cfg_DL cfg_B0; rw [encLeft_zero_sep0]; execute 2
  obtain ⟨_, cfg', h2, hhalt⟩ := mode_B0_singleton_zero_halts [(0, 0)]
  exact ⟨cfg', stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar h2), hhalt⟩
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩,
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    ⟨1, 1, 1, 3, 1, 1, 1, 2, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.A0, .B0, .C0, .D0, .AL1, .DL], by decide, by intro m; cases m <;> decide⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer,
    stack_system_closed⟩

end BusyBeaver.M_1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_HHH1RC
