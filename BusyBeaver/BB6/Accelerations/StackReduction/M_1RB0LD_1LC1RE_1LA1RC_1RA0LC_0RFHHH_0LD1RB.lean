/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB`.

Mixed-separator `(1, 2)` bounded-stack counter sweep closed under 2-step contractions
(`a_zero_sep1_two_steps`, `e_one_sep0_two_steps`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RFHHH_0LD1RB

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 1 => none
  | 5, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 1, Stmt.write 1 Dir.right)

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

omit [Inhabited Γ] in
private theorem list_pow_add_comm (l : List Γ) (n m : Nat) : l^n ++ l^m = l^m ++ l^n := by
  rw [← list_pow_add, add_comm, list_pow_add]

private theorem listblank_append_pow_add (s : ListBlank (Fin 2)) (n m : ℕ) :
    (s <+ (([1] : List (Fin 2)) ^ n)) <+ (([1] : List (Fin 2)) ^ m) =
    s <+ (([1] : List (Fin 2)) ^ (n + m)) := by
  rw [listblank_append_append, list_pow_add_comm, ← list_pow_add]

-- ============================================================================
-- 2nd-Order Digit-Stack Encodings (`maxSepL = 1, maxSepR = 2`)
-- ============================================================================

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a,
    b) :: L =>
      (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d,
    b) :: R =>
      (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)

@[simp] private theorem mod1_eq_zero (b : ℕ) : b % 1 = 0 := Nat.mod_one b

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R) := rfl

private theorem encLeft_cons_simp (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = ((0 : Fin 2) >> encLeft L) <+ (([1] : List (Fin 2)) ^ (a + 1)) := by
  simp only [encLeft_cons, Nat.one_mul, mod1_eq_zero]
  rfl

private theorem encLeft_zero (b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((0, b) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := by
  simp only [encLeft_cons, Nat.one_mul, mod1_eq_zero]
  rfl

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul, mod1_eq_zero]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_one (b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((1, b) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := by
  rw [encLeft_succ 0 b L, encLeft_zero]

private theorem encLeft_two (b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((2,
      b) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := by
  rw [encLeft_succ 1 b L, encLeft_one]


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

private def cfg_A (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_B (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_C (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_E (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, encLeft L, encRight R⟩⟩

private inductive StackMode
  | A
  | B
  | C
  | E
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .A, L, R => cfg_A L R
  | .B, L, R => cfg_B L R
  | .C, L, R => cfg_C L R
  | .E, L, R => cfg_E L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- Walk Lemmas
-- ============================================================================

private theorem walk_right_C (d : ℕ) (s Z : ListBlank (Fin 2)) :
    (s {{C}}> ((([1] : List (Fin 2)) ^ d) +> Z)) [target_tm]⊢*
    ((s <+ (([1] : List (Fin 2)) ^ d)) {{C}}> Z) := by
  induction d generalizing s with
  | zero => finish
  | succ d ih =>
    rw [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]
    have h1 : (s {{C}}> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> Z))) [target_tm]⊢*
              (((1 : Fin 2) >> s) {{C}}> ((([1] : List (Fin 2)) ^ d) +> Z)) := by
      execute 1
    have h2 := ih ((1 : Fin 2) >> s)
    have heq : ((1 : Fin 2) >> s) <+ (([1] : List (Fin 2)) ^ d) = s <+
      (([1] : List (Fin 2)) ^ (d + 1)) := by
      change (s <+ (([1] : List (Fin 2)) ^ 1)) <+ (([1] : List (Fin 2)) ^ d) = s <+
        (([1] : List (Fin 2)) ^ (d + 1))
      rw [listblank_append_pow_add, Nat.add_comm]
    rw [heq] at h2
    exact stepStar_trans h1 h2

private theorem walk_left_A_zero (b : ℕ) (L R : List (ℕ × ℕ)) :
    ((encLeft ((0, b) :: L)) <{{A}} (encRight R)) [target_tm]⊢* cfg_A (bumpHead L) R := by
  unfold cfg_A
  rw [encLeft_zero]
  execute 2

private theorem walk_left_A_one (b : ℕ) (L R : List (ℕ × ℕ)) :
    ((encLeft ((1, b) :: L)) <{{A}} (encRight R)) [target_tm]⊢*
    ((encLeft L) <{{A}} (encRight ((0, 1) :: R))) := by
  rw [encLeft_one, encRight_zero_sep1]
  execute 3

private theorem walk_left_A_add_two (a b : ℕ) (L R : List (ℕ × ℕ)) :
    ((encLeft ((a + 2, b) :: L)) <{{A}} (encRight R)) [target_tm]⊢*
    ((encLeft ((a, b) :: L)) <{{A}} (encRight ((0, 0) :: R))) := by
  cases a with
  | zero =>
    rw [encLeft_two, encLeft_zero, encRight_zero_sep0]
    execute 4
  | succ a' =>
    rw [encLeft_succ (a' + 1 + 1), encLeft_succ (a' + 1), encLeft_succ a', encRight_zero_sep0]
    execute 4

private theorem walk_left_A_block (b : ℕ) (L : List (ℕ × ℕ))
    (ih : ∀ R, ∃ L' R', ((encLeft L) <{{A}} (encRight R)) [target_tm]⊢* cfg_A L' R') :
    ∀ a R, ∃ L' R', ((encLeft ((a, b) :: L)) <{{A}} (encRight R)) [target_tm]⊢* cfg_A L' R'
  | 0, R => ⟨bumpHead L, R, walk_left_A_zero b L R⟩
  | 1, R => by
    obtain ⟨L', R', h⟩ := ih ((0, 1) :: R)
    exact ⟨L', R', stepStar_trans (walk_left_A_one b L R) h⟩
  | a + 2, R => by
    obtain ⟨L', R', h⟩ := walk_left_A_block b L ih a ((0, 0) :: R)
    exact ⟨L', R', stepStar_trans (walk_left_A_add_two a b L R) h⟩

private theorem walk_left_A : ∀ (L R : List (ℕ × ℕ)),
    ∃ L' R', ((encLeft L) <{{A}} (encRight R)) [target_tm]⊢* cfg_A L' R'
  | [], R => ⟨[], R, ⟨0, rfl⟩⟩
  | (a, b) :: L, R => walk_left_A_block b L (walk_left_A L) a R

-- ============================================================================
-- Mode Closure Lemmas
-- ============================================================================

private theorem mode_A_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_A L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · refine ⟨cfg_B (bumpHead L) [], ?_, Or.inl ⟨.B, bumpHead L, [], rfl⟩⟩
    unfold cfg_A cfg_B
    step; finish
  · rcases d with _ | d'
    · have hm := encRight_mod2 0 b R'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_E (bumpHead (bumpHead L)) R', ?_, Or.inl ⟨.E, bumpHead (bumpHead L), R', rfl⟩⟩
        unfold cfg_A cfg_E
        rw [hm, hb, encRight_zero_sep0]
        execute 2
      · refine
          ⟨cfg_A (bumpHead (bumpHead (bumpHead L))) R', ?_, Or.inl
            ⟨.A, bumpHead (bumpHead (bumpHead L)), R', rfl⟩⟩
        unfold cfg_A
        rw [hm, hb, encRight_zero_sep1]
        execute 5
    · refine
        ⟨⟨some E,
          ⟨1, encLeft (bumpHead (bumpHead L)),
            (([1] : List (Fin 2)) ^ d') +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R')⟩⟩,
              ?_, Or.inr rfl⟩
      unfold cfg_A
      rw [encRight_succ, encRight_cons_simp]
      execute 2

private theorem mode_E_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_E L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · refine ⟨cfg_A (bumpHead L) [], ?_, Or.inl ⟨.A, bumpHead L, [], rfl⟩⟩
    unfold cfg_E cfg_A
    execute 3
  · rcases d with _ | ⟨_ | d'⟩
    · have hm := encRight_mod2 0 b R'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_B ((0, 0) :: L) R', ?_, Or.inl ⟨.B, (0, 0) :: L, R', rfl⟩⟩
        unfold cfg_E cfg_B
        rw [hm, hb, encRight_zero_sep0, encLeft_zero]
        execute 2
      · refine ⟨cfg_C ((1, 0) :: L) R', ?_, Or.inl ⟨.C, (1, 0) :: L, R', rfl⟩⟩
        unfold cfg_E cfg_C
        rw [hm, hb, encRight_zero_sep1, encLeft_one]
        execute 5
    · have hm := encRight_mod2 1 b R'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_E ((1, 0) :: L) R', ?_, Or.inl ⟨.E, (1, 0) :: L, R', rfl⟩⟩
        unfold cfg_E
        rw [hm, hb, encRight_one_sep0, encLeft_one]
        execute 3
      · refine ⟨cfg_A ((2, 0) :: L) R', ?_, Or.inl ⟨.A, (2, 0) :: L, R', rfl⟩⟩
        unfold cfg_E cfg_A
        rw [hm, hb, encRight_one_sep1, encLeft_two]
        execute 6
    · refine
        ⟨⟨some E,
          ⟨1, encLeft ((1, 0) :: L),
            (([1] : List (Fin 2)) ^ d') +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R')⟩⟩,
              ?_, Or.inr rfl⟩
      unfold cfg_E
      rw [encRight_succ (d' + 1), encRight_succ d', encRight_cons_simp, encLeft_one]
      execute 3

private theorem mode_C_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  have h1 : (cfg_C L R) [target_tm]⊢⁺ ((encLeft L) <{{A}} (encRight (bumpHead R))) := by
    unfold cfg_C
    step; finish
  obtain ⟨L', R', h2⟩ := walk_left_A L (bumpHead R)
  exact ⟨cfg_A L' R', stepPlus_stepStar_stepPlus h1 h2, Or.inl ⟨.A, L', R', rfl⟩⟩

private theorem mode_B_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_B L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a, bL⟩, L'⟩
  · refine ⟨cfg_C [] (bumpHead R), ?_, Or.inl ⟨.C, [], bumpHead R, rfl⟩⟩
    unfold cfg_B cfg_C
    step; finish
  · rcases R with _ | ⟨⟨d, bR⟩, R'⟩
    · refine ⟨cfg_C ((a + 1, bL) :: L') [], ?_, Or.inl ⟨.C, (a + 1, bL) :: L', [], rfl⟩⟩
      unfold cfg_B cfg_C
      rw [encLeft_succ]
      cases a with
      | zero => rw [encLeft_zero]; execute 3
      | succ a' => rw [encLeft_succ]; execute 3
    · have h1 : (cfg_B ((a, bL) :: L') ((d, bR) :: R')) [target_tm]⊢⁺
                ((encLeft ((a + 1, bL) :: L')) {{C}}> (encRight ((d, bR) :: R'))) := by
        unfold cfg_B
        rw [encLeft_succ]
        cases a with
        | zero => rw [encLeft_zero]; execute 3
        | succ a' => rw [encLeft_succ]; execute 3
      have h2 : ((encLeft ((a + 1, bL) :: L')) {{C}}> (encRight ((d, bR) :: R'))) [target_tm]⊢*
                ((encLeft ((a + d + 2,
                  bL) :: L')) {{C}}> ((([0] : List (Fin 2)) ^ (1 + bR % 2)) +> encRight R')) := by
        rw [encRight_cons, Nat.one_mul]
        have hw := walk_right_C (d + 1) (encLeft ((a + 1,
          bL) :: L')) ((([0] : List (Fin 2)) ^ (1 + bR % 2)) +> encRight R')
        have heq : (encLeft ((a + 1,
          bL) :: L')) <+ (([1] : List (Fin 2)) ^ (d + 1)) = encLeft ((a + d + 2, bL) :: L') := by
          rw [encLeft_cons_simp (a + 1), encLeft_cons_simp (a + d + 2), listblank_append_pow_add]
          congr 2; omega
        rw [heq] at hw
        exact hw
      have h12 := stepPlus_stepStar_stepPlus h1 h2
      rcases mod2_cases bR with hb | hb
      · rw [hb] at h12
        have heqC : ((encLeft ((a + d + 2,
          bL) :: L')) {{C}}> ((([0] : List (Fin 2)) ^ (1 + 0)) +> encRight R')) =
                    cfg_C ((a + d + 2, bL) :: L') R' := by
          unfold cfg_C
          simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
            listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons]
        rw [heqC] at h12
        exact ⟨cfg_C ((a + d + 2, bL) :: L') R', h12, Or.inl ⟨.C, (a + d + 2, bL) :: L', R', rfl⟩⟩
      · rw [hb] at h12
        have h3 : ((encLeft ((a + d + 2,
          bL) :: L')) {{C}}> ((([0] : List (Fin 2)) ^ (1 + 1)) +> encRight R')) [target_tm]⊢*
                  ((encLeft ((a + d + 2, bL) :: L')) <{{A}} (encRight ((0, 0) :: R'))) := by
          rw [encRight_zero_sep0]
          simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
            listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons]
          execute 1
        obtain ⟨L'', R'', h4⟩ := walk_left_A ((a + d + 2, bL) :: L') ((0, 0) :: R')
        exact
          ⟨cfg_A L'' R'', stepPlus_stepStar_stepPlus h12 (stepStar_trans h3 h4), Or.inl
            ⟨.A, L'', R'', rfl⟩⟩

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | A => exact mode_A_closed L R
  | B => exact mode_B_closed L R
  | C => exact mode_C_closed L R
  | E => exact mode_E_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.B, [(0, 0), (4, 0)], [(0, 0), (0, 0)], ?_, by decide,
    ⟨(4, 0), by decide, by decide⟩⟩
  rw [init_nil]
  dsimp only [evalStackCfg, cfg_B]
  rw [encLeft_zero, encLeft_succ, encLeft_succ, encLeft_succ, encLeft_succ, encLeft_zero,
    encLeft_nil, zero_cons_default, encRight_zero_sep0, encRight_zero_sep0, encRight_nil]
  execute 47

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm a 1]; simp

private theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((d, b) :: R)).head = 1 := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm d 1]; simp

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_zero] at h
    have h1 := congrArg (fun s => s.tail.tail.head) h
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
  | A => exact ⟨A, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | B => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | C => exact ⟨C, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | E => exact ⟨E, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

-- ============================================================================
-- Step-Closed Non-Empty Left-Stack Invariant (`Inv760`) & Contractions
-- ============================================================================

/-- `bumpHead L` is always non-empty (`bumpHead [] = [(0, 0)]`). -/
private theorem bumpHead_ne_nil (L : List (ℕ × ℕ)) : bumpHead L ≠ [] := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩ <;> simp [bumpHead]

/-- Step-closed invariant `Inv760`: in Modes `B`, `C`, and `E`, the left stack `L`
is always non-empty (`L ≠ []`). Consequently, the `L = []` branch of Mode `B`
(`cfg_B [] R → cfg_C [] (bumpHead R)`) is 100% unreachable from `init []`! -/
private def Inv760 : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Prop
  | .A, _, _ => True
  | .B, L, _ => L ≠ []
  | .C, L, _ => L ≠ []
  | .E, L, _ => L ≠ []

private theorem init_reaches_inv760 :
    ∃ m L R, ((init []) [target_tm]⊢⁺ evalStackCfg m L R) ∧ Inv760 m L R := by
  refine ⟨.B, [(0, 0)], [], ?_, by simp [Inv760]⟩
  rw [init_nil]
  dsimp only [evalStackCfg]; unfold cfg_B
  rw [encLeft_zero, encLeft_nil, zero_cons_default, encRight_nil]
  step; finish

/-- Mode `B` is 100% halt-free and preserves `Inv760` (eliminating the unreachable `L = []`
  branch). -/
private theorem mode_B_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hinv : Inv760 .B L R) :
    ∃ m' L' R', ((cfg_B L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv760 m' L' R' := by
  rcases L with _ | ⟨⟨a, bL⟩, L'⟩
  · exact False.elim (hinv rfl)
  · rcases R with _ | ⟨⟨d, bR⟩, R'⟩
    · refine ⟨.C, (a + 1, bL) :: L', [], ?_, by simp [Inv760]⟩
      dsimp only [evalStackCfg]; unfold cfg_B cfg_C
      rw [encLeft_succ]
      cases a with
      | zero => rw [encLeft_zero]; execute 3
      | succ a' => rw [encLeft_succ]; execute 3
    · have h1 : (cfg_B ((a, bL) :: L') ((d, bR) :: R')) [target_tm]⊢⁺
                ((encLeft ((a + 1, bL) :: L')) {{C}}> (encRight ((d, bR) :: R'))) := by
        unfold cfg_B; rw [encLeft_succ]
        cases a with
        | zero => rw [encLeft_zero]; execute 3
        | succ a' => rw [encLeft_succ]; execute 3
      have h2 : ((encLeft ((a + 1, bL) :: L')) {{C}}> (encRight ((d, bR) :: R'))) [target_tm]⊢*
                ((encLeft ((a + d + 2,
                  bL) :: L')) {{C}}> ((([0] : List (Fin 2)) ^ (1 + bR % 2)) +> encRight R')) := by
        rw [encRight_cons, Nat.one_mul]
        have hw := walk_right_C (d + 1) (encLeft ((a + 1,
          bL) :: L')) ((([0] : List (Fin 2)) ^ (1 + bR % 2)) +> encRight R')
        have heq : (encLeft ((a + 1,
          bL) :: L')) <+ (([1] : List (Fin 2)) ^ (d + 1)) = encLeft ((a + d + 2, bL) :: L') := by
          rw [encLeft_cons_simp (a + 1), encLeft_cons_simp (a + d + 2), listblank_append_pow_add]
          congr 2; omega
        rw [heq] at hw; exact hw
      have h12 := stepPlus_stepStar_stepPlus h1 h2
      rcases mod2_cases bR with hb | hb
      · rw [hb] at h12
        have heqC : ((encLeft ((a + d + 2,
          bL) :: L')) {{C}}> ((([0] : List (Fin 2)) ^ (1 + 0)) +> encRight R')) =
                    cfg_C ((a + d + 2, bL) :: L') R' := by
          unfold cfg_C
          simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
            listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons]
        rw [heqC] at h12
        exact ⟨.C, (a + d + 2, bL) :: L', R', h12, by simp [Inv760]⟩
      · rw [hb] at h12
        have h3 : ((encLeft ((a + d + 2,
          bL) :: L')) {{C}}> ((([0] : List (Fin 2)) ^ (1 + 1)) +> encRight R')) [target_tm]⊢*
                  ((encLeft ((a + d + 2, bL) :: L')) <{{A}} (encRight ((0, 0) :: R'))) := by
          rw [encRight_zero_sep0]
          simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
            listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons]
          execute 1
        obtain ⟨L'', R'', h4⟩ := walk_left_A ((a + d + 2, bL) :: L') ((0, 0) :: R')
        exact ⟨.A, L'', R'', stepPlus_stepStar_stepPlus h12 (stepStar_trans h3 h4), trivial⟩

/-- Mode `C` is 100% halt-free and preserves `Inv760` (transitioning to Mode `A`). -/
private theorem mode_C_nonhalting_of_inv (L R : List (ℕ × ℕ)) :
    ∃ L' R', ((cfg_C L R) [target_tm]⊢⁺ cfg_A L' R') ∧ Inv760 .A L' R' := by
  have h1 : (cfg_C L R) [target_tm]⊢⁺ ((encLeft L) <{{A}} (encRight (bumpHead R))) := by
    unfold cfg_C; step; finish
  obtain ⟨L', R', h2⟩ := walk_left_A L (bumpHead R)
  exact ⟨L', R', stepPlus_stepStar_stepPlus h1 h2, trivial⟩

/-- In Mode `A`, `R = []` or `R = (0, b) :: R'` is non-halting and preserves `Inv760`
(isolating halting to `R = (d + 1, b) :: R'`). -/
private theorem mode_A_nonhalting_of_zero_or_nil (L R : List (ℕ × ℕ))
    (hR : R = [] ∨ ∃ b R', R = (0, b) :: R') :
    ∃ m' L' R', ((cfg_A L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv760 m' L' R' := by
  rcases hR with rfl | ⟨b, R', rfl⟩
  · refine ⟨.B, bumpHead L, [], ?_, bumpHead_ne_nil L⟩
    dsimp only [evalStackCfg]; unfold cfg_A cfg_B; step; finish
  · have hm := encRight_mod2 0 b R'
    rcases mod2_cases b with hb | hb
    · refine ⟨.E, bumpHead (bumpHead L), R', ?_, bumpHead_ne_nil _⟩
      dsimp only [evalStackCfg]; unfold cfg_A cfg_E; rw [hm, hb, encRight_zero_sep0]; execute 2
    · refine ⟨.A, bumpHead (bumpHead (bumpHead L)), R', ?_, trivial⟩
      dsimp only [evalStackCfg]; unfold cfg_A; rw [hm, hb, encRight_zero_sep1]; execute 5

/-- In Mode `E`, `R = []` or `R = (d, b) :: R'` with `d ≤ 1` is non-halting and preserves `Inv760`
(isolating halting to `R = (d + 2, b) :: R'`). -/
private theorem mode_E_nonhalting_of_le_one (L R : List (ℕ × ℕ))
    (hR : R = [] ∨ ∃ d b R', d ≤ 1 ∧ R = (d, b) :: R') :
    ∃ m' L' R', ((cfg_E L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv760 m' L' R' := by
  rcases hR with rfl | ⟨_ | _ | d', b, R', hd, rfl⟩
  · refine ⟨.A, bumpHead L, [], ?_, trivial⟩
    dsimp only [evalStackCfg]; unfold cfg_E cfg_A; execute 3
  · have hm := encRight_mod2 0 b R'
    rcases mod2_cases b with hb | hb
    · refine ⟨.B, (0, 0) :: L, R', ?_, by simp [Inv760]⟩
      dsimp only [evalStackCfg]; unfold cfg_E cfg_B; rw [hm, hb, encRight_zero_sep0, encLeft_zero];
        execute 2
    · refine ⟨.C, (1, 0) :: L, R', ?_, by simp [Inv760]⟩
      dsimp only [evalStackCfg]; unfold cfg_E cfg_C; rw [hm, hb, encRight_zero_sep1, encLeft_one];
        execute 5
  · have hm := encRight_mod2 1 b R'
    rcases mod2_cases b with hb | hb
    · refine ⟨.E, (1, 0) :: L, R', ?_, by simp [Inv760]⟩
      dsimp only [evalStackCfg]; unfold cfg_E; rw [hm, hb, encRight_one_sep0, encLeft_one];
        execute 3
    · refine ⟨.A, (2, 0) :: L, R', ?_, trivial⟩
      dsimp only [evalStackCfg]; unfold cfg_E cfg_A; rw [hm, hb, encRight_one_sep1, encLeft_two];
        execute 6
  · omega

/-- 1-step `A` `(0, 1)` drain: `A L ((0, 1) :: R') ⊢⁺ A (bumpHead^3 L) R'`. -/
private theorem a_zero_sep1_step (L R' : List (ℕ × ℕ)) :
    (cfg_A L ((0, 1) :: R')) [target_tm]⊢⁺ cfg_A (bumpHead (bumpHead (bumpHead L))) R' := by
  unfold cfg_A; rw [encRight_zero_sep1]; execute 5

/-- 2-step `A` `(0, 1)` contraction: `A L ((0, 1) :: (0, 1) :: R') ⊢⁺ A (bumpHead^6 L) R'`. -/
private theorem a_zero_sep1_two_steps (L R' : List (ℕ × ℕ)) :
    (cfg_A L ((0, 1) :: (0, 1) :: R')) [target_tm]⊢⁺
    cfg_A (bumpHead (bumpHead (bumpHead (bumpHead (bumpHead (bumpHead L)))))) R' :=
  stepPlus_trans (a_zero_sep1_step L ((0,
    1) :: R')) (a_zero_sep1_step (bumpHead (bumpHead (bumpHead L))) R')

/-- 1-step `E` `(1, 0)` transfer: `E L ((1, 0) :: R') ⊢⁺ E ((1, 0) :: L) R'`. -/
private theorem e_one_sep0_step (L R' : List (ℕ × ℕ)) :
    (cfg_E L ((1, 0) :: R')) [target_tm]⊢⁺ cfg_E ((1, 0) :: L) R' := by
  unfold cfg_E; rw [encRight_one_sep0, encLeft_one]; execute 3

/-- 2-step `E` `(1, 0)` contraction: `E L ((1, 0) :: (1, 0) :: R') ⊢⁺ E ((1, 0) :: (1, 0) :: L)
  R'`. -/
private theorem e_one_sep0_two_steps (L R' : List (ℕ × ℕ)) :
    (cfg_E L ((1, 0) :: (1, 0) :: R')) [target_tm]⊢⁺ cfg_E ((1, 0) :: (1, 0) :: L) R' :=
  stepPlus_trans (e_one_sep0_step L ((1, 0) :: R')) (e_one_sep0_step ((1, 0) :: L) R')

-- ============================================================================
-- Section 7B: Step-Closed `ValidStack760` Subsystem, Safe Shields & Halting Preimages
-- ============================================================================

/-- Configuration-level validity predicate `ValidStack760`: the configuration belongs to
`IsInStackSystem` and satisfies the step-closed non-empty left-stack invariant `Inv760`
(`L ≠ []` in Modes `B`, `C`, and `E`). -/
private def ValidStack760 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R ∧ Inv760 m L R

private theorem validStack760_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack760 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem init_reaches_validStack760 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack760 cfg₀ := by
  obtain ⟨m, L, R, hstep, hinv⟩ := init_reaches_inv760
  exact ⟨evalStackCfg m L R, hstep, m, L, R, rfl, hinv⟩

/-- `ValidStack760` is step-closed across all 4 stack modes: every `ValidStack760`
configuration either steps in `≥ 1` steps to another `ValidStack760` configuration or halts. -/
private theorem validStack760_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack760 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack760 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl, hinv⟩
  cases m with
  | B =>
    obtain ⟨m', L', R', hstep, hinv'⟩ := mode_B_nonhalting_of_inv L R hinv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', rfl, hinv'⟩⟩
  | C =>
    obtain ⟨L', R', hstep, hinv'⟩ := mode_C_nonhalting_of_inv L R
    exact ⟨cfg_A L' R', hstep, Or.inl ⟨.A, L', R', rfl, hinv'⟩⟩
  | A =>
    rcases R with _ | ⟨⟨_ | d', b⟩, R'⟩
    · obtain ⟨m', L', R'', hstep, hinv'⟩ := mode_A_nonhalting_of_zero_or_nil L [] (Or.inl rfl)
      exact ⟨evalStackCfg m' L' R'', hstep, Or.inl ⟨m', L', R'', rfl, hinv'⟩⟩
    · obtain ⟨m', L', R'', hstep, hinv'⟩ :=
        mode_A_nonhalting_of_zero_or_nil L ((0, b) :: R') (Or.inr ⟨b, R', rfl⟩)
      exact ⟨evalStackCfg m' L' R'', hstep, Or.inl ⟨m', L', R'', rfl, hinv'⟩⟩
    · refine ⟨⟨some E, ⟨1, encLeft (bumpHead (bumpHead L)),
        (([1] : List (Fin 2)) ^ d') +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R')⟩⟩,
        ?_, Or.inr rfl⟩
      dsimp only [evalStackCfg]; unfold cfg_A; rw [encRight_succ, encRight_cons_simp]; execute 2
  | E =>
    rcases R with _ | ⟨⟨_ | _ | d', b⟩, R'⟩
    · obtain ⟨m', L', R'', hstep, hinv'⟩ := mode_E_nonhalting_of_le_one L [] (Or.inl rfl)
      exact ⟨evalStackCfg m' L' R'', hstep, Or.inl ⟨m', L', R'', rfl, hinv'⟩⟩
    · obtain ⟨m', L', R'', hstep, hinv'⟩ :=
        mode_E_nonhalting_of_le_one L ((0, b) :: R') (Or.inr ⟨0, b, R', by omega, rfl⟩)
      exact ⟨evalStackCfg m' L' R'', hstep, Or.inl ⟨m', L', R'', rfl, hinv'⟩⟩
    · obtain ⟨m', L', R'', hstep, hinv'⟩ :=
        mode_E_nonhalting_of_le_one L ((1, b) :: R') (Or.inr ⟨1, b, R', by omega, rfl⟩)
      exact ⟨evalStackCfg m' L' R'', hstep, Or.inl ⟨m', L', R'', rfl, hinv'⟩⟩
    · refine ⟨⟨some E, ⟨1, encLeft ((1, 0) :: L),
        (([1] : List (Fin 2)) ^ d') +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R')⟩⟩,
        ?_, Or.inr rfl⟩
      dsimp only [evalStackCfg]; unfold cfg_E
      rw [encRight_succ (d' + 1), encRight_succ d', encRight_cons_simp, encLeft_one]
      execute 3

/-- Boundary non-halting shield for Mode `A`: `R = []` or the top right block has digit `0`. -/
private def SafeModeA760 (R : List (ℕ × ℕ)) : Prop :=
  R = [] ∨ ∃ b R', R = (0, b) :: R'

/-- Under `SafeModeA760 R`, Mode `A` steps to a `ValidStack760` configuration without halting. -/
private theorem mode_A_safe_nonhalting (L R : List (ℕ × ℕ)) (hsafe : SafeModeA760 R) :
    ∃ cfg', ((cfg_A L R) [target_tm]⊢⁺ cfg') ∧ ValidStack760 cfg' := by
  obtain ⟨m', L', R', hstep, hinv'⟩ := mode_A_nonhalting_of_zero_or_nil L R hsafe
  exact ⟨evalStackCfg m' L' R', hstep, m', L', R', rfl, hinv'⟩

/-- Boundary non-halting shield for Mode `E`: `R = []` or the top right block has digit `d ≤ 1`. -/
private def SafeModeE760 (R : List (ℕ × ℕ)) : Prop :=
  R = [] ∨ ∃ d b R', d ≤ 1 ∧ R = (d, b) :: R'

/-- Under `SafeModeE760 R`, Mode `E` steps to a `ValidStack760` configuration without halting. -/
private theorem mode_E_safe_nonhalting (L R : List (ℕ × ℕ)) (hsafe : SafeModeE760 R) :
    ∃ cfg', ((cfg_E L R) [target_tm]⊢⁺ cfg') ∧ ValidStack760 cfg' := by
  obtain ⟨m', L', R', hstep, hinv'⟩ := mode_E_nonhalting_of_le_one L R hsafe
  exact ⟨evalStackCfg m' L' R', hstep, m', L', R', rfl, hinv'⟩

/-- Constructive halting counterexample 1 for `ValidStack760`:
`cfg_A L ((d + 1, b) :: R')` satisfies `ValidStack760`, yet halts in 2 TM steps. -/
private theorem validStack760_halt_A_pos_head (L : List (ℕ × ℕ)) (d b : ℕ) (R' : List (ℕ × ℕ)) :
    ValidStack760 (cfg_A L ((d + 1, b) :: R')) ∧
    ∃ cfg', ((cfg_A L ((d + 1, b) :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨.A, L, (d + 1, b) :: R', rfl, trivial⟩,
    ⟨some E, ⟨1, encLeft (bumpHead (bumpHead L)),
      (([1] : List (Fin 2)) ^ d) +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R')⟩⟩,
    ?_, rfl⟩
  unfold cfg_A; rw [encRight_succ, encRight_cons_simp]; execute 2

/-- Constructive halting counterexample 2 for `ValidStack760`:
`cfg_E ((a, bL) :: L') ((d + 2, b) :: R')` satisfies `ValidStack760` (`L ≠ []`),
yet halts in 3 TM steps. -/
private theorem validStack760_halt_E_ge2_head (a bL : ℕ) (L' : List (ℕ × ℕ)) (d b : ℕ) (R' : List
  (ℕ × ℕ)) :
    ValidStack760 (cfg_E ((a, bL) :: L') ((d + 2, b) :: R')) ∧
    ∃ cfg', ((cfg_E ((a, bL) :: L') ((d + 2, b) :: R')) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨⟨.E, (a, bL) :: L', (d + 2, b) :: R', rfl, List.cons_ne_nil _ _⟩,
    ⟨some E, ⟨1, encLeft ((1, 0) :: (a, bL) :: L'),
      (([1] : List (Fin 2)) ^ d) +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R')⟩⟩,
    ?_, rfl⟩
  unfold cfg_E
  rw [encRight_succ (d + 1), encRight_succ d, encRight_cons_simp, encLeft_one]
  execute 3

/-- Constructive halting preimage 3 for `ValidStack760`:
`cfg_E ((a, bL) :: L') ((1, 1) :: (d + 1, b) :: R')` satisfies `ValidStack760` (`L ≠ []`),
steps in 6 TM steps to `cfg_A ((2, 0) :: (a, bL) :: L') ((d + 1, b) :: R')`,
  and halts in 8 TM steps. -/
private theorem validStack760_halt_E_one_sep1_to_A (a bL : ℕ) (L' : List (ℕ × ℕ)) (d b : ℕ) (R' :
  List (ℕ × ℕ)) :
    ValidStack760 (cfg_E ((a, bL) :: L') ((1, 1) :: (d + 1, b) :: R')) ∧
    ∃ cfg', ((cfg_E ((a, bL) :: L') ((1, 1) :: (d + 1, b) :: R')) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  have h1 : (cfg_E ((a, bL) :: L') ((1, 1) :: (d + 1, b) :: R')) [target_tm]⊢⁺
            cfg_A ((2, 0) :: (a, bL) :: L') ((d + 1, b) :: R') := by
    unfold cfg_E cfg_A
    rw [encRight_one_sep1, encLeft_two]
    execute 6
  obtain ⟨_, cfg', h2, hhalt⟩ := validStack760_halt_A_pos_head ((2, 0) :: (a, bL) :: L') d b R'
  exact ⟨⟨.E, (a, bL) :: L', (1, 1) :: (d + 1, b) :: R', rfl, List.cons_ne_nil _ _⟩,
    cfg', stepPlus_trans h1 h2, hhalt⟩

/-- Constructive halting preimage 4 for `ValidStack760`:
`cfg_C [(0, bL)] ((0, 0) :: R')` satisfies `ValidStack760` (`L ≠ []`), steps in 3 TM steps
to `cfg_A [(0, 0)] ((1, 0) :: R')`, and halts in 5 TM steps total. -/
private theorem validStack760_halt_C_zero_singleton_zero_cons (bL : ℕ) (R' : List (ℕ × ℕ)) :
    ValidStack760 (cfg_C [(0, bL)] ((0, 0) :: R')) ∧
    ∃ cfg', ((cfg_C [(0, bL)] ((0, 0) :: R')) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  have h1 : (cfg_C [(0, bL)] ((0, 0) :: R')) [target_tm]⊢⁺
            ((encLeft [(0, bL)]) <{{A}} (encRight ((1, 0) :: R'))) := by
    unfold cfg_C; step; finish
  have h2 := walk_left_A_zero bL [] ((1, 0) :: R')
  have h12 : (cfg_C [(0, bL)] ((0, 0) :: R')) [target_tm]⊢⁺ cfg_A [(0, 0)] ((1, 0) :: R') :=
    stepPlus_stepStar_stepPlus h1 h2
  obtain ⟨_, cfg', h3, hhalt⟩ := validStack760_halt_A_pos_head [(0, 0)] 0 0 R'
  exact ⟨⟨.C, [(0, bL)], (0, 0) :: R', rfl, List.cons_ne_nil _ _⟩,
    cfg', stepPlus_trans h12 h3, hhalt⟩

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
  refine Or.inr ⟨.E, .E, (1, 0), id, (fun L => (1, 0) :: L), (fun s => by simp), ?_⟩
  intro z L R
  exact e_one_sep0_step L (z :: R)

-- END EXPLORATORY DEFINITIONS AND LEMMAS

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩,
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    ⟨1, 1, 1, 1, 1, 1, 1, 2, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.A, .B, .C, .E], by decide, by intro m; cases m <;> decide⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RFHHH_0LD1RB
