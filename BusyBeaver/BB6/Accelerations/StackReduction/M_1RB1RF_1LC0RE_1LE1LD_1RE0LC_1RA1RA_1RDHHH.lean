/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---`

Formal `HasStackReduction` proof for `1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---`,
a compact 2-mode asymmetric `(1, 2)`-separator pair-stack (`dSym = 1, sSym = 0`).
Paired with `1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RDHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 5, 1 => none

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
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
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

private inductive StackMode
  | A
  | B
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .A, L, R => cfg_A L R
  | .B, L, R => cfg_B L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private def ValidOrHalt (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  IsInStackSystem cfg ∨ (step target_tm cfg).isNone

-- ============================================================================
-- Helper Configurations
-- ============================================================================

private def cfg_C0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{C}} ((0 : Fin 2) >> encRight R)

private def cfg_F_one (k : ℕ) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨0, encLeft ((4 * k + 1, 0) :: L), encRight R⟩⟩

private def cfg_F_two (k : ℕ) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨0, encLeft ((4 * k + 1, 0) :: L), (0 : Fin 2) >> encRight R⟩⟩

private def cfg_A_000 (n : ℕ) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A,
    ⟨0, encLeft L, (([1, 0] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> (0 : Fin 2) >> encRight R)⟩⟩

private def cfg_C_000 (j m : ℕ) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft ((2 * j,
    0) :: L)) <{{C}} ((0 : Fin 2) >> ((([1,
      0] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> (0 : Fin 2) >> encRight R)))

-- ============================================================================
-- Group A: `cfg_C0` Left-Walk Contractions
-- ============================================================================

private theorem rule_C0_zero (b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_C0 ((0, b) :: L) R) [target_tm]⊢⁺ cfg_A (bumpHead (bumpHead L)) R := by
  unfold cfg_C0 cfg_A
  rw [encLeft_zero]
  execute 3

private theorem rule_C0_one_nil (b : ℕ) (R : List (ℕ × ℕ)) :
    (cfg_C0 ((1, b) :: []) R) [target_tm]⊢⁺ cfg_A [(1, 0)] ((0, 1) :: R) := by
  unfold cfg_C0 cfg_A
  rw [encLeft_one, encLeft_nil, encLeft_one 0 [], encLeft_nil, encRight_zero_sep1]
  execute 12

private theorem rule_C0_one_cons (b a' b' : ℕ) (L' R : List (ℕ × ℕ)) :
    (cfg_C0 ((1, b) :: (a', b') :: L') R) [target_tm]⊢⁺ cfg_C0 ((a', b') :: L') ((0, 1) :: R) := by
  unfold cfg_C0
  rw [encLeft_one]
  cases a' with
  | zero =>
    rw [encLeft_zero b' L', encRight_zero_sep1]
    execute 9
  | succ a'' =>
    rw [encLeft_succ a'' b' L', encRight_zero_sep1]
    execute 9

private theorem rule_C0_add_two (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_C0 ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_C0 ((a, b) :: L) ((0, 0) :: R) := by
  unfold cfg_C0
  rw [encLeft_succ (a + 1) b L, encLeft_succ a b L, encRight_zero_sep0]
  cases a with
  | zero => rw [encLeft_zero]; execute 2
  | succ a' => rw [encLeft_succ]; execute 2

private theorem c0_block (b : ℕ) (L : List (ℕ × ℕ))
    (ihL : ∀ R, L = [] ∨ ∃ cfg', ((cfg_C0 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg') :
    ∀ (a : ℕ) (R : List (ℕ × ℕ)),
      ∃ cfg', ((cfg_C0 ((a, b) :: L) R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
  | 0, R =>
    ⟨cfg_A (bumpHead (bumpHead L)) R, rule_C0_zero b L R, ⟨.A, bumpHead (bumpHead L), R, rfl⟩⟩
  | 1, R => by
    rcases L with _ | ⟨⟨a', b'⟩, L'⟩
    · exact ⟨cfg_A [(1, 0)] ((0, 1) :: R), rule_C0_one_nil b R, ⟨.A, [(1, 0)], (0, 1) :: R, rfl⟩⟩
    · rcases ihL ((0, 1) :: R) with hnil | ⟨cfg', hplus, hsys⟩
      · cases hnil
      · exact ⟨cfg', stepPlus_trans (rule_C0_one_cons b a' b' L' R) hplus, hsys⟩
  | a + 2, R => by
    obtain ⟨cfg', hplus, hsys⟩ := c0_block b L ihL a ((0, 0) :: R)
    exact ⟨cfg', stepPlus_trans (rule_C0_add_two a b L R) hplus, hsys⟩

private theorem c0_closed_cons : ∀ (L : List (ℕ × ℕ)) (a b : ℕ) (R : List (ℕ × ℕ)),
    ∃ cfg', ((cfg_C0 ((a, b) :: L) R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
  | [], a, b, R => c0_block b [] (fun _ => Or.inl rfl) a R
  | (a', b') :: L', a, b, R =>
    c0_block b ((a', b') :: L') (fun R' => Or.inr (c0_closed_cons L' a' b' R')) a R

-- ============================================================================
-- Group B: `cfg_C_000` Left-Walk Contractions
-- ============================================================================

private theorem rule_C_000_zero (m : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_C_000 0 m L R) [target_tm]⊢⁺ cfg_A_000 m (bumpHead (bumpHead L)) R := by
  unfold cfg_C_000 cfg_A_000
  rw [Nat.mul_zero, encLeft_zero]
  execute 3

private theorem rule_C_000_succ (j m : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_C_000 (j + 1) m L R) [target_tm]⊢⁺ cfg_C_000 j (m + 1) L R := by
  unfold cfg_C_000
  have hj : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
  rw [hj, encLeft_succ (2 * j + 1) 0 L, encLeft_succ (2 * j) 0 L, pow_succ_list]
  cases j with
  | zero => rw [Nat.mul_zero, encLeft_zero]; execute 2
  | succ j' =>
    have hj' : 2 * (j' + 1) = 2 * j' + 1 + 1 := by omega
    rw [hj', encLeft_succ]; execute 2

private theorem walk_C_000 : ∀ (j m : ℕ) (L R : List (ℕ × ℕ)),
    (cfg_C_000 j m L R) [target_tm]⊢⁺ cfg_A_000 (m + j) (bumpHead (bumpHead L)) R
  | 0, m, L, R => by
    rw [Nat.add_zero]
    exact rule_C_000_zero m L R
  | j + 1, m, L, R => by
    have h1 := rule_C_000_succ j m L R
    have h2 := walk_C_000 j (m + 1) L R
    have heq : m + (j + 1) = (m + 1) + j := by omega
    rw [heq]
    exact stepPlus_trans h1 h2

-- ============================================================================
-- Group C: `cfg_A_000` Right-Drain Contractions
-- ============================================================================

private theorem rule_A_000_one (L R : List (ℕ × ℕ)) :
    (cfg_A_000 1 L R) [target_tm]⊢⁺ cfg_B ((1, 0) :: bumpHead L) R := by
  unfold cfg_A_000 cfg_B
  simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil]
  rw [encLeft_one]
  execute 4

private theorem rule_A_000_two_nil (L : List (ℕ × ℕ)) :
    (cfg_A_000 2 L []) [target_tm]⊢⁺ cfg_A ((4, 0) :: bumpHead L) [] := by
  unfold cfg_A_000 cfg_A
  simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil]
  rw [encRight_nil, encLeft_succ 3 0 (bumpHead L), encLeft_succ 2 0 (bumpHead L),
    encLeft_succ 1 0 (bumpHead L), encLeft_one 0 (bumpHead L)]
  execute 7

private theorem rule_A_000_two_zero_sep0 (L R : List (ℕ × ℕ)) :
    (cfg_A_000 2 L ((0, 0) :: R)) [target_tm]⊢⁺ cfg_F_one 1 (bumpHead L) R := by
  unfold cfg_A_000 cfg_F_one
  simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil]
  rw [encRight_zero_sep0 R, encLeft_succ 4 0 (bumpHead L), encLeft_succ 3 0 (bumpHead L),
    encLeft_succ 2 0 (bumpHead L), encLeft_succ 1 0 (bumpHead L), encLeft_one 0 (bumpHead L)]
  execute 8

private theorem rule_A_000_two_zero_sep1 (L R : List (ℕ × ℕ)) :
    (cfg_A_000 2 L ((0, 1) :: R)) [target_tm]⊢⁺ cfg_F_two 1 (bumpHead L) R := by
  unfold cfg_A_000 cfg_F_two
  simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil]
  rw [encRight_zero_sep1 R, encLeft_succ 4 0 (bumpHead L), encLeft_succ 3 0 (bumpHead L),
    encLeft_succ 2 0 (bumpHead L), encLeft_succ 1 0 (bumpHead L), encLeft_one 0 (bumpHead L)]
  execute 8

private theorem rule_A_000_two_succ_halt (d b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_A_000 2 L ((d + 1, b) :: R)) [target_tm]⊢⁺
      ⟨some F, ⟨1, encLeft ((5, 0) :: bumpHead L),
        (([1] : List (Fin 2)) ^ d) +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)⟩⟩ := by
  unfold cfg_A_000
  simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil]
  rw [encRight_succ d b R, encRight_cons_simp d b R, encLeft_succ 4 0 (bumpHead L),
    encLeft_succ 3 0 (bumpHead L), encLeft_succ 2 0 (bumpHead L),
    encLeft_succ 1 0 (bumpHead L), encLeft_one 0 (bumpHead L)]
  execute 8

private theorem rule_A_000_three (L R : List (ℕ × ℕ)) :
    (cfg_A_000 3 L R) [target_tm]⊢⁺
      cfg_C0 (bumpHead (bumpHead (bumpHead (bumpHead L)))) ((0, 0) :: (0, 0) :: R) := by
  unfold cfg_A_000 cfg_C0
  simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil]
  rw [← encLeft_cons_one (bumpHead (bumpHead (bumpHead L))),
    ← encLeft_cons_one (bumpHead (bumpHead L)),
    ← encLeft_cons_one (bumpHead L),
    ← encLeft_cons_one L,
    encRight_zero_sep0 ((0, 0) :: R), encRight_zero_sep0 R]
  execute 25

private theorem rule_A_000_add_three (n : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_A_000 (n + 3) L R) [target_tm]⊢⁺
      cfg_A_000 n ((0, 0) :: bumpHead (bumpHead (bumpHead (bumpHead L)))) R := by
  unfold cfg_A_000
  rw [show n + 3 = n + 1 + 1 + 1 by omega, pow_succ_list, pow_succ_list, pow_succ_list,
    encLeft_zero 0 (bumpHead (bumpHead (bumpHead (bumpHead L))))]
  simp only [cons_append_list, nil_append_list, listblank_append_cons]
  execute 14

private theorem a_000_from_two (R' : List (ℕ × ℕ))
    (h_two : ∀ L_2, ∃ cfg', ((cfg_A_000 2 L_2 R') [target_tm]⊢⁺ cfg') ∧ ValidOrHalt cfg') :
    ∀ (m : ℕ) (L_2 : List (ℕ × ℕ)),
      ∃ cfg', ((cfg_A_000 (m + 1) L_2 R') [target_tm]⊢⁺ cfg') ∧ ValidOrHalt cfg'
  | 0, L_2 =>
    ⟨cfg_B ((1, 0) :: bumpHead L_2) R', rule_A_000_one L_2 R',
      Or.inl ⟨.B, (1, 0) :: bumpHead L_2, R', rfl⟩⟩
  | 1, L_2 => h_two L_2
  | 2, L_2 => by
    have h25 := rule_A_000_three L_2 R'
    rcases L_2 with _ | ⟨⟨a0, b0⟩, L_2'⟩
    · obtain ⟨cfg', hf, hsys⟩ := c0_closed_cons [] 3 0 ((0, 0) :: (0, 0) :: R')
      exact ⟨cfg', stepPlus_trans h25 hf, Or.inl hsys⟩
    · obtain ⟨cfg', hf, hsys⟩ := c0_closed_cons L_2' (a0 + 4) b0 ((0, 0) :: (0, 0) :: R')
      exact ⟨cfg', stepPlus_trans h25 hf, Or.inl hsys⟩
  | m + 3, L_2 => by
    have h14 := rule_A_000_add_three (m + 1) L_2 R'
    obtain ⟨cfg', hm, hval⟩ :=
      a_000_from_two R' h_two m ((0, 0) :: bumpHead (bumpHead (bumpHead (bumpHead L_2))))
    exact ⟨cfg', stepPlus_trans h14 hm, hval⟩

-- ============================================================================
-- Group D: `cfg_F_one` and `cfg_F_two` Closure
-- ============================================================================

private theorem rule_F_one_nil (k : ℕ) (L : List (ℕ × ℕ)) :
    (cfg_F_one k L []) [target_tm]⊢⁺ cfg_A ((4 * k + 4, 0) :: L) [] := by
  unfold cfg_F_one cfg_A
  rw [encRight_nil, show 4 * k + 4 = (4 * k + 1) + 1 + 1 + 1 by omega,
    encLeft_succ ((4 * k + 1) + 1 + 1) 0 L, encLeft_succ ((4 * k + 1) + 1) 0 L,
    encLeft_succ (4 * k + 1) 0 L]
  execute 3

private theorem rule_F_one_zero_sep0 (k : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_F_one k L ((0, 0) :: R)) [target_tm]⊢⁺ cfg_C0 ((4 * k, 0) :: L) ((0, 1) :: R) := by
  unfold cfg_F_one cfg_C0
  rw [encRight_zero_sep0 R, encRight_zero_sep1 R, encLeft_succ (4 * k) 0 L]
  cases k with
  | zero => rw [Nat.mul_zero, encLeft_zero]; execute 4
  | succ k' =>
    rw [show 4 * (k' + 1) = (4 * k' + 3) + 1 by omega, encLeft_succ]
    execute 4

private theorem rule_F_one_zero_sep1 (k : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_F_one k L ((0, 1) :: R)) [target_tm]⊢⁺ cfg_C_000 (2 * k + 1) 0 L R := by
  unfold cfg_F_one cfg_C_000
  rw [encRight_zero_sep1 R, show 2 * (2 * k + 1) = (4 * k + 1) + 1 by omega,
    encLeft_succ (4 * k + 1) 0 L, pow_zero_list, listblank_append_nil]
  execute 2

private theorem rule_F_one_succ (k d b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_F_one k L ((d + 1, b) :: R)) [target_tm]⊢⁺ cfg_C0 ((4 * k + 2, 0) :: L) ((d, b) :: R) := by
  unfold cfg_F_one cfg_C0
  rw [encRight_succ d b R, show 4 * k + 2 = (4 * k + 1) + 1 by omega, encLeft_succ (4 * k + 1) 0 L]
  execute 2

private theorem rule_F_two_nil (k : ℕ) (L : List (ℕ × ℕ)) :
    (cfg_F_two k L []) [target_tm]⊢⁺ cfg_A ((4 * k + 4, 0) :: L) [] := by
  unfold cfg_F_two cfg_A
  rw [encRight_nil, show 4 * k + 4 = (4 * k + 1) + 1 + 1 + 1 by omega,
    encLeft_succ ((4 * k + 1) + 1 + 1) 0 L, encLeft_succ ((4 * k + 1) + 1) 0 L,
    encLeft_succ (4 * k + 1) 0 L]
  execute 3

private theorem rule_F_two_zero_sep0 (k : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_F_two k L ((0, 0) :: R)) [target_tm]⊢⁺ cfg_A ((4 * k + 4, 0) :: L) R := by
  unfold cfg_F_two cfg_A
  rw [encRight_zero_sep0 R, show 4 * k + 4 = (4 * k + 1) + 1 + 1 + 1 by omega,
    encLeft_succ ((4 * k + 1) + 1 + 1) 0 L, encLeft_succ ((4 * k + 1) + 1) 0 L,
    encLeft_succ (4 * k + 1) 0 L]
  execute 3

private theorem rule_F_two_zero_sep1 (k : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_F_two k L ((0, 1) :: R)) [target_tm]⊢⁺ cfg_B ((4 * k + 5, 0) :: L) R := by
  unfold cfg_F_two cfg_B
  rw [encRight_zero_sep1 R, show 4 * k + 5 = (4 * k + 1) + 1 + 1 + 1 + 1 by omega,
    encLeft_succ ((4 * k + 1) + 1 + 1 + 1) 0 L, encLeft_succ ((4 * k + 1) + 1 + 1) 0 L,
    encLeft_succ ((4 * k + 1) + 1) 0 L, encLeft_succ (4 * k + 1) 0 L]
  execute 4

private theorem rule_F_two_one_sep0 (k : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_F_two k L ((1, 0) :: R)) [target_tm]⊢⁺ cfg_F_one (k + 1) L R := by
  unfold cfg_F_two cfg_F_one
  rw [encRight_one_sep0 R, show 4 * (k + 1) + 1 = (4 * k + 1) + 1 + 1 + 1 + 1 by omega,
    encLeft_succ ((4 * k + 1) + 1 + 1 + 1) 0 L, encLeft_succ ((4 * k + 1) + 1 + 1) 0 L,
    encLeft_succ ((4 * k + 1) + 1) 0 L, encLeft_succ (4 * k + 1) 0 L]
  execute 4

private theorem rule_F_two_one_sep1 (k : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_F_two k L ((1, 1) :: R)) [target_tm]⊢⁺ cfg_F_two (k + 1) L R := by
  unfold cfg_F_two
  rw [encRight_one_sep1 R, show 4 * (k + 1) + 1 = (4 * k + 1) + 1 + 1 + 1 + 1 by omega,
    encLeft_succ ((4 * k + 1) + 1 + 1 + 1) 0 L, encLeft_succ ((4 * k + 1) + 1 + 1) 0 L,
    encLeft_succ ((4 * k + 1) + 1) 0 L, encLeft_succ (4 * k + 1) 0 L]
  execute 4

private theorem rule_F_two_add_two_halt (k d b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_F_two k L ((d + 2, b) :: R)) [target_tm]⊢⁺
      ⟨some F, ⟨1, encLeft ((4 * k + 5, 0) :: L),
        (([1] : List (Fin 2)) ^ d) +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)⟩⟩ := by
  unfold cfg_F_two
  rw [encRight_succ (d + 1) b R, encRight_succ d b R, encRight_cons_simp d b R,
    show 4 * k + 5 = (4 * k + 1) + 1 + 1 + 1 + 1 by omega,
    encLeft_succ ((4 * k + 1) + 1 + 1 + 1) 0 L, encLeft_succ ((4 * k + 1) + 1 + 1) 0 L,
    encLeft_succ ((4 * k + 1) + 1) 0 L, encLeft_succ (4 * k + 1) 0 L]
  execute 4

private theorem f_one_two_closed : ∀ (R : List (ℕ × ℕ)),
    (∀ k L, ∃ cfg', ((cfg_F_one k L R) [target_tm]⊢⁺ cfg') ∧ ValidOrHalt cfg') ∧
    (∀ k L, ∃ cfg', ((cfg_F_two k L R) [target_tm]⊢⁺ cfg') ∧ ValidOrHalt cfg')
  | [] =>
    ⟨fun k L =>
      ⟨cfg_A ((4 * k + 4, 0) :: L) [], rule_F_one_nil k L,
        Or.inl ⟨.A, (4 * k + 4, 0) :: L, [], rfl⟩⟩,
     fun k L =>
      ⟨cfg_A ((4 * k + 4, 0) :: L) [], rule_F_two_nil k L,
        Or.inl ⟨.A, (4 * k + 4, 0) :: L, [], rfl⟩⟩⟩
  | (d, b) :: R' => by
    have ihR' := f_one_two_closed R'
    refine ⟨fun k L => ?_, fun k L => ?_⟩
    · rcases d with _ | d'
      · have hmod : cfg_F_one k L ((0, b) :: R') = cfg_F_one k L ((0, b % 2) :: R') := by
          unfold cfg_F_one; rw [encRight_mod2]
        rw [hmod]
        rcases mod2_cases b with hb0 | hb1
        · rw [hb0]
          obtain ⟨cfg', hf, hsys⟩ := c0_closed_cons L (4 * k) 0 ((0, 1) :: R')
          exact ⟨cfg', stepPlus_trans (rule_F_one_zero_sep0 k L R') hf, Or.inl hsys⟩
        · rw [hb1]
          have h1 := rule_F_one_zero_sep1 k L R'
          have h2 := walk_C_000 (2 * k + 1) 0 L R'
          rw [Nat.zero_add] at h2
          have h_two : ∀ L_2, ∃ cfg', ((cfg_A_000 2 L_2 R') [target_tm]⊢⁺ cfg') ∧
            ValidOrHalt cfg' := by
            intro L_2
            rcases R' with _ | ⟨⟨_ | d'', b''⟩, R''⟩
            · exact ⟨cfg_A ((4, 0) :: bumpHead L_2) [], rule_A_000_two_nil L_2,
                Or.inl ⟨.A, (4, 0) :: bumpHead L_2, [], rfl⟩⟩
            · have hm2 : cfg_A_000 2 L_2 ((0, b'') :: R'') = cfg_A_000 2 L_2 ((0,
                b'' % 2) :: R'') := by
                unfold cfg_A_000; rw [encRight_mod2]
              rw [hm2]
              have ihR'' := f_one_two_closed R''
              rcases mod2_cases b'' with hb20 | hb21
              · rw [hb20]
                obtain ⟨cfg', ha1, hval⟩ := ihR''.1 1 (bumpHead L_2)
                exact ⟨cfg', stepPlus_trans (rule_A_000_two_zero_sep0 L_2 R'') ha1, hval⟩
              · rw [hb21]
                obtain ⟨cfg', ha2, hval⟩ := ihR''.2 1 (bumpHead L_2)
                exact ⟨cfg', stepPlus_trans (rule_A_000_two_zero_sep1 L_2 R'') ha2, hval⟩
            · exact ⟨_, rule_A_000_two_succ_halt d'' b'' L_2 R'', Or.inr rfl⟩
          obtain ⟨cfg', hd, hval⟩ := a_000_from_two R' h_two (2 * k) (bumpHead (bumpHead L))
          exact ⟨cfg', stepPlus_trans (stepPlus_trans h1 h2) hd, hval⟩
      · obtain ⟨cfg', hf, hsys⟩ := c0_closed_cons L (4 * k + 2) 0 ((d', b) :: R')
        exact ⟨cfg', stepPlus_trans (rule_F_one_succ k d' b L R') hf, Or.inl hsys⟩
    · rcases d with _ | _ | d'
      · have hmod : cfg_F_two k L ((0, b) :: R') = cfg_F_two k L ((0, b % 2) :: R') := by
          unfold cfg_F_two; rw [encRight_mod2]
        rw [hmod]
        rcases mod2_cases b with hb0 | hb1
        · rw [hb0]
          exact ⟨cfg_A ((4 * k + 4, 0) :: L) R', rule_F_two_zero_sep0 k L R',
            Or.inl ⟨.A, (4 * k + 4, 0) :: L, R', rfl⟩⟩
        · rw [hb1]
          exact ⟨cfg_B ((4 * k + 5, 0) :: L) R', rule_F_two_zero_sep1 k L R',
            Or.inl ⟨.B, (4 * k + 5, 0) :: L, R', rfl⟩⟩
      · have hmod : cfg_F_two k L ((1, b) :: R') = cfg_F_two k L ((1, b % 2) :: R') := by
          unfold cfg_F_two; rw [encRight_mod2]
        rw [hmod]
        rcases mod2_cases b with hb0 | hb1
        · rw [hb0]
          obtain ⟨cfg', ha1, hval⟩ := ihR'.1 (k + 1) L
          exact ⟨cfg', stepPlus_trans (rule_F_two_one_sep0 k L R') ha1, hval⟩
        · rw [hb1]
          obtain ⟨cfg', ha2, hval⟩ := ihR'.2 (k + 1) L
          exact ⟨cfg', stepPlus_trans (rule_F_two_one_sep1 k L R') ha2, hval⟩
      · exact ⟨_, rule_F_two_add_two_halt k d' b L R', Or.inr rfl⟩

-- ============================================================================
-- Group E: Mode D and Mode E Closure
-- ============================================================================

private theorem rule_A_nil (L : List (ℕ × ℕ)) :
    (cfg_A L []) [target_tm]⊢⁺ cfg_B (bumpHead L) [] := by
  unfold cfg_A cfg_B
  execute 1

private theorem rule_A_zero_sep0_nil (L : List (ℕ × ℕ)) :
    (cfg_A L [(0, 0)]) [target_tm]⊢⁺ cfg_A ((0, 0) :: bumpHead L) [] := by
  unfold cfg_A
  rw [encRight_zero_sep0 [], encRight_nil, encLeft_zero]
  execute 3

private theorem rule_A_zero_sep0_zero_sep0 (L R : List (ℕ × ℕ)) :
    (cfg_A L ((0, 0) :: (0, 0) :: R)) [target_tm]⊢⁺ cfg_F_one 0 (bumpHead L) R := by
  unfold cfg_A cfg_F_one
  rw [encRight_zero_sep0 ((0, 0) :: R), encRight_zero_sep0 R, Nat.mul_zero, Nat.zero_add,
    encLeft_one]
  execute 4

private theorem rule_A_zero_sep0_zero_sep1 (L R : List (ℕ × ℕ)) :
    (cfg_A L ((0, 0) :: (0, 1) :: R)) [target_tm]⊢⁺ cfg_F_two 0 (bumpHead L) R := by
  unfold cfg_A cfg_F_two
  rw [encRight_zero_sep0 ((0, 1) :: R), encRight_zero_sep1 R, Nat.mul_zero, Nat.zero_add,
    encLeft_one]
  execute 4

private theorem rule_A_zero_sep0_succ_halt (d₂ b₂ : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_A L ((0, 0) :: (d₂ + 1, b₂) :: R)) [target_tm]⊢⁺
      ⟨some F, ⟨1, encLeft ((1, 0) :: bumpHead L),
        (([1] : List (Fin 2)) ^ d₂) +> ((([0] : List (Fin 2)) ^ (1 + b₂ % 2)) +> encRight R)⟩⟩ := by
  unfold cfg_A
  rw [encRight_zero_sep0 ((d₂ + 1, b₂) :: R), encRight_succ d₂ b₂ R, encRight_cons_simp d₂ b₂ R,
    encLeft_one]
  execute 4

private theorem rule_A_zero_sep1 (L R : List (ℕ × ℕ)) :
    (cfg_A L ((0, 1) :: R)) [target_tm]⊢⁺ cfg_A ((0, 0) :: bumpHead L) R := by
  unfold cfg_A
  rw [encRight_zero_sep1 R, encLeft_zero]
  execute 3

private theorem rule_A_one_sep0 (L R : List (ℕ × ℕ)) :
    (cfg_A L ((1, 0) :: R)) [target_tm]⊢⁺ cfg_A ((0, 0) :: bumpHead L) R := by
  unfold cfg_A
  rw [encRight_one_sep0 R, encLeft_zero]
  execute 3

private theorem rule_A_one_sep1 (L R : List (ℕ × ℕ)) :
    (cfg_A L ((1, 1) :: R)) [target_tm]⊢⁺ cfg_B ((1, 0) :: bumpHead L) R := by
  unfold cfg_A cfg_B
  rw [encRight_one_sep1 R, encLeft_one]
  execute 4

private theorem rule_A_two_sep0 (L R : List (ℕ × ℕ)) :
    (cfg_A L ((2, 0) :: R)) [target_tm]⊢⁺ cfg_F_one 0 (bumpHead L) R := by
  unfold cfg_A cfg_F_one
  rw [encRight_succ 1 0 R, encRight_one_sep0 R, Nat.mul_zero, Nat.zero_add, encLeft_one]
  execute 4

private theorem rule_A_two_sep1 (L R : List (ℕ × ℕ)) :
    (cfg_A L ((2, 1) :: R)) [target_tm]⊢⁺ cfg_F_two 0 (bumpHead L) R := by
  unfold cfg_A cfg_F_two
  rw [encRight_succ 1 1 R, encRight_one_sep1 R, Nat.mul_zero, Nat.zero_add, encLeft_one]
  execute 4

private theorem rule_A_add_three_halt (d b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_A L ((d + 3, b) :: R)) [target_tm]⊢⁺
      ⟨some F, ⟨1, encLeft ((1, 0) :: bumpHead L),
        (([1] : List (Fin 2)) ^ d) +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)⟩⟩ := by
  unfold cfg_A
  rw [encRight_succ (d + 2) b R, encRight_succ (d + 1) b R, encRight_succ d b R,
    encRight_cons_simp d b R, encLeft_one]
  execute 4

private theorem mode_A_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_A L R) [target_tm]⊢⁺ cfg') ∧ ValidOrHalt cfg' := by
  rcases R with _ | ⟨⟨_ | _ | _ | d', b⟩, R'⟩
  · exact ⟨cfg_B (bumpHead L) [], rule_A_nil L, Or.inl ⟨.B, bumpHead L, [], rfl⟩⟩
  · have hmod : cfg_A L ((0, b) :: R') = cfg_A L ((0, b % 2) :: R') := by
      unfold cfg_A; rw [encRight_mod2]
    rw [hmod]
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0]
      rcases R' with _ | ⟨⟨_ | d₂, b₂⟩, R''⟩
      · exact ⟨cfg_A ((0, 0) :: bumpHead L) [], rule_A_zero_sep0_nil L,
          Or.inl ⟨.A, (0, 0) :: bumpHead L, [], rfl⟩⟩
      · have hmod2 : cfg_A L ((0, 0) :: (0, b₂) :: R'') = cfg_A L ((0, 0) :: (0,
          b₂ % 2) :: R'') := by
          unfold cfg_A; rw [encRight_zero_sep0, encRight_mod2, ← encRight_zero_sep0]
        rw [hmod2]
        rcases mod2_cases b₂ with hb20 | hb21
        · rw [hb20]
          obtain ⟨cfg', ha1, hval⟩ := (f_one_two_closed R'').1 0 (bumpHead L)
          exact ⟨cfg', stepPlus_trans (rule_A_zero_sep0_zero_sep0 L R'') ha1, hval⟩
        · rw [hb21]
          obtain ⟨cfg', ha2, hval⟩ := (f_one_two_closed R'').2 0 (bumpHead L)
          exact ⟨cfg', stepPlus_trans (rule_A_zero_sep0_zero_sep1 L R'') ha2, hval⟩
      · exact ⟨_, rule_A_zero_sep0_succ_halt d₂ b₂ L R'', Or.inr rfl⟩
    · rw [hb1]
      exact ⟨cfg_A ((0, 0) :: bumpHead L) R', rule_A_zero_sep1 L R',
        Or.inl ⟨.A, (0, 0) :: bumpHead L, R', rfl⟩⟩
  · have hmod : cfg_A L ((1, b) :: R') = cfg_A L ((1, b % 2) :: R') := by
      unfold cfg_A; rw [encRight_mod2]
    rw [hmod]
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0]
      exact ⟨cfg_A ((0, 0) :: bumpHead L) R', rule_A_one_sep0 L R',
        Or.inl ⟨.A, (0, 0) :: bumpHead L, R', rfl⟩⟩
    · rw [hb1]
      exact ⟨cfg_B ((1, 0) :: bumpHead L) R', rule_A_one_sep1 L R',
        Or.inl ⟨.B, (1, 0) :: bumpHead L, R', rfl⟩⟩
  · have hmod : cfg_A L ((2, b) :: R') = cfg_A L ((2, b % 2) :: R') := by
      unfold cfg_A; rw [encRight_mod2]
    rw [hmod]
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0]
      obtain ⟨cfg', ha1, hval⟩ := (f_one_two_closed R').1 0 (bumpHead L)
      exact ⟨cfg', stepPlus_trans (rule_A_two_sep0 L R') ha1, hval⟩
    · rw [hb1]
      obtain ⟨cfg', ha2, hval⟩ := (f_one_two_closed R').2 0 (bumpHead L)
      exact ⟨cfg', stepPlus_trans (rule_A_two_sep1 L R') ha2, hval⟩
  · exact ⟨_, rule_A_add_three_halt d' b L R', Or.inr rfl⟩

private theorem rule_B_nil_halt (R : List (ℕ × ℕ)) :
    (cfg_B [] R) [target_tm]⊢⁺ ⟨some F, ⟨1, encLeft [(1, 0)], encRight R⟩⟩ := by
  unfold cfg_B
  rw [encLeft_nil, encLeft_one, encLeft_nil]
  execute 4

private theorem rule_B_zero_nil (b : ℕ) (L : List (ℕ × ℕ)) :
    (cfg_B ((0, b) :: L) []) [target_tm]⊢⁺
      cfg_A (bumpHead (bumpHead (bumpHead (bumpHead (bumpHead (bumpHead L)))))) [] := by
  unfold cfg_B cfg_A
  rw [encLeft_zero, encRight_nil]
  execute 8

private theorem rule_B_zero_cons_halt (b d bR : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_B ((0, b) :: L) ((d, bR) :: R)) [target_tm]⊢⁺
      ⟨some F, ⟨1, encLeft (bumpHead (bumpHead (bumpHead L))),
        (([1] : List (Fin 2)) ^ d) +> ((([0] : List (Fin 2)) ^ (1 + bR % 2)) +> encRight R)⟩⟩ := by
  unfold cfg_B
  rw [encLeft_zero, encRight_cons_simp d bR R]
  execute 5

private theorem rule_B_one_nil (b : ℕ) (R : List (ℕ × ℕ)) :
    (cfg_B [(1, b)] R) [target_tm]⊢⁺ cfg_A [(1, 0)] ((0, 0) :: bumpHead R) := by
  unfold cfg_B cfg_A
  rw [encLeft_one b [], encLeft_nil, encLeft_one 0 [], encLeft_nil, encRight_zero_sep0 (bumpHead R)]
  execute 13

private theorem rule_B_one_cons (b a' b' : ℕ) (L' R : List (ℕ × ℕ)) :
    (cfg_B ((1, b) :: (a', b') :: L') R) [target_tm]⊢⁺
      cfg_C0 ((a', b') :: L') ((0, 0) :: bumpHead R) := by
  unfold cfg_B cfg_C0
  rw [encLeft_one b ((a', b') :: L'), encRight_zero_sep0 (bumpHead R)]
  cases a' with
  | zero => rw [encLeft_zero]; execute 10
  | succ a'' => rw [encLeft_succ]; execute 10

private theorem rule_B_add_two (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_B ((a + 2, b) :: L) R) [target_tm]⊢⁺
      cfg_C0 ((a, b) :: L) (bumpHead (bumpHead R)) := by
  unfold cfg_B cfg_C0
  rw [encLeft_succ (a + 1) b L, encLeft_succ a b L]
  cases a with
  | zero => rw [encLeft_zero]; execute 3
  | succ a' => rw [encLeft_succ]; execute 3

private theorem mode_B_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_B L R) [target_tm]⊢⁺ cfg') ∧ ValidOrHalt cfg' := by
  rcases L with _ | ⟨⟨_ | _ | a', b⟩, L'⟩
  · exact ⟨_, rule_B_nil_halt R, Or.inr rfl⟩
  · rcases R with _ | ⟨⟨d, bR⟩, R'⟩
    · exact ⟨_, rule_B_zero_nil b L',
        Or.inl ⟨.A, bumpHead (bumpHead (bumpHead (bumpHead (bumpHead (bumpHead L'))))), [], rfl⟩⟩
    · exact ⟨_, rule_B_zero_cons_halt b d bR L' R', Or.inr rfl⟩
  · rcases L' with _ | ⟨⟨a'', b''⟩, L''⟩
    · exact ⟨cfg_A [(1, 0)] ((0, 0) :: bumpHead R), rule_B_one_nil b R,
        Or.inl ⟨.A, [(1, 0)], (0, 0) :: bumpHead R, rfl⟩⟩
    · obtain ⟨cfg', hf, hsys⟩ := c0_closed_cons L'' a'' b'' ((0, 0) :: bumpHead R)
      exact ⟨cfg', stepPlus_trans (rule_B_one_cons b a'' b'' L'' R) hf, Or.inl hsys⟩
  · obtain ⟨cfg', hf, hsys⟩ := c0_closed_cons L' a' b (bumpHead (bumpHead R))
    exact ⟨cfg', stepPlus_trans (rule_B_add_two a' b L' R) hf, Or.inl hsys⟩

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | A => exact mode_A_closed L R
  | B => exact mode_B_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.A, [(1, 0)], [(0, 0), (0, 0), (1, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_A
  rw [encLeft_one 0, encLeft_nil, encRight_zero_sep0, encRight_zero_sep0, encRight_one_sep0,
    encRight_nil]
  execute 20

-- ============================================================================
-- Audit Obligations for `IsStackCryptid`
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

-- ============================================================================
-- Wave 16: Multi-Step Contractions, Non-Halting Closures, and `ValidStack148`
-- ============================================================================

private theorem replicate_snoc {α : Type*} (m : ℕ) (x : α) (xs : List α) :
    List.replicate m x ++ (x :: xs) = x :: (List.replicate m x ++ xs) := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, ih]

private theorem rule_C0_add_two_loop (m : ℕ) :
    ∀ (a b : ℕ) (L R : List (ℕ × ℕ)),
      (cfg_C0 ((a + 2 * m, b) :: L) R) [target_tm]⊢*
        cfg_C0 ((a, b) :: L) (List.replicate m (0, 0) ++ R) := by
  induction m with
  | zero =>
    intro a b L R
    exact ⟨0, rfl⟩
  | succ m' ih =>
    intro a b L R
    have ha : a + 2 * (m' + 1) = (a + 2 * m') + 2 := by ring
    rw [ha]
    have h1 := rule_C0_add_two (a + 2 * m') b L R
    have h2 := ih a b L ((0, 0) :: R)
    rw [replicate_snoc, ← List.cons_append, ← List.replicate_succ] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

private theorem rule_C0_one_sweep (m : ℕ) :
    ∀ (a' b' : ℕ) (L' R : List (ℕ × ℕ)),
      (cfg_C0 (List.replicate m (1, 0) ++ ((a', b') :: L')) R) [target_tm]⊢*
        cfg_C0 ((a', b') :: L') (List.replicate m (0, 1) ++ R) := by
  induction m with
  | zero =>
    intro a' b' L' R
    exact ⟨0, rfl⟩
  | succ m' ih =>
    intro a' b' L' R
    rcases m' with _ | m''
    · simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
      exact stepPlus_stepStar (rule_C0_one_cons 0 a' b' L' R)
    · simp only [List.replicate_succ, List.cons_append]
      have h1 := rule_C0_one_cons 0 1 0 (List.replicate m'' (1, 0) ++ ((a', b') :: L')) R
      have h2 := ih a' b' L' ((0, 1) :: R)
      simp only [List.replicate_succ, List.cons_append] at h2
      rw [replicate_snoc] at h2
      exact stepStar_trans (stepPlus_stepStar h1) h2

private theorem rule_F_two_one_sep1_sweep (m : ℕ) :
    ∀ (k : ℕ) (L R : List (ℕ × ℕ)),
      (cfg_F_two k L (List.replicate m (1, 1) ++ R)) [target_tm]⊢*
        cfg_F_two (k + m) L R := by
  induction m with
  | zero =>
    intro k L R
    rw [Nat.add_zero]
    exact ⟨0, rfl⟩
  | succ m' ih =>
    intro k L R
    simp only [List.replicate_succ, List.cons_append]
    have h1 := rule_F_two_one_sep1 k L (List.replicate m' (1, 1) ++ R)
    have h2 := ih (k + 1) L R
    have hk : k + 1 + m' = k + (m' + 1) := by ring
    rw [hk] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

private theorem mode_B_ge1_nonhalting (a b : ℕ) (L' R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_B ((a + 1, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases a with _ | a'
  · rcases L' with _ | ⟨⟨a'', b''⟩, L''⟩
    · exact ⟨cfg_A [(1, 0)] ((0, 0) :: bumpHead R), rule_B_one_nil b R,
        ⟨.A, [(1, 0)], (0, 0) :: bumpHead R, rfl⟩⟩
    · obtain ⟨cfg', hf, hsys⟩ := c0_closed_cons L'' a'' b'' ((0, 0) :: bumpHead R)
      exact ⟨cfg', stepPlus_trans (rule_B_one_cons b a'' b'' L'' R) hf, hsys⟩
  · obtain ⟨cfg', hf, hsys⟩ := c0_closed_cons L' a' b (bumpHead (bumpHead R))
    exact ⟨cfg', stepPlus_trans (rule_B_add_two a' b L' R) hf, hsys⟩

private theorem mode_B_zero_nil_nonhalting (b : ℕ) (L' : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_B ((0, b) :: L') []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' :=
  ⟨_, rule_B_zero_nil b L',
    ⟨.A, bumpHead (bumpHead (bumpHead (bumpHead (bumpHead (bumpHead L'))))), [], rfl⟩⟩

private theorem mode_A_nil_nonhalting (L : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_A L []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' :=
  ⟨cfg_B (bumpHead L) [], rule_A_nil L, ⟨.B, bumpHead L, [], rfl⟩⟩

private theorem mode_A_one_nonhalting (L R' : List (ℕ × ℕ)) (b : ℕ) :
    ∃ cfg', ((cfg_A L ((1, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  have hmod : cfg_A L ((1, b) :: R') = cfg_A L ((1, b % 2) :: R') := by
    unfold cfg_A; rw [encRight_mod2]
  rw [hmod]
  rcases mod2_cases b with hb0 | hb1
  · rw [hb0]
    exact ⟨cfg_A ((0, 0) :: bumpHead L) R', rule_A_one_sep0 L R',
      ⟨.A, (0, 0) :: bumpHead L, R', rfl⟩⟩
  · rw [hb1]
    exact ⟨cfg_B ((1, 0) :: bumpHead L) R', rule_A_one_sep1 L R',
      ⟨.B, (1, 0) :: bumpHead L, R', rfl⟩⟩

private theorem mode_A_zero_sep1_nonhalting (L R' : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_A L ((0, 1) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' :=
  ⟨cfg_A ((0, 0) :: bumpHead L) R', rule_A_zero_sep1 L R',
    ⟨.A, (0, 0) :: bumpHead L, R', rfl⟩⟩

private def normStackL1 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, _) :: xs => (a, 0) :: normStackL1 xs

private def normStackR2 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (d, b) :: xs => (d, b % 2) :: normStackR2 xs

private theorem encLeft_normStackL1 (L : List (ℕ × ℕ)) :
    encLeft (normStackL1 L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons hd L' ih =>
    rcases hd with ⟨a, b⟩
    simp only [normStackL1, encLeft_cons, mod1_eq_zero, ih]

private theorem encRight_normStackR2 (R : List (ℕ × ℕ)) :
    encRight (normStackR2 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons hd R' ih =>
    rcases hd with ⟨d, b⟩
    simp only [normStackR2, encRight_cons, Nat.mod_mod, ih]

private theorem normStackL1_valid (L : List (ℕ × ℕ)) :
    ∀ p ∈ normStackL1 L, p.2 = 0 := by
  induction L with
  | nil => intro p hp; cases hp
  | cons hd L' ih =>
    rcases hd with ⟨a, b⟩
    intro p hp
    simp only [normStackL1, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · rfl
    · exact ih p hp'

private theorem normStackR2_valid (R : List (ℕ × ℕ)) :
    ∀ p ∈ normStackR2 R, p.2 < 2 := by
  induction R with
  | nil => intro p hp; cases hp
  | cons hd R' ih =>
    rcases hd with ⟨d, b⟩
    intro p hp
    simp only [normStackR2, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact Nat.mod_lt b (by decide)
    · exact ih p hp'

private def ValidStack148 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ (m : StackMode) (L R : List (ℕ × ℕ)),
    cfg = evalStackCfg m L R ∧
    (∀ p ∈ L, p.2 = 0) ∧ (∀ p ∈ R, p.2 < 2)

private theorem validStack148_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack148 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_iff_validStack148 (cfg : Cfg (Fin 2) (Fin 6)) :
    IsInStackSystem cfg ↔ ValidStack148 cfg := by
  constructor
  · rintro ⟨m, L, R, rfl⟩
    refine ⟨m, normStackL1 L, normStackR2 R, ?_, normStackL1_valid L, normStackR2_valid R⟩
    cases m with
    | A =>
      dsimp only [evalStackCfg, cfg_A]
      rw [encLeft_normStackL1, encRight_normStackR2]
    | B =>
      dsimp only [evalStackCfg, cfg_B]
      rw [encLeft_normStackL1, encRight_normStackR2]
  · exact validStack148_subset cfg

private theorem init_reaches_validStack148 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack148 cfg₀ := by
  refine ⟨cfg_B [(6, 0)] [], ?_, ⟨.B, [(6, 0)], [], rfl, by decide, by decide⟩⟩
  rw [init_nil]
  unfold cfg_B
  rw [encLeft_succ 5 0 [], encLeft_succ 4 0 [], encLeft_succ 3 0 [],
    encLeft_succ 2 0 [], encLeft_succ 1 0 [], encLeft_one 0 [],
    encLeft_nil, zero_cons_default, encRight_nil]
  execute 10

private theorem validStack148_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack148 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack148 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hplus, hsys | hhalt⟩ := stack_system_closed cfg (validStack148_subset cfg h)
  · exact ⟨cfg', hplus, Or.inl ((isInStackSystem_iff_validStack148 cfg').mp hsys)⟩
  · exact ⟨cfg', hplus, Or.inr hhalt⟩

-- ============================================================================
-- Section 7B: Mode-B Non-Halting Shield & Carry-Escalation Halting Witnesses
-- ============================================================================

/-- Non-halting entry predicate for `StackMode.B`: `L` has top digit `a + 1 ≥ 1`
 or `L` starts with `(0, b)` at an empty right stack `R = []`. -/
private def SafeModeB148 (L R : List (ℕ × ℕ)) : Prop :=
  (∃ a b L', L = (a + 1, b) :: L') ∨ (∃ b L', L = (0, b) :: L' ∧ R = [])

/-- Every `cfg_B L R` satisfying `SafeModeB148 L R` is 100% halt-free and steps into
  `ValidStack148`. -/
private theorem safeModeB148_nonhalting (L R : List (ℕ × ℕ)) (h : SafeModeB148 L R) :
    ∃ cfg', ((cfg_B L R) [target_tm]⊢⁺ cfg') ∧ ValidStack148 cfg' := by
  rcases h with ⟨a, b, L', rfl⟩ | ⟨b, L', rfl, rfl⟩
  · obtain ⟨cfg', hstep, hsys⟩ := mode_B_ge1_nonhalting a b L' R
    exact ⟨cfg', hstep, (isInStackSystem_iff_validStack148 cfg').mp hsys⟩
  · obtain ⟨cfg', hstep, hsys⟩ := mode_B_zero_nil_nonhalting b L'
    exact ⟨cfg', hstep, (isInStackSystem_iff_validStack148 cfg').mp hsys⟩

/-- `bumpHead L` at `R = []` always satisfies `SafeModeB148`. -/
private theorem bumpHead_safeModeB148_nil (L : List (ℕ × ℕ)) :
    SafeModeB148 (bumpHead L) [] := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact Or.inr ⟨0, [], rfl, rfl⟩
  · exact Or.inl ⟨a, b, L', rfl⟩

/-- Every empty-right turnaround `cfg_A L []` enters `cfg_B (bumpHead L) []` inside
  `SafeModeB148`. -/
private theorem turnaround_A_nil_enters_safeModeB (L : List (ℕ × ℕ)) :
    ((cfg_A L []) [target_tm]⊢⁺ cfg_B (bumpHead L) []) ∧
    SafeModeB148 (bumpHead L) [] :=
  ⟨rule_A_nil L, bumpHead_safeModeB148_nil L⟩

/-- Every `(1, 1)` transition `cfg_A L ((1, 1) :: R)` enters `cfg_B` inside `SafeModeB148`. -/
private theorem turnaround_A_one_sep1_enters_safeModeB (L R : List (ℕ × ℕ)) :
    ((cfg_A L ((1, 1) :: R)) [target_tm]⊢⁺ cfg_B ((1, 0) :: bumpHead L) R) ∧
    SafeModeB148 ((1, 0) :: bumpHead L) R :=
  ⟨rule_A_one_sep1 L R, Or.inl ⟨0, 0, bumpHead L, rfl⟩⟩

/-- Boundary halting witness in `StackMode.A`: `cfg_A [(1, 0)] [(0, 0), (1, 0)]` satisfies
 `ValidStack148` and halts in 4 steps via `rule_A_zero_sep0_succ_halt`. -/
private theorem counterexample_validStack148_A_00_10_halts :
    ValidStack148 (cfg_A [(1, 0)] [(0, 0), (1, 0)]) ∧
    ∃ c, ((cfg_A [(1, 0)] [(0, 0), (1, 0)]) [target_tm]⊢⁺ c) ∧
      (step target_tm c).isNone := by
  refine ⟨⟨.A, [(1, 0)], [(0, 0), (1, 0)], rfl, by decide, by decide⟩, ?_⟩
  exact ⟨_, rule_A_zero_sep0_succ_halt 0 0 [(1, 0)] [], rfl⟩

/-- Two-macro-step halting witness from `SafeModeB148`:
 `cfg_B [(1, 0), (0, 0)] [(0, 0)]` satisfies both `ValidStack148` and `SafeModeB148`,
 steps via `rule_B_one_cons` + `rule_C0_zero` to `cfg_A [(1, 0)] [(0, 0), (1, 0)]`
 (because `bumpHead [(0, 0)] = [(1, 0)]` creates a positive second right digit),
 and halts in 4 steps via `rule_A_zero_sep0_succ_halt`. -/
private theorem counterexample_safeModeB148_B_10_00_00_halts :
    ValidStack148 (cfg_B [(1, 0), (0, 0)] [(0, 0)]) ∧
    SafeModeB148 [(1, 0), (0, 0)] [(0, 0)] ∧
    ∃ c, ((cfg_B [(1, 0), (0, 0)] [(0, 0)]) [target_tm]⊢⁺ c) ∧
      (step target_tm c).isNone := by
  refine ⟨⟨.B, [(1, 0), (0, 0)], [(0, 0)], rfl, by decide, by decide⟩,
    Or.inl ⟨0, 0, [(0, 0)], rfl⟩, ?_⟩
  have h1 := rule_B_one_cons 0 0 0 [] [(0, 0)]
  dsimp [bumpHead] at h1
  have h2 := rule_C0_zero 0 [] [(0, 0), (1, 0)]
  dsimp [bumpHead] at h2
  have h3 := rule_A_zero_sep0_succ_halt 0 0 [(1, 0)] []
  exact ⟨_, stepPlus_trans h1 (stepPlus_trans h2 h3), rfl⟩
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
  refine Or.inr ⟨.A, .B, (1, 1), id, fun L => (1, 0) :: bumpHead L, ?_, ?_⟩
  · intro s
    cases s <;> simp [bumpHead]
  · intro z L R
    exact rule_A_one_sep1 L (z :: R)

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩,
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    ⟨1, 1, 1, 1, 1, 1, 1, 2, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.A, .B], by decide, by intro m; cases m <;> decide⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer,
    stack_system_closed⟩

end BusyBeaver.M_1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RDHHH
