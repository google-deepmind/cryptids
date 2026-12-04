/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF`.

Five-mode bounded-digit `MItem` DFA stack counter (`cfg_D1_zero_sweep`, `step_DL_two_sweep`,
`step_AB_ER_peel2_loop`) using base-3 valuation measures; twin of
`1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LB_1RC1LC_1LD1RE_HHH0LA_1LE0RF_1RA0LF

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 0 => none
  | 3, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 5, Stmt.write 0 Dir.left)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
private def A : Fin 6 := 0
private def B : Fin 6 := 1
private def C : Fin 6 := 2
private def D : Fin 6 := 3
private def E : Fin 6 := 4
private def F : Fin 6 := 5

open BusyBeaver.PairStack Counter

local macro "normalize" : tactic => `(tactic| (
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
      pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
        zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
          Nat.mul_one]))
local macro "normalize_at" h:ident : tactic => `(tactic| (
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
      pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
        zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
          Nat.mul_one] at $h:ident))
local macro "walk" t:term : tactic => `(tactic| (
  (first | refine stepStar_trans $t ?_ | refine stepStar_stepPlus_stepPlus $t ?_)
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
      pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
        zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
          Nat.mul_one]))
local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
      pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
        zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
          Nat.mul_one]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, Tape.write, listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head, default_tail,
      zero_cons_default, pow_zero_list, pow_succ_list, nil_append_list, cons_append_list,
        ones_append_cons_one, zeros_append_cons_zero, pow_append_pow, zeros_append_default,
          Nat.mul_zero, Nat.mul_add, Nat.mul_one]))

-- ============================================================================
-- 2nd-Order Digit-Stack Encodings (left: stride 1, offset 1, maxSep 1;
-- right: stride 1, offset 1, maxSep 1)
-- ============================================================================

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R) := rfl

private theorem encLeft_mod1 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 1) :: L) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons]
  rw [show 1 * (a + 1) + 1 = 1 + (1 * a + 1) by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_d0_s0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d1_s0 (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_run_s0 (a : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      0) :: L) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encLeft L) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encLeft_succ, ih]; normalize

private theorem encRight_mod1 (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a, b) :: R) = encRight ((a, b % 1) :: R) := by
  simp only [encRight_cons, Nat.mod_mod]

private theorem encRight_succ (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a + 1, b) :: R) = (1 : Fin 2) >> encRight ((a, b) :: R) := by
  simp only [encRight_cons]
  rw [show 1 * (a + 1) + 1 = 1 + (1 * a + 1) by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_d0_s0 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d1_s0 (R : List (ℕ × ℕ)) :
    encRight ((1, 0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_run_s0 (a : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a,
      0) :: R) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encRight R) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encRight_succ, ih]; normalize

@[simp] private theorem encLeft_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead, encLeft]
  · exact (encLeft_succ a b L').symm

@[simp] private theorem encRight_cons_one (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bumpHead R) := by
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · simp [bumpHead, encRight]
  · exact (encRight_succ a b R').symm

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [encLeft_nil, encRight_nil, encLeft_cons_one, encRight_cons_one, multiStep_zero,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
        pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
          zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
            Nat.mul_one]
  try rfl))
local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

private def cfg_AB_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_AR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{A}}> (encRight R)

private def cfg_BB_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_BR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{B}}> (encRight R)

private def cfg_CB_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_ER_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{E}}> (encRight R)


private inductive StackMode
  | AB_n_n
  | AR_n_n
  | BB_n_n
  | BR_n_n
  | CB_n_n
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .AB_n_n, L, R => cfg_AB_n_n L R
  | .AR_n_n, L, R => cfg_AR_n_n L R
  | .BB_n_n, L, R => cfg_BB_n_n L R
  | .BR_n_n, L, R => cfg_BR_n_n L R
  | .CB_n_n, L, R => cfg_CB_n_n L R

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
  · exact ⟨cfg', stepPlus_trans h1 hStep, hEnd⟩

private theorem closes_of_stepPlus {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h1 : c₁ [target_tm]⊢⁺ c₂) (h2 : Closes c₂) : Closes c₁ :=
  closes_of_stepPlus_roc h1 (Or.inr (Or.inr h2))

-- ============================================================================
-- Mode Closure Lemmas
-- ============================================================================

private theorem close_ER_nonempty (a b : ℕ) (L R : List (ℕ × ℕ)) :
    Closes (cfg_ER_n_n ((a, b) :: L) R) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_AB_n_n ((a, b) :: L) [], ?_, Or.inl ⟨.AB_n_n, (a, b) :: L, [], rfl⟩⟩
    unfold cfg_ER_n_n cfg_AB_n_n
    rw [encLeft_mod1 a b L, Nat.mod_one b, encLeft_run_s0 a L]
    iterate 4 step
    finish
  · rcases a1 with _ | a5
    · rcases R3 with _ | ⟨⟨a6, b7⟩, R8⟩
      · refine
          ⟨cfg_AB_n_n ((0, 0) :: (a, b) :: L) [], ?_, Or.inl
            ⟨.AB_n_n, (0, 0) :: (a, b) :: L, [], rfl⟩⟩
        unfold cfg_ER_n_n cfg_AB_n_n
        rw [encRight_mod1 0 b2 [], Nat.mod_one b2, encRight_d0_s0 [], encLeft_d0_s0 ((a, b) :: L)]
        iterate 2 step
        finish
      · refine
          ⟨cfg_AR_n_n ((0, 0) :: (a, b) :: L) ((a6, 0) :: R8), ?_, Or.inl
            ⟨.AR_n_n, (0, 0) :: (a, b) :: L, (a6, 0) :: R8, rfl⟩⟩
        unfold cfg_ER_n_n cfg_AR_n_n
        rw [encRight_mod1 0 b2 ((a6, b7) :: R8), Nat.mod_one b2, encRight_d0_s0 ((a6, b7) :: R8),
          encRight_mod1 a6 b7 R8, Nat.mod_one b7, encRight_run_s0 a6 R8,
            encLeft_d0_s0 ((a, b) :: L)]
        iterate 2 step
        finish
    · rcases a5 with _ | a10
      · refine
          ⟨cfg_BB_n_n (bumpHead (bumpHead ((a, b) :: L))) R3, ?_, Or.inl
            ⟨.BB_n_n, bumpHead (bumpHead ((a, b) :: L)), R3, rfl⟩⟩
        unfold cfg_ER_n_n cfg_BB_n_n
        rw [encRight_mod1 ((0) + 1) b2 R3, Nat.mod_one b2, encRight_d1_s0 R3,
          ← encLeft_cons_one (bumpHead ((a, b) :: L)), ← encLeft_cons_one ((a, b) :: L)]
        iterate 4 step
        finish
      · refine
          ⟨cfg_AB_n_n (bumpHead ((a, b) :: L)) ((a10, 0) :: R3), ?_, Or.inl
            ⟨.AB_n_n, bumpHead ((a, b) :: L), (a10, 0) :: R3, rfl⟩⟩
        unfold cfg_ER_n_n cfg_AB_n_n
        rw [encRight_mod1 ((a10 + 1) + 1) b2 R3, Nat.mod_one b2, encRight_succ (a10 + 1) 0 R3,
          encRight_succ a10 0 R3, encRight_run_s0 a10 R3, ← encLeft_cons_one ((a, b) :: L)]
        iterate 3 step
        finish

private theorem close_ER_bumpHead (L R : List (ℕ × ℕ)) :
    Closes (cfg_ER_n_n (bumpHead L) R) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact close_ER_nonempty 0 0 [] R
  · exact close_ER_nonempty (a + 1) b L' R

private theorem mode_AB_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AB_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_BB_n_n (bumpHead L) [], ?_, Or.inl ⟨.BB_n_n, bumpHead L, [], rfl⟩⟩
    unfold cfg_AB_n_n cfg_BB_n_n
    rw [← encLeft_cons_one L]
    iterate 1 step
    finish
  · refine
      ⟨cfg_BR_n_n (bumpHead L) ((a1, 0) :: R3), ?_, Or.inl
        ⟨.BR_n_n, bumpHead L, (a1, 0) :: R3, rfl⟩⟩
    unfold cfg_AB_n_n cfg_BR_n_n
    rw [encRight_mod1 a1 b2 R3, Nat.mod_one b2, encRight_run_s0 a1 R3, ← encLeft_cons_one L]
    iterate 1 step
    finish

private theorem mode_BB_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BB_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_CB_n_n (bumpHead L) [], ?_, Or.inl ⟨.CB_n_n, bumpHead L, [], rfl⟩⟩
    unfold cfg_BB_n_n cfg_CB_n_n
    rw [← encLeft_cons_one L]
    iterate 1 step
    finish
  · rcases a1 with _ | a5
    · refine
        ⟨cfg_AB_n_n (bumpHead (bumpHead L)) R3, ?_, Or.inl
          ⟨.AB_n_n, bumpHead (bumpHead L), R3, rfl⟩⟩
      unfold cfg_BB_n_n cfg_AB_n_n
      rw [encRight_mod1 0 b2 R3, Nat.mod_one b2, encRight_d0_s0 R3, ← encLeft_cons_one (bumpHead L),
        ← encLeft_cons_one L]
      iterate 6 step
      finish
    · have hstep : (cfg_BB_n_n L ((a5 + 1, b2) :: R3)) [target_tm]⊢⁺
          cfg_ER_n_n (bumpHead (bumpHead L)) ((a5, 0) :: R3) := by
        unfold cfg_BB_n_n cfg_ER_n_n
        rw [encRight_mod1 (a5 + 1) b2 R3, Nat.mod_one b2, encRight_succ a5 0 R3,
          encRight_run_s0 a5 R3, ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
        iterate 2 step
        finish
      exact closes_of_stepPlus hstep (close_ER_bumpHead (bumpHead L) ((a5, 0) :: R3))

private theorem mode_BR_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_CB_n_n (bumpHead L) [], ?_, Or.inl ⟨.CB_n_n, bumpHead L, [], rfl⟩⟩
    unfold cfg_BR_n_n cfg_CB_n_n
    rw [← encLeft_cons_one L]
    iterate 1 step
    finish
  · rcases L with _ | ⟨⟨a5, b6⟩, L7⟩
    · refine ⟨cfg_CB_n_n [] ((a1, 0) :: R3), ?_, Or.inl ⟨.CB_n_n, [], (a1, 0) :: R3, rfl⟩⟩
      unfold cfg_BR_n_n cfg_CB_n_n
      rw [encRight_mod1 a1 b2 R3, Nat.mod_one b2, encRight_run_s0 a1 R3]
      iterate 1 step
      finish
    · have hstep : (cfg_BR_n_n ((a5, b6) :: L7) ((a1, b2) :: R3)) [target_tm]⊢⁺
          cfg_ER_n_n ((a5, 0) :: L7) ((a1, 0) :: R3) := by
        unfold cfg_BR_n_n cfg_ER_n_n
        rw [encRight_mod1 a1 b2 R3, Nat.mod_one b2, encRight_run_s0 a1 R3, encLeft_mod1 a5 b6 L7,
          Nat.mod_one b6, encLeft_run_s0 a5 L7]
        iterate 2 step
        finish
      exact closes_of_stepPlus hstep (close_ER_nonempty a5 0 L7 ((a1, 0) :: R3))


private def cfg_D1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨1, encLeft L, encRight R⟩⟩

private theorem cfg_D1_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_D1 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  induction L generalizing R with
  | nil =>
    refine ⟨cfg_BB_n_n [(0, 0)] R, ?_, Or.inl ⟨.BB_n_n, [(0, 0)], R, rfl⟩⟩
    unfold cfg_D1 cfg_BB_n_n
    rw [encLeft_d0_s0 []]
    iterate 2 step
    finish
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    rcases a with _ | a'
    · have hstep : (cfg_D1 ((0, b) :: L') R) [target_tm]⊢⁺ cfg_D1 L' ((0, 0) :: R) := by
        unfold cfg_D1
        rw [encLeft_mod1 0 b L', Nat.mod_one b, encLeft_d0_s0 L', encRight_d0_s0 R]
        iterate 4 step
        finish
      obtain ⟨cfg', hplus, hsys⟩ := ih ((0, 0) :: R)
      exact ⟨cfg', stepPlus_trans hstep hplus, hsys⟩
    · refine
        ⟨cfg_AR_n_n ((a', 0) :: L') ((0, 0) :: R), ?_, Or.inl
          ⟨.AR_n_n, (a', 0) :: L', (0, 0) :: R, rfl⟩⟩
      unfold cfg_D1 cfg_AR_n_n
      rw [encLeft_mod1 (a' + 1) b L', Nat.mod_one b, encLeft_succ a' 0 L', encLeft_run_s0 a' L',
        encRight_d0_s0 R]
      iterate 1 step
      finish

private theorem mode_CB_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CB_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨⟨some D, ⟨0, default, (1 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
    unfold cfg_CB_n_n
    iterate 1 step
    finish
  · rcases a1 with _ | a5
    · refine
        ⟨cfg_BB_n_n (bumpHead L3) (bumpHead R), ?_, Or.inl ⟨.BB_n_n, bumpHead L3, bumpHead R, rfl⟩⟩
      unfold cfg_CB_n_n cfg_BB_n_n
      rw [encLeft_mod1 0 b2 L3, Nat.mod_one b2, encLeft_d0_s0 L3, ← encLeft_cons_one L3,
        ← encRight_cons_one R]
      iterate 3 step
      finish
    · rcases a5 with _ | a6
      · have hstep : (cfg_CB_n_n ((1, b2) :: L3) R) [target_tm]⊢⁺ cfg_D1 L3 ((0,
          0) :: bumpHead R) := by
          unfold cfg_CB_n_n cfg_D1
          rw [encLeft_mod1 1 b2 L3, Nat.mod_one b2, encLeft_d1_s0 L3, encRight_d0_s0 (bumpHead R),
            ← encRight_cons_one R]
          iterate 5 step
          finish
        obtain ⟨cfg', hplus, hsys⟩ := cfg_D1_closed L3 ((0, 0) :: bumpHead R)
        exact ⟨cfg', stepPlus_trans hstep hplus, hsys⟩
      · refine
          ⟨cfg_AR_n_n ((a6, 0) :: L3) ((0, 0) :: bumpHead R), ?_, Or.inl
            ⟨.AR_n_n, (a6, 0) :: L3, (0, 0) :: bumpHead R, rfl⟩⟩
        unfold cfg_CB_n_n cfg_AR_n_n
        rw [encLeft_mod1 ((a6 + 1) + 1) b2 L3, Nat.mod_one b2, encLeft_succ (a6 + 1) 0 L3,
          encLeft_succ a6 0 L3, encLeft_run_s0 a6 L3, encRight_d0_s0 (bumpHead R),
            ← encRight_cons_one R]
        iterate 2 step
        finish


-- ============================================================================
-- Inner Transducer for mode_AR_n_n_closed (L = (0, b6) :: L7, R = (0, b2) :: R3)
-- ============================================================================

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

private def cfgDL (R3 L : List (ℕ × ℕ)) (M : List MItem) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{D}} (encM (encRight R3) M)

private def cfgAB (R3 L : List (ℕ × ℕ)) (M : List MItem) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, encLeft L, encM (encRight R3) M⟩⟩

private def cfgBB (R3 L : List (ℕ × ℕ)) (M : List MItem) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft L, encM (encRight R3) M⟩⟩

private def cfgER (R3 L : List (ℕ × ℕ)) (M : List MItem) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{E}}> (encM (encRight R3) M)


private theorem step_entry_DL (b6 b2 : ℕ) (L7 R3 : List (ℕ × ℕ)) :
    (cfg_AR_n_n ((0, b6) :: L7) ((0, b2) :: R3)) [target_tm]⊢⁺
    cfgDL R3 L7 [.run 1, .zero] := by
  unfold cfg_AR_n_n cfgDL
  rw [encLeft_mod1 0 b6 L7, Nat.mod_one b6, encLeft_d0_s0 L7,
      encRight_mod1 0 b2 R3, Nat.mod_one b2, encRight_d0_s0 R3]
  simp only [encM_cons_run, encM_cons_zero, encM_nil, pow_succ_list, pow_zero_list,
    cons_append_list, nil_append_list, listblank_append_cons, listblank_append_nil]
  execute 3

private theorem step_DL_nil_isNone (R3 : List (ℕ × ℕ)) (M : List MItem) :
    (step target_tm (cfgDL R3 [] M)).isNone = true := by
  rfl

private theorem step_DL_zero (b : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgDL R3 ((0, b) :: L) M) [target_tm]⊢⁺ cfgBB R3 (bumpHead L) M := by
  unfold cfgDL cfgBB
  rw [encLeft_mod1 0 b L, Nat.mod_one b, encLeft_d0_s0 L, ← encLeft_cons_one L]
  execute 2

private theorem step_DL_one (b : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgDL R3 ((1, b) :: L) M) [target_tm]⊢⁺ cfgDL R3 (bumpHead L) (.run 0 :: M) := by
  unfold cfgDL
  rw [encLeft_mod1 1 b L, Nat.mod_one b, encLeft_d1_s0 L, ← encLeft_cons_one L]
  simp only [encM_cons_run, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil]
  execute 4

private theorem step_DL_two (b : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgDL R3 ((2, b) :: L) M) [target_tm]⊢⁺ cfgDL R3 L (.run 1 :: .zero :: M) := by
  unfold cfgDL
  rw [encLeft_mod1 2 b L, Nat.mod_one b, encLeft_succ 1 0 L, encLeft_d1_s0 L]
  simp only [encM_cons_run, encM_cons_zero, pow_succ_list, pow_zero_list, cons_append_list,
    nil_append_list, listblank_append_cons, listblank_append_nil]
  execute 4

private theorem step_DL_add3 (a b : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgDL R3 ((a + 3, b) :: L) M) [target_tm]⊢⁺ cfgAB R3 ((0, 0) :: (a, 0) :: L) M := by
  unfold cfgDL cfgAB
  rw [encLeft_mod1 (a + 3) b L, Nat.mod_one b, encLeft_succ (a + 2) 0 L,
      encLeft_succ (a + 1) 0 L, encLeft_succ a 0 L, encLeft_d0_s0 ((a, 0) :: L),
      encLeft_run_s0 a L]
  execute 6

private theorem step_AB_zero (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgAB R3 L (.zero :: M)) [target_tm]⊢⁺ cfgBB R3 (bumpHead L) M := by
  unfold cfgAB cfgBB
  rw [← encLeft_cons_one L]
  simp only [encM_cons_zero]
  execute 1

private theorem step_AB_run (d : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgAB R3 L (.run d :: M)) [target_tm]⊢⁺ cfgER R3 (bumpHead L) (.run d :: M) := by
  unfold cfgAB cfgER
  rw [← encLeft_cons_one L]
  simp only [encM_cons_run, pow_succ_list, cons_append_list,
    nil_append_list, listblank_append_cons]
  execute 3

private theorem step_BB_zero_nil (R3 L : List (ℕ × ℕ)) :
    (cfgBB R3 L [.zero]) [target_tm]⊢⁺ cfg_CB_n_n (bumpHead L) R3 := by
  unfold cfgBB cfg_CB_n_n
  rw [← encLeft_cons_one L]
  simp only [encM_cons_zero, encM_nil]
  execute 1

private theorem step_BB_zero_zero (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgBB R3 L (.zero :: .zero :: M)) [target_tm]⊢⁺ cfgDL R3 (bumpHead L) (.run 0 :: M) := by
  unfold cfgBB cfgDL
  rw [← encLeft_cons_one L]
  simp only [encM_cons_zero, encM_cons_run, pow_succ_list, pow_zero_list, cons_append_list,
    nil_append_list, listblank_append_cons, listblank_append_nil]
  execute 2

private theorem step_BB_zero_run (d : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgBB R3 L (.zero :: .run d :: M)) [target_tm]⊢⁺ cfgDL R3 (bumpHead L) (.run (d + 1) :: M) :=
      by
  unfold cfgBB cfgDL
  rw [← encLeft_cons_one L]
  simp only [encM_cons_zero, encM_cons_run, pow_succ_list, cons_append_list,
    nil_append_list, listblank_append_cons]
  execute 2


private def validDFA : Bool → List MItem → Prop
  | false, [] => True
  | false, .run 0 :: M => validDFA false M
  | false, .run 1 :: M => validDFA true M
  | true, .run 0 :: M => validDFA true M
  | true, .zero :: M => validDFA false M
  | _, _ => False

private def ValidR0 (M : List MItem) : Prop :=
  validDFA false M ∧ M ≠ []

private theorem step_BB_run_zero_to_AB (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgBB R3 L (.run 0 :: M)) [target_tm]⊢⁺ cfgAB R3 (bumpHead (bumpHead L)) M := by
  unfold cfgBB cfgAB
  rw [← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
  simp only [encM_cons_run, pow_succ_list, pow_zero_list, cons_append_list,
    nil_append_list, listblank_append_cons, listblank_append_nil]
  execute 6

private theorem step_BB_run_zero (R3 L : List (ℕ × ℕ)) (M : List MItem) (hM : ValidR0 M) :
    (cfgBB R3 L (.run 0 :: M)) [target_tm]⊢⁺ cfgER R3 (bumpHead (bumpHead (bumpHead L))) M := by
  rcases hM with ⟨hVal, hNe⟩
  rcases M with _ | ⟨hd, tl⟩
  · exact absurd rfl hNe
  · rcases hd with _ | d
    · exact False.elim hVal
    · exact stepPlus_trans (step_BB_run_zero_to_AB R3 L (.run d :: tl))
        (step_AB_run d R3 (bumpHead (bumpHead L)) tl)

private theorem step_BB_run_succ (d : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgBB R3 L (.run (d + 1) :: M)) [target_tm]⊢⁺ cfgER R3 (bumpHead (bumpHead L)) (.run d :: M) :=
      by
  unfold cfgBB cfgER
  rw [← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
  simp only [encM_cons_run, pow_succ_list, cons_append_list,
    nil_append_list, listblank_append_cons]
  execute 2

private theorem step_ER_run_zero_nil (R3 L : List (ℕ × ℕ)) :
    (cfgER R3 L [.run 0]) [target_tm]⊢⁺ cfg_AR_n_n ((0, 0) :: L) R3 := by
  unfold cfgER cfg_AR_n_n
  rw [encLeft_d0_s0 L]
  simp only [encM_cons_run, encM_nil, pow_succ_list, pow_zero_list, cons_append_list,
    nil_append_list, listblank_append_cons, listblank_append_nil]
  execute 2

private theorem step_ER_run_zero_zero (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgER R3 L (.run 0 :: .zero :: M)) [target_tm]⊢⁺ cfgAB R3 ((0, 0) :: L) M := by
  unfold cfgER cfgAB
  rw [encLeft_d0_s0 L]
  simp only [encM_cons_run, encM_cons_zero, pow_succ_list, pow_zero_list, cons_append_list,
    nil_append_list, listblank_append_cons, listblank_append_nil]
  execute 2

private theorem step_ER_run_zero_run_zero (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgER R3 L (.run 0 :: .run 0 :: M)) [target_tm]⊢⁺ cfgDL R3 L (.run 1 :: .zero :: M) := by
  unfold cfgER cfgDL
  simp only [encM_cons_run, encM_cons_zero, pow_succ_list, pow_zero_list, cons_append_list,
    nil_append_list, listblank_append_cons, listblank_append_nil]
  execute 5

private theorem step_ER_run_zero_run_succ (d : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgER R3 L (.run 0 :: .run (d + 1) :: M)) [target_tm]⊢⁺ cfgDL R3 L (.run 1 :: .run d :: M) :=
      by
  unfold cfgER cfgDL
  simp only [encM_cons_run, pow_succ_list, pow_zero_list, cons_append_list,
    nil_append_list, listblank_append_cons, listblank_append_nil]
  execute 5

private theorem step_ER_run_one (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgER R3 L (.run 1 :: M)) [target_tm]⊢⁺ cfgBB R3 (bumpHead (bumpHead L)) M := by
  unfold cfgER cfgBB
  rw [← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
  simp only [encM_cons_run, pow_succ_list, pow_zero_list, cons_append_list,
    nil_append_list, listblank_append_cons, listblank_append_nil]
  execute 4

private theorem step_ER_run_add2 (d : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgER R3 L (.run (d + 2) :: M)) [target_tm]⊢⁺ cfgAB R3 (bumpHead L) (.run d :: M) := by
  unfold cfgER cfgAB
  rw [← encLeft_cons_one L]
  simp only [encM_cons_run, pow_succ_list, cons_append_list,
    nil_append_list, listblank_append_cons]
  execute 3

private theorem close_AB_nil (R3 L : List (ℕ × ℕ)) : Closes (cfgAB R3 L []) :=
  mode_AB_n_n_closed L R3

private theorem close_BB_nil (R3 L : List (ℕ × ℕ)) : Closes (cfgBB R3 L []) :=
  mode_BB_n_n_closed L R3

private theorem close_ER_nil (a b : ℕ) (R3 L : List (ℕ × ℕ)) : Closes (cfgER R3 ((a, b) :: L) []) :=
  close_ER_nonempty a b L R3

private theorem close_BB_zero_nil (R3 L : List (ℕ × ℕ)) : Closes (cfgBB R3 L [.zero]) :=
  ⟨cfg_CB_n_n (bumpHead L) R3, step_BB_zero_nil R3 L, Or.inl ⟨.CB_n_n, bumpHead L, R3, rfl⟩⟩

private theorem close_ER_run_zero_nil (R3 L : List (ℕ × ℕ)) : Closes (cfgER R3 L [.run 0]) :=
  ⟨cfg_AR_n_n ((0, 0) :: L) R3, step_ER_run_zero_nil R3 L, Or.inl ⟨.AR_n_n, (0, 0) :: L, R3, rfl⟩⟩


private def dVal : MItem → ℕ
  | .zero => 0
  | .run 0 => 1
  | .run _ => 2

private def val : List MItem → ℕ
  | [] => 0
  | hd :: tl => dVal hd + 3 * val tl

@[simp] private theorem val_nil : val [] = 0 := rfl
@[simp] private theorem val_cons (hd : MItem) (tl : List MItem) : val (hd :: tl) = dVal hd + 3 *
  val tl := rfl

private def pow3 : ℕ → ℕ
  | 0 => 1
  | k + 1 => pow3 k * 3

@[simp] private theorem pow3_zero : pow3 0 = 1 := rfl
@[simp] private theorem pow3_succ (k : ℕ) : pow3 (k + 1) = pow3 k * 3 := rfl

private theorem pow3_succ_mul (k a : ℕ) : pow3 (k + 1) * a = pow3 k * (3 * a) := by
  rw [pow3_succ, Nat.mul_assoc]

private theorem pow3_pos (k : ℕ) : 1 ≤ pow3 k := by
  induction k with
  | zero => decide
  | succ k ih => simp [pow3]; omega

private theorem bound_add (c k a b : ℕ) (h : a + c ≤ b) : c + pow3 k * a ≤ pow3 k * b := by
  have hp : 1 ≤ pow3 k := pow3_pos k
  have hle : pow3 k * (a + c) ≤ pow3 k * b := Nat.mul_le_mul_left (pow3 k) h
  have hc : 1 * c ≤ pow3 k * c := Nat.mul_le_mul_right c hp
  rw [Nat.mul_add] at hle
  rw [Nat.one_mul] at hc
  omega

private theorem bound_odd (k a b : ℕ) (h : a < b) : 1 + pow3 k * a ≤ pow3 k * b :=
  bound_add 1 k a b h

private theorem bound_even (k a b : ℕ) (h : a + 3 ≤ b) : 3 + pow3 k * a ≤ pow3 k * b :=
  bound_add 3 k a b h

private def StartsR0 : List MItem → Prop
  | .run 0 :: _ => True
  | _ => False

private def StartsR1 : List MItem → Prop
  | .run 1 :: _ => True
  | _ => False

private def StartsR1Z : List MItem → Prop
  | .run 1 :: .zero :: _ => True
  | _ => False

private def StartsR1R0 : List MItem → Prop
  | .run 1 :: .run 0 :: _ => True
  | _ => False

private def StartsR0R1R0 : List MItem → Prop
  | .run 0 :: .run 1 :: .run 0 :: _ => True
  | _ => False

private theorem startsR0R1R0_cons (M : List MItem) (h : StartsR1R0 M) : StartsR0R1R0 (.run 0 :: M)
  := by
  match M, h with
  | .run 1 :: .run 0 :: _, _ => trivial

private theorem startsR1_of_startsR1R0 (M : List MItem) (h : StartsR1R0 M) : StartsR1 M := by
  match M, h with
  | .run 1 :: .run 0 :: _, _ => trivial

private def gStep : List MItem → List MItem
  | .run 0 :: tl => .run 1 :: .zero :: tl
  | .run 1 :: tl => .run 1 :: .run 0 :: tl
  | M => M

private theorem step_AB_zero_r0_run (c : ℕ) (R3 S : List (ℕ × ℕ)) (M : List MItem) (hM : ValidR0 M)
  :
    ValidR0 (gStep M) ∧ (gStep M).length = M.length + 1 ∧
      val (gStep M) + 1 = 3 * val M ∧ StartsR1 (gStep M) ∧
      (StartsR1 M → StartsR1R0 (gStep M)) ∧
      ((cfgAB R3 ((0, 0) :: (c, 0) :: S) (.run 0 :: M)) [target_tm]⊢⁺
       cfgDL R3 ((c + 1, 0) :: S) (.run 0 :: gStep M)) := by
  rcases hM with ⟨hVal, hNe⟩
  rcases M with _ | ⟨hd, tl⟩
  · exact absurd rfl hNe
  · rcases hd with _ | d
    · exact False.elim hVal
    · rcases d with _ | d
      · refine ⟨⟨hVal, by simp [gStep]⟩, by simp [gStep], by simp [gStep, val, dVal]; omega,
          trivial, fun h => False.elim h, ?_⟩
        exact stepPlus_trans (step_AB_run 0 R3 ((0, 0) :: (c, 0) :: S) (.run 0 :: tl))
          (stepPlus_trans (step_ER_run_zero_run_zero R3 ((1, 0) :: (c, 0) :: S) tl)
            (step_DL_one 0 R3 ((c, 0) :: S) (.run 1 :: .zero :: tl)))
      · rcases d with _ | d
        · refine ⟨⟨hVal, by simp [gStep]⟩, by simp [gStep], by simp [gStep, val, dVal]; omega,
            trivial, fun _ => trivial, ?_⟩
          exact stepPlus_trans (step_AB_run 0 R3 ((0, 0) :: (c, 0) :: S) (.run 1 :: tl))
            (stepPlus_trans (step_ER_run_zero_run_succ 0 R3 ((1, 0) :: (c, 0) :: S) tl)
              (step_DL_one 0 R3 ((c, 0) :: S) (.run 1 :: .run 0 :: tl)))
        · exact False.elim hVal

private theorem step_DL_add3_r0_run (c b : ℕ) (R3 S : List (ℕ × ℕ)) (M : List MItem) (hM : ValidR0
  M) :
    ValidR0 (gStep M) ∧ (gStep M).length = M.length + 1 ∧
      val (gStep M) + 1 = 3 * val M ∧ StartsR1 (gStep M) ∧
      (StartsR1 M → StartsR1R0 (gStep M)) ∧
      ((cfgDL R3 ((c + 3, b) :: S) (.run 0 :: M)) [target_tm]⊢⁺
       cfgDL R3 ((c + 1, 0) :: S) (.run 0 :: gStep M)) := by
  obtain ⟨hV, hL, hVal, hS1, hS10, hStep⟩ := step_AB_zero_r0_run c R3 S M hM
  exact ⟨hV, hL, hVal, hS1, hS10, stepPlus_trans (step_DL_add3 c b R3 S (.run 0 :: M)) hStep⟩

private theorem step_DL_odd_r0_run (k : ℕ) : ∀ (b : ℕ) (R3 S : List (ℕ × ℕ)) (M : List MItem),
    ValidR0 M →
    ∃ M', ValidR0 M' ∧ M'.length = M.length + k + 1 ∧
      val M' ≤ 1 + pow3 (k + 1) * val M ∧ StartsR0 M' ∧
      ((StartsR1R0 M ∨ (StartsR1 M ∧ 1 ≤ k) ∨ 2 ≤ k) → StartsR0R1R0 M') ∧
      ((cfgDL R3 ((2 * k + 1, b) :: S) (.run 0 :: M)) [target_tm]⊢⁺
       cfgDL R3 (bumpHead S) (.run 0 :: M')) := by
  induction k with
  | zero =>
    intro b R3 S M hM
    refine ⟨.run 0 :: M, ⟨hM.1, by simp⟩, by simp, by simp [val, dVal, pow3], trivial, ?_,
      step_DL_one b R3 S (.run 0 :: M)⟩
    intro h
    rcases h with h10 | ⟨_, hk⟩ | hk
    · exact startsR0R1R0_cons M h10
    · omega
    · omega
  | succ k ih =>
    intro b R3 S M hM
    have hEq : 2 * (k + 1) + 1 = (2 * k) + 3 := by omega
    rw [hEq]
    obtain ⟨hV1, hL1, hVal1, hS1, hS10, hStep1⟩ := step_DL_add3_r0_run (2 * k) b R3 S M hM
    obtain ⟨M₂, hV2, hL2, hVal2, hS0, hStarts2, hStep2⟩ := ih 0 R3 S (gStep M) hV1
    have hValBound : val M₂ ≤ 1 + pow3 (k + 1 + 1) * val M := by
      have hle : 1 + pow3 (k + 1) * val (gStep M) ≤ pow3 (k + 1) * (3 * val M) :=
        bound_odd (k + 1) (val (gStep M)) (3 * val M) (by omega)
      rw [← pow3_succ_mul (k + 1) (val M)] at hle
      omega
    have hStarts : (StartsR1R0 M ∨ (StartsR1 M ∧ 1 ≤ k + 1) ∨ 2 ≤ k + 1) → StartsR0R1R0 M₂ := by
      intro h
      apply hStarts2
      rcases h with h10 | ⟨h1, _⟩ | hk
      · exact Or.inl (hS10 (startsR1_of_startsR1R0 M h10))
      · exact Or.inl (hS10 h1)
      · exact Or.inr (Or.inl ⟨hS1, by omega⟩)
    exact ⟨M₂, hV2, by omega, hValBound, hS0, hStarts, stepPlus_trans hStep1 hStep2⟩

private theorem step_DL_even_r0_run (k : ℕ) : ∀ (b : ℕ) (R3 S : List (ℕ × ℕ)) (M : List MItem),
    ValidR0 M →
    ∃ M', ValidR0 M' ∧ M'.length = M.length + k ∧
      val M' ≤ pow3 k * val M ∧
      ((cfgDL R3 ((2 * k + 2, b) :: S) (.run 0 :: M)) [target_tm]⊢⁺
       cfgDL R3 S (.run 1 :: .zero :: .run 0 :: M')) := by
  induction k with
  | zero =>
    intro b R3 S M hM
    exact ⟨M, hM, by simp, by simp [pow3], step_DL_two b R3 S (.run 0 :: M)⟩
  | succ k ih =>
    intro b R3 S M hM
    have hEq : 2 * (k + 1) + 2 = (2 * k + 1) + 3 := by omega
    rw [hEq]
    obtain ⟨hV1, hL1, hVal1, _, _, hStep1⟩ := step_DL_add3_r0_run (2 * k + 1) b R3 S M hM
    obtain ⟨M₂, hV2, hL2, hVal2, hStep2⟩ := ih 0 R3 S (gStep M) hV1
    have hValBound : val M₂ ≤ pow3 (k + 1) * val M := by
      have hle : pow3 k * val (gStep M) ≤ pow3 k * (3 * val M) :=
        Nat.mul_le_mul_left (pow3 k) (by omega)
      rw [← pow3_succ_mul k (val M)] at hle
      omega
    exact ⟨M₂, hV2, by omega, hValBound, stepPlus_trans hStep1 hStep2⟩

private theorem step_DL_zero_r1_z_r0 (c' : ℕ) (R3 S : List (ℕ × ℕ)) (M : List MItem) (hM : ValidR0
  M) :
    ((cfgDL R3 ((0, 0) :: (c', 0) :: S) (.run 1 :: .zero :: .run 0 :: M)) [target_tm]⊢⁺
     cfgDL R3 ((c' + 4, 0) :: S) (.run 0 :: gStep M)) := by
  obtain ⟨_, _, _, _, _, hStep⟩ := step_AB_zero_r0_run (c' + 3) R3 S M hM
  exact stepPlus_trans (step_DL_zero 0 R3 ((c', 0) :: S) (.run 1 :: .zero :: .run 0 :: M))
    (stepPlus_trans (step_BB_run_succ 0 R3 ((c' + 1, 0) :: S) (.zero :: .run 0 :: M))
      (stepPlus_trans (step_ER_run_zero_zero R3 ((c' + 3, 0) :: S) (.run 0 :: M)) hStep))

private def Phi (w : List MItem) : List MItem :=
  .run 0 :: gStep (gStep (gStep w))

private theorem step_DL_Phi_raw (c'' : ℕ) (R3 S : List (ℕ × ℕ)) (M₁ : List MItem) (hV1 : ValidR0
  M₁) :
    ValidR0 (Phi M₁) ∧ (Phi M₁).length = M₁.length + 4 ∧
      val (Phi M₁) + 38 = 81 * val M₁ ∧
      ((cfgDL R3 ((0, 0) :: (c'' + 1, 0) :: S) (.run 1 :: .zero :: .run 0 :: M₁)) [target_tm]⊢⁺
       cfgDL R3 ((c'' + 1, 0) :: S) (Phi M₁)) := by
  have hStep7 := step_DL_zero_r1_z_r0 (c'' + 1) R3 S M₁ hV1
  have hEq1 : (c'' + 1) + 4 = (c'' + 2) + 3 := by omega
  rw [hEq1] at hStep7
  obtain ⟨hV2, hL2, hVal2, _, _, _⟩ := step_AB_zero_r0_run 0 R3 S M₁ hV1
  obtain ⟨hV3, hL3, hVal3, _, _, hStep8⟩ := step_DL_add3_r0_run (c'' + 2) 0 R3 S (gStep M₁) hV2
  obtain ⟨hV4, hL4, hVal4, _, _, hStep9⟩ := step_DL_add3_r0_run c'' 0 R3 S (gStep (gStep M₁)) hV3
  refine ⟨⟨hV4.1, by simp [Phi]⟩, by simp [Phi]; omega, by simp [Phi, dVal]; omega, ?_⟩
  exact stepPlus_trans hStep7 (stepPlus_trans hStep8 hStep9)

private def Res0 (N B k : ℕ) (R3 S : List (ℕ × ℕ)) (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  Closes cfg ∨
  ∃ M₁, ValidR0 M₁ ∧ M₁.length = N ∧ val M₁ < B ∧
    (1 ≤ k → StartsR0 M₁) ∧ (3 ≤ k → StartsR0R1R0 M₁) ∧
    (cfg [target_tm]⊢⁺ cfgDL R3 (bumpHead S) (.run 0 :: M₁))

private def ResA (N B : ℕ) (R3 S : List (ℕ × ℕ)) (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  Closes cfg ∨
  ∃ out_M, ValidR0 out_M ∧ out_M.length = N + 2 ∧ val out_M < B ∧ StartsR1Z out_M ∧
    (cfg [target_tm]⊢⁺ cfgDL R3 S out_M)

private theorem res0_of_stepPlus {N B k : ℕ} {R3 S : List (ℕ × ℕ)} {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h1 : c₁ [target_tm]⊢⁺ c₂) (h2 : Res0 N B k R3 S c₂) : Res0 N B k R3 S c₁ := by
  rcases h2 with hClose | ⟨M₁, hV, hL, hVal, hS0, hS, hStep⟩
  · exact Or.inl (closes_of_stepPlus h1 hClose)
  · exact Or.inr ⟨M₁, hV, hL, hVal, hS0, hS, stepPlus_trans h1 hStep⟩

private theorem res0_mono {N B₁ B₂ k₁ k₂ : ℕ} {R3 S : List (ℕ × ℕ)} {cfg : Cfg (Fin 2) (Fin 6)}
    (h : Res0 N B₁ k₂ R3 S cfg) (hB : B₁ ≤ B₂) (hk : k₁ ≤ k₂) : Res0 N B₂ k₁ R3 S cfg := by
  rcases h with hClose | ⟨M₁, hV, hL, hVal, hS0, hS, hStep⟩
  · exact Or.inl hClose
  · exact Or.inr ⟨M₁, hV, hL, by omega, fun h1 => hS0 (by omega), fun h3 => hS (by omega), hStep⟩

private theorem resA_of_stepPlus {N B : ℕ} {R3 S : List (ℕ × ℕ)} {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h1 : c₁ [target_tm]⊢⁺ c₂) (h2 : ResA N B R3 S c₂) : ResA N B R3 S c₁ := by
  rcases h2 with hClose | ⟨M₁, hV, hL, hVal, hS, hStep⟩
  · exact Or.inl (closes_of_stepPlus h1 hClose)
  · exact Or.inr ⟨M₁, hV, hL, hVal, hS, stepPlus_trans h1 hStep⟩

private theorem resA_mono {N B₁ B₂ : ℕ} {R3 S : List (ℕ × ℕ)} {cfg : Cfg (Fin 2) (Fin 6)}
    (h : ResA N B₁ R3 S cfg) (hB : B₁ ≤ B₂) : ResA N B₂ R3 S cfg := by
  rcases h with hClose | ⟨M₁, hV, hL, hVal, hS, hStep⟩
  · exact Or.inl hClose
  · exact Or.inr ⟨M₁, hV, hL, by omega, hS, hStep⟩

private def Shape0At (n : ℕ) : Prop :=
  ∀ (R3 S : List (ℕ × ℕ)) (M : List MItem),
    validDFA false M → M.length = n → Res0 n (val M) 0 R3 S (cfgAB R3 ((0, 0) :: S) M)

private def ShapeAAt (n : ℕ) : Prop :=
  ∀ (R3 S : List (ℕ × ℕ)) (M_f : List MItem),
    validDFA false M_f → M_f.length + 1 = n →
    ResA n (9 * (1 + 3 * val M_f)) R3 S (cfgAB R3 ((0, 0) :: S) (.run 1 :: M_f))

private def IHAt (N : ℕ) : Prop :=
  ∀ n < N, Shape0At n ∧ ShapeAAt n

private theorem finish_DL_odd {N : ℕ} (hIH : IHAt N) (k : ℕ) (R3 S : List (ℕ × ℕ)) (out_M : List
  MItem)
    (hOut : ValidR0 out_M) (hLen : k + out_M.length = N) :
    Res0 N (1 + pow3 k * val out_M) k R3 S (cfgDL R3 ((2 * k + 1, 0) :: S) out_M) := by
  rcases k with _ | k'
  · exact Or.inr ⟨out_M, hOut, by omega, by simp [pow3], fun h => by omega, fun h => by
      omega, step_DL_one 0 R3 S out_M⟩
  · have hEq : 2 * (k' + 1) + 1 = (2 * k') + 3 := by omega
    rw [hEq]
    apply res0_of_stepPlus (step_DL_add3 (2 * k') 0 R3 S out_M)
    rcases (hIH out_M.length (by
      omega)).1 R3 ((2 * k', 0) :: S) out_M hOut.1 rfl with hClose |
        ⟨M₁, hV1, hL1, hVal1, _, _, hStep1⟩
    · exact Or.inl hClose
    · obtain ⟨M₂, hV2, hL2, hVal2, hS0, hStarts2, hStep2⟩ := step_DL_odd_r0_run k' 0 R3 S M₁ hV1
      have hValBound : val M₂ < 1 + pow3 (k' + 1) * val out_M := by
        have hb := bound_odd (k' + 1) (val M₁) (val out_M) hVal1
        omega
      exact Or.inr
        ⟨M₂, hV2, by omega, hValBound, fun _ => hS0, fun h3 => hStarts2 (Or.inr (Or.inr (by
          omega))),
        stepPlus_trans hStep1 hStep2⟩

private theorem finish_DL_even {N : ℕ} (hIH : IHAt N) (k : ℕ) (R3 S : List (ℕ × ℕ)) (out_M : List
  MItem)
    (hOut : validDFA false out_M) (hLen : k + out_M.length = N) :
    ResA N (3 + pow3 k * (9 * val out_M)) R3 S (cfgDL R3 ((2 * k + 2, 0) :: S) out_M) := by
  rcases k with _ | k'
  · exact Or.inr ⟨.run 1 :: .zero :: out_M, ⟨hOut, by simp⟩, by simp [ ← hLen ],
      by simp [val, dVal, pow3]; omega, trivial, step_DL_two 0 R3 S out_M⟩
  · have hEq : 2 * (k' + 1) + 2 = (2 * k' + 1) + 3 := by omega
    rw [hEq]
    apply resA_of_stepPlus (step_DL_add3 (2 * k' + 1) 0 R3 S out_M)
    rcases (hIH out_M.length (by
      omega)).1 R3 ((2 * k' + 1, 0) :: S) out_M hOut rfl with hClose |
        ⟨M₁, hV1, hL1, hVal1, _, _, hStep1⟩
    · exact Or.inl hClose
    · obtain ⟨M₂, hV2, hL2, hVal2, hStep2⟩ := step_DL_even_r0_run k' 0 R3 S M₁ hV1
      have hValBound : val (.run 1 :: .zero :: .run 0 :: M₂) < 3 + pow3 (k' + 1) * (9 * val out_M)
        := by
        have hb : 9 + pow3 k' * (27 * val M₁) ≤ pow3 k' * (27 * val out_M) :=
          bound_add 9 k' (27 * val M₁) (27 * val out_M) (by omega)
        have h27 : 27 * val M₂ ≤ pow3 k' * (27 * val M₁) := by
          have hle := Nat.mul_le_mul_left 27 hVal2
          rw [← Nat.mul_assoc, Nat.mul_comm 27 (pow3 k'), Nat.mul_assoc] at hle
          exact hle
        rw [pow3_succ_mul, show 3 * (9 * val out_M) = 27 * val out_M by omega]
        simp [val, dVal]
        omega
      exact Or.inr ⟨.run 1 :: .zero :: .run 0 :: M₂, ⟨hV2.1, by simp⟩, by simp; omega,
        hValBound, trivial, stepPlus_trans hStep1 hStep2⟩

private theorem helper_ShapeC {N : ℕ} (hIH : IHAt N) (R3 S' : List (ℕ × ℕ)) (M_t : List MItem)
    (hMt : validDFA true M_t) (hlt : M_t.length < N) :
    Closes (cfgAB R3 ((0, 0) :: S') (.run 1 :: .zero :: M_t)) ∨
    ∃ M₁, ValidR0 M₁ ∧ M₁.length = M_t.length ∧ val M₁ ≤ val M_t ∧
      ((cfgAB R3 ((0, 0) :: S') (.run 1 :: .zero :: M_t)) [target_tm]⊢⁺
       cfgDL R3 S' (.run 1 :: .zero :: .run 0 :: M₁)) := by
  have h12 : (cfgAB R3 ((0, 0) :: S') (.run 1 :: .zero :: M_t)) [target_tm]⊢⁺
      cfgBB R3 ((3, 0) :: S') (.zero :: M_t) :=
    stepPlus_trans (step_AB_run 1 R3 ((0, 0) :: S') (.zero :: M_t))
      (step_ER_run_one R3 ((1, 0) :: S') (.zero :: M_t))
  have hSub : ∃ M_sub, validDFA false M_sub ∧ M_sub.length = M_t.length ∧ val M_sub = val M_t + 1 ∧
      ((cfgBB R3 ((3, 0) :: S') (.zero :: M_t)) [target_tm]⊢⁺ cfgDL R3 ((4, 0) :: S') M_sub) := by
    rcases M_t with _ | ⟨hd, tl⟩
    · exact False.elim hMt
    · rcases hd with _ | d
      · exact
          ⟨.run 0 :: tl, hMt, rfl, by simp [val, dVal]; omega,
            step_BB_zero_zero R3 ((3, 0) :: S') tl⟩
      · rcases d with _ | d
        · exact
            ⟨.run 1 :: tl, hMt, rfl, by simp [val, dVal]; omega,
              step_BB_zero_run 0 R3 ((3, 0) :: S') tl⟩
        · exact False.elim hMt
  obtain ⟨M_sub, hVSub, hLSub, hValSub, hStep3⟩ := hSub
  have hStep4 : (cfgAB R3 ((0, 0) :: S') (.run 1 :: .zero :: M_t)) [target_tm]⊢⁺
      cfgAB R3 ((0, 0) :: (1, 0) :: S') M_sub :=
    stepPlus_trans h12 (stepPlus_trans hStep3 (step_DL_add3 1 0 R3 S' M_sub))
  rcases (hIH M_t.length hlt).1 R3 ((1, 0) :: S') M_sub hVSub hLSub with hClose |
    ⟨M₁, hV1, hL1, hVal1, _, _, hStep5⟩
  · exact Or.inl (closes_of_stepPlus hStep4 hClose)
  · exact Or.inr ⟨M₁, hV1, hL1, by omega,
      stepPlus_trans hStep4 (stepPlus_trans hStep5 (step_DL_two 0 R3 S' (.run 0 :: M₁)))⟩

private theorem helper_ShapeB {N : ℕ} (hIH : IHAt N) (c'' : ℕ) (R3 S : List (ℕ × ℕ)) (M_t : List
  MItem)
    (hMt : validDFA true M_t) (hlt : M_t.length < N) :
    Closes (cfgAB R3 ((0, 0) :: (c'' + 1, 0) :: S) (.run 2 :: M_t)) ∨
    ∃ out_M, ValidR0 out_M ∧ out_M.length = M_t.length + 3 ∧ val out_M < 27 * val M_t ∧
      ((cfgAB R3 ((0, 0) :: (c'' + 1, 0) :: S) (.run 2 :: M_t)) [target_tm]⊢⁺
       cfgDL R3 ((c'' + 1, 0) :: S) out_M) := by
  have h123 : (cfgAB R3 ((0, 0) :: (c'' + 1, 0) :: S) (.run 2 :: M_t)) [target_tm]⊢⁺
      cfgER R3 ((3, 0) :: (c'' + 1, 0) :: S) (.run 0 :: M_t) :=
    stepPlus_trans (step_AB_run 2 R3 ((0, 0) :: (c'' + 1, 0) :: S) M_t)
      (stepPlus_trans (step_ER_run_add2 0 R3 ((1, 0) :: (c'' + 1, 0) :: S) M_t)
        (step_AB_run 0 R3 ((2, 0) :: (c'' + 1, 0) :: S) M_t))
  rcases M_t with _ | ⟨hd, tl⟩
  · exact False.elim hMt
  · rcases hd with _ | d
    · have h4 : (cfgAB R3 ((0, 0) :: (c'' + 1, 0) :: S) (.run 2 :: .zero :: tl)) [target_tm]⊢⁺
          cfgAB R3 ((0, 0) :: (3, 0) :: (c'' + 1, 0) :: S) tl :=
        stepPlus_trans h123 (step_ER_run_zero_zero R3 ((3, 0) :: (c'' + 1, 0) :: S) tl)
      rcases (hIH tl.length (by
        simp at hlt; omega)).1 R3 ((3, 0) :: (c'' + 1, 0) :: S) tl hMt rfl with hClose |
          ⟨M₁, hV1, hL1, hVal1, _, _, hStep5⟩
      · exact Or.inl (closes_of_stepPlus h4 hClose)
      · obtain
          ⟨M₂, hV2, hL2, hVal2, hStep6⟩ := step_DL_even_r0_run 1 0 R3 ((c'' + 1, 0) :: S) M₁ hV1
        refine Or.inr ⟨.run 1 :: .zero :: .run 0 :: M₂, ⟨hV2.1, by simp⟩, by simp; omega, ?_,
          stepPlus_trans h4 (stepPlus_trans hStep5 hStep6)⟩
        simp [val, dVal, pow3] at hVal2 ⊢
        omega
    · rcases d with _ | d
      · have h45 : (cfgAB R3 ((0, 0) :: (c'' + 1, 0) :: S) (.run 2 :: .run 0 :: tl)) [target_tm]⊢⁺
            cfgAB R3 ((0, 0) :: (0, 0) :: (c'' + 1, 0) :: S) (.run 1 :: .zero :: tl) :=
          stepPlus_trans h123
            (stepPlus_trans (step_ER_run_zero_run_zero R3 ((3, 0) :: (c'' + 1, 0) :: S) tl)
              (step_DL_add3 0 0 R3 ((c'' + 1, 0) :: S) (.run 1 :: .zero :: tl)))
        rcases helper_ShapeC hIH R3 ((0, 0) :: (c'' + 1, 0) :: S) tl hMt (by
          simp at hlt; omega) with hClose | ⟨M₁, hV1, hL1, hVal1, hStep6⟩
        · exact Or.inl (closes_of_stepPlus h45 hClose)
        · obtain ⟨hVP, hLP, hValP, hStepP⟩ := step_DL_Phi_raw c'' R3 S M₁ hV1
          refine Or.inr ⟨Phi M₁, hVP, by simp at hL1 ⊢; omega, ?_,
            stepPlus_trans h45 (stepPlus_trans hStep6 hStepP)⟩
          simp [val, dVal]
          omega
      · exact False.elim hMt

private theorem finish_DL_odd_r1z_r0 {N : ℕ} (hIH : IHAt N) (k : ℕ) (R3 S : List (ℕ × ℕ)) (M₁ :
  List MItem)
    (hV1 : ValidR0 M₁) (hLen : k + 1 + (M₁.length + 3) = N) :
    Res0 N (1 + pow3 (k + 1) * val (.run 1 :: .zero :: .run 0 :: M₁)) (k + 2) R3 S
      (cfgDL R3 ((2 * k + 3, 0) :: S) (.run 1 :: .zero :: .run 0 :: M₁)) := by
  have hStepA : (cfgDL R3 ((2 * k + 3, 0) :: S) (.run 1 :: .zero :: .run 0 :: M₁)) [target_tm]⊢⁺
      cfgAB R3 ((0, 0) :: (1, 0) :: (2 * k, 0) :: S) (.run 1 :: M₁) := by
    have s1 := step_DL_add3 (2 * k) 0 R3 S (.run 1 :: .zero :: .run 0 :: M₁)
    have s2 := step_AB_run 1 R3 ((0, 0) :: (2 * k, 0) :: S) (.zero :: .run 0 :: M₁)
    have s3 := step_ER_run_one R3 ((1, 0) :: (2 * k, 0) :: S) (.zero :: .run 0 :: M₁)
    have s4 := step_BB_zero_run 0 R3 ((3, 0) :: (2 * k, 0) :: S) M₁
    have s5 := step_DL_add3 1 0 R3 ((2 * k, 0) :: S) (.run 1 :: M₁)
    exact stepPlus_trans s1 (stepPlus_trans s2 (stepPlus_trans s3 (stepPlus_trans s4 s5)))
  apply res0_of_stepPlus hStepA
  rcases (hIH (M₁.length + 1) (by omega)).2 R3 ((1, 0) :: (2 * k, 0) :: S) M₁ hV1.1 rfl with
    hClose | ⟨out_M, hOut, hLOut, hValOut, hS1Z, hStepB⟩
  · exact Or.inl hClose
  · have hStepC : (cfgDL R3 ((1, 0) :: (2 * k, 0) :: S) out_M) [target_tm]⊢⁺
        cfgDL R3 ((2 * k + 1, 0) :: S) (.run 0 :: out_M) :=
      step_DL_one 0 R3 ((2 * k, 0) :: S) out_M
    obtain ⟨M₂, hV2, hL2, hVal2, hS0, hStarts2, hStepD⟩ :=
      step_DL_odd_r0_run k 0 R3 S out_M hOut
    have hS1 : StartsR1 out_M := by
      match out_M, hS1Z with
      | .run 1 :: .zero :: _, _ => trivial
    have hValBound : val M₂ < 1 + pow3 (k + 1) * val (.run 1 :: .zero :: .run 0 :: M₁) := by
      have hlt : val out_M < val (.run 1 :: .zero :: .run 0 :: M₁) := by
        simp [val, dVal] at hValOut ⊢; omega
      have hb := bound_odd (k + 1) (val out_M) (val (.run 1 :: .zero :: .run 0 :: M₁)) hlt
      omega
    exact Or.inr ⟨M₂, hV2, by omega, hValBound,
      fun _ => hS0,
      fun hk => hStarts2 (Or.inr (Or.inl ⟨hS1, by omega⟩)),
      stepPlus_trans hStepB (stepPlus_trans hStepC hStepD)⟩

private theorem er_run0_odd {N : ℕ} (hIH : IHAt N) (R3 S : List (ℕ × ℕ)) (tl : List MItem)
    (k : ℕ) (hVal : validDFA true tl) (hLen : k + 2 + (tl.length + 1) = N) :
    Res0 N (pow3 k * (9 * val (.run 0 :: tl))) (k + 2) R3 S
      (cfgER R3 ((2 * k + 6, 0) :: S) (.run 0 :: tl)) := by
  rcases tl with _ | ⟨hd2, tl2⟩
  · exact False.elim hVal
  · rcases hd2 with _ | d2
    · apply res0_of_stepPlus (step_ER_run_zero_zero R3 ((2 * k + 6, 0) :: S) tl2)
      rcases (hIH tl2.length (by
        simp at hLen; omega)).1 R3 ((2 * k + 6, 0) :: S) tl2 hVal rfl with hClose |
          ⟨M₁, hV1, hL1, hVal1, _, _, hStep2⟩
      · exact Or.inl hClose
      · have hEq : 2 * k + 6 + 1 = 2 * (k + 3) + 1 := by omega
        rw [bumpHead, hEq] at hStep2
        obtain
          ⟨M₂, hV2, hL2, hVal2, hS0, hStarts2, hStep3⟩ := step_DL_odd_r0_run (k + 3) 0 R3 S M₁ hV1
        have hValBound : val M₂ < pow3 k * (9 * val (.run 0 :: .zero :: tl2)) := by
          have hb := bound_odd (k + 3 + 1) (val M₁) (val tl2) hVal1
          have hlt : pow3 (k + 3 + 1) * val tl2 < pow3 k * (9 * val (.run 0 :: .zero :: tl2)) := by
            rw [pow3_succ_mul, pow3_succ_mul, pow3_succ_mul, pow3_succ_mul]
            have hp := pow3_pos k
            have hmul :=
              Nat.mul_le_mul_left (pow3 k) (show 3 * (3 * (3 * (3 * val tl2))) + 1 ≤ 9 * val (.run
                0 :: .zero :: tl2) by simp [val, dVal]; omega)
            rw [Nat.mul_add, Nat.mul_one] at hmul
            omega
          omega
        exact Or.inr ⟨M₂, hV2, by simp at hLen ⊢; omega, hValBound,
          fun _ => hS0, fun _ => hStarts2 (Or.inr (Or.inr (by
            omega))), stepPlus_trans hStep2 hStep3⟩
    · rcases d2 with _ | d2
      · have h12 : (cfgER R3 ((2 * k + 6, 0) :: S) (.run 0 :: .run 0 :: tl2)) [target_tm]⊢⁺
            cfgAB R3 ((0, 0) :: (2 * k + 3, 0) :: S) (.run 1 :: .zero :: tl2) := by
          have step1 := step_ER_run_zero_run_zero R3 ((2 * k + 6, 0) :: S) tl2
          have hEq : 2 * k + 6 = (2 * k + 3) + 3 := by omega
          rw [hEq] at step1
          exact stepPlus_trans step1 (step_DL_add3 (2 * k + 3) 0 R3 S (.run 1 :: .zero :: tl2))
        apply res0_of_stepPlus h12
        rcases helper_ShapeC hIH R3 ((2 * k + 3, 0) :: S) tl2 hVal (by
          simp at hLen; omega) with hClose | ⟨M₁, hV1, hL1, hVal1, hStep3⟩
        · exact Or.inl hClose
        · apply res0_of_stepPlus hStep3
          refine res0_mono (finish_DL_odd_r1z_r0 hIH k R3 S M₁ hV1 (by
            simp at hLen; omega)) ?_ (le_refl (k + 2))
          rw [pow3_succ_mul]
          exact bound_odd k (3 * val (.run 1 :: .zero :: .run 0 :: M₁)) (9 * val (.run 0 :: .run 0
            :: tl2)) (by simp [val, dVal]; omega)
      · exact False.elim hVal

private theorem er_run0_even {N : ℕ} (hIH : IHAt N) (R3 S : List (ℕ × ℕ)) (tl : List MItem)
    (k : ℕ) (hVal : validDFA true tl) (hLen : k + 1 + (tl.length + 1) = N) :
    ResA N (pow3 k * (27 * val (.run 0 :: tl))) R3 S
      (cfgER R3 ((2 * k + 5, 0) :: S) (.run 0 :: tl)) := by
  rcases tl with _ | ⟨hd2, tl2⟩
  · exact False.elim hVal
  · rcases hd2 with _ | d2
    · apply resA_of_stepPlus (step_ER_run_zero_zero R3 ((2 * k + 5, 0) :: S) tl2)
      rcases (hIH tl2.length (by
        simp at hLen; omega)).1 R3 ((2 * k + 5, 0) :: S) tl2 hVal rfl with hClose |
          ⟨M₁, hV1, hL1, hVal1, _, _, hStep2⟩
      · exact Or.inl hClose
      · have hEq : 2 * k + 5 + 1 = 2 * (k + 2) + 2 := by omega
        rw [bumpHead, hEq] at hStep2
        obtain ⟨M₂, hV2, hL2, hVal2, hStep3⟩ := step_DL_even_r0_run (k + 2) 0 R3 S M₁ hV1
        have hValBound : val (.run 1 :: .zero :: .run 0 :: M₂) < pow3 k * (27 * val (.run 0 ::
          .zero :: tl2)) := by
          have h27 : 27 * val M₂ ≤ pow3 k * (243 * val M₁) := by
            have hle := Nat.mul_le_mul_left 27 hVal2
            rw [pow3_succ_mul, pow3_succ_mul] at hle
            rw [← Nat.mul_assoc, Nat.mul_comm 27 (pow3 k), Nat.mul_assoc] at hle
            exact le_trans hle (Nat.mul_le_mul_left (pow3 k) (by omega))
          have hb : 12 + pow3 k * (243 * val M₁) ≤ pow3 k * (27 * val (.run 0 :: .zero :: tl2)) :=
            bound_add 12 k (243 * val M₁) (27 * val (.run 0 :: .zero :: tl2)) (by
              simp [val, dVal]; omega)
          have hLHS : val (.run 1 :: .zero :: .run 0 :: M₂) = 11 + 27 * val M₂ := by
            simp [val, dVal]; omega
          omega
        exact Or.inr ⟨.run 1 :: .zero :: .run 0 :: M₂, ⟨hV2.1, by simp⟩, by simp at hLen ⊢; omega,
          hValBound, trivial, stepPlus_trans hStep2 hStep3⟩
    · rcases d2 with _ | d2
      · have h12 : (cfgER R3 ((2 * k + 5, 0) :: S) (.run 0 :: .run 0 :: tl2)) [target_tm]⊢⁺
            cfgAB R3 ((0, 0) :: (2 * k + 2, 0) :: S) (.run 1 :: .zero :: tl2) := by
          have step1 := step_ER_run_zero_run_zero R3 ((2 * k + 5, 0) :: S) tl2
          have hEq : 2 * k + 5 = (2 * k + 2) + 3 := by omega
          rw [hEq] at step1
          exact stepPlus_trans step1 (step_DL_add3 (2 * k + 2) 0 R3 S (.run 1 :: .zero :: tl2))
        apply resA_of_stepPlus h12
        rcases helper_ShapeC hIH R3 ((2 * k + 2, 0) :: S) tl2 hVal (by
          simp at hLen; omega) with hClose | ⟨M₁, hV1, hL1, hVal1, hStep3⟩
        · exact Or.inl hClose
        · apply resA_of_stepPlus hStep3
          refine resA_mono (finish_DL_even hIH k R3 S (.run 1 :: .zero :: .run 0 :: M₁) hV1.1 (by
            simp at hLen ⊢; omega)) ?_
          exact bound_even k (9 * val (.run 1 :: .zero :: .run 0 :: M₁)) (27 * val (.run 0 :: .run
            0 :: tl2)) (by simp [val, dVal]; omega)
      · exact False.elim hVal

private theorem loop0_aux {N : ℕ} (hIH : IHAt N) (R3 S : List (ℕ × ℕ)) (m : ℕ) :
    ∀ M : List MItem, M.length = m →
    (∀ k, validDFA false M → k + M.length = N →
      Res0 N (pow3 k * val M) k R3 S (cfgER R3 ((2 * k + 1, 0) :: S) M)) ∧
    (∀ k, validDFA true M → k + 1 + M.length = N →
      Res0 N (pow3 k * (2 + 3 * val M)) k R3 S (cfgBB R3 ((2 * k + 3, 0) :: S) M)) ∧
    (∀ k, validDFA true M → k + 2 + M.length = N →
      Res0 N (pow3 k * (9 * val M)) (k + 2) R3 S (cfgAB R3 ((2 * k + 5, 0) :: S) M)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro M hm
    rcases M with _ | ⟨hd, tl⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro k _ _
        exact Or.inl (close_ER_nil (2 * k + 1) 0 R3 S)
      · intro k hVal _
        exact False.elim hVal
      · intro k hVal _
        exact False.elim hVal
    · refine ⟨?_, ?_, ?_⟩
      · intro k hVal hLen
        rcases hd with _ | d
        · exact False.elim hVal
        · rcases d with _ | d
          · rcases tl with _ | ⟨hd2, tl2⟩
            · exact Or.inl (close_ER_run_zero_nil R3 ((2 * k + 1, 0) :: S))
            · rcases hd2 with _ | d2
              · exact False.elim hVal
              · rcases d2 with _ | d2
                · apply res0_of_stepPlus (step_ER_run_zero_run_zero R3 ((2 * k + 1, 0) :: S) tl2)
                  exact res0_mono (finish_DL_odd hIH k R3 S (.run 1 :: .zero :: tl2)
                    ⟨hVal, by simp⟩ (by simp at hLen ⊢; omega))
                    (bound_odd k (val (.run 1 :: .zero :: tl2)) (val (.run 0 :: .run 0 :: tl2)) (by
                      simp [val, dVal]; omega)) (le_refl k)
                · rcases d2 with _ | d2
                  · apply res0_of_stepPlus (step_ER_run_zero_run_succ 0 R3 ((2 * k + 1,
                      0) :: S) tl2)
                    exact res0_mono (finish_DL_odd hIH k R3 S (.run 1 :: .run 0 :: tl2)
                      ⟨hVal, by simp⟩ (by simp at hLen ⊢; omega))
                      (bound_odd k (val (.run 1 :: .run 0 :: tl2)) (val (.run 0 :: .run 1 :: tl2))
                        (by simp [val, dVal]; omega)) (le_refl k)
                  · exact False.elim hVal
          · rcases d with _ | d
            · apply res0_of_stepPlus (step_ER_run_one R3 ((2 * k + 1, 0) :: S) tl)
              exact (ih tl.length (by simp [← hm]) tl rfl).2.1 k hVal (by simp at hLen ⊢; omega)
            · exact False.elim hVal
      · intro k hVal hLen
        rcases hd with _ | d
        · rcases tl with _ | ⟨hd2, tl2⟩
          · exact Or.inl (close_BB_zero_nil R3 ((2 * k + 3, 0) :: S))
          · rcases hd2 with _ | d2
            · exact False.elim hVal
            · rcases d2 with _ | d2
              · have h12 : (cfgBB R3 ((2 * k + 3, 0) :: S) (.zero :: .run 0 :: tl2)) [target_tm]⊢⁺
                    cfgAB R3 ((0, 0) :: (2 * k + 1, 0) :: S) (.run 1 :: tl2) := by
                  have step1 := step_BB_zero_run 0 R3 ((2 * k + 3, 0) :: S) tl2
                  have hEq : 2 * k + 3 + 1 = (2 * k + 1) + 3 := by omega
                  simpa [bumpHead, hEq] using stepPlus_trans step1
                    (step_DL_add3 (2 * k + 1) 0 R3 S (.run 1 :: tl2))
                apply res0_of_stepPlus h12
                rcases (hIH (tl2.length + 1) (by
                  simp at hLen ⊢; omega)).2 R3 ((2 * k + 1, 0) :: S) tl2 hVal rfl with hClose |
                    ⟨out_M, hOut, hLOut, hValOut, _, hStep3⟩
                · exact Or.inl hClose
                · apply res0_of_stepPlus hStep3
                  exact res0_mono (finish_DL_odd hIH k R3 S out_M hOut (by simp at hLen ⊢; omega))
                    (bound_odd k (val out_M) (2 + 3 * val (.zero :: .run 0 :: tl2)) (by
                      simp [val, dVal]; omega)) (le_refl k)
              · rcases d2 with _ | d2
                · have h12 : (cfgBB R3 ((2 * k + 3, 0) :: S) (.zero :: .run 1 :: tl2)) [target_tm]⊢⁺
                      cfgAB R3 ((0, 0) :: (2 * k + 1, 0) :: S) (.run 2 :: tl2) := by
                    have step1 := step_BB_zero_run 1 R3 ((2 * k + 3, 0) :: S) tl2
                    have hEq : 2 * k + 3 + 1 = (2 * k + 1) + 3 := by omega
                    simpa [bumpHead, hEq] using stepPlus_trans step1
                      (step_DL_add3 (2 * k + 1) 0 R3 S (.run 2 :: tl2))
                  apply res0_of_stepPlus h12
                  rcases helper_ShapeB hIH (2 * k) R3 S tl2 hVal (by
                    simp at hLen ⊢; omega) with hClose | ⟨out_M, hOut, hLOut, hValOut, hStep3⟩
                  · exact Or.inl hClose
                  · apply res0_of_stepPlus hStep3
                    exact res0_mono (finish_DL_odd hIH k R3 S out_M hOut (by simp at hLen ⊢; omega))
                      (bound_odd k (val out_M) (2 + 3 * val (.zero :: .run 1 :: tl2)) (by
                        simp [val, dVal]; omega)) (le_refl k)
                · exact False.elim hVal
        · rcases d with _ | d
          · have step1 := step_BB_run_zero_to_AB R3 ((2 * k + 3, 0) :: S) tl
            have hEq : 2 * k + 3 + 1 + 1 = 2 * k + 5 := by omega
            have hRes := (ih tl.length (by simp [← hm]) tl rfl).2.2 k hVal (by
              simp at hLen ⊢; omega)
            have hMono : Res0 N (pow3 k * (2 + 3 * val (.run 0 :: tl))) k R3 S (cfgAB R3 ((2 * k +
              5, 0) :: S) tl) :=
              res0_mono hRes (Nat.mul_le_mul_left (pow3 k) (by simp [val, dVal]; omega)) (by omega)
            simpa [bumpHead, hEq] using res0_of_stepPlus step1 hMono
          · exact False.elim hVal
      · intro k hVal hLen
        rcases hd with _ | d
        · have step1 := step_AB_zero R3 ((2 * k + 5, 0) :: S) tl
          have hEq : 2 * k + 5 + 1 = 2 * k + 6 := by omega
          rw [bumpHead, hEq] at step1
          apply res0_of_stepPlus step1
          rcases tl with _ | ⟨hd2, tl2⟩
          · exact Or.inl (close_BB_nil R3 ((2 * k + 6, 0) :: S))
          · rcases hd2 with _ | d2
            · exact False.elim hVal
            · rcases d2 with _ | d2
              · rcases tl2 with _ | ⟨hd3, tl3⟩
                · exact Or.inl (closes_of_stepPlus (step_BB_run_zero_to_AB R3 ((2 * k + 6,
                    0) :: S) [])
                    (close_AB_nil R3 (bumpHead (bumpHead ((2 * k + 6, 0) :: S)))))
                · have step2 := step_BB_run_zero R3 ((2 * k + 6, 0) :: S) (hd3 :: tl3)
                    ⟨hVal, by simp⟩
                  have hEq2 : 2 * k + 6 + 1 + 1 + 1 = 2 * (k + 4) + 1 := by omega
                  rw [bumpHead, bumpHead, bumpHead, hEq2] at step2
                  apply res0_of_stepPlus step2
                  refine res0_mono ((ih (hd3 :: tl3).length (by
                    simp [← hm]) (hd3 :: tl3) rfl).1 (k + 4) hVal (by simp at hLen ⊢; omega)) ?_ (by
                      omega)
                  rw [pow3_succ_mul, pow3_succ_mul, pow3_succ_mul, pow3_succ_mul]
                  exact Nat.mul_le_mul_left (pow3 k) (by simp [val, dVal]; omega)
              · rcases d2 with _ | d2
                · have step2 := step_BB_run_succ 0 R3 ((2 * k + 6, 0) :: S) tl2
                  have hEq2 : 2 * k + 6 + 1 + 1 = 2 * (k + 1) + 6 := by omega
                  rw [bumpHead, bumpHead, hEq2] at step2
                  apply res0_of_stepPlus step2
                  refine res0_mono (er_run0_odd hIH R3 S tl2 (k + 1) hVal (by
                    simp at hLen ⊢; omega)) ?_ (by omega)
                  rw [pow3_succ_mul]
                  exact Nat.mul_le_mul_left (pow3 k) (by simp [val, dVal]; omega)
                · exact False.elim hVal
        · rcases d with _ | d
          · have step1 := step_AB_run 0 R3 ((2 * k + 5, 0) :: S) tl
            have hEq : 2 * k + 5 + 1 = 2 * k + 6 := by omega
            rw [bumpHead, hEq] at step1
            exact res0_of_stepPlus step1 (er_run0_odd hIH R3 S tl k hVal hLen)
          · exact False.elim hVal

private theorem loop0 {N : ℕ} (hIH : IHAt N) (R3 S : List (ℕ × ℕ)) (M : List MItem) :
    (∀ k, validDFA false M → k + M.length = N →
      Res0 N (pow3 k * val M) k R3 S (cfgER R3 ((2 * k + 1, 0) :: S) M)) ∧
    (∀ k, validDFA true M → k + 1 + M.length = N →
      Res0 N (pow3 k * (2 + 3 * val M)) k R3 S (cfgBB R3 ((2 * k + 3, 0) :: S) M)) ∧
    (∀ k, validDFA true M → k + 2 + M.length = N →
      Res0 N (pow3 k * (9 * val M)) (k + 2) R3 S (cfgAB R3 ((2 * k + 5, 0) :: S) M)) :=
  loop0_aux hIH R3 S M.length M rfl

private theorem loopA_aux {N : ℕ} (hIH : IHAt N) (R3 S : List (ℕ × ℕ)) (m : ℕ) :
    ∀ M : List MItem, M.length = m →
    (∀ k, validDFA false M → k + 2 + M.length = N →
      ResA N (pow3 k * (81 * val M)) R3 S (cfgER R3 ((2 * k + 6, 0) :: S) M)) ∧
    (∀ k, validDFA true M → k + 3 + M.length = N →
      ResA N (pow3 k * (81 * (2 + 3 * val M))) R3 S (cfgBB R3 ((2 * k + 8, 0) :: S) M)) ∧
    (∀ k, validDFA true M → k + 1 + M.length = N →
      ResA N (pow3 k * (27 * val M)) R3 S (cfgAB R3 ((2 * k + 4, 0) :: S) M)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro M hm
    rcases M with _ | ⟨hd, tl⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro k _ _
        exact Or.inl (close_ER_nil (2 * k + 6) 0 R3 S)
      · intro k hVal _
        exact False.elim hVal
      · intro k hVal _
        exact False.elim hVal
    · refine ⟨?_, ?_, ?_⟩
      · intro k hVal hLen
        rcases hd with _ | d
        · exact False.elim hVal
        · rcases d with _ | d
          · rcases tl with _ | ⟨hd2, tl2⟩
            · exact Or.inl (close_ER_run_zero_nil R3 ((2 * k + 6, 0) :: S))
            · rcases hd2 with _ | d2
              · exact False.elim hVal
              · rcases d2 with _ | d2
                · have step1 := step_ER_run_zero_run_zero R3 ((2 * k + 6, 0) :: S) tl2
                  have hEq : 2 * k + 6 = 2 * (k + 2) + 2 := by omega
                  rw [hEq] at step1
                  apply resA_of_stepPlus step1
                  refine resA_mono (finish_DL_even hIH (k + 2) R3 S (.run 1 :: .zero :: tl2) hVal
                    (by simp at hLen ⊢; omega)) ?_
                  rw [pow3_succ_mul, pow3_succ_mul]
                  exact bound_even k (3 * (3 * (9 * val (.run 1 :: .zero :: tl2)))) (81 * val (.run
                    0 :: .run 0 :: tl2)) (by simp [val, dVal]; omega)
                · rcases d2 with _ | d2
                  · have step1 := step_ER_run_zero_run_succ 0 R3 ((2 * k + 6, 0) :: S) tl2
                    have hEq : 2 * k + 6 = 2 * (k + 2) + 2 := by omega
                    rw [hEq] at step1
                    apply resA_of_stepPlus step1
                    refine resA_mono (finish_DL_even hIH (k + 2) R3 S (.run 1 :: .run 0 :: tl2)
                      hVal (by simp at hLen ⊢; omega)) ?_
                    rw [pow3_succ_mul, pow3_succ_mul]
                    exact bound_even k (3 * (3 * (9 * val (.run 1 :: .run 0 :: tl2)))) (81 * val
                      (.run 0 :: .run 1 :: tl2)) (by simp [val, dVal]; omega)
                  · exact False.elim hVal
          · rcases d with _ | d
            · apply resA_of_stepPlus (step_ER_run_one R3 ((2 * k + 6, 0) :: S) tl)
              exact (ih tl.length (by simp [← hm]) tl rfl).2.1 k hVal (by simp at hLen ⊢; omega)
            · exact False.elim hVal
      · intro k hVal hLen
        rcases hd with _ | d
        · rcases tl with _ | ⟨hd2, tl2⟩
          · exact Or.inl (close_BB_zero_nil R3 ((2 * k + 8, 0) :: S))
          · rcases hd2 with _ | d2
            · exact False.elim hVal
            · rcases d2 with _ | d2
              · have h12 : (cfgBB R3 ((2 * k + 8, 0) :: S) (.zero :: .run 0 :: tl2)) [target_tm]⊢⁺
                    cfgAB R3 ((0, 0) :: (2 * (k + 2) + 2, 0) :: S) (.run 1 :: tl2) := by
                  have step1 := step_BB_zero_run 0 R3 ((2 * k + 8, 0) :: S) tl2
                  have hEq : 2 * k + 8 + 1 = (2 * (k + 2) + 2) + 3 := by omega
                  simpa [bumpHead, hEq] using stepPlus_trans step1
                    (step_DL_add3 (2 * (k + 2) + 2) 0 R3 S (.run 1 :: tl2))
                apply resA_of_stepPlus h12
                rcases (hIH (tl2.length + 1) (by
                  simp at hLen ⊢;
                    omega)).2 R3 ((2 * (k + 2) + 2, 0) :: S) tl2 hVal rfl with hClose |
                      ⟨out_M, hOut, hLOut, hValOut, _, hStep3⟩
                · exact Or.inl hClose
                · apply resA_of_stepPlus hStep3
                  refine resA_mono (finish_DL_even hIH (k + 2) R3 S out_M hOut.1 (by
                    simp at hLen ⊢; omega)) ?_
                  rw [pow3_succ_mul, pow3_succ_mul]
                  exact bound_even k (3 * (3 * (9 * val out_M))) (81 * (2 + 3 * val (.zero :: .run
                    0 :: tl2))) (by simp [val, dVal]; omega)
              · rcases d2 with _ | d2
                · have h12 : (cfgBB R3 ((2 * k + 8, 0) :: S) (.zero :: .run 1 :: tl2)) [target_tm]⊢⁺
                      cfgAB R3 ((0, 0) :: ((2 * k + 5) + 1, 0) :: S) (.run 2 :: tl2) := by
                    have step1 := step_BB_zero_run 1 R3 ((2 * k + 8, 0) :: S) tl2
                    have hEq : 2 * k + 8 + 1 = ((2 * k + 5) + 1) + 3 := by omega
                    simpa [bumpHead, hEq] using stepPlus_trans step1
                      (step_DL_add3 ((2 * k + 5) + 1) 0 R3 S (.run 2 :: tl2))
                  apply resA_of_stepPlus h12
                  rcases helper_ShapeB hIH (2 * k + 5) R3 S tl2 hVal (by
                    simp at hLen ⊢; omega) with hClose | ⟨out_M, hOut, hLOut, hValOut, hStep3⟩
                  · exact Or.inl hClose
                  · have hEq2 : (2 * k + 5) + 1 = 2 * (k + 2) + 2 := by omega
                    rw [hEq2] at hStep3
                    apply resA_of_stepPlus hStep3
                    refine resA_mono (finish_DL_even hIH (k + 2) R3 S out_M hOut.1 (by
                      simp at hLen ⊢; omega)) ?_
                    rw [pow3_succ_mul, pow3_succ_mul]
                    exact bound_even k (3 * (3 * (9 * val out_M))) (81 * (2 + 3 * val (.zero ::
                      .run 1 :: tl2))) (by simp [val, dVal]; omega)
                · exact False.elim hVal
        · rcases d with _ | d
          · have step1 := step_BB_run_zero_to_AB R3 ((2 * k + 8, 0) :: S) tl
            have hEq : 2 * k + 8 + 1 + 1 = 2 * (k + 3) + 4 := by omega
            have hRes := (ih tl.length (by simp [← hm]) tl rfl).2.2 (k + 3) hVal (by
              simp at hLen ⊢; omega)
            have hMono : ResA N (pow3 k * (81 * (2 + 3 * val (.run 0 :: tl)))) R3 S (cfgAB R3 ((2 *
              (k + 3) + 4, 0) :: S) tl) := by
              refine resA_mono hRes ?_
              rw [pow3_succ_mul, pow3_succ_mul, pow3_succ_mul]
              exact Nat.mul_le_mul_left (pow3 k) (by simp [val, dVal]; omega)
            simpa [bumpHead, hEq] using resA_of_stepPlus step1 hMono
          · exact False.elim hVal
      · intro k hVal hLen
        rcases hd with _ | d
        · have step1 := step_AB_zero R3 ((2 * k + 4, 0) :: S) tl
          have hEq : 2 * k + 4 + 1 = 2 * k + 5 := by omega
          rw [bumpHead, hEq] at step1
          apply resA_of_stepPlus step1
          rcases tl with _ | ⟨hd2, tl2⟩
          · exact Or.inl (close_BB_nil R3 ((2 * k + 5, 0) :: S))
          · rcases hd2 with _ | d2
            · exact False.elim hVal
            · rcases d2 with _ | d2
              · rcases tl2 with _ | ⟨hd3, tl3⟩
                · exact Or.inl (closes_of_stepPlus (step_BB_run_zero_to_AB R3 ((2 * k + 5,
                    0) :: S) [])
                    (close_AB_nil R3 (bumpHead (bumpHead ((2 * k + 5, 0) :: S)))))
                · have step2 := step_BB_run_zero R3 ((2 * k + 5, 0) :: S) (hd3 :: tl3)
                    ⟨hVal, by simp⟩
                  have hEq2 : 2 * k + 5 + 1 + 1 + 1 = 2 * (k + 1) + 6 := by omega
                  rw [bumpHead, bumpHead, bumpHead, hEq2] at step2
                  apply resA_of_stepPlus step2
                  refine resA_mono ((ih (hd3 :: tl3).length (by
                    simp [← hm]) (hd3 :: tl3) rfl).1 (k + 1) hVal (by simp at hLen ⊢; omega)) ?_
                  rw [pow3_succ_mul]
                  exact Nat.mul_le_mul_left (pow3 k) (by simp [val, dVal]; omega)
              · rcases d2 with _ | d2
                · have step2 := step_BB_run_succ 0 R3 ((2 * k + 5, 0) :: S) tl2
                  have hEq2 : 2 * k + 5 + 1 + 1 = 2 * (k + 1) + 5 := by omega
                  rw [bumpHead, bumpHead, hEq2] at step2
                  apply resA_of_stepPlus step2
                  refine resA_mono (er_run0_even hIH R3 S tl2 (k + 1) hVal (by
                    simp at hLen ⊢; omega)) ?_
                  rw [pow3_succ_mul]
                  exact Nat.mul_le_mul_left (pow3 k) (by simp [val, dVal]; omega)
                · exact False.elim hVal
        · rcases d with _ | d
          · have step1 := step_AB_run 0 R3 ((2 * k + 4, 0) :: S) tl
            have hEq : 2 * k + 4 + 1 = 2 * k + 5 := by omega
            rw [bumpHead, hEq] at step1
            exact resA_of_stepPlus step1 (er_run0_even hIH R3 S tl k hVal hLen)
          · exact False.elim hVal

private theorem loopA {N : ℕ} (hIH : IHAt N) (R3 S : List (ℕ × ℕ)) (M : List MItem) :
    (∀ k, validDFA false M → k + 2 + M.length = N →
      ResA N (pow3 k * (81 * val M)) R3 S (cfgER R3 ((2 * k + 6, 0) :: S) M)) ∧
    (∀ k, validDFA true M → k + 3 + M.length = N →
      ResA N (pow3 k * (81 * (2 + 3 * val M))) R3 S (cfgBB R3 ((2 * k + 8, 0) :: S) M)) ∧
    (∀ k, validDFA true M → k + 1 + M.length = N →
      ResA N (pow3 k * (27 * val M)) R3 S (cfgAB R3 ((2 * k + 4, 0) :: S) M)) :=
  loopA_aux hIH R3 S M.length M rfl

private theorem shape0_and_shapeA (N : ℕ) : Shape0At N ∧ ShapeAAt N := by
  induction N using Nat.strong_induction_on with
  | h N hIH =>
    refine ⟨?_, ?_⟩
    · intro R3 S M hVal hLen
      rcases M with _ | ⟨hd, tl⟩
      · exact Or.inl (close_AB_nil R3 ((0, 0) :: S))
      · rcases hd with _ | d
        · exact False.elim hVal
        · rcases d with _ | d
          · apply res0_of_stepPlus (step_AB_run 0 R3 ((0, 0) :: S) tl)
            exact res0_mono ((loop0 hIH R3 S (.run 0 :: tl)).1 0 hVal (by omega)) (by
              simp [pow3]) (le_refl 0)
          · rcases d with _ | d
            · apply res0_of_stepPlus (stepPlus_trans (step_AB_run 1 R3 ((0, 0) :: S) tl)
                (step_ER_run_one R3 ((1, 0) :: S) tl))
              exact res0_mono ((loop0 hIH R3 S tl).2.1 0 hVal (by simp at hLen; omega)) (by
                simp [pow3, val, dVal]) (le_refl 0)
            · exact False.elim hVal
    · intro R3 S M_f hVal hLen
      rcases M_f with _ | ⟨hd, tl⟩
      · exact Or.inl (closes_of_stepPlus (stepPlus_trans (step_AB_run 1 R3 ((0, 0) :: S) [])
          (step_ER_run_one R3 ((1, 0) :: S) [])) (close_BB_nil R3 ((3, 0) :: S)))
      · rcases hd with _ | d
        · exact False.elim hVal
        · rcases d with _ | d
          · rcases tl with _ | ⟨hd2, tl2⟩
            · exact Or.inl (closes_of_stepPlus (stepPlus_trans (step_AB_run 1 R3 ((0,
                0) :: S) [.run 0])
                (stepPlus_trans (step_ER_run_one R3 ((1, 0) :: S) [.run 0])
                  (step_BB_run_zero_to_AB R3 ((3, 0) :: S) [])))
                (close_AB_nil R3 ((5, 0) :: S)))
            · apply resA_of_stepPlus (stepPlus_trans (step_AB_run 1 R3 ((0,
                0) :: S) (.run 0 :: hd2 :: tl2))
                (stepPlus_trans (step_ER_run_one R3 ((1, 0) :: S) (.run 0 :: hd2 :: tl2))
                  (step_BB_run_zero R3 ((3, 0) :: S) (hd2 :: tl2) ⟨hVal, by simp⟩)))
              exact resA_mono ((loopA hIH R3 S (hd2 :: tl2)).1 0 hVal (by
                simp at hLen ⊢; omega)) (by simp [pow3, val, dVal]; omega)
          · rcases d with _ | d
            · apply resA_of_stepPlus (stepPlus_trans (step_AB_run 1 R3 ((0, 0) :: S) (.run 1 :: tl))
                (stepPlus_trans (step_ER_run_one R3 ((1, 0) :: S) (.run 1 :: tl))
                  (step_BB_run_succ 0 R3 ((3, 0) :: S) tl)))
              exact resA_mono (er_run0_even hIH R3 S tl 0 hVal (by simp at hLen ⊢; omega)) (by
                simp [pow3, val, dVal]; omega)
            · exact False.elim hVal


private theorem all_IH (N : ℕ) : IHAt N := fun n _ => shape0_and_shapeA n

private theorem step_AB_peel (R3 S : List (ℕ × ℕ)) (u1_t : List MItem) :
    (cfgAB R3 ((0, 0) :: S) (.run 1 :: .zero :: .run 1 :: .run 0 :: .run 0 :: u1_t)) [target_tm]⊢⁺
    cfgAB R3 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: S) (.run 1 :: u1_t) := by
  have s1 := step_AB_run 1 R3 ((0, 0) :: S) (.zero :: .run 1 :: .run 0 :: .run 0 :: u1_t)
  have s2 := step_ER_run_one R3 ((1, 0) :: S) (.zero :: .run 1 :: .run 0 :: .run 0 :: u1_t)
  have s3 := step_BB_zero_run 1 R3 ((3, 0) :: S) (.run 0 :: .run 0 :: u1_t)
  have s4 := step_DL_add3 1 0 R3 S (.run 2 :: .run 0 :: .run 0 :: u1_t)
  have s5 := step_AB_run 2 R3 ((0, 0) :: (1, 0) :: S) (.run 0 :: .run 0 :: u1_t)
  have s6 := step_ER_run_add2 0 R3 ((1, 0) :: (1, 0) :: S) (.run 0 :: .run 0 :: u1_t)
  have s7 := step_AB_run 0 R3 ((2, 0) :: (1, 0) :: S) (.run 0 :: .run 0 :: u1_t)
  have s8 := step_ER_run_zero_run_zero R3 ((3, 0) :: (1, 0) :: S) (.run 0 :: u1_t)
  have s9 := step_DL_add3 0 0 R3 ((1, 0) :: S) (.run 1 :: .zero :: .run 0 :: u1_t)
  have s10 := step_AB_run 1 R3 ((0, 0) :: (0, 0) :: (1, 0) :: S) (.zero :: .run 0 :: u1_t)
  have s11 := step_ER_run_one R3 ((1, 0) :: (0, 0) :: (1, 0) :: S) (.zero :: .run 0 :: u1_t)
  have s12 := step_BB_zero_run 0 R3 ((3, 0) :: (0, 0) :: (1, 0) :: S) u1_t
  have s13 := step_DL_add3 1 0 R3 ((0, 0) :: (1, 0) :: S) (.run 1 :: u1_t)
  exact stepPlus_trans s1 (stepPlus_trans s2 (stepPlus_trans s3 (stepPlus_trans s4
    (stepPlus_trans s5 (stepPlus_trans s6 (stepPlus_trans s7 (stepPlus_trans s8
    (stepPlus_trans s9 (stepPlus_trans s10 (stepPlus_trans s11 (stepPlus_trans s12 s13)))))))))))

private theorem step_AB_Phi (R3 S : List (ℕ × ℕ)) (u : List MItem) (hu : ValidR0 u) :
    (cfgAB R3 ((0, 0) :: S) (gStep (Phi u))) [target_tm]⊢⁺
    cfgAB R3 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: S) (gStep u) := by
  rcases hu with ⟨hVal, hNe⟩
  rcases u with _ | ⟨hd, tl⟩
  · exact absurd rfl hNe
  · rcases hd with _ | d
    · exact False.elim hVal
    · rcases d with _ | d
      · exact step_AB_peel R3 S (.zero :: tl)
      · rcases d with _ | d
        · exact step_AB_peel R3 S (.run 0 :: tl)
        · exact False.elim hVal

private theorem step_DL_Phi (R3 S : List (ℕ × ℕ)) (u' : List MItem) (hu' : ValidR0 u') :
    (cfgDL R3 (bumpHead ((1, 0) :: (0, 0) :: (1, 0) :: S)) (.run 0 :: u')) [target_tm]⊢⁺
    cfgDL R3 (bumpHead S) (.run 0 :: Phi u') := by
  exact stepPlus_trans (step_DL_two 0 R3 ((0, 0) :: (1, 0) :: S) (.run 0 :: u'))
    (stepPlus_trans (step_DL_Phi_raw 0 R3 S u' hu').2.2.2
      (step_DL_one 0 R3 S (Phi u')))

private def PhiN : ℕ → List MItem → List MItem
  | 0, w => w
  | r + 1, w => Phi (PhiN r w)

private theorem validR0_PhiN (r : ℕ) (w : List MItem) (hw : ValidR0 w) : ValidR0 (PhiN r w) := by
  induction r with
  | zero => exact hw
  | succ r ih => exact (step_DL_Phi_raw 0 [] [] (PhiN r w) ih).1

private theorem PhiN_Phi (r : ℕ) (M : List MItem) : PhiN r (Phi M) = PhiN (r + 1) M := by
  induction r with
  | zero => rfl
  | succ r ih => simp [PhiN, ih]

private def pushPhiStack : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, S => S
  | r + 1, S => pushPhiStack r ((1, 0) :: (0, 0) :: (1, 0) :: S)

private theorem wrap_PhiN_concrete (r : ℕ) (R3 S : List (ℕ × ℕ)) (w : List MItem) (hw : ValidR0 w)
    {P : List MItem → Prop}
    (hInner : Closes (cfgAB R3 ((0, 0) :: pushPhiStack r S) (gStep w)) ∨
      ∃ u', ValidR0 u' ∧ P u' ∧
        ((cfgAB R3 ((0, 0) :: pushPhiStack r S) (gStep w)) [target_tm]⊢⁺
         cfgDL R3 (bumpHead (pushPhiStack r S)) (.run 0 :: u'))) :
    Closes (cfgAB R3 ((0, 0) :: S) (gStep (PhiN r w))) ∨
    ∃ u', ValidR0 u' ∧ P u' ∧
      ((cfgAB R3 ((0, 0) :: S) (gStep (PhiN r w))) [target_tm]⊢⁺
       cfgDL R3 (bumpHead S) (.run 0 :: PhiN r u')) := by
  induction r generalizing S with
  | zero => exact hInner
  | succ r ih =>
    have hPeel := step_AB_Phi R3 S (PhiN r w) (validR0_PhiN r w hw)
    rcases ih ((1, 0) :: (0, 0) :: (1, 0) :: S) hInner with hClose | ⟨u', hu', hP, hStep⟩
    · exact Or.inl (closes_of_stepPlus hPeel hClose)
    · exact Or.inr ⟨u', hu', hP, stepPlus_trans hPeel
        (stepPlus_trans hStep (step_DL_Phi R3 S (PhiN r u') (validR0_PhiN r u' hu')))⟩

private def stage : List MItem → ℕ
  | .run 0 :: .run 1 :: .run 0 :: _ => 3
  | .run 1 :: .zero :: _ => 2
  | .run 0 :: .run 0 :: _ => 1
  | .run 0 :: .run 1 :: .zero :: _ => 1
  | _ => 0

private theorem stage_le_three (w : List MItem) : stage w ≤ 3 := by
  unfold stage
  split <;> omega

private theorem stage_of_startsR1Z (w : List MItem) (h : StartsR1Z w) : stage w = 2 := by
  match w, h with
  | .run 1 :: .zero :: _, _ => rfl

private theorem stage_of_startsR0R1R0 (w : List MItem) (h : StartsR0R1R0 w) : stage w = 3 := by
  match w, h with
  | .run 0 :: .run 1 :: .run 0 :: _, _ => rfl

private theorem stage_run0_cons (M : List MItem) (hM : ValidR0 M) : 1 ≤ stage (.run 0 :: M) := by
  rcases hM with ⟨hVal, hNe⟩
  rcases M with _ | ⟨hd, tl⟩
  · exact absurd rfl hNe
  · rcases hd with _ | d
    · exact False.elim hVal
    · rcases d with _ | d
      · simp [stage]
      · rcases d with _ | d
        · rcases tl with _ | ⟨hd2, tl2⟩
          · exact False.elim hVal
          · rcases hd2 with _ | d2
            · simp [stage]
            · rcases d2 with _ | d2
              · simp [stage]
              · exact False.elim hVal
        · exact False.elim hVal

private def mLen (w : List MItem) : ℕ := w.length + 3 - stage w
private def mVal (w : List MItem) : ℕ := pow3 (3 - stage w) * val w

private theorem measure_dec_stage_lt (w wn : List MItem)
    (hLen : wn.length = w.length + 1) (hVal : val wn < 3 * val w)
    (hStage : stage w < stage wn) :
    mLen wn < mLen w ∨ (mLen wn = mLen w ∧ mVal wn < mVal w) := by
  have hle3 : stage wn ≤ 3 := stage_le_three wn
  by_cases h2 : stage w + 2 ≤ stage wn
  · left
    unfold mLen
    omega
  · right
    have hEqS : stage wn = stage w + 1 := by omega
    refine ⟨by unfold mLen; omega, ?_⟩
    unfold mVal
    have hSub : 3 - stage w = (3 - stage wn) + 1 := by omega
    rw [hSub, pow3_succ_mul]
    have hb := bound_odd (3 - stage wn) (val wn) (3 * val w) hVal
    omega

private theorem measure_dec_stage_three (w M₁ : List MItem)
    (hStage : stage w = 3) (hLen : M₁.length + 3 = w.length)
    (hVal : 27 * val M₁ + 16 ≤ val w) :
    mLen M₁ < mLen w ∨ (mLen M₁ = mLen w ∧ mVal M₁ < mVal w) := by
  have hle3 : stage M₁ ≤ 3 := stage_le_three M₁
  by_cases h1 : 1 ≤ stage M₁
  · left
    unfold mLen
    omega
  · right
    have hS0 : stage M₁ = 0 := by omega
    refine ⟨by unfold mLen; omega, ?_⟩
    unfold mVal
    rw [hStage, hS0]
    simp [pow3]
    omega

private theorem step_AB_gStep_stage (R3 S' : List (ℕ × ℕ)) (w : List MItem) (hw : ValidR0 w) :
    Closes (cfgAB R3 ((0, 0) :: S') (gStep w)) ∨
    (∃ wn, ValidR0 wn ∧ wn.length = w.length + 1 ∧ val wn < 3 * val w ∧ stage w < stage wn ∧
      ((cfgAB R3 ((0, 0) :: S') (gStep w)) [target_tm]⊢⁺ cfgDL R3 (bumpHead S') (.run 0 :: wn))) ∨
    (stage w = 3 ∧ ∃ M₁, ValidR0 M₁ ∧ M₁.length + 3 = w.length ∧ 27 * val M₁ + 16 ≤ val w ∧
      ((cfgAB R3 ((0,
        0) :: S') (gStep w)) [target_tm]⊢⁺ cfgDL R3 (bumpHead S') (.run 0 :: Phi M₁))) := by
  rcases hw with ⟨hVal, hNe⟩
  rcases w with _ | ⟨hd, tl⟩
  · exact absurd rfl hNe
  · rcases hd with _ | d
    · exact False.elim hVal
    · rcases d with _ | d
      · have h12 : (cfgAB R3 ((0, 0) :: S') (.run 1 :: .zero :: tl)) [target_tm]⊢⁺
            cfgBB R3 ((3, 0) :: S') (.zero :: tl) :=
          stepPlus_trans (step_AB_run 1 R3 ((0, 0) :: S') (.zero :: tl))
            (step_ER_run_one R3 ((1, 0) :: S') (.zero :: tl))
        rcases tl with _ | ⟨hd2, tl2⟩
        · exact Or.inl (closes_of_stepPlus h12 (close_BB_zero_nil R3 ((3, 0) :: S')))
        · rcases hd2 with _ | d2
          · exact False.elim hVal
          · rcases d2 with _ | d2
            · have h34 : (cfgAB R3 ((0, 0) :: S') (.run 1 :: .zero :: .run 0 :: tl2)) [target_tm]⊢⁺
                  cfgAB R3 ((0, 0) :: (1, 0) :: S') (.run 1 :: tl2) :=
                stepPlus_trans h12
                  (stepPlus_trans (step_BB_zero_run 0 R3 ((3, 0) :: S') tl2)
                    (step_DL_add3 1 0 R3 S' (.run 1 :: tl2)))
              rcases (shape0_and_shapeA (tl2.length + 1)).2 R3 ((1,
                0) :: S') tl2 hVal rfl with hClose | ⟨out_M, hOut, hLOut, hValOut, hS1Z, hStep5⟩
              · exact Or.inl (closes_of_stepPlus h34 hClose)
              · refine Or.inr (Or.inl ⟨out_M, hOut, by simp; omega, by simp [val, dVal]; omega, ?_,
                  stepPlus_trans h34 (stepPlus_trans hStep5 (step_DL_one 0 R3 S' out_M))⟩)
                rw [stage_of_startsR1Z out_M hS1Z]
                simp [stage]
            · rcases d2 with _ | d2
              · have h34 : (cfgAB R3 ((0,
                  0) :: S') (.run 1 :: .zero :: .run 1 :: tl2)) [target_tm]⊢⁺
                    cfgER R3 ((3, 0) :: (1, 0) :: S') (.run 0 :: tl2) :=
                  stepPlus_trans h12
                    (stepPlus_trans (step_BB_zero_run 1 R3 ((3, 0) :: S') tl2)
                      (stepPlus_trans (step_DL_add3 1 0 R3 S' (.run 2 :: tl2))
                        (stepPlus_trans (step_AB_run 2 R3 ((0, 0) :: (1, 0) :: S') tl2)
                          (stepPlus_trans (step_ER_run_add2 0 R3 ((1, 0) :: (1, 0) :: S') tl2)
                            (step_AB_run 0 R3 ((2, 0) :: (1, 0) :: S') tl2)))))
                rcases tl2 with _ | ⟨hd3, tl3⟩
                · exact False.elim hVal
                · rcases hd3 with _ | d3
                  · have h5 : (cfgAB R3 ((0,
                      0) :: S') (.run 1 :: .zero :: .run 1 :: .zero :: tl3)) [target_tm]⊢⁺
                        cfgAB R3 ((0, 0) :: (3, 0) :: (1, 0) :: S') tl3 :=
                      stepPlus_trans h34 (step_ER_run_zero_zero R3 ((3, 0) :: (1, 0) :: S') tl3)
                    rcases (shape0_and_shapeA tl3.length).1 R3 ((3, 0) :: (1,
                      0) :: S') tl3 hVal rfl with hClose | ⟨M₁, hV1, hL1, hVal1, _, _, hStep6⟩
                    · exact Or.inl (closes_of_stepPlus h5 hClose)
                    · obtain
                        ⟨M₂, hV2, hL2, hVal2,
                          hStep7⟩ := step_DL_even_r0_run 1 0 R3 ((1, 0) :: S') M₁ hV1
                      refine Or.inr (Or.inl
                        ⟨.run 1 :: .zero :: .run 0 :: M₂,
                          ⟨hV2.1, by simp⟩, by simp; omega, ?_, by simp [stage],
                        stepPlus_trans h5 (stepPlus_trans hStep6 (stepPlus_trans hStep7
                          (step_DL_one 0 R3 S' (.run 1 :: .zero :: .run 0 :: M₂))))⟩)
                      simp [val, dVal, pow3] at hVal2 ⊢
                      omega
                  · rcases d3 with _ | d3
                    · have h56 : (cfgAB R3 ((0,
                        0) :: S') (.run 1 :: .zero :: .run 1 :: .run 0 :: tl3)) [target_tm]⊢⁺
                          cfgAB R3 ((0, 0) :: (0, 0) :: (1, 0) :: S') (.run 1 :: .zero :: tl3) :=
                        stepPlus_trans h34
                          (stepPlus_trans (step_ER_run_zero_run_zero R3 ((3, 0) :: (1,
                            0) :: S') tl3)
                            (step_DL_add3 0 0 R3 ((1, 0) :: S') (.run 1 :: .zero :: tl3)))
                      rcases helper_ShapeC (all_IH (tl3.length + 1)) R3 ((0, 0) :: (1,
                        0) :: S') tl3 hVal (Nat.lt_succ_self _) with hClose |
                          ⟨M₁, hV1, hL1, hVal1, hStep7⟩
                      · exact Or.inl (closes_of_stepPlus h56 hClose)
                      · obtain ⟨_, _, _, hStepP⟩ := step_DL_Phi_raw 0 R3 S' M₁ hV1
                        refine Or.inr (Or.inr
                          ⟨rfl, M₁, hV1, by simp; omega, by simp [val, dVal]; omega,
                          stepPlus_trans h56 (stepPlus_trans hStep7 (stepPlus_trans hStepP
                            (step_DL_one 0 R3 S' (Phi M₁))))⟩)
                    · exact False.elim hVal
              · exact False.elim hVal
      · rcases d with _ | d
        · have h123 : (cfgAB R3 ((0, 0) :: S') (.run 1 :: .run 0 :: tl)) [target_tm]⊢⁺
              cfgAB R3 ((5, 0) :: S') tl :=
            stepPlus_trans (step_AB_run 1 R3 ((0, 0) :: S') (.run 0 :: tl))
              (stepPlus_trans (step_ER_run_one R3 ((1, 0) :: S') (.run 0 :: tl))
                (step_BB_run_zero_to_AB R3 ((3, 0) :: S') tl))
          rcases tl with _ | ⟨hd2, tl2⟩
          · exact False.elim hVal
          · rcases hd2 with _ | d2
            · have h4 : (cfgAB R3 ((0, 0) :: S') (.run 1 :: .run 0 :: .zero :: tl2)) [target_tm]⊢⁺
                  cfgBB R3 ((6, 0) :: S') tl2 :=
                stepPlus_trans h123 (step_AB_zero R3 ((5, 0) :: S') tl2)
              rcases tl2 with _ | ⟨hd3, tl3⟩
              · exact Or.inl (closes_of_stepPlus h4 (close_BB_nil R3 ((6, 0) :: S')))
              · rcases hd3 with _ | d3
                · exact False.elim hVal
                · rcases d3 with _ | d3
                  · rcases tl3 with _ | ⟨hd4, tl4⟩
                    · exact Or.inl (closes_of_stepPlus
                        (stepPlus_trans h4 (step_BB_run_zero_to_AB R3 ((6, 0) :: S') []))
                        (close_AB_nil R3 ((8, 0) :: S')))
                    · have h5 : (cfgAB R3 ((0,
                        0) :: S') (.run 1 :: .run 0 :: .zero :: .run 0 :: hd4 :: tl4)) [target_tm]⊢⁺
                          cfgER R3 ((2 * 4 + 1, 0) :: S') (hd4 :: tl4) :=
                        stepPlus_trans h4 (step_BB_run_zero R3 ((6, 0) :: S') (hd4 :: tl4)
                          ⟨hVal, by simp⟩)
                      rcases (loop0 (all_IH (4 + (hd4 :: tl4).length)) R3 S' (hd4 :: tl4)).1 4 hVal
                        rfl with hClose | ⟨M₁, hV1, hL1, hVal1, _, hS, hStep5⟩
                      · exact Or.inl (closes_of_stepPlus h5 hClose)
                      · refine Or.inr (Or.inl
                          ⟨M₁, hV1, by simp at hL1 ⊢; omega, ?_, ?_, stepPlus_trans h5 hStep5⟩)
                        · simp [val, dVal, pow3] at hVal1 ⊢; omega
                        · rw [stage_of_startsR0R1R0 M₁ (hS (by omega))]; simp [stage]
                  · rcases d3 with _ | d3
                    · have h5 : (cfgAB R3 ((0,
                        0) :: S') (.run 1 :: .run 0 :: .zero :: .run 1 :: tl3)) [target_tm]⊢⁺
                          cfgER R3 ((2 * 1 + 6, 0) :: S') (.run 0 :: tl3) :=
                        stepPlus_trans h4 (step_BB_run_succ 0 R3 ((6, 0) :: S') tl3)
                      rcases er_run0_odd (all_IH (1 + 2 + (tl3.length + 1))) R3 S' tl3 1 hVal rfl
                        with hClose | ⟨M₁, hV1, hL1, hVal1, _, hS, hStep5⟩
                      · exact Or.inl (closes_of_stepPlus h5 hClose)
                      · refine Or.inr (Or.inl
                          ⟨M₁, hV1, by simp; omega, ?_, ?_, stepPlus_trans h5 hStep5⟩)
                        · simp [val, dVal, pow3] at hVal1 ⊢; omega
                        · rw [stage_of_startsR0R1R0 M₁ (hS (by omega))]; simp [stage]
                    · exact False.elim hVal
            · rcases d2 with _ | d2
              · have h123' : (cfgAB R3 ((0,
                  0) :: S') (.run 1 :: .run 0 :: .run 0 :: tl2)) [target_tm]⊢⁺
                    cfgER R3 ((6, 0) :: S') (.run 0 :: tl2) :=
                  stepPlus_trans h123 (step_AB_run 0 R3 ((5, 0) :: S') tl2)
                rcases tl2 with _ | ⟨hd3, tl3⟩
                · exact False.elim hVal
                · rcases hd3 with _ | d3
                  · have h4 : (cfgAB R3 ((0,
                      0) :: S') (.run 1 :: .run 0 :: .run 0 :: .zero :: tl3)) [target_tm]⊢⁺
                        cfgAB R3 ((0, 0) :: (6, 0) :: S') tl3 :=
                      stepPlus_trans h123' (step_ER_run_zero_zero R3 ((6, 0) :: S') tl3)
                    rcases (shape0_and_shapeA tl3.length).1 R3 ((6,
                      0) :: S') tl3 hVal rfl with hClose | ⟨M₁, hV1, hL1, hVal1, _, _, hStep5⟩
                    · exact Or.inl (closes_of_stepPlus h4 hClose)
                    · obtain
                        ⟨M₂, hV2, hL2, hVal2, _, hStarts2,
                          hStep6⟩ := step_DL_odd_r0_run 3 0 R3 S' M₁ hV1
                      refine Or.inr (Or.inl ⟨M₂, hV2, by simp; omega, ?_, ?_,
                        stepPlus_trans h4 (stepPlus_trans hStep5 hStep6)⟩)
                      · have hb := bound_odd 4 (val M₁) (val tl3) hVal1
                        simp [val, dVal, pow3] at hVal2 hb ⊢
                        omega
                      · rw [stage_of_startsR0R1R0 M₂ (hStarts2 (Or.inr (Or.inr (by omega))))]
                        simp [stage]
                  · rcases d3 with _ | d3
                    · have h45 : (cfgAB R3 ((0,
                        0) :: S') (.run 1 :: .run 0 :: .run 0 :: .run 0 :: tl3)) [target_tm]⊢⁺
                          cfgAB R3 ((0, 0) :: (3, 0) :: S') (.run 1 :: .zero :: tl3) :=
                        stepPlus_trans h123'
                          (stepPlus_trans (step_ER_run_zero_run_zero R3 ((6, 0) :: S') tl3)
                            (step_DL_add3 3 0 R3 S' (.run 1 :: .zero :: tl3)))
                      rcases helper_ShapeC (all_IH (tl3.length + 1)) R3 ((3,
                        0) :: S') tl3 hVal (Nat.lt_succ_self _) with hClose |
                          ⟨M₁, hV1, hL1, hVal1, hStep6⟩
                      · exact Or.inl (closes_of_stepPlus h45 hClose)
                      · have hStep7 := stepPlus_trans h45
                          (stepPlus_trans hStep6 (step_DL_add3 0 0 R3 S' (.run 1 :: .zero :: .run 0
                            :: M₁)))
                        rcases (shape0_and_shapeA (M₁.length + 3)).1 R3 ((0,
                          0) :: S') (.run 1 :: .zero :: .run 0 :: M₁) hV1.1 rfl with hClose2 |
                            ⟨M₂, hV2, hL2, hVal2, _, _, hStep8⟩
                        · exact Or.inl (closes_of_stepPlus hStep7 hClose2)
                        · have hStage2 := stage_run0_cons M₂ hV2
                          refine Or.inr (Or.inl
                            ⟨.run 0 :: M₂,
                              ⟨hV2.1, by simp⟩, by simp; omega,
                                ?_, show 0 < stage (.run 0 :: M₂) by omega,
                            stepPlus_trans hStep7 (stepPlus_trans hStep8 (step_DL_one 0 R3 S' (.run
                              0 :: M₂)))⟩)
                          simp [val, dVal] at hVal2 ⊢
                          omega
                    · exact False.elim hVal
              · exact False.elim hVal
        · exact False.elim hVal

private theorem step_DL_zero_r0_r0_to_AB (R3 : List (ℕ × ℕ)) (U : List MItem) (hU : ValidR0 U) :
    (cfgDL R3 [(0, 0)] (.run 0 :: .run 0 :: U)) [target_tm]⊢⁺
    cfgAB R3 ((0, 0) :: [(0, 0)]) (gStep U) := by
  have h12 : (cfgDL R3 [(0, 0)] (.run 0 :: .run 0 :: U)) [target_tm]⊢⁺
      cfgER R3 [(3, 0)] (.run 0 :: U) :=
    stepPlus_trans (step_DL_zero 0 R3 [] (.run 0 :: .run 0 :: U))
      (step_BB_run_zero R3 [(0, 0)] (.run 0 :: U) ⟨hU.1, by simp⟩)
  rcases hU with ⟨hVal, hNe⟩
  rcases U with _ | ⟨hd, tl⟩
  · exact absurd rfl hNe
  · rcases hd with _ | d
    · exact False.elim hVal
    · rcases d with _ | d
      · exact stepPlus_trans h12
          (stepPlus_trans (step_ER_run_zero_run_zero R3 [(3, 0)] tl)
            (step_DL_add3 0 0 R3 [] (.run 1 :: .zero :: tl)))
      · rcases d with _ | d
        · exact stepPlus_trans h12
            (stepPlus_trans (step_ER_run_zero_run_succ 0 R3 [(3, 0)] tl)
              (step_DL_add3 0 0 R3 [] (.run 1 :: .run 0 :: tl)))
        · exact False.elim hVal

private theorem step_AB_gStep_PhiN (r : ℕ) (R3 : List (ℕ × ℕ)) (w : List MItem) (hw : ValidR0 w) :
    Closes (cfgAB R3 ((0, 0) :: [(0, 0)]) (gStep (PhiN r w))) ∨
    ∃ r' u, ValidR0 u ∧ (mLen u < mLen w ∨ (mLen u = mLen w ∧ mVal u < mVal w)) ∧
      ((cfgAB R3 ((0, 0) :: [(0, 0)]) (gStep (PhiN r w))) [target_tm]⊢⁺
       cfgDL R3 [(0, 0)] (.run 0 :: .run 0 :: PhiN r' u)) := by
  rcases step_AB_gStep_stage R3 (pushPhiStack r [(0, 0)]) w hw with
    hClose | ⟨wn, hVn, hLn, hValn, hSn, hStepn⟩ | ⟨hS3, M₁, hV1, hL1, hVal1, hStep1⟩
  · rcases wrap_PhiN_concrete r R3 [(0, 0)] w hw (P := fun _ => False) (Or.inl hClose) with hC |
      ⟨_, _, hF, _⟩
    · exact Or.inl hC
    · exact False.elim hF
  · have hWrap := wrap_PhiN_concrete r R3 [(0, 0)] w hw
      (P := fun u => u.length = w.length + 1 ∧ val u < 3 * val w ∧ stage w < stage u)
      (Or.inr ⟨wn, hVn, ⟨hLn, hValn, hSn⟩, hStepn⟩)
    rcases hWrap with hC | ⟨u', hu', ⟨hLu, hValu, hSu⟩, hStep⟩
    · exact Or.inl hC
    · exact Or.inr ⟨r, u', hu', measure_dec_stage_lt w u' hLu hValu hSu,
        stepPlus_trans hStep (step_DL_one 0 R3 [] (.run 0 :: PhiN r u'))⟩
  · have hPhiV : ValidR0 (Phi M₁) := (step_DL_Phi_raw 0 [] [] M₁ hV1).1
    have hWrap := wrap_PhiN_concrete r R3 [(0, 0)] w hw
      (P := fun u => u = Phi M₁)
      (Or.inr ⟨Phi M₁, hPhiV, rfl, hStep1⟩)
    rcases hWrap with hC | ⟨u', _, rfl, hStep⟩
    · exact Or.inl hC
    · rw [PhiN_Phi r M₁] at hStep
      exact Or.inr ⟨r + 1, M₁, hV1, measure_dec_stage_three w M₁ hS3 hL1 hVal1,
        stepPlus_trans hStep (step_DL_one 0 R3 [] (.run 0 :: PhiN (r + 1) M₁))⟩

private theorem close_DL_PhiN_aux (R3 : List (ℕ × ℕ)) (L : ℕ) :
    ∀ V : ℕ, ∀ r : ℕ, ∀ w : List MItem,
      ValidR0 w → mLen w = L → mVal w = V →
      Closes (cfgDL R3 [(0, 0)] (.run 0 :: .run 0 :: PhiN r w)) := by
  induction L using Nat.strong_induction_on with
  | h L ihL =>
    intro V
    induction V using Nat.strong_induction_on with
    | h V ihV =>
      intro r w hw hL hV
      have h1 := step_DL_zero_r0_r0_to_AB R3 (PhiN r w) (validR0_PhiN r w hw)
      rcases step_AB_gStep_PhiN r R3 w hw with hClose | ⟨r', u, hu, hLex, hStep⟩
      · exact closes_of_stepPlus h1 hClose
      · apply closes_of_stepPlus (stepPlus_trans h1 hStep)
        rcases hLex with hLt | ⟨hEqL, hLtV⟩
        · exact ihL (mLen u) (by omega) (mVal u) r' u hu rfl rfl
        · exact ihV (mVal u) (by omega) r' u hu (by omega) rfl

private theorem close_DL_zero_r0_r0 (R3 : List (ℕ × ℕ)) (U : List MItem) (hU : validDFA false U) :
    Closes (cfgDL R3 [(0, 0)] (.run 0 :: .run 0 :: U)) := by
  rcases U with _ | ⟨hd, tl⟩
  · exact closes_of_stepPlus
      (stepPlus_trans (step_DL_zero 0 R3 [] [.run 0, .run 0])
        (step_BB_run_zero R3 [(0, 0)] [.run 0] ⟨by simp [validDFA], by simp⟩))
      (close_ER_run_zero_nil R3 [(3, 0)])
  · exact close_DL_PhiN_aux R3 (mLen (hd :: tl)) (mVal (hd :: tl)) 0 (hd :: tl)
      ⟨hU, by simp⟩ rfl rfl

private theorem step_ER_even (m : ℕ) (R3 S₁ : List (ℕ × ℕ)) (M₂ : List MItem) (hM2 : validDFA false
  M₂) :
    Closes (cfgER R3 ((2 * m + 2, 0) :: S₁) M₂) ∨
    ∃ out_M, ValidR0 out_M ∧
      ((cfgER R3 ((2 * m + 2, 0) :: S₁) M₂) [target_tm]⊢⁺ cfgDL R3 S₁ out_M) := by
  rcases M₂ with _ | ⟨hd, tl⟩
  · exact Or.inl (close_ER_nil (2 * m + 2) 0 R3 S₁)
  · rcases hd with _ | d
    · exact False.elim hM2
    · rcases d with _ | d
      · rcases tl with _ | ⟨hd2, tl2⟩
        · exact Or.inl (close_ER_run_zero_nil R3 ((2 * m + 2, 0) :: S₁))
        · rcases hd2 with _ | d2
          · exact False.elim hM2
          · rcases d2 with _ | d2
            · rcases finish_DL_even (all_IH (m + (tl2.length + 2))) m R3 S₁ (.run 1 :: .zero ::
                tl2) hM2 rfl with hC | ⟨out_M, hO, _, _, _, hS⟩
              · exact Or.inl (closes_of_stepPlus (step_ER_run_zero_run_zero R3 ((2 * m + 2,
                  0) :: S₁) tl2) hC)
              · exact Or.inr
                  ⟨out_M,
                    hO, stepPlus_trans (step_ER_run_zero_run_zero R3 ((2 * m + 2, 0) :: S₁) tl2) hS⟩
            · rcases d2 with _ | d2
              · rcases finish_DL_even (all_IH (m + (tl2.length + 2))) m R3 S₁ (.run 1 :: .run 0 ::
                  tl2) hM2 rfl with hC | ⟨out_M, hO, _, _, _, hS⟩
                · exact Or.inl (closes_of_stepPlus (step_ER_run_zero_run_succ 0 R3 ((2 * m + 2,
                    0) :: S₁) tl2) hC)
                · exact Or.inr
                    ⟨out_M, hO,
                      stepPlus_trans (step_ER_run_zero_run_succ 0 R3 ((2 * m + 2, 0) :: S₁) tl2) hS⟩
              · exact False.elim hM2
      · rcases d with _ | d
        · have h1 := step_ER_run_one R3 ((2 * m + 2, 0) :: S₁) tl
          rcases tl with _ | ⟨hd2, tl2⟩
          · exact False.elim hM2
          · rcases hd2 with _ | d2
            · rcases tl2 with _ | ⟨hd3, tl3⟩
              · exact Or.inl (closes_of_stepPlus h1 (close_BB_zero_nil R3 ((2 * m + 4, 0) :: S₁)))
              · rcases hd3 with _ | d3
                · exact False.elim hM2
                · rcases d3 with _ | d3
                  · have h23 : (cfgER R3 ((2 * m + 2,
                      0) :: S₁) (.run 1 :: .zero :: .run 0 :: tl3)) [target_tm]⊢⁺
                        cfgAB R3 ((0, 0) :: (2 * m + 2, 0) :: S₁) (.run 1 :: tl3) := by
                      have s2 := step_BB_zero_run 0 R3 ((2 * m + 4, 0) :: S₁) tl3
                      have hEq : 2 * m + 4 + 1 = (2 * m + 2) + 3 := by omega
                      simpa [bumpHead,
                        hEq] using stepPlus_trans h1 (stepPlus_trans s2 (step_DL_add3 (2 * m + 2) 0
                          R3 S₁ (.run 1 :: tl3)))
                    rcases (shape0_and_shapeA (tl3.length + 1)).2 R3 ((2 * m + 2,
                      0) :: S₁) tl3 hM2 rfl with hC | ⟨out_M, hO, _, _, _, hS4⟩
                    · exact Or.inl (closes_of_stepPlus h23 hC)
                    · rcases finish_DL_even (all_IH (m + out_M.length)) m R3 S₁ out_M hO.1 rfl with
                        hC2 | ⟨out_M2, hO2, _, _, _, hS5⟩
                      · exact Or.inl (closes_of_stepPlus (stepPlus_trans h23 hS4) hC2)
                      · exact Or.inr ⟨out_M2, hO2, stepPlus_trans h23 (stepPlus_trans hS4 hS5)⟩
                  · rcases d3 with _ | d3
                    · have h23 : (cfgER R3 ((2 * m + 2,
                        0) :: S₁) (.run 1 :: .zero :: .run 1 :: tl3)) [target_tm]⊢⁺
                          cfgAB R3 ((0, 0) :: ((2 * m + 1) + 1, 0) :: S₁) (.run 2 :: tl3) := by
                        have s2 := step_BB_zero_run 1 R3 ((2 * m + 4, 0) :: S₁) tl3
                        have hEq : 2 * m + 4 + 1 = ((2 * m + 1) + 1) + 3 := by omega
                        simpa [bumpHead,
                          hEq] using stepPlus_trans h1 (stepPlus_trans s2 (step_DL_add3 ((2 * m +
                            1) + 1) 0 R3 S₁ (.run 2 :: tl3)))
                      rcases helper_ShapeB (all_IH (tl3.length + 1)) (2 * m + 1) R3 S₁ tl3 hM2
                        (Nat.lt_succ_self _) with hC | ⟨out_M, hO, _, _, hS4⟩
                      · exact Or.inl (closes_of_stepPlus h23 hC)
                      · have hEq2 : (2 * m + 1) + 1 = 2 * m + 2 := by omega
                        rw [hEq2] at hS4
                        rcases finish_DL_even (all_IH (m + out_M.length)) m R3 S₁ out_M hO.1 rfl
                          with hC2 | ⟨out_M2, hO2, _, _, _, hS5⟩
                        · exact Or.inl (closes_of_stepPlus (stepPlus_trans h23 hS4) hC2)
                        · exact Or.inr ⟨out_M2, hO2, stepPlus_trans h23 (stepPlus_trans hS4 hS5)⟩
                    · exact False.elim hM2
            · rcases d2 with _ | d2
              · have h12 : (cfgER R3 ((2 * m + 2, 0) :: S₁) (.run 1 :: .run 0 :: tl2)) [target_tm]⊢⁺
                    cfgAB R3 ((2 * (m + 1) + 4, 0) :: S₁) tl2 := by
                  have s2 := step_BB_run_zero_to_AB R3 ((2 * m + 4, 0) :: S₁) tl2
                  have hEq : 2 * m + 4 + 1 + 1 = 2 * (m + 1) + 4 := by omega
                  simpa [bumpHead, hEq] using stepPlus_trans h1 s2
                rcases (loopA (all_IH ((m + 1) + 1 + tl2.length)) R3 S₁ tl2).2.2 (m + 1) hM2 rfl
                  with hC | ⟨out_M, hO, _, _, _, hS3⟩
                · exact Or.inl (closes_of_stepPlus h12 hC)
                · exact Or.inr ⟨out_M, hO, stepPlus_trans h12 hS3⟩
              · exact False.elim hM2
        · exact False.elim hM2

private theorem close_DL_zero_single (R3 : List (ℕ × ℕ)) (M : List MItem) (hM : ValidR0 M) :
    Closes (cfgDL R3 [(0, 0)] M) := by
  rcases hM with ⟨hVal, hNe⟩
  rcases M with _ | ⟨hd, tl⟩
  · exact absurd rfl hNe
  · rcases hd with _ | d
    · exact False.elim hVal
    · rcases d with _ | d
      · rcases tl with _ | ⟨hd2, tl2⟩
        · exact closes_of_stepPlus
            (stepPlus_trans (step_DL_zero 0 R3 [] [.run 0]) (step_BB_run_zero_to_AB R3 [(0, 0)] []))
            (close_AB_nil R3 [(2, 0)])
        · rcases hd2 with _ | d2
          · exact False.elim hVal
          · rcases d2 with _ | d2
            · exact close_DL_zero_r0_r0 R3 tl2 hVal
            · rcases d2 with _ | d2
              · have h12 : (cfgDL R3 [(0, 0)] (.run 0 :: .run 1 :: tl2)) [target_tm]⊢⁺
                    cfgER R3 ((2 * 1 + 1, 0) :: []) (.run 1 :: tl2) :=
                  stepPlus_trans (step_DL_zero 0 R3 [] (.run 0 :: .run 1 :: tl2))
                    (step_BB_run_zero R3 [(0, 0)] (.run 1 :: tl2) ⟨hVal, by simp⟩)
                rcases (loop0 (all_IH (1 + (tl2.length + 1))) R3 [] (.run 1 :: tl2)).1 1 hVal rfl
                  with hC | ⟨M₁, hV1, _, _, hS0, _, hS3⟩
                · exact closes_of_stepPlus h12 hC
                · have hS0' : StartsR0 M₁ := hS0 (by omega)
                  match M₁, hV1, hS0' with
                  | .run 0 :: U, ⟨hVU, _⟩, _ =>
                    exact closes_of_stepPlus (stepPlus_trans h12 hS3) (close_DL_zero_r0_r0 R3 U hVU)
              · exact False.elim hVal
      · rcases d with _ | d
        · have h12 : (cfgDL R3 [(0, 0)] (.run 1 :: tl)) [target_tm]⊢⁺
              cfgER R3 [(2, 0)] (.run 0 :: tl) :=
            stepPlus_trans (step_DL_zero 0 R3 [] (.run 1 :: tl))
              (step_BB_run_succ 0 R3 [(0, 0)] tl)
          rcases tl with _ | ⟨hd2, tl2⟩
          · exact False.elim hVal
          · rcases hd2 with _ | d2
            · have h3 := stepPlus_trans h12 (step_ER_run_zero_zero R3 [(2, 0)] tl2)
              rcases (shape0_and_shapeA tl2.length).1 R3 [(2, 0)] tl2 hVal rfl with hC |
                ⟨M₁, hV1, _, _, _, _, hS4⟩
              · exact closes_of_stepPlus h3 hC
              · obtain ⟨M₂, hV2, _, _, hS0, _, hS5⟩ := step_DL_odd_r0_run 1 0 R3 [] M₁ hV1
                match M₂, hV2, hS0 with
                | .run 0 :: U, ⟨hVU, _⟩, _ =>
                  exact closes_of_stepPlus (stepPlus_trans h3 (stepPlus_trans hS4 hS5))
                    (close_DL_zero_r0_r0 R3 U hVU)
            · rcases d2 with _ | d2
              · have h34 := stepPlus_trans h12
                  (stepPlus_trans (step_ER_run_zero_run_zero R3 [(2, 0)] tl2)
                    (step_DL_two 0 R3 [] (.run 1 :: .zero :: tl2)))
                exact closes_of_stepPlus_roc h34 (Or.inr (Or.inl (step_DL_nil_isNone R3 (.run 1 ::
                  .zero :: .run 1 :: .zero :: tl2))))
              · exact False.elim hVal
        · exact False.elim hVal

private theorem cfgDL_mod1 (c b : ℕ) (R3 S : List (ℕ × ℕ)) (M : List MItem) :
    cfgDL R3 ((c, b) :: S) M = cfgDL R3 ((c, 0) :: S) M := by
  simp only [cfgDL, encLeft_mod1 c b S, Nat.mod_one]

private theorem bumpHead_length_le (S : List (ℕ × ℕ)) : (bumpHead S).length ≤ S.length + 1 := by
  rcases S with _ | ⟨⟨a, b⟩, S'⟩ <;> simp [bumpHead]

private theorem close_DL_valid (R3 : List (ℕ × ℕ)) (n : ℕ) :
    ∀ S : List (ℕ × ℕ), S.length = n → ∀ M : List MItem, ValidR0 M →
      ReachableOrCloses (cfgDL R3 S M) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hLen M hM
    rcases S with _ | ⟨⟨c, b⟩, S'⟩
    · exact Or.inr (Or.inl (step_DL_nil_isNone R3 M))
    · rw [cfgDL_mod1 c b R3 S' M]
      apply Or.inr ∘ Or.inr
      by_cases hc : c = 0
      · subst hc
        rcases S' with _ | ⟨⟨c', b'⟩, S''⟩
        · exact close_DL_zero_single R3 M hM
        · have h1 := step_DL_zero 0 R3 ((c', b') :: S'') M
          have hBB : cfgBB R3 (bumpHead ((c', b') :: S'')) M = cfgBB R3 ((c' + 1, 0) :: S'') M := by
            simp only [bumpHead, cfgBB, encLeft_mod1 (c' + 1) b' S'', Nat.mod_one]
          rw [hBB] at h1
          rcases hM with ⟨hVal, hNe⟩
          rcases M with _ | ⟨hd, tl⟩
          · exact absurd rfl hNe
          · rcases hd with _ | d
            · exact False.elim hVal
            · rcases d with _ | d
              · rcases tl with _ | ⟨hd2, tl2⟩
                · have h2 := stepPlus_trans h1 (step_BB_run_zero_to_AB R3 ((c' + 1, 0) :: S'') [])
                  exact closes_of_stepPlus h2 (close_AB_nil R3 (bumpHead (bumpHead ((c' + 1,
                    0) :: S''))))
                · have h2 := stepPlus_trans h1 (step_BB_run_zero R3 ((c' + 1,
                    0) :: S'') (hd2 :: tl2) ⟨hVal, by simp⟩)
                  have hEq : c' + 1 + 1 + 1 + 1 = c' + 4 := by omega
                  rw [bumpHead, bumpHead, bumpHead, hEq] at h2
                  rcases Nat.even_or_odd (c' + 4) with ⟨m, hm⟩ | ⟨k, hk⟩
                  · have hm' : c' + 4 = 2 * (m - 1) + 2 := by omega
                    rw [hm'] at h2
                    rcases step_ER_even (m - 1) R3 S'' (hd2 :: tl2) hVal with hC | ⟨out_M, hO, h3⟩
                    · exact closes_of_stepPlus h2 hC
                    · exact closes_of_stepPlus_roc (stepPlus_trans h2 h3)
                        (ih S''.length (by simp at hLen; omega) S'' rfl out_M hO)
                  · rw [hk] at h2
                    rcases (loop0 (all_IH (k + (hd2 :: tl2).length)) R3 S'' (hd2 :: tl2)).1 k hVal
                      rfl with hC | ⟨M₃, hV3, _, _, _, _, h3⟩
                    · exact closes_of_stepPlus h2 hC
                    · have hBLen := bumpHead_length_le S''
                      exact closes_of_stepPlus_roc (stepPlus_trans h2 h3)
                        (ih (bumpHead S'').length (by
                          simp at hLen; omega) (bumpHead S'') rfl (.run 0 :: M₃) ⟨hV3.1, by simp⟩)
              · rcases d with _ | d
                · have h2 := stepPlus_trans h1 (step_BB_run_succ 0 R3 ((c' + 1, 0) :: S'') tl)
                  have hEq : c' + 1 + 1 + 1 = c' + 3 := by omega
                  rw [bumpHead, bumpHead, hEq] at h2
                  rcases tl with _ | ⟨hd2, tl2⟩
                  · exact False.elim hVal
                  · rcases hd2 with _ | d2
                    · have h3 := stepPlus_trans h2 (step_ER_run_zero_zero R3 ((c' + 3,
                        0) :: S'') tl2)
                      rcases (shape0_and_shapeA tl2.length).1 R3 ((c' + 3,
                        0) :: S'') tl2 hVal rfl with hC | ⟨M₁, hV1, _, _, _, _, hS4⟩
                      · exact closes_of_stepPlus h3 hC
                      · exact closes_of_stepPlus_roc (stepPlus_trans h3 hS4)
                          (ih ((c' + 4, 0) :: S'').length (by
                            simp at hLen ⊢; omega) ((c' + 4, 0) :: S'') rfl (.run 0 :: M₁)
                              ⟨hV1.1, by simp⟩)
                    · rcases d2 with _ | d2
                      · have h34 := stepPlus_trans h2
                          (stepPlus_trans (step_ER_run_zero_run_zero R3 ((c' + 3, 0) :: S'') tl2)
                            (step_DL_add3 c' 0 R3 S'' (.run 1 :: .zero :: tl2)))
                        rcases helper_ShapeC (all_IH (tl2.length + 1)) R3 ((c',
                          0) :: S'') tl2 hVal (Nat.lt_succ_self _) with hC | ⟨M₁, hV1, _, _, hS5⟩
                        · exact closes_of_stepPlus h34 hC
                        · exact closes_of_stepPlus_roc (stepPlus_trans h34 hS5)
                            (ih ((c', 0) :: S'').length (by
                              simp at hLen ⊢;
                                omega) ((c', 0) :: S'') rfl (.run 1 :: .zero :: .run 0 :: M₁)
                                  ⟨hV1.1, by simp⟩)
                      · exact False.elim hVal
                · exact False.elim hVal
      · rcases Nat.even_or_odd c with ⟨m, hm⟩ | ⟨k, hk⟩
        · have hm' : c = 2 * (m - 1) + 2 := by omega
          rw [hm']
          rcases finish_DL_even (all_IH ((m - 1) + M.length)) (m - 1) R3 S' M hM.1 rfl with hC |
            ⟨out_M, hO, _, _, _, h1⟩
          · exact hC
          · exact closes_of_stepPlus_roc h1
              (ih S'.length (by simp at hLen; omega) S' rfl out_M hO)
        · rw [hk]
          rcases finish_DL_odd (all_IH (k + M.length)) k R3 S' M hM rfl with hC |
            ⟨M₁, hV1, _, _, _, _, h1⟩
          · exact hC
          · rcases S' with _ | ⟨⟨c', b'⟩, S''⟩
            · exact closes_of_stepPlus h1 (close_DL_zero_single R3 (.run 0 :: M₁) ⟨hV1.1, by simp⟩)
            · exact closes_of_stepPlus_roc h1
                (ih ((c' + 1, b') :: S'').length (by
                  simp at hLen ⊢; omega) ((c' + 1, b') :: S'') rfl (.run 0 :: M₁) ⟨hV1.1, by simp⟩)

private theorem mode_AR_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AR_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_BB_n_n (bumpHead L) [], ?_, Or.inl ⟨.BB_n_n, bumpHead L, [], rfl⟩⟩
    unfold cfg_AR_n_n cfg_BB_n_n
    rw [← encLeft_cons_one L]
    iterate 1 step
    finish
  · rcases L with _ | ⟨⟨a5, b6⟩, L7⟩
    · rcases a1 with _ | a9
      · refine
          ⟨cfg_BB_n_n [(0, 0)] ((0, 0) :: R3), ?_, Or.inl ⟨.BB_n_n, [(0, 0)], (0, 0) :: R3, rfl⟩⟩
        unfold cfg_AR_n_n cfg_BB_n_n
        rw [encRight_mod1 0 b2 R3, Nat.mod_one b2, encRight_d0_s0 R3, encLeft_d0_s0 []]
        iterate 5 step
        finish
      · refine
          ⟨cfg_CB_n_n [(0, 0)] ((a9, 0) :: R3), ?_, Or.inl ⟨.CB_n_n, [(0, 0)], (a9, 0) :: R3, rfl⟩⟩
        unfold cfg_AR_n_n cfg_CB_n_n
        rw [encRight_mod1 (a9 + 1) b2 R3, Nat.mod_one b2, encRight_succ a9 0 R3,
          encRight_run_s0 a9 R3, encLeft_d0_s0 []]
        iterate 2 step
        finish
    · rcases a5 with _ | a10
      · rcases a1 with _ | a11
        · exact closes_of_stepPlus_roc (step_entry_DL b6 b2 L7 R3)
            (close_DL_valid R3 L7.length L7 rfl [.run 1, .zero] ⟨by simp [validDFA], by simp⟩)
        · refine
            ⟨cfg_CB_n_n L7 ((0, 0) :: (a11, 0) :: R3), ?_, Or.inl
              ⟨.CB_n_n, L7, (0, 0) :: (a11, 0) :: R3, rfl⟩⟩
          unfold cfg_AR_n_n cfg_CB_n_n
          rw [encRight_mod1 (a11 + 1) b2 R3, Nat.mod_one b2, encRight_succ a11 0 R3,
            encRight_run_s0 a11 R3, encLeft_mod1 0 b6 L7, Nat.mod_one b6, encLeft_d0_s0 L7,
              encRight_d0_s0 ((a11, 0) :: R3), encRight_run_s0 a11 R3]
          iterate 2 step
          finish
      · rcases a1 with _ | a17
        · refine
            ⟨cfg_AB_n_n ((0, 0) :: (a10, 0) :: L7) R3, ?_, Or.inl
              ⟨.AB_n_n, (0, 0) :: (a10, 0) :: L7, R3, rfl⟩⟩
          unfold cfg_AR_n_n cfg_AB_n_n
          rw [encRight_mod1 0 b2 R3, Nat.mod_one b2, encRight_d0_s0 R3,
            encLeft_mod1 (a10 + 1) b6 L7, Nat.mod_one b6, encLeft_succ a10 0 L7,
              encLeft_run_s0 a10 L7, encLeft_d0_s0 ((a10, 0) :: L7), encLeft_run_s0 a10 L7]
          iterate 5 step
          finish
        · refine
            ⟨cfg_BR_n_n ((a10, 0) :: L7) ((0, 0) :: (a17, 0) :: R3), ?_, Or.inl
              ⟨.BR_n_n, (a10, 0) :: L7, (0, 0) :: (a17, 0) :: R3, rfl⟩⟩
          unfold cfg_AR_n_n cfg_BR_n_n
          rw [encRight_mod1 (a17 + 1) b2 R3, Nat.mod_one b2, encRight_succ a17 0 R3,
            encRight_run_s0 a17 R3, encLeft_mod1 (a10 + 1) b6 L7, Nat.mod_one b6,
              encLeft_succ a10 0 L7, encLeft_run_s0 a10 L7, encRight_d0_s0 ((a17, 0) :: R3),
                encRight_run_s0 a17 R3]
          iterate 1 step
          finish

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | AB_n_n => exact mode_AB_n_n_closed L R
  | AR_n_n => exact mode_AR_n_n_closed L R
  | BB_n_n => exact mode_BB_n_n_closed L R
  | BR_n_n => exact mode_BR_n_n_closed L R
  | CB_n_n => exact mode_CB_n_n_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.AR_n_n, [(0, 0), (3, 0)], [(0, 0), (0, 0)], ?_, by decide, ⟨(3, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_AR_n_n
  rw [encLeft_d0_s0 [(3, 0)], encLeft_succ 2 0 [], encLeft_succ 1 0 [], encLeft_succ 0 0 [],
    encLeft_d0_s0 [], encLeft_nil, encRight_d0_s0 [(0, 0)], encRight_d0_s0 [], encRight_nil]
  execute 24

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
  refine Or.inl ⟨.CB_n_n, .BB_n_n, (0, 0), fun p => (p.1 + 1, p.2), bumpHead, ?_, ?_⟩
  · intro s
    cases s <;> simp [bumpHead]
  · intro z L R
    rcases z with ⟨a, b⟩
    dsimp only [evalStackCfg]
    unfold cfg_CB_n_n cfg_BB_n_n
    rw [encLeft_d0_s0 ((a, b) :: L), encLeft_succ a b L, ← encRight_cons_one R]
    execute 3

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 := by
  rw [encLeft_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod1] at h
    have hb0 : b % 1 = 0 := Nat.mod_one b
    rw [hb0, encLeft_run_s0] at h
    rcases a with _ | a'
    · rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
        simp at h2
      · have h1 := congrArg (fun s => s.tail.tail.head) h
        normalize_at h1
        rw [audit_encLeft_head a' b' L''] at h1; contradiction
    · have h1 := congrArg (fun s => s.tail.head) h
      normalize_at h1
      contradiction

private theorem audit_encRight_head (a b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((a, b) :: R)).head = 1 := by
  rw [encRight_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_mod1] at h
    have hb0 : b % 1 = 0 := Nat.mod_one b
    rw [hb0, encRight_run_s0] at h
    rcases a with _ | a'
    · rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
        simp at h2
      · have h1 := congrArg (fun s => s.tail.tail.head) h
        normalize_at h1
        rw [audit_encRight_head a' b' R''] at h1; contradiction
    · have h1 := congrArg (fun s => s.tail.head) h
      normalize_at h1
      contradiction

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | AB_n_n => exact ⟨A, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | AR_n_n => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | BB_n_n => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | BR_n_n => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | CB_n_n => exact ⟨C, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

private theorem audit_block_encoding :
    ∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ a b L, encLeft ((a, b) :: L) =
        (encLeft L <+ (([(0 : Fin 2)] : List (Fin 2)) ^ (sepL + b % maxSepL))) <+
          (([(1 : Fin 2)] : List (Fin 2)) ^ (strideL * a + offsetL))) ∧
      (∀ d b R, encRight ((d, b) :: R) =
        (([(1 : Fin 2)] : List (Fin 2)) ^ (strideR * d + offsetR)) +>
          ((([(0 : Fin 2)] : List (Fin 2)) ^ (sepR + b % maxSepR)) +> encRight R)) :=
  ⟨1, 1, 1, 1, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.AB_n_n, .AR_n_n, .BB_n_n, .BR_n_n, .CB_n_n], by decide, fun m => by cases m <;> decide⟩

-- ============================================================================
-- Multi-Step Stack Contractions, Non-Halting Closures & Invariant (`ValidStack519`)
-- ============================================================================

private def bumpIter : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | n + 1, L => bumpHead (bumpIter n L)

private theorem bumpIter_zero (L : List (ℕ × ℕ)) : bumpIter 0 L = L := rfl

private theorem bumpIter_succ (n : ℕ) (L : List (ℕ × ℕ)) :
    bumpIter (n + 1) L = bumpHead (bumpIter n L) := rfl

private theorem bumpIter_succ_right (n : ℕ) (L : List (ℕ × ℕ)) :
    bumpIter (n + 1) L = bumpIter n (bumpHead L) := by
  induction n generalizing L with
  | zero => rfl
  | succ k ih => exact congrArg bumpHead (ih L)

private theorem replicate_succ_append {α : Type*} (m : ℕ) (x : α) (xs : List α) :
    List.replicate (m + 1) x ++ xs = List.replicate m x ++ (x :: xs) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (x :: ·) ih

private theorem cfg_D1_zero_step (b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_D1 ((0, b) :: L) R) [target_tm]⊢⁺ cfg_D1 L ((0, 0) :: R) := by
  unfold cfg_D1
  rw [encLeft_mod1 0 b L, Nat.mod_one b, encLeft_d0_s0 L, encRight_d0_s0 R]
  execute 4

private theorem cfg_D1_zero_s0 (L R : List (ℕ × ℕ)) :
    (cfg_D1 ((0, 0) :: L) R) [target_tm]⊢⁺ cfg_D1 L ((0, 0) :: R) :=
  cfg_D1_zero_step 0 L R

private theorem cfg_D1_zero_sweep (m : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_D1 (List.replicate m (0, 0) ++ L) R) [target_tm]⊢*
    cfg_D1 L (List.replicate m (0, 0) ++ R) := by
  induction m generalizing R with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    exact ⟨0, rfl⟩
  | succ m ih =>
    rw [replicate_succ_append m (0, 0) R]
    simp only [List.replicate_succ, List.cons_append]
    exact stepStar_trans
      (stepPlus_stepStar (cfg_D1_zero_s0 (List.replicate m (0, 0) ++ L) R))
      (ih ((0, 0) :: R))

private theorem cfg_D1_zero_sweep_nil (m : ℕ) (R : List (ℕ × ℕ)) :
    (cfg_D1 (List.replicate m (0, 0)) R) [target_tm]⊢⁺
    cfg_BB_n_n [(0, 0)] (List.replicate m (0, 0) ++ R) := by
  have h1 := cfg_D1_zero_sweep m [] R
  rw [List.append_nil] at h1
  have h2 : (cfg_D1 [] (List.replicate m (0, 0) ++ R)) [target_tm]⊢⁺
      cfg_BB_n_n [(0, 0)] (List.replicate m (0, 0) ++ R) := by
    unfold cfg_D1 cfg_BB_n_n
    rw [encLeft_d0_s0 []]
    execute 2
  exact stepStar_stepPlus_stepPlus h1 h2

private theorem cfg_D1_zero_sweep_succ (m a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_D1 (List.replicate m (0, 0) ++ ((a + 1, b) :: L)) R) [target_tm]⊢⁺
    cfg_AR_n_n ((a, 0) :: L) ((0, 0) :: (List.replicate m (0, 0) ++ R)) := by
  have h1 := cfg_D1_zero_sweep m ((a + 1, b) :: L) R
  have h2 : (cfg_D1 ((a + 1, b) :: L) (List.replicate m (0, 0) ++ R)) [target_tm]⊢⁺
      cfg_AR_n_n ((a, 0) :: L) ((0, 0) :: (List.replicate m (0, 0) ++ R)) := by
    unfold cfg_D1 cfg_AR_n_n
    rw [encLeft_mod1 (a + 1) b L, Nat.mod_one b, encLeft_succ a 0 L, encLeft_run_s0 a L,
        encRight_d0_s0 (List.replicate m (0, 0) ++ R)]
    execute 1
  exact stepStar_stepPlus_stepPlus h1 h2

private def pushRun1Zero : ℕ → List MItem → List MItem
  | 0, M => M
  | k + 1, M => .run 1 :: .zero :: pushRun1Zero k M

private theorem pushRun1Zero_succ_right (m : ℕ) (M : List MItem) :
    pushRun1Zero (m + 1) M = pushRun1Zero m (.run 1 :: .zero :: M) := by
  induction m generalizing M with
  | zero => rfl
  | succ k ih => exact congrArg (fun xs => .run 1 :: .zero :: xs) (ih M)

private theorem step_DL_two_sweep (m : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgDL R3 (List.replicate m (2, 0) ++ L) M) [target_tm]⊢*
    cfgDL R3 L (pushRun1Zero m M) := by
  induction m generalizing M with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, pushRun1Zero]
    exact ⟨0, rfl⟩
  | succ m ih =>
    rw [pushRun1Zero_succ_right m M]
    simp only [List.replicate_succ, List.cons_append]
    exact stepStar_trans
      (stepPlus_stepStar (step_DL_two 0 R3 (List.replicate m (2, 0) ++ L) M))
      (ih (.run 1 :: .zero :: M))

private theorem step_AB_ER_peel2 (d : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgAB R3 L (.run (d + 2) :: M)) [target_tm]⊢⁺
    cfgAB R3 (bumpHead (bumpHead L)) (.run d :: M) :=
  stepPlus_trans (step_AB_run (d + 2) R3 L M) (step_ER_run_add2 d R3 (bumpHead L) M)

private theorem step_AB_ER_peel2_loop (m d : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) :
    (cfgAB R3 L (.run (d + 2 * m) :: M)) [target_tm]⊢*
    cfgAB R3 (bumpIter (2 * m) L) (.run d :: M) := by
  induction m generalizing d L with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, bumpIter_zero]
    exact ⟨0, rfl⟩
  | succ m ih =>
    have hd : d + 2 * (m + 1) = (d + 2 * m) + 2 := by omega
    have hb : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [hd, hb, bumpIter_succ_right (2 * m + 1) L, bumpIter_succ_right (2 * m) (bumpHead L)]
    exact stepStar_trans
      (stepPlus_stepStar (step_AB_ER_peel2 (d + 2 * m) R3 L M))
      (ih d (bumpHead (bumpHead L)))

private theorem cfg_ER_nonempty_nonhalting (a b : ℕ) (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ER_n_n ((a, b) :: L) R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_AB_n_n ((a, b) :: L) [], ?_, ⟨.AB_n_n, (a, b) :: L, [], rfl⟩⟩
    unfold cfg_ER_n_n cfg_AB_n_n
    rw [encLeft_mod1 a b L, Nat.mod_one b, encLeft_run_s0 a L]
    execute 4
  · rcases a1 with _ | a5
    · rcases R3 with _ | ⟨⟨a6, b7⟩, R8⟩
      · refine
          ⟨cfg_AB_n_n ((0, 0) :: (a, b) :: L) [], ?_, ⟨.AB_n_n, (0, 0) :: (a, b) :: L, [], rfl⟩⟩
        unfold cfg_ER_n_n cfg_AB_n_n
        rw [encRight_mod1 0 b2 [], Nat.mod_one b2, encRight_d0_s0 [], encLeft_d0_s0 ((a, b) :: L)]
        execute 2
      · refine
          ⟨cfg_AR_n_n ((0, 0) :: (a, b) :: L) ((a6, 0) :: R8), ?_,
            ⟨.AR_n_n, (0, 0) :: (a, b) :: L, (a6, 0) :: R8, rfl⟩⟩
        unfold cfg_ER_n_n cfg_AR_n_n
        rw [encRight_mod1 0 b2 ((a6, b7) :: R8), Nat.mod_one b2, encRight_d0_s0 ((a6, b7) :: R8),
            encRight_mod1 a6 b7 R8, Nat.mod_one b7, encRight_run_s0 a6 R8,
              encLeft_d0_s0 ((a, b) :: L)]
        execute 2
    · rcases a5 with _ | a10
      · refine
          ⟨cfg_BB_n_n (bumpHead (bumpHead ((a, b) :: L))) R3, ?_,
            ⟨.BB_n_n, bumpHead (bumpHead ((a, b) :: L)), R3, rfl⟩⟩
        unfold cfg_ER_n_n cfg_BB_n_n
        rw [encRight_mod1 ((0) + 1) b2 R3, Nat.mod_one b2, encRight_d1_s0 R3,
            ← encLeft_cons_one (bumpHead ((a, b) :: L)), ← encLeft_cons_one ((a, b) :: L)]
        execute 4
      · refine
          ⟨cfg_AB_n_n (bumpHead ((a, b) :: L)) ((a10, 0) :: R3), ?_,
            ⟨.AB_n_n, bumpHead ((a, b) :: L), (a10, 0) :: R3, rfl⟩⟩
        unfold cfg_ER_n_n cfg_AB_n_n
        rw [encRight_mod1 ((a10 + 1) + 1) b2 R3, Nat.mod_one b2, encRight_succ (a10 + 1) 0 R3,
            encRight_succ a10 0 R3, encRight_run_s0 a10 R3, ← encLeft_cons_one ((a, b) :: L)]
        execute 3

private theorem cfg_ER_bumpHead_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ER_n_n (bumpHead L) R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact cfg_ER_nonempty_nonhalting 0 0 [] R
  · exact cfg_ER_nonempty_nonhalting (a + 1) b L' R

private theorem mode_AB_n_n_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AB_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_BB_n_n (bumpHead L) [], ?_, ⟨.BB_n_n, bumpHead L, [], rfl⟩⟩
    unfold cfg_AB_n_n cfg_BB_n_n
    rw [← encLeft_cons_one L]
    execute 1
  · refine ⟨cfg_BR_n_n (bumpHead L) ((a1, 0) :: R3), ?_, ⟨.BR_n_n, bumpHead L, (a1, 0) :: R3, rfl⟩⟩
    unfold cfg_AB_n_n cfg_BR_n_n
    rw [encRight_mod1 a1 b2 R3, Nat.mod_one b2, encRight_run_s0 a1 R3, ← encLeft_cons_one L]
    execute 1

private theorem mode_BB_n_n_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BB_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_CB_n_n (bumpHead L) [], ?_, ⟨.CB_n_n, bumpHead L, [], rfl⟩⟩
    unfold cfg_BB_n_n cfg_CB_n_n
    rw [← encLeft_cons_one L]
    execute 1
  · rcases a1 with _ | a5
    · refine ⟨cfg_AB_n_n (bumpHead (bumpHead L)) R3, ?_, ⟨.AB_n_n, bumpHead (bumpHead L), R3, rfl⟩⟩
      unfold cfg_BB_n_n cfg_AB_n_n
      rw [encRight_mod1 0 b2 R3, Nat.mod_one b2, encRight_d0_s0 R3, ← encLeft_cons_one (bumpHead L),
        ← encLeft_cons_one L]
      execute 6
    · have hstep : (cfg_BB_n_n L ((a5 + 1, b2) :: R3)) [target_tm]⊢⁺
          cfg_ER_n_n (bumpHead (bumpHead L)) ((a5, 0) :: R3) := by
        unfold cfg_BB_n_n cfg_ER_n_n
        rw [encRight_mod1 (a5 + 1) b2 R3, Nat.mod_one b2, encRight_succ a5 0 R3,
          encRight_run_s0 a5 R3,
            ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
        execute 2
      obtain ⟨cfg', hplus, hsys⟩ := cfg_ER_bumpHead_nonhalting (bumpHead L) ((a5, 0) :: R3)
      exact ⟨cfg', stepPlus_trans hstep hplus, hsys⟩

private theorem mode_BR_n_n_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_CB_n_n (bumpHead L) [], ?_, ⟨.CB_n_n, bumpHead L, [], rfl⟩⟩
    unfold cfg_BR_n_n cfg_CB_n_n
    rw [← encLeft_cons_one L]
    execute 1
  · rcases L with _ | ⟨⟨a5, b6⟩, L7⟩
    · refine ⟨cfg_CB_n_n [] ((a1, 0) :: R3), ?_, ⟨.CB_n_n, [], (a1, 0) :: R3, rfl⟩⟩
      unfold cfg_BR_n_n cfg_CB_n_n
      rw [encRight_mod1 a1 b2 R3, Nat.mod_one b2, encRight_run_s0 a1 R3]
      execute 1
    · have hstep : (cfg_BR_n_n ((a5, b6) :: L7) ((a1, b2) :: R3)) [target_tm]⊢⁺
          cfg_ER_n_n ((a5, 0) :: L7) ((a1, 0) :: R3) := by
        unfold cfg_BR_n_n cfg_ER_n_n
        rw [encRight_mod1 a1 b2 R3, Nat.mod_one b2, encRight_run_s0 a1 R3,
            encLeft_mod1 a5 b6 L7, Nat.mod_one b6, encLeft_run_s0 a5 L7]
        execute 2
      obtain ⟨cfg', hplus, hsys⟩ := cfg_ER_nonempty_nonhalting a5 0 L7 ((a1, 0) :: R3)
      exact ⟨cfg', stepPlus_trans hstep hplus, hsys⟩

private theorem cfg_D1_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_D1 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  induction L generalizing R with
  | nil =>
    refine ⟨cfg_BB_n_n [(0, 0)] R, ?_, ⟨.BB_n_n, [(0, 0)], R, rfl⟩⟩
    unfold cfg_D1 cfg_BB_n_n
    rw [encLeft_d0_s0 []]
    execute 2
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    rcases a with _ | a'
    · obtain ⟨cfg', hplus, hsys⟩ := ih ((0, 0) :: R)
      exact ⟨cfg', stepPlus_trans (cfg_D1_zero_step b L' R) hplus, hsys⟩
    · refine
        ⟨cfg_AR_n_n ((a', 0) :: L') ((0, 0) :: R), ?_, ⟨.AR_n_n, (a', 0) :: L', (0, 0) :: R, rfl⟩⟩
      unfold cfg_D1 cfg_AR_n_n
      rw [encLeft_mod1 (a' + 1) b L', Nat.mod_one b, encLeft_succ a' 0 L', encLeft_run_s0 a' L',
        encRight_d0_s0 R]
      execute 1

private theorem mode_CB_n_n_nonempty_nonhalting (a1 b2 : ℕ) (L3 R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CB_n_n ((a1, b2) :: L3) R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases a1 with _ | a5
  · refine ⟨cfg_BB_n_n (bumpHead L3) (bumpHead R), ?_, ⟨.BB_n_n, bumpHead L3, bumpHead R, rfl⟩⟩
    unfold cfg_CB_n_n cfg_BB_n_n
    rw [encLeft_mod1 0 b2 L3, Nat.mod_one b2, encLeft_d0_s0 L3, ← encLeft_cons_one L3,
      ← encRight_cons_one R]
    execute 3
  · rcases a5 with _ | a6
    · have hstep : (cfg_CB_n_n ((1, b2) :: L3) R) [target_tm]⊢⁺ cfg_D1 L3 ((0,
        0) :: bumpHead R) := by
        unfold cfg_CB_n_n cfg_D1
        rw [encLeft_mod1 1 b2 L3, Nat.mod_one b2, encLeft_d1_s0 L3, encRight_d0_s0 (bumpHead R),
          ← encRight_cons_one R]
        execute 5
      obtain ⟨cfg', hplus, hsys⟩ := cfg_D1_nonhalting L3 ((0, 0) :: bumpHead R)
      exact ⟨cfg', stepPlus_trans hstep hplus, hsys⟩
    · refine
        ⟨cfg_AR_n_n ((a6, 0) :: L3) ((0, 0) :: bumpHead R), ?_,
          ⟨.AR_n_n, (a6, 0) :: L3, (0, 0) :: bumpHead R, rfl⟩⟩
      unfold cfg_CB_n_n cfg_AR_n_n
      rw [encLeft_mod1 ((a6 + 1) + 1) b2 L3, Nat.mod_one b2, encLeft_succ (a6 + 1) 0 L3,
          encLeft_succ a6 0 L3, encLeft_run_s0 a6 L3, encRight_d0_s0 (bumpHead R),
            ← encRight_cons_one R]
      execute 2

private def normStack : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, _) :: S => (a, 0) :: normStack S

private theorem normStack_snd_zero (S : List (ℕ × ℕ)) :
    ∀ p ∈ normStack S, p.2 = 0 := by
  induction S with
  | nil => intro p hp; cases hp
  | cons q S' ih =>
    rcases q with ⟨a, b⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · rfl
    · exact ih p hp'

private theorem encLeft_normStack (L : List (ℕ × ℕ)) :
    encLeft (normStack L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    rw [normStack, encLeft_mod1 a b L', Nat.mod_one b, encLeft_cons, encLeft_cons, ih]

private theorem encRight_normStack (R : List (ℕ × ℕ)) :
    encRight (normStack R) = encRight R := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    rw [normStack, encRight_mod1 d b R', Nat.mod_one b, encRight_cons, encRight_cons, ih]

private theorem evalStackCfg_normStack (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m (normStack L) (normStack R) = evalStackCfg m L R := by
  cases m <;> simp only [evalStackCfg, cfg_AB_n_n, cfg_AR_n_n, cfg_BB_n_n, cfg_BR_n_n,
    cfg_CB_n_n, encLeft_normStack, encRight_normStack]

/-- Canonical zero-separator stack invariant for `IsInStackSystem`. -/
private def ValidStack519 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, (∀ p ∈ L, p.2 = 0) ∧ (∀ p ∈ R, p.2 = 0) ∧ cfg = evalStackCfg m L R

private theorem validStack519_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack519 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, _, _, rfl⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_to_validStack519 (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem
  cfg) :
    ValidStack519 cfg := by
  rcases h with ⟨m, L, R, rfl⟩
  exact ⟨m, normStack L, normStack R, normStack_snd_zero L, normStack_snd_zero R,
    (evalStackCfg_normStack m L R).symm⟩

private theorem init_reaches_validStack519 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack519 cfg₀ := by
  obtain ⟨m_g, L_g, R_g, hstep, _, _⟩ := init_reaches_stack_system
  exact ⟨evalStackCfg m_g L_g R_g, hstep,
    isInStackSystem_to_validStack519 (evalStackCfg m_g L_g R_g) ⟨m_g, L_g, R_g, rfl⟩⟩

private theorem validStack519_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack519 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack519 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hstep, hsys | hhalt⟩ := stack_system_closed cfg (validStack519_subset cfg h)
  · exact ⟨cfg', hstep, Or.inl (isInStackSystem_to_validStack519 cfg' hsys)⟩
  · exact ⟨cfg', hstep, Or.inr hhalt⟩

-- ============================================================================
-- Safe Boundary Non-Halting Closures & Halting Preimage Theorems (`ValidStack519`)
-- ============================================================================

private theorem mode_AR_n_n_nil_right_nonhalting (L : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AR_n_n L []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨cfg_BB_n_n (bumpHead L) [], ?_, ⟨.BB_n_n, bumpHead L, [], rfl⟩⟩
  unfold cfg_AR_n_n cfg_BB_n_n
  rw [← encLeft_cons_one L]
  execute 1

private theorem mode_AR_n_n_nil_left_nonhalting (R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AR_n_n [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · exact mode_AR_n_n_nil_right_nonhalting []
  · rcases a1 with _ | a9
    · refine ⟨cfg_BB_n_n [(0, 0)] ((0, 0) :: R3), ?_, ⟨.BB_n_n, [(0, 0)], (0, 0) :: R3, rfl⟩⟩
      unfold cfg_AR_n_n cfg_BB_n_n
      rw [encRight_mod1 0 b2 R3, Nat.mod_one b2, encRight_d0_s0 R3, encLeft_d0_s0 []]
      execute 5
    · refine ⟨cfg_CB_n_n [(0, 0)] ((a9, 0) :: R3), ?_, ⟨.CB_n_n, [(0, 0)], (a9, 0) :: R3, rfl⟩⟩
      unfold cfg_AR_n_n cfg_CB_n_n
      rw [encRight_mod1 (a9 + 1) b2 R3, Nat.mod_one b2, encRight_succ a9 0 R3,
        encRight_run_s0 a9 R3, encLeft_d0_s0 []]
      execute 2

private theorem mode_AR_n_n_succ_left_nonhalting (a10 b6 : ℕ) (L7 R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AR_n_n ((a10 + 1, b6) :: L7) R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · exact mode_AR_n_n_nil_right_nonhalting ((a10 + 1, b6) :: L7)
  · rcases a1 with _ | a17
    · refine
        ⟨cfg_AB_n_n ((0, 0) :: (a10, 0) :: L7) R3, ?_, ⟨.AB_n_n, (0, 0) :: (a10, 0) :: L7, R3, rfl⟩⟩
      unfold cfg_AR_n_n cfg_AB_n_n
      rw [encRight_mod1 0 b2 R3, Nat.mod_one b2, encRight_d0_s0 R3,
          encLeft_mod1 (a10 + 1) b6 L7, Nat.mod_one b6, encLeft_succ a10 0 L7,
            encLeft_run_s0 a10 L7,
          encLeft_d0_s0 ((a10, 0) :: L7), encLeft_run_s0 a10 L7]
      execute 5
    · refine
        ⟨cfg_BR_n_n ((a10, 0) :: L7) ((0, 0) :: (a17, 0) :: R3), ?_,
          ⟨.BR_n_n, (a10, 0) :: L7, (0, 0) :: (a17, 0) :: R3, rfl⟩⟩
      unfold cfg_AR_n_n cfg_BR_n_n
      rw [encRight_mod1 (a17 + 1) b2 R3, Nat.mod_one b2, encRight_succ a17 0 R3,
        encRight_run_s0 a17 R3,
          encLeft_mod1 (a10 + 1) b6 L7, Nat.mod_one b6, encLeft_succ a10 0 L7,
            encLeft_run_s0 a10 L7,
          encRight_d0_s0 ((a17, 0) :: R3), encRight_run_s0 a17 R3]
      execute 1

private theorem mode_AR_n_n_succ_right_nonhalting (a11 b2 : ℕ) (L R3 : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AR_n_n L ((a11 + 1, b2) :: R3)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨_ | a10, b6⟩, L7⟩
  · exact mode_AR_n_n_nil_left_nonhalting ((a11 + 1, b2) :: R3)
  · refine
      ⟨cfg_CB_n_n L7 ((0, 0) :: (a11, 0) :: R3), ?_, ⟨.CB_n_n, L7, (0, 0) :: (a11, 0) :: R3, rfl⟩⟩
    unfold cfg_AR_n_n cfg_CB_n_n
    rw [encRight_mod1 (a11 + 1) b2 R3, Nat.mod_one b2, encRight_succ a11 0 R3,
      encRight_run_s0 a11 R3,
        encLeft_mod1 0 b6 L7, Nat.mod_one b6, encLeft_d0_s0 L7,
        encRight_d0_s0 ((a11, 0) :: R3), encRight_run_s0 a11 R3]
    execute 2
  · exact mode_AR_n_n_succ_left_nonhalting a10 b6 L7 ((a11 + 1, b2) :: R3)

/-- Explicit halting `ValidStack519` family in Mode `CB_n_n` when `L = []`. -/
private theorem validStack519_halt_CB_nil (R : List (ℕ × ℕ)) :
    ValidStack519 (cfg_CB_n_n [] R) ∧
    ∃ cfg_halt, ((cfg_CB_n_n [] R) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone := by
  refine ⟨isInStackSystem_to_validStack519 _ ⟨.CB_n_n, [], R, rfl⟩,
    ⟨⟨some D, ⟨0, default, Turing.ListBlank.cons (1 : Fin 2) (encRight R)⟩⟩, ?_, rfl⟩⟩
  unfold cfg_CB_n_n
  execute 1

/-- Multi-step halting preimage in `ValidStack519`: `cfg_BR_n_n [] ((a, 0) :: R)` steps to
 `cfg_CB_n_n [] ((a, 0) :: R)` and halts. -/
private theorem validStack519_halt_BR_nil_cons (a : ℕ) (R : List (ℕ × ℕ)) :
    ValidStack519 (cfg_BR_n_n [] ((a, 0) :: R)) ∧
    ∃ cfg_halt, ((cfg_BR_n_n [] ((a, 0) :: R)) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  have h1 : (cfg_BR_n_n [] ((a, 0) :: R)) [target_tm]⊢⁺ cfg_CB_n_n [] ((a, 0) :: R) := by
    unfold cfg_BR_n_n cfg_CB_n_n
    rw [encRight_run_s0 a R]
    execute 1
  obtain ⟨_, cfg_halt, h2, hnone⟩ := validStack519_halt_CB_nil ((a, 0) :: R)
  exact ⟨isInStackSystem_to_validStack519 _ ⟨.BR_n_n, [], (a, 0) :: R, rfl⟩,
    cfg_halt, stepPlus_trans h1 h2, hnone⟩

/-- Multi-step halting preimage in `ValidStack519`: `cfg_AR_n_n [(0, 0)] ((0, 0) :: R3)` enters
 the inner `DL` transducer at `L7 = []` (`cfgDL R3 [] [.run 1, .zero]`) and halts. -/
private theorem validStack519_halt_AR_zero_zero_nil (R3 : List (ℕ × ℕ)) :
    ValidStack519 (cfg_AR_n_n [(0, 0)] ((0, 0) :: R3)) ∧
    ∃ cfg_halt, ((cfg_AR_n_n [(0, 0)] ((0, 0) :: R3)) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone :=
  ⟨isInStackSystem_to_validStack519 _ ⟨.AR_n_n, [(0, 0)], (0, 0) :: R3, rfl⟩,
    cfgDL R3 [] [.run 1, .zero], step_entry_DL 0 0 [] R3, step_DL_nil_isNone R3 [.run 1, .zero]⟩

/-- Multi-step halting preimage in `ValidStack519`: for any `m : ℕ`,
 `cfg_AR_n_n ((0, 0) :: List.replicate m (2, 0)) ((0, 0) :: R3)` sweeps `m` blocks of `(2, 0)`
 in `cfgDL` to `cfgDL R3 [] (pushRun1Zero m [.run 1, .zero])` and halts. -/
private theorem validStack519_halt_AR_two_sweep (m : ℕ) (R3 : List (ℕ × ℕ)) :
    ValidStack519 (cfg_AR_n_n ((0, 0) :: List.replicate m (2, 0)) ((0, 0) :: R3)) ∧
    ∃ cfg_halt,
      ((cfg_AR_n_n ((0, 0) :: List.replicate m (2, 0)) ((0, 0) :: R3)) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  have h1 := step_entry_DL 0 0 (List.replicate m (2, 0)) R3
  have h2 := step_DL_two_sweep m R3 [] [.run 1, .zero]
  rw [List.append_nil] at h2
  exact
    ⟨isInStackSystem_to_validStack519 _
      ⟨.AR_n_n, (0, 0) :: List.replicate m (2, 0), (0, 0) :: R3, rfl⟩,
    cfgDL R3 [] (pushRun1Zero m [.run 1, .zero]),
    stepPlus_stepStar_stepPlus h1 h2,
    step_DL_nil_isNone R3 (pushRun1Zero m [.run 1, .zero])⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  ⟨StackMode, (1 : Fin 2), (0 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB0LB_1RC1LC_1LD1RE_HHH0LA_1LE0RF_1RA0LF
