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
# Busy Beaver Holdout `1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB`

Formal `HasStackReduction` proof for `1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB`,
a 3-mode (`AL`, `BR`, `DR`) asymmetric `(2, 1)`-separator pair-stack (`dSym = 1, sSym = 0`)
with inductive multi-block walk contractions (`walkL_AL_zeros`, `walkR_DR_zeros`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RFHHH_1LA0LB

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => none
  | 5, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.left)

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
@[simp] private theorem init_nil : (init ([] : List (Fin 2))) =
  ⟨some A, ⟨0, default, default⟩⟩ := rfl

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

private theorem encLeft_cons_simp (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (1 : Fin 2) >> ((encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([1] : List (Fin 2)) ^ a)) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm a 1, list_pow_add, listblank_append_right_assoc]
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

private theorem encRight_three (R : List (ℕ × ℕ)) :
    encRight ((3,
      0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        encRight R := rfl

private theorem encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (1 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_cons_simp (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
        ((([0] : List (Fin 2)) ^ 1) +> encRight R)) := by
  simp only [encRight_cons, Nat.one_mul, Nat.mod_one, Nat.add_zero]
  rw [Nat.add_comm d 1, list_pow_add, listblank_append_right_assoc]
  rfl

private def push01 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (a, b) :: L => (0, 1) :: (a, b) :: L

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

private theorem encLeft_push01 (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L = encLeft (push01 L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [push01]
  · rfl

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

-- ============================================================================
-- Local Prefix Encoding `encP`
-- ============================================================================

private def encP : List (ℕ × ℕ) → List (ℕ × ℕ) → ListBlank (Fin 2)
  | [], R_bot => encRight R_bot
  | (d, s) :: P, R_bot =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
      ((([0] : List (Fin 2)) ^ (1 + s)) +> encP P R_bot)

@[simp] private theorem encP_nil (R_bot : List (ℕ × ℕ)) : encP [] R_bot = encRight R_bot := rfl
@[simp] private theorem encP_cons (d s : ℕ) (P R_bot : List (ℕ × ℕ)) :
    encP ((d,
      s) :: P) R_bot = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + s)) +> encP P R_bot) := rfl

private theorem encP_zero_zero (P R_bot : List (ℕ × ℕ)) :
    encP ((0, 0) :: P) R_bot = (1 : Fin 2) >> (0 : Fin 2) >> encP P R_bot := rfl

private theorem encP_zero_one (P R_bot : List (ℕ × ℕ)) :
    encP ((0, 1) :: P) R_bot = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encP P R_bot := rfl

private theorem encP_zero_two (P R_bot : List (ℕ × ℕ)) :
    encP ((0,
      2) :: P) R_bot = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encP P R_bot :=
        rfl

private theorem encP_one_zero (P R_bot : List (ℕ × ℕ)) :
    encP ((1, 0) :: P) R_bot = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encP P R_bot := rfl

private theorem encP_one_one (P R_bot : List (ℕ × ℕ)) :
    encP ((1,
      1) :: P) R_bot = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encP P R_bot :=
        rfl

private theorem encP_two_zero (P R_bot : List (ℕ × ℕ)) :
    encP ((2,
      0) :: P) R_bot = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encP P R_bot :=
        rfl

private theorem encP_succ_d (d s : ℕ) (P R_bot : List (ℕ × ℕ)) :
    encP ((d + 1, s) :: P) R_bot = (1 : Fin 2) >> encP ((d, s) :: P) R_bot := by
  simp only [encP_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encP_cons_simp (d s : ℕ) (P R_bot : List (ℕ × ℕ)) :
    encP ((d,
      s) :: P) R_bot = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
        ((([0] : List (Fin 2)) ^ (1 + s)) +> encP P R_bot)) := by
  simp only [encP_cons, Nat.one_mul]
  rw [Nat.add_comm d 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encP_zero_s (s : ℕ) (P R_bot : List (ℕ × ℕ)) :
    encP ((0,
      s) :: P) R_bot = (1 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ s) +> encP P R_bot) :=
        by
  simp only [encP_cons, Nat.one_mul, Nat.zero_add]
  rw [list_pow_add, listblank_append_right_assoc]
  simp

private theorem encP_zero_succ_s (s : ℕ) (P R_bot : List (ℕ × ℕ)) :
    encP ((0,
      s + 1) :: P) R_bot = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ s)
        +> encP P R_bot) := by
  simp only [encP_cons, Nat.one_mul, Nat.zero_add]
  rw [show 1 + (s + 1) = 2 + s by omega, list_pow_add, listblank_append_right_assoc]
  simp

private theorem encP_zero_succ2_s (s : ℕ) (P R_bot : List (ℕ × ℕ)) :
    encP ((0,
      s + 2) :: P) R_bot = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([0] :
        List (Fin 2)) ^ s) +> encP P R_bot) := by
  simp only [encP_cons, Nat.one_mul, Nat.zero_add]
  rw [show 1 + (s + 2) = 3 + s by omega, list_pow_add, listblank_append_right_assoc]
  simp

private theorem encP_one_s (s : ℕ) (P R_bot : List (ℕ × ℕ)) :
    encP ((1,
      s) :: P) R_bot = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ s) +>
        encP P R_bot) := by
  simp only [encP_cons, Nat.one_mul]
  rw [show (1 + 1 : ℕ) = 2 from rfl, list_pow_add, listblank_append_right_assoc]
  simp

private theorem encP_one_succ_s (s : ℕ) (P R_bot : List (ℕ × ℕ)) :
    encP ((1,
      s + 1) :: P) R_bot = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([0] :
        List (Fin 2)) ^ s) +> encP P R_bot) := by
  simp only [encP_cons, Nat.one_mul]
  rw [show (1 + 1 : ℕ) = 2 from rfl, show 1 + (s + 1) = 2 + s by omega, list_pow_add,
    listblank_append_right_assoc]
  simp

private theorem encP_one_succ2_s (s : ℕ) (P R_bot : List (ℕ × ℕ)) :
    encP ((1,
      s + 2) :: P) R_bot = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2)
        >> ((([0] : List (Fin 2)) ^ s) +> encP P R_bot) := by
  simp only [encP_cons, Nat.one_mul]
  rw [show (1 + 1 : ℕ) = 2 from rfl, show 1 + (s + 2) = 3 + s by omega, list_pow_add,
    listblank_append_right_assoc]
  simp

private theorem encP_two_s (s : ℕ) (P R_bot : List (ℕ × ℕ)) :
    encP ((2,
      s) :: P) R_bot = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([0] : List
        (Fin 2)) ^ s) +> encP P R_bot) := by
  simp only [encP_cons, Nat.one_mul]
  rw [show (2 + 1 : ℕ) = 3 from rfl, list_pow_add, listblank_append_right_assoc]
  simp

private theorem encP_singleton_zero_zero (R_bot : List (ℕ × ℕ)) :
    encP [(0, 0)] R_bot = encRight ((0, 0) :: R_bot) := rfl

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil, encLeft_cons_one, encRight_cons_one,
    encLeft_bumpHead_head, encLeft_bumpHead_tail, encRight_bumpHead_head, encRight_bumpHead_tail,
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

-- ============================================================================
-- Canonical Stack Modes (`AL, BR, DR`)
-- ============================================================================

private def cfg_AL (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{A}} (encRight R)

private def cfg_BR (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{B}}> (encRight R)

private def cfg_DR (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{D}}> (encRight R)

private inductive StackMode
  | AL
  | BR
  | DR
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .AL, L, R => cfg_AL L R
  | .BR, L, R => cfg_BR L R
  | .DR, L, R => cfg_DR L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- Style A Inductive Multi-Block Walk Lemmas (`pushZeros`, `walkL_AL_zeros`, `walkR_DR_zeros`)
-- ============================================================================

private def pushZeros : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, S => S
  | k + 1, S => (0, 0) :: pushZeros k S

@[simp] private theorem pushZeros_zero (S : List (ℕ × ℕ)) : pushZeros 0 S = S := rfl
@[simp] private theorem pushZeros_succ (k : ℕ) (S : List (ℕ × ℕ)) : pushZeros (k + 1) S = (0,
  0) :: pushZeros k S := rfl

private theorem pushZeros_comm (k : ℕ) (S : List (ℕ × ℕ)) :
    pushZeros k ((0, 0) :: S) = (0, 0) :: pushZeros k S := by
  induction k with
  | zero => rfl
  | succ k' ih => simp only [pushZeros_succ, ih]

private theorem step_AL_zero_zero (L R : List (ℕ × ℕ)) :
    (cfg_AL ((0, 0) :: L) R) [target_tm]⊢⁺ cfg_AL L ((0, 0) :: R) := by
  unfold cfg_AL
  rw [encLeft_zero_sep0, encRight_zero]
  execute 2

private theorem walkL_AL_zeros (k : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_AL (pushZeros (k + 1) L) R) [target_tm]⊢⁺ cfg_AL L (pushZeros (k + 1) R) := by
  induction k generalizing L R with
  | zero => exact step_AL_zero_zero L R
  | succ k' ih =>
    have h1 : (cfg_AL ((0, 0) :: pushZeros (k' + 1) L) R) [target_tm]⊢⁺
        cfg_AL (pushZeros (k' + 1) L) ((0, 0) :: R) :=
      step_AL_zero_zero (pushZeros (k' + 1) L) R
    have h2 := ih L ((0, 0) :: R)
    rw [pushZeros_comm (k' + 1) R] at h2
    exact stepPlus_trans h1 h2

private theorem step_DR_zero_zero (L R : List (ℕ × ℕ)) :
    (cfg_DR L ((0, 0) :: (0, 0) :: R)) [target_tm]⊢⁺ cfg_DR ((0, 0) :: L) ((0, 0) :: R) := by
  unfold cfg_DR
  rw [encRight_zero ((0, 0) :: R), encRight_zero R, encLeft_zero_sep0]
  execute 6

private theorem walkR_DR_zeros (k : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_DR L (pushZeros (k + 1) ((0, 0) :: R))) [target_tm]⊢⁺
      cfg_DR (pushZeros (k + 1) L) ((0, 0) :: R) := by
  induction k generalizing L R with
  | zero => exact step_DR_zero_zero L R
  | succ k' ih =>
    have h1 : (cfg_DR L ((0, 0) :: pushZeros (k' + 1) ((0, 0) :: R))) [target_tm]⊢⁺
        cfg_DR ((0, 0) :: L) (pushZeros (k' + 1) ((0, 0) :: R)) := by
      have h_eq : pushZeros (k' + 1) ((0, 0) :: R) = (0, 0) :: pushZeros k' ((0, 0) :: R) := rfl
      rw [h_eq]
      exact step_DR_zero_zero L (pushZeros k' ((0, 0) :: R))
    have h2 := ih ((0, 0) :: L) R
    rw [pushZeros_comm (k' + 1) L] at h2
    exact stepPlus_trans h1 h2

-- ============================================================================
-- Local 4-Mode System (`AL, BR, DR, CR`), `ValidP`, and `measureMagic`
-- ============================================================================

private inductive LocalMode
  | AL
  | BR
  | DR
  | CR
deriving DecidableEq

private def evalLocalCfg : LocalMode → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2)
  (Fin 6)
  | .AL, L, P, R_bot => (encLeft L) <{{A}} (encP P R_bot)
  | .BR, L, P, R_bot => (encLeft L) {{B}}> (encP P R_bot)
  | .DR, L, P, R_bot => (encLeft L) {{D}}> (encP P R_bot)
  | .CR, L, P, R_bot => ((0 : Fin 2) >> encLeft L) {{C}}> (encP P R_bot)

@[simp] private theorem evalLocalCfg_AL (L P R_bot : List (ℕ × ℕ)) :
    evalLocalCfg .AL L P R_bot = (encLeft L) <{{A}} (encP P R_bot) := rfl
@[simp] private theorem evalLocalCfg_BR (L P R_bot : List (ℕ × ℕ)) :
    evalLocalCfg .BR L P R_bot = (encLeft L) {{B}}> (encP P R_bot) := rfl
@[simp] private theorem evalLocalCfg_DR (L P R_bot : List (ℕ × ℕ)) :
    evalLocalCfg .DR L P R_bot = (encLeft L) {{D}}> (encP P R_bot) := rfl
@[simp] private theorem evalLocalCfg_CR (L P R_bot : List (ℕ × ℕ)) :
    evalLocalCfg .CR L P R_bot = ((0 : Fin 2) >> encLeft L) {{C}}> (encP P R_bot) := rfl

private def lastSepPos : List (ℕ × ℕ) → Prop
  | [] => False
  | [(_, s)] => s ≥ 1
  | _ :: tl => lastSepPos tl

@[simp] private theorem lastSepPos_nil : lastSepPos [] ↔ False := Iff.rfl
@[simp] private theorem lastSepPos_singleton (d s : ℕ) : lastSepPos [(d, s)] ↔ s ≥ 1 := Iff.rfl
@[simp] private theorem lastSepPos_cons_cons (x y : ℕ × ℕ) (tl : List (ℕ × ℕ)) :
    lastSepPos (x :: y :: tl) ↔ lastSepPos (y :: tl) := Iff.rfl

private theorem lastSepPos_ne_nil {P : List (ℕ × ℕ)} (h : lastSepPos P) : P ≠ [] := by
  intro hnil; subst hnil; exact h

private theorem lastSepPos_change_head_d (d₁ d₂ s : ℕ) (tl : List (ℕ × ℕ)) :
    lastSepPos ((d₁, s) :: tl) ↔ lastSepPos ((d₂, s) :: tl) := by
  cases tl <;> rfl

private theorem lastSepPos_prepend (x : ℕ × ℕ) {P : List (ℕ × ℕ)} (h : lastSepPos P) :
    lastSepPos (x :: P) := by
  rcases P with _ | ⟨y, tl⟩
  · exact absurd h id
  · exact h

private theorem lastSepPos_succ_s_pos (d s : ℕ) (tl : List (ℕ × ℕ)) (h : lastSepPos ((d,
  s + 1) :: tl)) :
    lastSepPos ((0, s + 2) :: tl) := by
  rcases tl with _ | ⟨y, tl'⟩
  · simp
  · exact h

private def headLZero : List (ℕ × ℕ) → Prop
  | [] => False
  | (a, _) :: _ => a = 0

private def headLLeOne : List (ℕ × ℕ) → Prop
  | [] => False
  | (a, _) :: _ => a ≤ 1

private def headPDGeOne : List (ℕ × ℕ) → Prop
  | [] => False
  | (d, _) :: _ => d ≥ 1

private def headPNeZeroZero : List (ℕ × ℕ) → Prop
  | [] => False
  | (d, s) :: _ => d ≠ 0 ∨ s ≠ 0

@[simp] private theorem headLZero_nil : headLZero [] ↔ False := Iff.rfl
@[simp] private theorem headLZero_cons (a b : ℕ) (L : List (ℕ × ℕ)) : headLZero ((a,
  b) :: L) ↔ a = 0 := Iff.rfl
@[simp] private theorem headLLeOne_nil : headLLeOne [] ↔ False := Iff.rfl
@[simp] private theorem headLLeOne_cons (a b : ℕ) (L : List (ℕ × ℕ)) : headLLeOne ((a,
  b) :: L) ↔ a ≤ 1 := Iff.rfl
@[simp] private theorem headPDGeOne_nil : headPDGeOne [] ↔ False := Iff.rfl
@[simp] private theorem headPDGeOne_cons (d s : ℕ) (P : List (ℕ × ℕ)) : headPDGeOne ((d,
  s) :: P) ↔ d ≥ 1 := Iff.rfl
@[simp] private theorem headPNeZeroZero_nil : headPNeZeroZero [] ↔ False := Iff.rfl
@[simp] private theorem headPNeZeroZero_cons (d s : ℕ) (P : List (ℕ × ℕ)) : headPNeZeroZero ((d,
  s) :: P) ↔ d ≠ 0 ∨ s ≠ 0 := Iff.rfl

@[simp] private theorem headLZero_push01 (L : List (ℕ × ℕ)) : headLZero (push01 L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩ <;> simp [push01]

@[simp] private theorem bumpHead_ne_nil (L : List (ℕ × ℕ)) : bumpHead L ≠ [] := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩ <;> simp [bumpHead]

@[simp] private theorem push01_ne_nil (L : List (ℕ × ℕ)) : push01 L ≠ [] := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩ <;> simp [push01]

private structure ValidP (m : LocalMode) (L P : List (ℕ × ℕ)) : Prop where
  last_pos : lastSepPos P
  nonempty_L : m ≠ .AL → L ≠ []
  al_head : m = .AL → headPDGeOne P → headLZero L
  cr_head : m = .CR → headLZero L
  br_head : m = .BR → headPNeZeroZero P → headLLeOne L

private theorem validP_AL {L P : List (ℕ × ℕ)} (hlast : lastSepPos P) (hal : headPDGeOne P →
  headLZero L) :
    ValidP .AL L P :=
  { last_pos := hlast
    nonempty_L := fun h => absurd rfl h
    al_head := fun _ => hal
    cr_head := fun h => by cases h
    br_head := fun h => by cases h }

private theorem validP_BR {L P : List (ℕ × ℕ)} (hlast : lastSepPos P) (hne : L ≠ [])
    (hbr : headPNeZeroZero P → headLLeOne L) : ValidP .BR L P :=
  { last_pos := hlast
    nonempty_L := fun _ => hne
    al_head := fun h => by cases h
    cr_head := fun h => by cases h
    br_head := fun _ => hbr }

private theorem validP_DR {L P : List (ℕ × ℕ)} (hlast : lastSepPos P) (hne : L ≠ []) :
    ValidP .DR L P :=
  { last_pos := hlast
    nonempty_L := fun _ => hne
    al_head := fun h => by cases h
    cr_head := fun h => by cases h
    br_head := fun h => by cases h }

private theorem validP_CR {L P : List (ℕ × ℕ)} (hlast : lastSepPos P) (hcr : headLZero L) :
    ValidP .CR L P :=
  { last_pos := hlast
    nonempty_L := fun _ hnil => by subst hnil; exact hcr
    al_head := fun h => by cases h
    cr_head := fun _ => hcr
    br_head := fun h => by cases h }

-- ============================================================================
-- Measure Definitions and Algebraic Lemmas
-- ============================================================================

private def nOddPair : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | (a, b) :: rest =>
    let p := nOddPair rest
    let r0 := if b % 2 = 0 ∨ rest = [] then p.1 else p.2
    (a % 2 + r0, (a + 1) % 2 + r0)

private def fLPair : List (ℕ × ℕ) → ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | (a, b) :: rest, k =>
    let q0 := a / 2
    let pay0 := if a % 2 = 1 then k + q0 else 0
    let q1 := (a + 1) / 2
    let pay1 := if (a + 1) % 2 = 1 then k + q1 else 0
    let v0 :=
      if rest = [] then 0
      else if b % 2 = 0 then (fLPair rest (k + q0 + 1)).1
      else (fLPair rest (k + q0 + 1)).2
    let v1 :=
      if rest = [] then 0
      else if b % 2 = 0 then (fLPair rest (k + q1 + 1)).1
      else (fLPair rest (k + q1 + 1)).2
    (pay0 + v0, pay1 + v1)

private def sumDS : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (d, s) :: P => (d + s) + sumDS P

private def posP_ds : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (d, s) :: P => (d + s) * P.length + posP_ds P

private def excessD : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (d, _) :: P => (d - 1) + excessD P

private def sumA1 : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, _) :: L => (a + 1) + sumA1 L

private def nOddVal (m : LocalMode) (L : List (ℕ × ℕ)) : ℕ :=
  if m = .CR then (nOddPair L).2 else (nOddPair L).1

private def fVal (m : LocalMode) (L : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  if m = .CR then (fLPair L k).2 else (fLPair L k).1

private def isAL (m : LocalMode) : ℕ :=
  if m = .AL then 1 else 0

private def tieVal (m : LocalMode) (L P : List (ℕ × ℕ)) : ℕ :=
  match m with
  | .AL => sumA1 L
  | .BR => 3 * P.length + 2
  | .CR => 3 * P.length + 1
  | .DR => 3 * P.length

private def measureMagic (m : LocalMode) (L P : List (ℕ × ℕ)) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (nOddVal m L + sumDS P, fVal m L (P.length - 1) + posP_ds P, excessD P, isAL m, tieVal m L P)

private def Lex5 (x y : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  x.1 < y.1 ∨
  (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨
  (x.2.1 = y.2.1 ∧ (x.2.2.1 < y.2.2.1 ∨
  (x.2.2.1 = y.2.2.1 ∧ (x.2.2.2.1 < y.2.2.2.1 ∨
  (x.2.2.2.1 = y.2.2.2.1 ∧ x.2.2.2.2 < y.2.2.2.2)))))))

private theorem lex5_of_w0 {x y : ℕ × ℕ × ℕ × ℕ × ℕ} (h0 : x.1 < y.1) : Lex5 x y := Or.inl h0
private theorem lex5_of_w1 {x y : ℕ × ℕ × ℕ × ℕ × ℕ} (h0 : x.1 = y.1) (h1 : x.2.1 < y.2.1) : Lex5 x
  y :=
  Or.inr ⟨h0, Or.inl h1⟩
private theorem lex5_of_w2 {x y : ℕ × ℕ × ℕ × ℕ × ℕ} (h0 : x.1 = y.1) (h1 : x.2.1 = y.2.1) (h2 :
  x.2.2.1 < y.2.2.1) : Lex5 x y :=
  Or.inr ⟨h0, Or.inr ⟨h1, Or.inl h2⟩⟩
private theorem lex5_of_w3 {x y : ℕ × ℕ × ℕ × ℕ × ℕ} (h0 : x.1 = y.1) (h1 : x.2.1 = y.2.1) (h2 :
  x.2.2.1 = y.2.2.1) (h3 : x.2.2.2.1 < y.2.2.2.1) : Lex5 x y :=
  Or.inr ⟨h0, Or.inr ⟨h1, Or.inr ⟨h2, Or.inl h3⟩⟩⟩
private theorem lex5_of_w4 {x y : ℕ × ℕ × ℕ × ℕ × ℕ} (h0 : x.1 = y.1) (h1 : x.2.1 = y.2.1) (h2 :
  x.2.2.1 = y.2.2.1) (h3 : x.2.2.2.1 = y.2.2.2.1) (h4 : x.2.2.2.2 < y.2.2.2.2) : Lex5 x y :=
  Or.inr ⟨h0, Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, h4⟩⟩⟩⟩

private theorem lex5_ind (P : (ℕ × ℕ × ℕ × ℕ × ℕ) → Prop)
    (step : ∀ x, (∀ y, Lex5 y x → P y) → P x) : ∀ x, P x := by
  have main : ∀ w0 w1 w2 w3 w4, P (w0, w1, w2, w3, w4) := by
    intro w0
    induction w0 using Nat.strong_induction_on with
    | h w0 ih0 =>
      intro w1
      induction w1 using Nat.strong_induction_on with
      | h w1 ih1 =>
        intro w2
        induction w2 using Nat.strong_induction_on with
        | h w2 ih2 =>
          intro w3
          induction w3 using Nat.strong_induction_on with
          | h w3 ih3 =>
            intro w4
            induction w4 using Nat.strong_induction_on with
            | h w4 ih4 =>
              apply step (w0, w1, w2, w3, w4)
              intro ⟨y0, y1, y2, y3, y4⟩ hlex
              rcases hlex with h0 | ⟨rfl, h1 | ⟨rfl, h2 | ⟨rfl, h3 | ⟨rfl, h4⟩⟩⟩⟩
              · exact ih0 y0 h0 y1 y2 y3 y4
              · exact ih1 y1 h1 y2 y3 y4
              · exact ih2 y2 h2 y3 y4
              · exact ih3 y3 h3 y4
              · exact ih4 y4 h4
  intro ⟨w0, w1, w2, w3, w4⟩
  exact main w0 w1 w2 w3 w4

@[simp] private theorem sumDS_nil : sumDS [] = 0 := rfl
@[simp] private theorem sumDS_cons (d s : ℕ) (P : List (ℕ × ℕ)) : sumDS ((d,
  s) :: P) = (d + s) + sumDS P := rfl
@[simp] private theorem posP_ds_nil : posP_ds [] = 0 := rfl
@[simp] private theorem posP_ds_cons (d s : ℕ) (P : List (ℕ × ℕ)) : posP_ds ((d,
  s) :: P) = (d + s) * P.length + posP_ds P := rfl
@[simp] private theorem excessD_nil : excessD [] = 0 := rfl
@[simp] private theorem excessD_cons (d s : ℕ) (P : List (ℕ × ℕ)) : excessD ((d,
  s) :: P) = (d - 1) + excessD P := rfl
@[simp] private theorem sumA1_nil : sumA1 [] = 0 := rfl
@[simp] private theorem sumA1_cons (a b : ℕ) (L : List (ℕ × ℕ)) : sumA1 ((a,
  b) :: L) = (a + 1) + sumA1 L := rfl

@[simp] private theorem nOddVal_AL (L : List (ℕ × ℕ)) : nOddVal .AL L = (nOddPair L).1 := rfl
@[simp] private theorem nOddVal_BR (L : List (ℕ × ℕ)) : nOddVal .BR L = (nOddPair L).1 := rfl
@[simp] private theorem nOddVal_DR (L : List (ℕ × ℕ)) : nOddVal .DR L = (nOddPair L).1 := rfl
@[simp] private theorem nOddVal_CR (L : List (ℕ × ℕ)) : nOddVal .CR L = (nOddPair L).2 := rfl

@[simp] private theorem fVal_AL (L : List (ℕ × ℕ)) (k : ℕ) : fVal .AL L k = (fLPair L k).1 := rfl
@[simp] private theorem fVal_BR (L : List (ℕ × ℕ)) (k : ℕ) : fVal .BR L k = (fLPair L k).1 := rfl
@[simp] private theorem fVal_DR (L : List (ℕ × ℕ)) (k : ℕ) : fVal .DR L k = (fLPair L k).1 := rfl
@[simp] private theorem fVal_CR (L : List (ℕ × ℕ)) (k : ℕ) : fVal .CR L k = (fLPair L k).2 := rfl

@[simp] private theorem isAL_AL : isAL .AL = 1 := rfl
@[simp] private theorem isAL_BR : isAL .BR = 0 := rfl
@[simp] private theorem isAL_DR : isAL .DR = 0 := rfl
@[simp] private theorem isAL_CR : isAL .CR = 0 := rfl

@[simp] private theorem tieVal_AL (L P : List (ℕ × ℕ)) : tieVal .AL L P = sumA1 L := rfl
@[simp] private theorem tieVal_BR (L P : List (ℕ × ℕ)) : tieVal .BR L P = 3 * P.length + 2 := rfl
@[simp] private theorem tieVal_CR (L P : List (ℕ × ℕ)) : tieVal .CR L P = 3 * P.length + 1 := rfl
@[simp] private theorem tieVal_DR (L P : List (ℕ × ℕ)) : tieVal .DR L P = 3 * P.length := rfl

@[simp] private theorem nOddPair_nil : nOddPair [] = (0, 0) := rfl
@[simp] private theorem fLPair_nil (k : ℕ) : fLPair [] k = (0, 0) := rfl

private theorem nOddPair_zero_zero (L : List (ℕ × ℕ)) :
    (nOddPair ((0, 0) :: L)).1 = (nOddPair L).1 := by
  simp [nOddPair]

private theorem nOddPair_zero_zero_snd (L : List (ℕ × ℕ)) :
    (nOddPair ((0, 0) :: L)).2 = 1 + (nOddPair L).1 := by
  simp [nOddPair]

private theorem nOddPair_one_zero (L : List (ℕ × ℕ)) :
    (nOddPair ((1, 0) :: L)).1 = 1 + (nOddPair L).1 := by
  simp [nOddPair]

private theorem nOddPair_zero_one_cons (x : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    (nOddPair ((0, 1) :: x :: L)).1 = (nOddPair (x :: L)).2 := by
  simp [nOddPair]

private theorem nOddPair_zero_one_cons_snd (x : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    (nOddPair ((0, 1) :: x :: L)).2 = 1 + (nOddPair (x :: L)).2 := by
  simp [nOddPair]

private theorem nOddPair_bumpHead_fst (L : List (ℕ × ℕ)) :
    (nOddPair (bumpHead L)).1 = (nOddPair L).2 := by
  rcases L with _ | ⟨⟨a, b⟩, rest⟩ <;> rfl

private theorem nOddPair_push01_fst (L : List (ℕ × ℕ)) :
    (nOddPair (push01 L)).1 = (nOddPair L).2 := by
  rcases L with _ | ⟨⟨a, b⟩, rest⟩
  · rfl
  · simp [push01, nOddPair]

private theorem nOddPair_add_two_fst (a b : ℕ) (rest : List (ℕ × ℕ)) :
    (nOddPair ((a + 2, b) :: rest)).1 = (nOddPair ((a, b) :: rest)).1 := by
  simp only [nOddPair, Nat.add_mod_right]

private theorem fLPair_zero_zero (L : List (ℕ × ℕ)) (k : ℕ) :
    (fLPair ((0, 0) :: L) k).1 = (fLPair L (k + 1)).1 := by
  rcases L with _ | ⟨hd, tl⟩ <;> simp [fLPair]

private theorem fLPair_zero_zero_snd (L : List (ℕ × ℕ)) (k : ℕ) :
    (fLPair ((0, 0) :: L) k).2 = k + (fLPair L (k + 1)).1 := by
  rcases L with _ | ⟨hd, tl⟩ <;> simp [fLPair]

private theorem fLPair_one_zero (L : List (ℕ × ℕ)) (k : ℕ) :
    (fLPair ((1, 0) :: L) k).1 = k + (fLPair L (k + 1)).1 := by
  rcases L with _ | ⟨hd, tl⟩ <;> simp [fLPair]

private theorem fLPair_zero_one_cons (x : ℕ × ℕ) (L : List (ℕ × ℕ)) (k : ℕ) :
    (fLPair ((0, 1) :: x :: L) k).1 = (fLPair (x :: L) (k + 1)).2 := by
  simp [fLPair]

private theorem fLPair_zero_one_cons_snd (x : ℕ × ℕ) (L : List (ℕ × ℕ)) (k : ℕ) :
    (fLPair ((0, 1) :: x :: L) k).2 = k + (fLPair (x :: L) (k + 1)).2 := by
  simp [fLPair]

private theorem fLPair_bumpHead_fst (L : List (ℕ × ℕ)) (k : ℕ) :
    (fLPair (bumpHead L) k).1 = (fLPair L k).2 := by
  rcases L with _ | ⟨⟨a, b⟩, rest⟩
  · simp [bumpHead, fLPair]
  · rfl

private theorem fLPair_push01_fst (L : List (ℕ × ℕ)) (k : ℕ) :
    (fLPair (push01 L) k).1 = (fLPair L (k + 1)).2 := by
  rcases L with _ | ⟨⟨a, b⟩, rest⟩
  · simp [push01, fLPair]
  · simp [push01, fLPair]

private theorem fLPair_add_two_fst (a b : ℕ) (rest : List (ℕ × ℕ)) (k : ℕ) :
    (fLPair ((a + 2, b) :: rest) k).1 = (fLPair ((a, b) :: rest) (k + 1)).1 := by
  have hdiv : (a + 2) / 2 = a / 2 + 1 := by omega
  have hmod : (a + 2) % 2 = a % 2 := Nat.add_mod_right a 2
  have hshift : k + ((a + 2) / 2) + 1 = (k + 1) + a / 2 + 1 := by omega
  have hpay : (if (a + 2) % 2 = 1 then k + (a + 2) / 2 else 0) =
              (if a % 2 = 1 then (k + 1) + a / 2 else 0) := by
    rw [hmod, hdiv]
    split_ifs <;> omega
  simp only [fLPair, hpay, hshift]

private theorem nOddPair_zero_even (b : ℕ) (L_tail : List (ℕ × ℕ)) (hb : b % 2 = 0) :
    (nOddPair ((0, b) :: L_tail)).1 = (nOddPair L_tail).1 := by
  simp [nOddPair, hb]

private theorem fLPair_zero_even (b : ℕ) (L_tail : List (ℕ × ℕ)) (k : ℕ) (hb : b % 2 = 0) :
    (fLPair ((0, b) :: L_tail) k).1 = (fLPair L_tail (k + 1)).1 := by
  rcases L_tail with _ | ⟨hd, tl⟩ <;> simp [fLPair, hb]

private theorem nOddPair_zero_odd (b : ℕ) (L_tail : List (ℕ × ℕ)) (hb : b % 2 = 1) :
    (nOddPair ((0, b) :: L_tail)).1 = (nOddPair (bumpHead L_tail)).1 := by
  rcases L_tail with _ | ⟨⟨a2, b2⟩, tl⟩ <;> simp [nOddPair, bumpHead, hb]

private theorem fLPair_zero_odd (b : ℕ) (L_tail : List (ℕ × ℕ)) (k : ℕ) (hb : b % 2 = 1) :
    (fLPair ((0, b) :: L_tail) k).1 = (fLPair (bumpHead L_tail) (k + 1)).1 := by
  rcases L_tail with _ | ⟨⟨a2, b2⟩, tl⟩ <;> simp [fLPair, bumpHead, hb]

private theorem nOddPair_one_even (b : ℕ) (L_tail : List (ℕ × ℕ)) (hb : b % 2 = 0) :
    (nOddPair ((1, b) :: L_tail)).1 = 1 + (nOddPair ((0, 0) :: L_tail)).1 := by
  simp [nOddPair, hb]

private theorem fLPair_one_even (b : ℕ) (L_tail : List (ℕ × ℕ)) (k : ℕ) (hb : b % 2 = 0) :
    (fLPair ((1, b) :: L_tail) k).1 = k + (fLPair ((0, 0) :: L_tail) k).1 := by
  rcases L_tail with _ | ⟨hd, tl⟩ <;> simp [fLPair, hb]

private theorem nOddPair_one_odd (b : ℕ) (L_tail : List (ℕ × ℕ)) (hb : b % 2 = 1) :
    (nOddPair ((1, b) :: L_tail)).1 = 1 + (nOddPair (push01 L_tail)).1 := by
  rcases L_tail with _ | ⟨⟨a2, b2⟩, tl⟩ <;> simp [nOddPair, push01, hb]

private theorem fLPair_one_odd (b : ℕ) (L_tail : List (ℕ × ℕ)) (k : ℕ) (hb : b % 2 = 1) :
    (fLPair ((1, b) :: L_tail) k).1 = k + (fLPair (push01 L_tail) k).1 := by
  rcases L_tail with _ | ⟨⟨a2, b2⟩, tl⟩ <;> simp [fLPair, push01, hb]

private theorem sumA1_push01_le (L_tail : List (ℕ × ℕ)) :
    sumA1 (push01 L_tail) ≤ 1 + sumA1 L_tail := by
  rcases L_tail with _ | ⟨⟨a2, b2⟩, tl⟩ <;> simp [push01]

private theorem nOddPair_two_even (b : ℕ) (L_tail : List (ℕ × ℕ)) (hb : b % 2 = 0) :
    (nOddPair ((2, b) :: L_tail)).1 = (nOddPair ((0, 0) :: L_tail)).1 := by
  simp [nOddPair, hb]

private theorem fLPair_two_even (b : ℕ) (L_tail : List (ℕ × ℕ)) (k : ℕ) (hb : b % 2 = 0) :
    (fLPair ((2, b) :: L_tail) k).1 = (fLPair ((0, 0) :: L_tail) (k + 1)).1 := by
  rcases L_tail with _ | ⟨hd, tl⟩ <;> simp [fLPair, hb, Nat.add_assoc]

private theorem nOddPair_two_odd (b : ℕ) (L_tail : List (ℕ × ℕ)) (hb : b % 2 = 1) :
    (nOddPair ((2, b) :: L_tail)).1 = (nOddPair (push01 L_tail)).1 := by
  rcases L_tail with _ | ⟨⟨a2, b2⟩, tl⟩ <;> simp [nOddPair, push01, hb]

private theorem fLPair_two_odd (b : ℕ) (L_tail : List (ℕ × ℕ)) (k : ℕ) (hb : b % 2 = 1) :
    (fLPair ((2, b) :: L_tail) k).1 = (fLPair (push01 L_tail) (k + 1)).1 := by
  rcases L_tail with _ | ⟨⟨a2, b2⟩, tl⟩ <;> simp [fLPair, push01, hb, Nat.add_assoc]

private theorem nOddPair_zero_b_fst_eq_one_b (b : ℕ) (L_tail : List (ℕ × ℕ)) :
    (nOddPair ((1, b) :: L_tail)).1 = 1 + (nOddPair ((0, b) :: L_tail)).1 := by
  simp [nOddPair]

private theorem fLPair_zero_b_fst_eq_one_b (b : ℕ) (L_tail : List (ℕ × ℕ)) (k : ℕ) :
    (fLPair ((1, b) :: L_tail) k).1 = k + (fLPair ((0, b) :: L_tail) k).1 := by
  simp [fLPair]

private theorem nOddPair_one_b_fst_eq_two_b (b : ℕ) (L_tail : List (ℕ × ℕ)) :
    (nOddPair ((1, b) :: L_tail)).1 = 1 + (nOddPair ((2, b) :: L_tail)).1 := by
  simp [nOddPair]

-- ============================================================================
-- Clean CR Exit Lemma (`cr_clean_closes`)
-- ============================================================================

private theorem cr_clean_closes (b0 : ℕ) (L_tail R_bot : List (ℕ × ℕ)) :
    ∃ cfg', ((evalLocalCfg .CR ((0, b0) :: L_tail) [] R_bot) [target_tm]⊢⁺ cfg') ∧
            IsInStackSystem cfg' := by
  rcases R_bot with _ | ⟨⟨_ | _ | d', c⟩, R'⟩
  · refine ⟨cfg_DR ((0, b0) :: L_tail) [], ?_, ⟨.DR, (0, b0) :: L_tail, [], rfl⟩⟩
    dsimp only [evalLocalCfg, cfg_DR]
    rw [encP_nil, encRight_nil, encLeft_cons_simp 0 b0 L_tail]
    execute 1
  · refine
      ⟨cfg_BR ((0, 1) :: (0, b0) :: L_tail) R', ?_, ⟨.BR, (0, 1) :: (0, b0) :: L_tail, R', rfl⟩⟩
    dsimp only [evalLocalCfg, cfg_BR]
    rw [encP_nil, encRight_mod1 0 c R', encRight_zero, encLeft_zero_sep1]
    execute 2
  · refine
      ⟨cfg_DR ((2, b0) :: L_tail) ((0, 0) :: R'), ?_, ⟨.DR, (2, b0) :: L_tail, (0, 0) :: R', rfl⟩⟩
    dsimp only [evalLocalCfg, cfg_DR]
    have hm := encLeft_mod2 0 b0 L_tail
    have hm2 := encLeft_mod2 2 b0 L_tail
    rw [encP_nil, encRight_mod1 1 c R', encRight_one, encRight_zero, hm, hm2]
    rcases mod2_cases b0 with hb | hb
    · rw [hb, encLeft_zero_sep0, encLeft_two_sep0]
      execute 7
    · rw [hb, encLeft_zero_sep1, encLeft_two_sep1]
      execute 7
  · refine
      ⟨cfg_AL ((0, 1) :: (0, b0) :: L_tail) ((d', 0) :: R'), ?_,
        ⟨.AL, (0, 1) :: (0, b0) :: L_tail, (d', 0) :: R', rfl⟩⟩
    dsimp only [evalLocalCfg, cfg_AL]
    rw [encP_nil, encRight_mod1 (d' + 2) c R', encRight_succ (d' + 1) 0 R', encRight_succ d' 0 R',
      encLeft_zero_sep1]
    execute 1
-- ============================================================================
-- Local 4-Mode Step Outcomes (`LocalStepOut`)
-- ============================================================================

private def LocalStepOut (m : LocalMode) (L P R_bot : List (ℕ × ℕ)) : Prop :=
  (∃ cfg', ((evalLocalCfg m L P R_bot) [target_tm]⊢⁺ cfg') ∧
           (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)) ∨
  (∃ m' L' P', ((evalLocalCfg m L P R_bot) [target_tm]⊢⁺ evalLocalCfg m' L' P' R_bot) ∧
               ValidP m' L' P' ∧
               Lex5 (measureMagic m' L' P') (measureMagic m L P))

private theorem local_out_clean_AL {m : LocalMode} {L P R_bot L' R' : List (ℕ × ℕ)}
    (h : (evalLocalCfg m L P R_bot) [target_tm]⊢⁺ cfg_AL L' R') : LocalStepOut m L P R_bot :=
  Or.inl ⟨cfg_AL L' R', h, Or.inl ⟨.AL, L', R', rfl⟩⟩

private theorem local_out_clean_DR {m : LocalMode} {L P R_bot L' R' : List (ℕ × ℕ)}
    (h : (evalLocalCfg m L P R_bot) [target_tm]⊢⁺ cfg_DR L' R') : LocalStepOut m L P R_bot :=
  Or.inl ⟨cfg_DR L' R', h, Or.inl ⟨.DR, L', R', rfl⟩⟩

private theorem local_out_clean_CR {m : LocalMode} {L P R_bot : List (ℕ × ℕ)} {b0 : ℕ} {L_tail :
  List (ℕ × ℕ)}
    (h : (evalLocalCfg m L P R_bot) [target_tm]⊢⁺ evalLocalCfg .CR ((0, b0) :: L_tail) [] R_bot) :
    LocalStepOut m L P R_bot := by
  obtain ⟨cfg', h2, h3⟩ := cr_clean_closes b0 L_tail R_bot
  exact Or.inl ⟨cfg', stepPlus_trans h h2, Or.inl h3⟩

private theorem local_out_halt {m : LocalMode} {L P R_bot : List (ℕ × ℕ)} {cfg' : Cfg (Fin 2) (Fin
  6)}
    (h : (evalLocalCfg m L P R_bot) [target_tm]⊢⁺ cfg')
    (hhalt : (step target_tm cfg').isNone) : LocalStepOut m L P R_bot :=
  Or.inl ⟨cfg', h, Or.inr hhalt⟩

private theorem local_out_step {m m' : LocalMode} {L P L' P' R_bot : List (ℕ × ℕ)}
    (h : (evalLocalCfg m L P R_bot) [target_tm]⊢⁺ evalLocalCfg m' L' P' R_bot)
    (hv : ValidP m' L' P')
    (hlex : Lex5 (measureMagic m' L' P') (measureMagic m L P)) : LocalStepOut m L P R_bot :=
  Or.inr ⟨m', L', P', h, hv, hlex⟩

-- ============================================================================
-- Mode `AL` Local Step (`local_AL_step`)
-- ============================================================================

private theorem local_AL_step (L P R_bot : List (ℕ × ℕ)) (hv : ValidP .AL L P) :
    LocalStepOut .AL L P R_bot := by
  have hp_ne := lastSepPos_ne_nil hv.last_pos
  rcases P with _ | ⟨⟨d0, s0⟩, P_tail⟩
  · exact absurd rfl hp_ne
  rcases L with _ | ⟨⟨_ | _ | a', b⟩, L_tail⟩
  · refine local_out_step ?_ (validP_BR hv.last_pos (by simp)
      (by intro _; simp)) ?_ (m' := .BR) (L' := [(0, 0)]) (P' := (d0, s0) :: P_tail)
    · dsimp only [evalLocalCfg]
      rw [encLeft_nil, encLeft_zero_sep0]
      execute 1
    · apply lex5_of_w3
      · simp [measureMagic, nOddPair_zero_zero]
      · simp [measureMagic, fLPair_zero_zero]
      · rfl
      · simp [measureMagic]
  · have hm := encLeft_mod2 0 b L_tail
    rcases mod2_cases b with hb | hb
    · refine local_out_step ?_ (validP_AL (lastSepPos_prepend (0, 0) hv.last_pos)
        (by intro hd; simp at hd)) ?_ (m' := .AL) (L' := L_tail) (P' := (0, 0) :: (d0,
          s0) :: P_tail)
      · dsimp only [evalLocalCfg]
        rw [hm, hb, encLeft_zero_sep0, encP_zero_zero]
        execute 2
      · apply lex5_of_w4
        · simp [measureMagic, nOddPair_zero_even b L_tail hb]
        · simp [measureMagic, fLPair_zero_even b L_tail P_tail.length hb]
        · simp [measureMagic]
        · rfl
        · simp [measureMagic]
    · refine local_out_step ?_ (validP_BR (lastSepPos_prepend (0,
        0) hv.last_pos) (bumpHead_ne_nil L_tail)
          (by intro hd; simp at hd)) ?_ (m' := .BR) (L' := bumpHead L_tail) (P' := (0, 0) :: (d0,
            s0) :: P_tail)
      · dsimp only [evalLocalCfg]
        rw [hm, hb, encLeft_zero_sep1, encP_zero_zero]
        execute 3
      · apply lex5_of_w3
        · simp [measureMagic, nOddPair_zero_odd b L_tail hb]
        · simp [measureMagic, fLPair_zero_odd b L_tail P_tail.length hb]
        · simp [measureMagic]
        · simp [measureMagic]
  · have hd0 : d0 = 0 := by
      rcases d0 with _ | d0'
      · rfl
      · have h_al := hv.al_head rfl (by simp)
        simp at h_al
    subst hd0
    have hm := encLeft_mod2 1 b L_tail
    rcases mod2_cases b with hb | hb
    · refine local_out_step ?_ (validP_AL ((lastSepPos_change_head_d 0 1 s0 P_tail).mp hv.last_pos)
        (by intro _; simp)) ?_ (m' := .AL) (L' := (0, 0) :: L_tail) (P' := (1, s0) :: P_tail)
      · dsimp only [evalLocalCfg]
        rw [hm, hb, encLeft_one_sep0, encLeft_zero_sep0, encP_succ_d 0 s0 P_tail R_bot]
        execute 9
      · apply lex5_of_w4
        · simp [measureMagic, nOddPair_one_even b L_tail hb]
          try omega
        · simp [measureMagic, fLPair_one_even b L_tail P_tail.length hb]
          try ring
        · simp [measureMagic]
        · rfl
        · simp [measureMagic]
    · refine local_out_step ?_ (validP_AL ((lastSepPos_change_head_d 0 1 s0 P_tail).mp hv.last_pos)
        (by intro _; exact headLZero_push01 L_tail)) ?_ (m' := .AL) (L' := push01 L_tail) (P' := (1,
          s0) :: P_tail)
      · dsimp only [evalLocalCfg]
        rw [hm, hb, encLeft_one_sep1, ← encLeft_push01, encP_succ_d 0 s0 P_tail R_bot]
        execute 9
      · apply lex5_of_w4
        · simp [measureMagic, nOddPair_one_odd b L_tail hb]
          try omega
        · simp [measureMagic, fLPair_one_odd b L_tail P_tail.length hb]
          try ring
        · simp [measureMagic]
        · rfl
        · have hle := sumA1_push01_le L_tail
          simp [measureMagic]
          try omega
  · rcases a' with _ | a''
    · have hm := encLeft_mod2 2 b L_tail
      rcases mod2_cases b with hb | hb
      · refine local_out_step ?_ (validP_DR (lastSepPos_prepend (0, 0) hv.last_pos)
          (by simp)) ?_ (m' := .DR) (L' := (0, 0) :: L_tail) (P' := (0, 0) :: (d0, s0) :: P_tail)
        · dsimp only [evalLocalCfg]
          rw [hm, hb, encLeft_two_sep0, encLeft_zero_sep0, encP_zero_zero]
          execute 5
        · apply lex5_of_w3
          · simp [measureMagic, nOddPair_two_even b L_tail hb]
          · simp [measureMagic, fLPair_two_even b L_tail P_tail.length hb]
          · simp [measureMagic]
          · simp [measureMagic]
      · refine local_out_step ?_ (validP_DR (lastSepPos_prepend (0,
          0) hv.last_pos) (push01_ne_nil L_tail)) ?_ (m' := .DR) (L' := push01 L_tail) (P' := (0,
            0) :: (d0, s0) :: P_tail)
        · dsimp only [evalLocalCfg]
          rw [hm, hb, encLeft_two_sep1, ← encLeft_push01, encP_zero_zero]
          execute 5
        · apply lex5_of_w3
          · simp [measureMagic, nOddPair_two_odd b L_tail hb]
          · simp [measureMagic, fLPair_two_odd b L_tail P_tail.length hb]
          · simp [measureMagic]
          · simp [measureMagic]
    · refine local_out_step ?_ (validP_DR (lastSepPos_prepend (0, 0) hv.last_pos)
        (by simp)) ?_ (m' := .DR) (L' := (a'' + 1, b) :: L_tail) (P' := (0, 0) :: (d0,
          s0) :: P_tail)
      · dsimp only [evalLocalCfg]
        rw [encLeft_succ (a'' + 2) b L_tail, encLeft_succ (a'' + 1) b L_tail,
          encLeft_cons_simp (a'' + 1) b L_tail, encP_zero_zero]
        execute 5
      · apply lex5_of_w3
        · simp [measureMagic, nOddPair_add_two_fst (a'' + 1) b L_tail]
        · simp [measureMagic, fLPair_add_two_fst (a'' + 1) b L_tail P_tail.length]
        · simp [measureMagic]
        · simp [measureMagic]
-- ============================================================================
-- Mode `BR` Local Step (`local_BR_step`)
-- ============================================================================

private theorem local_BR_step (L P R_bot : List (ℕ × ℕ)) (hv : ValidP .BR L P) :
    LocalStepOut .BR L P R_bot := by
  have hp_ne := lastSepPos_ne_nil hv.last_pos
  have hl_ne := hv.nonempty_L (by decide)
  rcases L with _ | ⟨⟨a0, b0⟩, L_tail⟩
  · exact absurd rfl hl_ne
  rcases P with _ | ⟨⟨_ | d1', _ | s1'⟩, P_rest⟩
  · exact absurd rfl hp_ne
 -- Case d1 = 0, s1 = 0: P = (0, 0) :: P_rest
  · rcases P_rest with _ | ⟨⟨_ | _ | d2', _ | _ | s2'⟩, P_rest2⟩
    · have h_false : lastSepPos [(0, 0)] := hv.last_pos
      simp at h_false
 -- d2 = 0, s2 = 0
    · rcases P_rest2 with _ | ⟨hd3, tl3⟩
      · have h_false : lastSepPos [(0, 0), (0, 0)] := hv.last_pos
        simp at h_false
      · refine local_out_step ?_ (validP_BR hv.last_pos (by simp)
          (by intro _; simp)) ?_ (m' := .BR) (L' := (0, 0) :: (a0 + 2,
            b0) :: L_tail) (P' := hd3 :: tl3)
        · dsimp only [evalLocalCfg]
          rw [encP_zero_zero, encP_zero_zero, encLeft_zero_sep0, encLeft_succ (a0 + 1) b0 L_tail,
            encLeft_succ a0 b0 L_tail]
          execute 4
        · apply lex5_of_w4
          · simp [measureMagic, nOddPair_zero_zero, nOddPair_add_two_fst a0 b0 L_tail]
          · simp [measureMagic, fLPair_zero_zero, fLPair_add_two_fst a0 b0 L_tail (tl3.length + 1)]
          · simp [measureMagic]
          · rfl
          · simp [measureMagic]; try omega
 -- d2 = 0, s2 = 1
    · rcases P_rest2 with _ | ⟨hd3, tl3⟩
      · refine local_out_clean_CR (b0 := 0) (L_tail := (a0 + 2, b0) :: L_tail) ?_
        dsimp only [evalLocalCfg]
        rw [encP_zero_zero, encP_zero_one, encP_nil, encLeft_zero_sep0,
          encLeft_succ (a0 + 1) b0 L_tail, encLeft_succ a0 b0 L_tail]
        execute 5
      · refine local_out_step ?_ (validP_CR hv.last_pos
          (by simp)) ?_ (m' := .CR) (L' := (0, 0) :: (a0 + 2, b0) :: L_tail) (P' := hd3 :: tl3)
        · dsimp only [evalLocalCfg]
          rw [encP_zero_zero, encP_zero_one, encLeft_zero_sep0, encLeft_succ (a0 + 1) b0 L_tail,
            encLeft_succ a0 b0 L_tail]
          execute 5
        · apply lex5_of_w1
          · simp [measureMagic, nOddPair_zero_zero_snd, nOddPair_add_two_fst a0 b0 L_tail]
            try omega
          · simp [measureMagic, fLPair_zero_zero_snd,
              fLPair_add_two_fst a0 b0 L_tail (tl3.length + 1)]
            try omega
 -- d2 = 0, s2 = s2' + 2
    · rcases P_rest2 with _ | ⟨hd3, tl3⟩
      · rcases s2' with _ | s2''
        · refine local_out_clean_DR (L' := (0, 0) :: (a0 + 2, b0) :: L_tail) (R' := (0,
            0) :: R_bot) ?_
          dsimp only [evalLocalCfg, cfg_DR]
          rw [encP_zero_zero, encP_zero_two, encP_nil, encRight_zero, encLeft_zero_sep0,
            encLeft_succ (a0 + 1) b0 L_tail, encLeft_succ a0 b0 L_tail]
          execute 8
        · refine local_out_step ?_ (validP_DR (by simp)
            (by simp)) ?_ (m' := .DR) (L' := (0, 0) :: (a0 + 2,
              b0) :: L_tail) (P' := [(0, s2'' + 1)])
          · dsimp only [evalLocalCfg]
            rw [encP_zero_zero, encP_zero_succ2_s (s2'' + 1), encP_zero_s (s2'' + 1),
              encLeft_zero_sep0, encLeft_succ (a0 + 1) b0 L_tail, encLeft_succ a0 b0 L_tail]
            execute 8
          · apply lex5_of_w0
            simp [measureMagic, nOddPair_zero_zero, nOddPair_add_two_fst a0 b0 L_tail]
            try omega
      · refine local_out_step ?_ (validP_DR hv.last_pos
          (by simp)) ?_ (m' := .DR) (L' := (0, 0) :: (a0 + 2, b0) :: L_tail) (P' := (0,
            s2') :: hd3 :: tl3)
        · dsimp only [evalLocalCfg]
          rw [encP_zero_zero, encP_zero_succ2_s s2', encP_zero_s s2', encLeft_zero_sep0,
            encLeft_succ (a0 + 1) b0 L_tail, encLeft_succ a0 b0 L_tail]
          execute 8
        · apply lex5_of_w0
          simp [measureMagic, nOddPair_zero_zero, nOddPair_add_two_fst a0 b0 L_tail]
          try omega
 -- d2 = 1, s2 = 0 (19-step rule)
    · rcases P_rest2 with _ | ⟨⟨d3, s3⟩, P_rest3⟩
      · have h_false : lastSepPos [(0, 0), (1, 0)] := hv.last_pos
        simp at h_false
      · rcases a0 with _ | a0'
        · have hm := encLeft_mod2 0 b0 L_tail
          rcases mod2_cases b0 with hb0 | hb0
          · refine local_out_step ?_ (validP_AL ((lastSepPos_change_head_d d3 (d3 + 1) s3
              P_rest3).mp hv.last_pos)
                (by intro _; simp)) ?_ (m' := .AL) (L' := (0, 0) :: (0, 0) :: (0,
                  0) :: L_tail) (P' := (d3 + 1, s3) :: P_rest3)
            · dsimp only [evalLocalCfg]
              rw [hm, hb0, encLeft_zero_sep0, encLeft_zero_sep0, encLeft_zero_sep0,
                encLeft_zero_sep0, encP_zero_zero, encP_one_zero, encP_succ_d d3 s3 P_rest3 R_bot]
              execute 19
            · apply lex5_of_w1
              · simp [measureMagic, nOddPair_zero_even b0 L_tail hb0, nOddPair_zero_zero]
                try omega
              · simp [measureMagic, fLPair_zero_even b0 L_tail (P_rest3.length + 2) hb0,
                  fLPair_zero_zero]
                try ring_nf; try omega
          · refine local_out_step ?_ (validP_AL ((lastSepPos_change_head_d d3 (d3 + 1) s3
              P_rest3).mp hv.last_pos)
                (by intro _; simp)) ?_ (m' := .AL) (L' := (0, 0) :: (0,
                  0) :: push01 L_tail) (P' := (d3 + 1, s3) :: P_rest3)
            · dsimp only [evalLocalCfg]
              rw [hm, hb0, encLeft_zero_sep1, encP_zero_zero, encP_one_zero,
                encLeft_zero_sep0 ((0, 0) :: push01 L_tail), encLeft_zero_sep0 (push01 L_tail),
                  ← encLeft_push01, encP_succ_d d3 s3 P_rest3 R_bot]
              execute 19
            · apply lex5_of_w1
              · simp [measureMagic, nOddPair_zero_odd b0 L_tail hb0, nOddPair_zero_zero,
                  nOddPair_push01_fst, nOddPair_bumpHead_fst]
                try omega
              · simp [measureMagic, fLPair_zero_odd b0 L_tail (P_rest3.length + 2) hb0,
                  fLPair_zero_zero, fLPair_push01_fst, fLPair_bumpHead_fst]
                try ring_nf; try omega
        · refine local_out_step ?_ (validP_AL ((lastSepPos_change_head_d d3 (d3 + 1) s3 P_rest3).mp
            hv.last_pos)
              (by intro _; simp)) ?_ (m' := .AL) (L' := (0, 0) :: (0, 0) :: (a0' + 1,
                b0) :: L_tail) (P' := (d3 + 1, s3) :: P_rest3)
          · dsimp only [evalLocalCfg]
            rw [encLeft_cons_simp (a0' + 1) b0 L_tail, encP_zero_zero, encP_one_zero,
              encLeft_zero_sep0, encLeft_zero_sep0, encLeft_cons_simp (a0' + 1) b0 L_tail,
                encP_succ_d d3 s3 P_rest3 R_bot]
            execute 19
          · apply lex5_of_w1
            · simp [measureMagic, nOddPair_zero_zero]
              try omega
            · simp [measureMagic, fLPair_zero_zero]
              try ring_nf; try omega
 -- d2 = 1, s2 = 1 (10-step rule, s2 = 1)
    · rcases a0 with _ | a0'
      · have hm := encLeft_mod2 0 b0 L_tail
        rcases mod2_cases b0 with hb0 | hb0
        · refine local_out_step ?_ (validP_DR (lastSepPos_succ_s_pos 1 0 P_rest2 hv.last_pos)
            (by simp)) ?_ (m' := .DR) (L' := (0, 0) :: L_tail) (P' := (0, 0) :: (0, 2) :: P_rest2)
          · dsimp only [evalLocalCfg]
            rw [hm, hb0, encLeft_zero_sep0, encP_zero_zero, encP_one_one, encP_zero_zero,
              encP_zero_two]
            execute 10
          · apply lex5_of_w4
            · simp [measureMagic, nOddPair_zero_even b0 L_tail hb0, nOddPair_zero_zero]
              try omega
            · simp [measureMagic, fLPair_zero_even b0 L_tail (P_rest2.length + 1) hb0,
                fLPair_zero_zero]
            · simp [measureMagic]
            · rfl
            · simp [measureMagic]
        · refine local_out_step ?_ (validP_DR (lastSepPos_succ_s_pos 1 0 P_rest2 hv.last_pos)
            (push01_ne_nil L_tail)) ?_ (m' := .DR) (L' := push01 L_tail) (P' := (0, 0) :: (0,
              2) :: P_rest2)
          · dsimp only [evalLocalCfg]
            rw [hm, hb0, encLeft_zero_sep1, encP_zero_zero, encP_one_one, ← encLeft_push01,
              encP_zero_zero, encP_zero_two]
            execute 10
          · apply lex5_of_w4
            · simp [measureMagic, nOddPair_zero_odd b0 L_tail hb0, nOddPair_push01_fst,
                nOddPair_bumpHead_fst]
              try omega
            · simp [measureMagic, fLPair_zero_odd b0 L_tail (P_rest2.length + 1) hb0,
                fLPair_push01_fst, fLPair_bumpHead_fst]
            · simp [measureMagic]
            · rfl
            · simp [measureMagic]
      · refine local_out_step ?_ (validP_DR (lastSepPos_succ_s_pos 1 0 P_rest2 hv.last_pos)
          (by simp)) ?_ (m' := .DR) (L' := (a0' + 1, b0) :: L_tail) (P' := (0, 0) :: (0,
            2) :: P_rest2)
        · dsimp only [evalLocalCfg]
          rw [encLeft_cons_simp (a0' + 1) b0 L_tail, encP_zero_zero, encP_one_one, encP_zero_zero,
            encP_zero_two]
          execute 10
        · apply lex5_of_w4
          · simp [measureMagic]; try omega
          · simp [measureMagic]
          · simp [measureMagic]
          · rfl
          · simp [measureMagic]
 -- d2 = 1, s2 = s2' + 2 (10-step rule, s2 >= 2)
    · rcases a0 with _ | a0'
      · have hm := encLeft_mod2 0 b0 L_tail
        rcases mod2_cases b0 with hb0 | hb0
        · refine local_out_step ?_ (validP_DR (lastSepPos_succ_s_pos 1 (s2' + 1) P_rest2
            hv.last_pos)
              (by simp)) ?_ (m' := .DR) (L' := (0, 0) :: L_tail) (P' := (0, 0) :: (0,
                s2' + 3) :: P_rest2)
          · dsimp only [evalLocalCfg]
            rw [hm, hb0, encLeft_zero_sep0, encP_zero_zero, encP_one_succ_s (s2' + 1),
              encP_zero_zero, encP_zero_succ2_s (s2' + 1)]
            execute 10
          · apply lex5_of_w4
            · simp [measureMagic, nOddPair_zero_even b0 L_tail hb0, nOddPair_zero_zero]
              try omega
            · simp [measureMagic, fLPair_zero_even b0 L_tail (P_rest2.length + 1) hb0,
                fLPair_zero_zero]
              try omega
            · simp [measureMagic]
            · rfl
            · simp [measureMagic]
        · refine local_out_step ?_ (validP_DR (lastSepPos_succ_s_pos 1 (s2' + 1) P_rest2
            hv.last_pos) (push01_ne_nil L_tail)) ?_ (m' := .DR) (L' := push01 L_tail) (P' := (0,
              0) :: (0, s2' + 3) :: P_rest2)
          · dsimp only [evalLocalCfg]
            rw [hm, hb0, encLeft_zero_sep1, encP_zero_zero, encP_one_succ_s (s2' + 1),
              ← encLeft_push01, encP_zero_zero, encP_zero_succ2_s (s2' + 1)]
            execute 10
          · apply lex5_of_w4
            · simp [measureMagic, nOddPair_zero_odd b0 L_tail hb0, nOddPair_push01_fst,
                nOddPair_bumpHead_fst]
              try omega
            · simp [measureMagic, fLPair_zero_odd b0 L_tail (P_rest2.length + 1) hb0,
                fLPair_push01_fst, fLPair_bumpHead_fst]
              try omega
            · simp [measureMagic]
            · rfl
            · simp [measureMagic]
      · refine local_out_step ?_ (validP_DR (lastSepPos_succ_s_pos 1 (s2' + 1) P_rest2 hv.last_pos)
          (by simp)) ?_ (m' := .DR) (L' := (a0' + 1, b0) :: L_tail) (P' := (0, 0) :: (0,
            s2' + 3) :: P_rest2)
        · dsimp only [evalLocalCfg]
          rw [encLeft_cons_simp (a0' + 1) b0 L_tail, encP_zero_zero, encP_one_succ_s (s2' + 1),
            encP_zero_zero, encP_zero_succ2_s (s2' + 1)]
          execute 10
        · apply lex5_of_w4
          · simp [measureMagic]; try omega
          · simp [measureMagic]; try omega
          · simp [measureMagic]
          · rfl
          · simp [measureMagic]
 -- d2 = d2' + 2, s2 = 0
    · refine local_out_step ?_ (validP_AL ((lastSepPos_change_head_d (d2' + 2) d2' 0 P_rest2).mp
        hv.last_pos)
          (by intro _; simp)) ?_ (m' := .AL) (L' := (0, 0) :: (a0 + 2, b0) :: L_tail) (P' := (d2',
            0) :: P_rest2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_zero, encP_succ_d (d2' + 1) 0, encP_succ_d d2' 0, encLeft_zero_sep0,
          encLeft_succ (a0 + 1) b0 L_tail, encLeft_succ a0 b0 L_tail]
        execute 3
      · apply lex5_of_w0
        simp [measureMagic, nOddPair_zero_zero, nOddPair_add_two_fst a0 b0 L_tail]
        try omega
 -- d2 = d2' + 2, s2 = 1
    · refine local_out_step ?_ (validP_AL ((lastSepPos_change_head_d (d2' + 2) d2' 1 P_rest2).mp
        hv.last_pos)
          (by intro _; simp)) ?_ (m' := .AL) (L' := (0, 0) :: (a0 + 2, b0) :: L_tail) (P' := (d2',
            1) :: P_rest2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_zero, encP_succ_d (d2' + 1) 1, encP_succ_d d2' 1, encLeft_zero_sep0,
          encLeft_succ (a0 + 1) b0 L_tail, encLeft_succ a0 b0 L_tail]
        execute 3
      · apply lex5_of_w0
        simp [measureMagic, nOddPair_zero_zero, nOddPair_add_two_fst a0 b0 L_tail]
        try omega
 -- d2 = d2' + 2, s2 = s2' + 2
    · refine local_out_step ?_ (validP_AL ((lastSepPos_change_head_d (d2' + 2) d2' (s2' + 2)
        P_rest2).mp hv.last_pos)
          (by intro _; simp)) ?_ (m' := .AL) (L' := (0, 0) :: (a0 + 2, b0) :: L_tail) (P' := (d2',
            s2' + 2) :: P_rest2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_zero, encP_succ_d (d2' + 1) (s2' + 2), encP_succ_d d2' (s2' + 2),
          encLeft_zero_sep0, encLeft_succ (a0 + 1) b0 L_tail, encLeft_succ a0 b0 L_tail]
        execute 3
      · apply lex5_of_w0
        simp [measureMagic, nOddPair_zero_zero, nOddPair_add_two_fst a0 b0 L_tail]
        try omega
 -- Case d1 = 0, s1 = s1' + 1 (s1 >= 1)
  · have ha0_le : a0 ≤ 1 := hv.br_head rfl (by simp)
    rcases P_rest with _ | ⟨hd2, tl2⟩
    · rcases s1' with _ | s1''
      · refine local_out_clean_DR (L' := (a0 + 1, b0) :: L_tail) (R' := (0, 0) :: R_bot) ?_
        dsimp only [evalLocalCfg, cfg_DR]
        rw [encP_zero_one, encP_nil, encRight_zero, encLeft_succ a0 b0 L_tail]
        execute 3
      · refine local_out_step ?_ (validP_DR (by simp)
          (by simp)) ?_ (m' := .DR) (L' := (a0 + 1, b0) :: L_tail) (P' := [(0, s1'' + 1)])
        · dsimp only [evalLocalCfg]
          rw [encP_zero_succ_s (s1'' + 1), encP_zero_s (s1'' + 1), encLeft_succ a0 b0 L_tail]
          execute 3
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha0_le with rfl | rfl
          · apply lex5_of_w4
            · simp [measureMagic, nOddPair_zero_b_fst_eq_one_b b0 L_tail]; try omega
            · simp [measureMagic, fLPair_zero_b_fst_eq_one_b b0 L_tail 0]
            · simp [measureMagic]
            · rfl
            · simp [measureMagic]
          · apply lex5_of_w0
            simp [measureMagic, nOddPair_one_b_fst_eq_two_b b0 L_tail]
            try omega
    · refine local_out_step ?_ (validP_DR hv.last_pos
        (by simp)) ?_ (m' := .DR) (L' := (a0 + 1, b0) :: L_tail) (P' := (0, s1') :: hd2 :: tl2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_succ_s s1', encP_zero_s s1', encLeft_succ a0 b0 L_tail]
        execute 3
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha0_le with rfl | rfl
        · apply lex5_of_w4
          · simp [measureMagic, nOddPair_zero_b_fst_eq_one_b b0 L_tail]; try omega
          · simp [measureMagic, fLPair_zero_b_fst_eq_one_b b0 L_tail (tl2.length + 1)]
            try ring
          · simp [measureMagic]
          · rfl
          · simp [measureMagic]
        · apply lex5_of_w0
          simp [measureMagic, nOddPair_one_b_fst_eq_two_b b0 L_tail]
          try omega
 -- Case d1 = d1' + 1, s1 = 0
  · have ha0_le : a0 ≤ 1 := hv.br_head rfl (by simp)
    refine local_out_step ?_ (validP_DR ((lastSepPos_change_head_d (d1' + 1) d1' 0 P_rest).mp
      hv.last_pos)
        (by simp)) ?_ (m' := .DR) (L' := (a0 + 1, b0) :: L_tail) (P' := (d1', 0) :: P_rest)
    · dsimp only [evalLocalCfg]
      rw [encP_succ_d d1' 0, encLeft_succ a0 b0 L_tail]
      execute 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha0_le with rfl | rfl
      · rcases d1' with _ | d1''
        · apply lex5_of_w4
          · simp [measureMagic, nOddPair_zero_b_fst_eq_one_b b0 L_tail]; try omega
          · simp [measureMagic, fLPair_zero_b_fst_eq_one_b b0 L_tail P_rest.length]; try omega
          · simp [measureMagic]
          · rfl
          · simp [measureMagic]
        · apply lex5_of_w2
          · simp [measureMagic, nOddPair_zero_b_fst_eq_one_b b0 L_tail]; try omega
          · simp [measureMagic, fLPair_zero_b_fst_eq_one_b b0 L_tail P_rest.length]; try ring
          · simp [measureMagic]; try omega
      · apply lex5_of_w0
        simp [measureMagic, nOddPair_one_b_fst_eq_two_b b0 L_tail]
        try omega
 -- Case d1 = d1' + 1, s1 = s1' + 1
  · have ha0_le : a0 ≤ 1 := hv.br_head rfl (by simp)
    refine local_out_step ?_ (validP_DR ((lastSepPos_change_head_d (d1' + 1) d1' (s1' + 1)
      P_rest).mp hv.last_pos)
        (by simp)) ?_ (m' := .DR) (L' := (a0 + 1, b0) :: L_tail) (P' := (d1', s1' + 1) :: P_rest)
    · dsimp only [evalLocalCfg]
      rw [encP_succ_d d1' (s1' + 1), encLeft_succ a0 b0 L_tail]
      execute 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha0_le with rfl | rfl
      · rcases d1' with _ | d1''
        · apply lex5_of_w4
          · simp [measureMagic, nOddPair_zero_b_fst_eq_one_b b0 L_tail]; try omega
          · simp [measureMagic, fLPair_zero_b_fst_eq_one_b b0 L_tail P_rest.length]; try ring
          · simp [measureMagic]
          · rfl
          · simp [measureMagic]
        · apply lex5_of_w2
          · simp [measureMagic, nOddPair_zero_b_fst_eq_one_b b0 L_tail]; try omega
          · simp [measureMagic, fLPair_zero_b_fst_eq_one_b b0 L_tail P_rest.length]; try ring
          · simp [measureMagic]; try omega
      · apply lex5_of_w0
        simp [measureMagic, nOddPair_one_b_fst_eq_two_b b0 L_tail]
        try omega
-- ============================================================================
-- Mode `DR` Local Step (`local_DR_step`)
-- ============================================================================

private theorem local_DR_step (L P R_bot : List (ℕ × ℕ)) (hv : ValidP .DR L P) :
    LocalStepOut .DR L P R_bot := by
  have hp_ne := lastSepPos_ne_nil hv.last_pos
  have hl_ne := hv.nonempty_L (by decide)
  rcases L with _ | ⟨⟨a0, b0⟩, L_tail⟩
  · exact absurd rfl hl_ne
  rcases P with _ | ⟨⟨_ | d1', _ | _ | s1'⟩, P_rest⟩
  · exact absurd rfl hp_ne
 -- Case d1 = 0, s1 = 0
  · rcases P_rest with _ | ⟨⟨_ | _ | _ | d2', _ | _ | s2'⟩, P_rest2⟩
    · have h_false : lastSepPos [(0, 0)] := hv.last_pos
      simp at h_false
 -- d2 = 0, s2 = 0
    · refine local_out_step ?_ (validP_DR hv.last_pos
        (by simp)) ?_ (m' := .DR) (L' := (0, 0) :: (a0, b0) :: L_tail) (P' := (0, 0) :: P_rest2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_zero, encP_zero_zero, encLeft_zero_sep0]
        execute 6
      · apply lex5_of_w4
        · simp [measureMagic, nOddPair_zero_zero]
        · simp [measureMagic, fLPair_zero_zero]
        · simp [measureMagic]
        · rfl
        · simp [measureMagic]
 -- d2 = 0, s2 = 1
    · refine local_out_step ?_ (validP_DR hv.last_pos
        (by simp)) ?_ (m' := .DR) (L' := (0, 0) :: (a0, b0) :: L_tail) (P' := (0, 1) :: P_rest2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_zero, encP_zero_one, encLeft_zero_sep0]
        execute 6
      · apply lex5_of_w4
        · simp [measureMagic, nOddPair_zero_zero]
        · simp [measureMagic, fLPair_zero_zero]
        · simp [measureMagic]
        · rfl
        · simp [measureMagic]
 -- d2 = 0, s2 = s2' + 2
    · refine local_out_step ?_ (validP_DR hv.last_pos
        (by simp)) ?_ (m' := .DR) (L' := (0, 0) :: (a0, b0) :: L_tail) (P' := (0,
          s2' + 2) :: P_rest2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_zero, encP_zero_succ2_s s2', encLeft_zero_sep0]
        execute 6
      · apply lex5_of_w4
        · simp [measureMagic, nOddPair_zero_zero]
        · simp [measureMagic, fLPair_zero_zero]
        · simp [measureMagic]
        · rfl
        · simp [measureMagic]
 -- d2 = 1, s2 = 0
    · rcases P_rest2 with _ | ⟨hd3, tl3⟩
      · have h_false : lastSepPos [(0, 0), (1, 0)] := hv.last_pos
        simp at h_false
      · refine local_out_step ?_ (validP_BR hv.last_pos (by simp)
          (by intro _; simp)) ?_ (m' := .BR) (L' := (0, 0) :: (1, 0) :: (a0,
            b0) :: L_tail) (P' := hd3 :: tl3)
        · dsimp only [evalLocalCfg]
          rw [encP_zero_zero, encP_one_zero, encLeft_zero_sep0, encLeft_one_sep0]
          execute 7
        · apply lex5_of_w4
          · simp [measureMagic, nOddPair_zero_zero, nOddPair_one_zero]; try omega
          · simp [measureMagic, fLPair_zero_zero, fLPair_one_zero]; try omega
          · simp [measureMagic]
          · rfl
          · simp [measureMagic]; try omega
 -- d2 = 1, s2 = 1
    · rcases P_rest2 with _ | ⟨hd3, tl3⟩
      · refine local_out_clean_CR (b0 := 0) (L_tail := (1, 0) :: (a0, b0) :: L_tail) ?_
        dsimp only [evalLocalCfg]
        rw [encP_zero_zero, encP_one_one, encP_nil, encLeft_zero_sep0, encLeft_one_sep0]
        execute 8
      · refine local_out_step ?_ (validP_CR hv.last_pos
          (by simp)) ?_ (m' := .CR) (L' := (0, 0) :: (1, 0) :: (a0,
            b0) :: L_tail) (P' := hd3 :: tl3)
        · dsimp only [evalLocalCfg]
          rw [encP_zero_zero, encP_one_one, encLeft_zero_sep0, encLeft_one_sep0]
          execute 8
        · apply lex5_of_w1
          · simp [measureMagic, nOddPair_zero_zero_snd, nOddPair_one_zero]; try omega
          · simp [measureMagic, fLPair_zero_zero_snd, fLPair_one_zero]; try omega
 -- d2 = 1, s2 = s2' + 2
    · rcases P_rest2 with _ | ⟨hd3, tl3⟩
      · rcases s2' with _ | s2''
        · refine local_out_clean_DR (L' := (0, 0) :: (1, 0) :: (a0, b0) :: L_tail) (R' := (0,
            0) :: R_bot) ?_
          dsimp only [evalLocalCfg, cfg_DR]
          rw [encP_zero_zero, encP_one_succ2_s 0, encP_nil, encRight_zero, encLeft_zero_sep0,
            encLeft_one_sep0]
          execute 11
        · refine local_out_step ?_ (validP_DR (by simp)
            (by simp)) ?_ (m' := .DR) (L' := (0, 0) :: (1, 0) :: (a0,
              b0) :: L_tail) (P' := [(0, s2'' + 1)])
          · dsimp only [evalLocalCfg]
            rw [encP_zero_zero, encP_one_succ2_s (s2'' + 1), encP_zero_s (s2'' + 1),
              encLeft_zero_sep0, encLeft_one_sep0]
            execute 11
          · apply lex5_of_w0
            simp [measureMagic, nOddPair_zero_zero, nOddPair_one_zero]; try omega
      · refine local_out_step ?_ (validP_DR hv.last_pos
          (by simp)) ?_ (m' := .DR) (L' := (0, 0) :: (1, 0) :: (a0, b0) :: L_tail) (P' := (0,
            s2') :: hd3 :: tl3)
        · dsimp only [evalLocalCfg]
          rw [encP_zero_zero, encP_one_succ2_s s2', encP_zero_s s2', encLeft_zero_sep0,
            encLeft_one_sep0]
          execute 11
        · apply lex5_of_w0
          simp [measureMagic, nOddPair_zero_zero, nOddPair_one_zero]; try omega
 -- d2 = 2, s2 = 0
    · refine local_out_step ?_ (validP_AL
        (by
          cases P_rest2 with
          | nil => simp
          | cons _ _ => exact (by simpa [lastSepPos_cons_cons] using hv.last_pos))
          (by intro hd; simp at hd)) ?_ (m' := .AL) (L' := (1, 0) :: (a0, b0) :: L_tail) (P' := (0,
            1) :: P_rest2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_zero, encP_two_zero, encP_zero_one, encLeft_one_sep0]
        execute 8
      · apply lex5_of_w2
        · simp [measureMagic, nOddPair_one_zero]; try omega
        · simp [measureMagic, fLPair_one_zero]; try ring
        · simp [measureMagic]
 -- d2 = 2, s2 = 1
    · refine local_out_step ?_ (validP_AL (lastSepPos_succ_s_pos 2 0 P_rest2 hv.last_pos)
        (by intro hd; simp at hd)) ?_ (m' := .AL) (L' := (1, 0) :: (a0, b0) :: L_tail) (P' := (0,
          2) :: P_rest2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_zero, encP_two_s 1, encP_zero_two, encLeft_one_sep0]
        execute 8
      · apply lex5_of_w2
        · simp [measureMagic, nOddPair_one_zero]; try omega
        · simp [measureMagic, fLPair_one_zero]; try ring
        · simp [measureMagic]
 -- d2 = 2, s2 = s2' + 2
    · refine local_out_step ?_ (validP_AL (lastSepPos_succ_s_pos 2 (s2' + 1) P_rest2 hv.last_pos)
        (by intro hd; simp at hd)) ?_ (m' := .AL) (L' := (1, 0) :: (a0, b0) :: L_tail) (P' := (0,
          s2' + 3) :: P_rest2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_zero, encP_two_s (s2' + 2), encP_zero_succ_s (s2' + 2), encLeft_one_sep0]
        execute 8
      · apply lex5_of_w2
        · simp [measureMagic, nOddPair_one_zero]; try omega
        · simp [measureMagic, fLPair_one_zero]; try ring
        · simp [measureMagic]
 -- d2 = d2' + 3, s2 = 0
    · refine local_out_step ?_ (validP_AL ((lastSepPos_change_head_d (d2' + 3) d2' 0 P_rest2).mp
        hv.last_pos)
          (by intro _; simp)) ?_ (m' := .AL) (L' := (0, 0) :: (1, 0) :: (a0,
            b0) :: L_tail) (P' := (d2', 0) :: P_rest2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_zero, encP_succ_d (d2' + 2) 0, encP_succ_d (d2' + 1) 0, encP_succ_d d2' 0,
          encLeft_zero_sep0, encLeft_one_sep0]
        execute 6
      · apply lex5_of_w0
        simp [measureMagic, nOddPair_zero_zero, nOddPair_one_zero]; try omega
 -- d2 = d2' + 3, s2 = 1
    · refine local_out_step ?_ (validP_AL ((lastSepPos_change_head_d (d2' + 3) d2' 1 P_rest2).mp
        hv.last_pos)
          (by intro _; simp)) ?_ (m' := .AL) (L' := (0, 0) :: (1, 0) :: (a0,
            b0) :: L_tail) (P' := (d2', 1) :: P_rest2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_zero, encP_succ_d (d2' + 2) 1, encP_succ_d (d2' + 1) 1, encP_succ_d d2' 1,
          encLeft_zero_sep0, encLeft_one_sep0]
        execute 6
      · apply lex5_of_w0
        simp [measureMagic, nOddPair_zero_zero, nOddPair_one_zero]; try omega
 -- d2 = d2' + 3, s2 = s2' + 2
    · refine local_out_step ?_ (validP_AL ((lastSepPos_change_head_d (d2' + 3) d2' (s2' + 2)
        P_rest2).mp hv.last_pos)
          (by intro _; simp)) ?_ (m' := .AL) (L' := (0, 0) :: (1, 0) :: (a0,
            b0) :: L_tail) (P' := (d2', s2' + 2) :: P_rest2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_zero, encP_succ_d (d2' + 2) (s2' + 2), encP_succ_d (d2' + 1) (s2' + 2),
          encP_succ_d d2' (s2' + 2), encLeft_zero_sep0, encLeft_one_sep0]
        execute 6
      · apply lex5_of_w0
        simp [measureMagic, nOddPair_zero_zero, nOddPair_one_zero]; try omega
 -- Case d1 = 0, s1 = 1
  · rcases P_rest with _ | ⟨⟨d2, s2⟩, P_rest2⟩
    · refine local_out_clean_AL (L' := (0, 0) :: (a0, b0) :: L_tail) (R' := bumpHead R_bot) ?_
      dsimp only [evalLocalCfg, cfg_AL]
      rw [encP_zero_one, encP_nil, encLeft_zero_sep0]
      execute 3
    · refine local_out_step ?_ (validP_AL ((lastSepPos_change_head_d d2 (d2 + 1) s2 P_rest2).mp
        hv.last_pos)
          (by intro _; simp)) ?_ (m' := .AL) (L' := (0, 0) :: (a0, b0) :: L_tail) (P' := (d2 + 1,
            s2) :: P_rest2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_one, encP_succ_d d2 s2 P_rest2 R_bot, encLeft_zero_sep0]
        execute 3
      · apply lex5_of_w1
        · simp [measureMagic, nOddPair_zero_zero]; try omega
        · simp [measureMagic, fLPair_zero_zero]; try ring_nf; try omega
 -- Case d1 = 0, s1 = s1' + 2
  · rcases P_rest with _ | ⟨hd2, tl2⟩
    · rcases s1' with _ | s1''
      · refine local_out_clean_AL (L' := (0, 0) :: (a0, b0) :: L_tail) (R' := (0, 0) :: R_bot) ?_
        dsimp only [evalLocalCfg, cfg_AL]
        rw [encP_zero_two, encP_nil, encRight_zero, encLeft_zero_sep0]
        execute 3
      · refine local_out_step ?_ (validP_AL (by simp)
          (by intro hd; simp at hd)) ?_ (m' := .AL) (L' := (0, 0) :: (a0,
            b0) :: L_tail) (P' := [(0, s1'' + 1)])
        · dsimp only [evalLocalCfg]
          rw [encP_zero_succ2_s (s1'' + 1), encP_zero_s (s1'' + 1), encLeft_zero_sep0]
          execute 3
        · apply lex5_of_w0
          simp [measureMagic, nOddPair_zero_zero]; try omega
    · refine local_out_step ?_ (validP_AL hv.last_pos
        (by intro hd; simp at hd)) ?_ (m' := .AL) (L' := (0, 0) :: (a0, b0) :: L_tail) (P' := (0,
          s1') :: hd2 :: tl2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_succ2_s s1', encP_zero_s s1', encLeft_zero_sep0]
        execute 3
      · apply lex5_of_w0
        simp [measureMagic, nOddPair_zero_zero]; try omega
 -- Case d1 = d1' + 1, s1 = 0 (halts in 1 step at state E on 1)
  · refine local_out_halt (cfg' :=
      ⟨some E,
        ⟨1, (0 : Fin 2) >> encLeft ((a0, b0) :: L_tail),
          ((([1] : List (Fin 2)) ^ d1') +>
            ((([0] : List (Fin 2)) ^ 1) +> encP P_rest R_bot))⟩⟩) ?_ rfl
    dsimp only [evalLocalCfg]
    rw [encP_succ_d d1' 0, encP_cons_simp d1' 0]
    execute 1
 -- Case d1 = d1' + 1, s1 = 1
  · refine local_out_halt (cfg' :=
      ⟨some E,
        ⟨1, (0 : Fin 2) >> encLeft ((a0, b0) :: L_tail),
          ((([1] : List (Fin 2)) ^ d1') +>
            ((([0] : List (Fin 2)) ^ 2) +> encP P_rest R_bot))⟩⟩) ?_ rfl
    dsimp only [evalLocalCfg]
    rw [encP_succ_d d1' 1, encP_cons_simp d1' 1]
    execute 1
 -- Case d1 = d1' + 1, s1 = s1' + 2
  · refine local_out_halt (cfg' :=
      ⟨some E,
        ⟨1, (0 : Fin 2) >> encLeft ((a0, b0) :: L_tail),
          ((([1] : List (Fin 2)) ^ d1') +>
            ((([0] : List (Fin 2)) ^ (1 + (s1' + 2))) +> encP P_rest R_bot))⟩⟩) ?_ rfl
    dsimp only [evalLocalCfg]
    rw [encP_succ_d d1' (s1' + 2), encP_cons_simp d1' (s1' + 2)]
    execute 1

-- ============================================================================
-- Mode `CR` Local Step (`local_CR_step`)
-- ============================================================================

private theorem local_CR_step (L P R_bot : List (ℕ × ℕ)) (hv : ValidP .CR L P) :
    LocalStepOut .CR L P R_bot := by
  have hp_ne := lastSepPos_ne_nil hv.last_pos
  have hl_ne := hv.nonempty_L (by decide)
  rcases L with _ | ⟨⟨a0, b0⟩, L_tail⟩
  · exact absurd rfl hl_ne
  have ha0 : a0 = 0 := hv.cr_head rfl
  subst ha0
  rcases P with _ | ⟨⟨_ | _ | d1', _ | _ | s1'⟩, P_rest⟩
  · exact absurd rfl hp_ne
 -- d1 = 0, s1 = 0
  · rcases P_rest with _ | ⟨hd2, tl2⟩
    · have h_false : lastSepPos [(0, 0)] := hv.last_pos
      simp at h_false
    · refine local_out_step ?_ (validP_BR hv.last_pos (by simp)
        (by intro _; simp)) ?_ (m' := .BR) (L' := (0, 1) :: (0, b0) :: L_tail) (P' := hd2 :: tl2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_zero, encLeft_zero_sep1]
        execute 2
      · apply lex5_of_w4
        · simp [measureMagic, nOddPair_zero_one_cons]
        · simp [measureMagic, fLPair_zero_one_cons]
        · simp [measureMagic]
        · rfl
        · simp [measureMagic]; try omega
 -- d1 = 0, s1 = 1
  · rcases P_rest with _ | ⟨hd2, tl2⟩
    · refine local_out_clean_CR (b0 := 1) (L_tail := (0, b0) :: L_tail) ?_
      dsimp only [evalLocalCfg]
      rw [encP_zero_one, encP_nil, encLeft_zero_sep1]
      execute 3
    · refine local_out_step ?_ (validP_CR hv.last_pos
        (by simp)) ?_ (m' := .CR) (L' := (0, 1) :: (0, b0) :: L_tail) (P' := hd2 :: tl2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_one, encLeft_zero_sep1]
        execute 3
      · apply lex5_of_w1
        · simp [measureMagic, nOddPair_zero_one_cons_snd]; try omega
        · simp [measureMagic, fLPair_zero_one_cons_snd]; try omega
 -- d1 = 0, s1 = s1' + 2
  · rcases P_rest with _ | ⟨hd2, tl2⟩
    · rcases s1' with _ | s1''
      · refine local_out_clean_DR (L' := (0, 1) :: (0, b0) :: L_tail) (R' := (0, 0) :: R_bot) ?_
        dsimp only [evalLocalCfg, cfg_DR]
        rw [encP_zero_two, encP_nil, encRight_zero, encLeft_zero_sep1]
        execute 6
      · refine local_out_step ?_ (validP_DR (by simp)
          (by simp)) ?_ (m' := .DR) (L' := (0, 1) :: (0, b0) :: L_tail) (P' := [(0, s1'' + 1)])
        · dsimp only [evalLocalCfg]
          rw [encP_zero_succ2_s (s1'' + 1), encP_zero_s (s1'' + 1), encLeft_zero_sep1]
          execute 6
        · apply lex5_of_w0
          simp [measureMagic, nOddPair_zero_one_cons]; try omega
    · refine local_out_step ?_ (validP_DR hv.last_pos
        (by simp)) ?_ (m' := .DR) (L' := (0, 1) :: (0, b0) :: L_tail) (P' := (0, s1') :: hd2 :: tl2)
      · dsimp only [evalLocalCfg]
        rw [encP_zero_succ2_s s1', encP_zero_s s1', encLeft_zero_sep1]
        execute 6
      · apply lex5_of_w0
        simp [measureMagic, nOddPair_zero_one_cons]; try omega
 -- d1 = 1, s1 = 0 (7-step rule)
  · rcases P_rest with _ | ⟨hd2, tl2⟩
    · have h_false : lastSepPos [(1, 0)] := hv.last_pos
      simp at h_false
    · refine local_out_step ?_ (validP_DR hv.last_pos
        (by simp)) ?_ (m' := .DR) (L' := (2, b0) :: L_tail) (P' := (0, 0) :: hd2 :: tl2)
      · dsimp only [evalLocalCfg]
        have hm := encLeft_mod2 0 b0 L_tail
        have hm2 := encLeft_mod2 2 b0 L_tail
        rw [encP_one_zero, encP_zero_zero, hm, hm2]
        rcases mod2_cases b0 with hb | hb
        · rw [hb, encLeft_zero_sep0, encLeft_two_sep0]
          execute 7
        · rw [hb, encLeft_zero_sep1, encLeft_two_sep1]
          execute 7
      · apply lex5_of_w0
        have hn : (nOddPair ((0, b0) :: L_tail)).2 = 1 + (nOddPair ((2, b0) :: L_tail)).1 := by
          simp [nOddPair]
        simp [measureMagic, hn]; try omega
 -- d1 = 1, s1 = 1 (7-step rule)
  · refine local_out_step ?_ (validP_DR ((lastSepPos_change_head_d 1 0 1 P_rest).mp hv.last_pos)
      (by simp)) ?_ (m' := .DR) (L' := (2, b0) :: L_tail) (P' := (0, 1) :: P_rest)
    · dsimp only [evalLocalCfg]
      have hm := encLeft_mod2 0 b0 L_tail
      have hm2 := encLeft_mod2 2 b0 L_tail
      rw [encP_one_one, encP_zero_one, hm, hm2]
      rcases mod2_cases b0 with hb | hb
      · rw [hb, encLeft_zero_sep0, encLeft_two_sep0]
        execute 7
      · rw [hb, encLeft_zero_sep1, encLeft_two_sep1]
        execute 7
    · apply lex5_of_w0
      have hn : (nOddPair ((0, b0) :: L_tail)).2 = 1 + (nOddPair ((2, b0) :: L_tail)).1 := by
        simp [nOddPair]
      simp [measureMagic, hn]; try omega
 -- d1 = 1, s1 = s1' + 2 (7-step rule)
  · refine local_out_step ?_ (validP_DR ((lastSepPos_change_head_d 1 0 (s1' + 2) P_rest).mp
      hv.last_pos)
        (by simp)) ?_ (m' := .DR) (L' := (2, b0) :: L_tail) (P' := (0, s1' + 2) :: P_rest)
    · dsimp only [evalLocalCfg]
      have hm := encLeft_mod2 0 b0 L_tail
      have hm2 := encLeft_mod2 2 b0 L_tail
      rw [encP_one_succ2_s s1', encP_zero_succ2_s s1', hm, hm2]
      rcases mod2_cases b0 with hb | hb
      · rw [hb, encLeft_zero_sep0, encLeft_two_sep0]
        execute 7
      · rw [hb, encLeft_zero_sep1, encLeft_two_sep1]
        execute 7
    · apply lex5_of_w0
      have hn : (nOddPair ((0, b0) :: L_tail)).2 = 1 + (nOddPair ((2, b0) :: L_tail)).1 := by
        simp [nOddPair]
      simp [measureMagic, hn]; try omega
 -- d1 = d1' + 2, s1 = 0
  · refine local_out_step ?_ (validP_AL ((lastSepPos_change_head_d (d1' + 2) d1' 0 P_rest).mp
      hv.last_pos)
        (by intro _; simp)) ?_ (m' := .AL) (L' := (0, 1) :: (0, b0) :: L_tail) (P' := (d1',
          0) :: P_rest)
    · dsimp only [evalLocalCfg]
      rw [encP_succ_d (d1' + 1) 0, encP_succ_d d1' 0, encLeft_zero_sep1]
      execute 1
    · apply lex5_of_w0
      simp [measureMagic, nOddPair_zero_one_cons]; try omega
 -- d1 = d1' + 2, s1 = 1
  · refine local_out_step ?_ (validP_AL ((lastSepPos_change_head_d (d1' + 2) d1' 1 P_rest).mp
      hv.last_pos)
        (by intro _; simp)) ?_ (m' := .AL) (L' := (0, 1) :: (0, b0) :: L_tail) (P' := (d1',
          1) :: P_rest)
    · dsimp only [evalLocalCfg]
      rw [encP_succ_d (d1' + 1) 1, encP_succ_d d1' 1, encLeft_zero_sep1]
      execute 1
    · apply lex5_of_w0
      simp [measureMagic, nOddPair_zero_one_cons]; try omega
 -- d1 = d1' + 2, s1 = s1' + 2
  · refine local_out_step ?_ (validP_AL ((lastSepPos_change_head_d (d1' + 2) d1' (s1' + 2)
      P_rest).mp hv.last_pos)
        (by intro _; simp)) ?_ (m' := .AL) (L' := (0, 1) :: (0, b0) :: L_tail) (P' := (d1',
          s1' + 2) :: P_rest)
    · dsimp only [evalLocalCfg]
      rw [encP_succ_d (d1' + 1) (s1' + 2), encP_succ_d d1' (s1' + 2), encLeft_zero_sep1]
      execute 1
    · apply lex5_of_w0
      simp [measureMagic, nOddPair_zero_one_cons]; try omega

-- ============================================================================
-- Local 4-Mode Termination (`local_P_step` and `local_P_run`)
-- ============================================================================

private theorem local_P_step (m : LocalMode) (L P R_bot : List (ℕ × ℕ)) (hv : ValidP m L P) :
    LocalStepOut m L P R_bot := by
  cases m with
  | AL => exact local_AL_step L P R_bot hv
  | BR => exact local_BR_step L P R_bot hv
  | DR => exact local_DR_step L P R_bot hv
  | CR => exact local_CR_step L P R_bot hv

private theorem local_P_run (m : LocalMode) (L P R_bot : List (ℕ × ℕ)) (hv : ValidP m L P) :
    ∃ cfg', ((evalLocalCfg m L P R_bot) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  have key : ∀ v, ∀ m L P, measureMagic m L P = v → ValidP m L P →
      ∃ cfg', ((evalLocalCfg m L P R_bot) [target_tm]⊢⁺ cfg') ∧
              (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
    intro v
    refine lex5_ind (fun v => ∀ m L P, measureMagic m L P = v → ValidP m L P →
      ∃ cfg', ((evalLocalCfg m L P R_bot) [target_tm]⊢⁺ cfg') ∧
              (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)) ?_ v
    intro x ih m L P hmeas hv'
    rcases local_P_step m L P R_bot hv' with hout | ⟨m', L', P', hstep, hv'', hlex⟩
    · exact hout
    · subst hmeas
      obtain ⟨cfg', hstep2, hfin⟩ := ih (measureMagic m' L' P') hlex m' L' P' rfl hv''
      exact ⟨cfg', stepPlus_trans hstep hstep2, hfin⟩
  exact key (measureMagic m L P) m L P rfl hv

-- ============================================================================
-- Canonical Stack Mode Closure (`mode_AL_closed`, `mode_BR_closed`, `mode_DR_closed`)
-- ============================================================================

private theorem mode_AL_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AL L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | _ | a', b⟩, L'⟩
  · refine ⟨cfg_BR [(0, 0)] R, ?_, Or.inl ⟨.BR, [(0, 0)], R, rfl⟩⟩
    unfold cfg_AL cfg_BR
    rw [encLeft_nil, encLeft_zero_sep0]
    execute 1
  · have hm := encLeft_mod2 0 b L'
    rcases mod2_cases b with hb | hb
    · refine ⟨cfg_AL L' ((0, 0) :: R), ?_, Or.inl ⟨.AL, L', (0, 0) :: R, rfl⟩⟩
      have h_eq : cfg_AL ((0, b) :: L') R = cfg_AL (pushZeros 1 L') R := by
        unfold cfg_AL; rw [hm, hb]; rfl
      rw [h_eq]
      exact walkL_AL_zeros 0 L' R
    · refine ⟨cfg_BR (bumpHead L') ((0, 0) :: R), ?_, Or.inl ⟨.BR, bumpHead L', (0, 0) :: R, rfl⟩⟩
      unfold cfg_AL cfg_BR
      rw [hm, hb, encLeft_zero_sep1, encRight_zero]
      execute 3
  · have hm := encLeft_mod2 1 b L'
    rcases mod2_cases b with hb | hb
    · refine ⟨cfg_AL ((0, 0) :: L') (bumpHead R), ?_, Or.inl ⟨.AL, (0, 0) :: L', bumpHead R, rfl⟩⟩
      unfold cfg_AL
      rw [hm, hb, encLeft_one_sep0, encLeft_zero_sep0]
      execute 9
    · refine ⟨cfg_AL (push01 L') (bumpHead R), ?_, Or.inl ⟨.AL, push01 L', bumpHead R, rfl⟩⟩
      unfold cfg_AL
      rw [hm, hb, encLeft_one_sep1, ← encLeft_push01]
      execute 9
  · rcases a' with _ | a''
    · have hm := encLeft_mod2 2 b L'
      rcases mod2_cases b with hb | hb
      · refine
          ⟨cfg_DR ((0, 0) :: L') ((0, 0) :: R), ?_, Or.inl ⟨.DR, (0, 0) :: L', (0, 0) :: R, rfl⟩⟩
        unfold cfg_AL cfg_DR
        rw [hm, hb, encLeft_two_sep0, encLeft_zero_sep0, encRight_zero]
        execute 5
      · refine ⟨cfg_DR (push01 L') ((0, 0) :: R), ?_, Or.inl ⟨.DR, push01 L', (0, 0) :: R, rfl⟩⟩
        unfold cfg_AL cfg_DR
        rw [hm, hb, encLeft_two_sep1, ← encLeft_push01, encRight_zero]
        execute 5
    · refine
        ⟨cfg_DR ((a'' + 1, b) :: L') ((0, 0) :: R), ?_, Or.inl
          ⟨.DR, (a'' + 1, b) :: L', (0, 0) :: R, rfl⟩⟩
      unfold cfg_AL cfg_DR
      rw [encLeft_succ (a'' + 2) b L', encLeft_succ (a'' + 1) b L',
        encLeft_cons_simp (a'' + 1) b L', encRight_zero]
      execute 5

private theorem mode_BR_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | d1', c1⟩, R'⟩
  · refine ⟨cfg_DR L [], ?_, Or.inl ⟨.DR, L, [], rfl⟩⟩
    unfold cfg_BR cfg_DR
    rw [encRight_nil]
    execute 2
  · rcases R' with _ | ⟨⟨_ | _ | d2', c2⟩, R''⟩
    · refine ⟨cfg_DR (bumpHead L) [], ?_, Or.inl ⟨.DR, bumpHead L, [], rfl⟩⟩
      unfold cfg_BR cfg_DR
      rw [encRight_mod1 0 c1 [], encRight_zero, encRight_nil]
      execute 1
    · refine
        ⟨cfg_BR ((0, 0) :: bumpHead (bumpHead L)) R'', ?_, Or.inl
          ⟨.BR, (0, 0) :: bumpHead (bumpHead L), R'', rfl⟩⟩
      unfold cfg_BR
      rw [encRight_mod1 0 c1 _, encRight_zero, encRight_mod1 0 c2 R'', encRight_zero,
        encLeft_zero_sep0]
      execute 4
    · have h1 : (cfg_BR L ((0, c1) :: (1, c2) :: R'')) [target_tm]⊢⁺
          evalLocalCfg .AL (bumpHead (bumpHead L)) [(0, 1)] R'' := by
        dsimp only [cfg_BR, evalLocalCfg]
        rw [encRight_mod1 0 c1 _, encRight_zero, encRight_mod1 1 c2 R'', encRight_one,
          encP_zero_one, encP_nil]
        execute 5
      have hv : ValidP .AL (bumpHead (bumpHead L)) [(0, 1)] :=
        validP_AL (by simp) (by intro hd; simp at hd)
      obtain ⟨cfg', h2, h3⟩ := local_P_run .AL (bumpHead (bumpHead L)) [(0, 1)] R'' hv
      exact ⟨cfg', stepPlus_trans h1 h2, h3⟩
    · refine
        ⟨cfg_AL ((0, 0) :: bumpHead (bumpHead L)) ((d2', 0) :: R''), ?_, Or.inl
          ⟨.AL, (0, 0) :: bumpHead (bumpHead L), (d2', 0) :: R'', rfl⟩⟩
      unfold cfg_BR cfg_AL
      rw [encRight_mod1 0 c1 _, encRight_zero, encRight_mod1 (d2' + 2) c2 R'',
        encRight_succ (d2' + 1) 0 R'', encRight_succ d2' 0 R'', encLeft_zero_sep0]
      execute 3
  · refine ⟨cfg_DR (bumpHead L) ((d1', 0) :: R'), ?_, Or.inl ⟨.DR, bumpHead L, (d1', 0) :: R', rfl⟩⟩
    unfold cfg_BR cfg_DR
    rw [encRight_mod1 (d1' + 1) c1 R', encRight_succ d1' 0 R']
    execute 1

private theorem mode_DR_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DR L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | d1', c1⟩, R'⟩
  · refine ⟨cfg_DR L [(0, 0)], ?_, Or.inl ⟨.DR, L, [(0, 0)], rfl⟩⟩
    unfold cfg_DR
    rw [encRight_nil, encRight_zero, encRight_nil]
    execute 2
  · rcases R' with _ | ⟨⟨_ | _ | _ | d2', c2⟩, R''⟩
    · refine ⟨cfg_AL ((0, 0) :: L) [(0, 0)], ?_, Or.inl ⟨.AL, (0, 0) :: L, [(0, 0)], rfl⟩⟩
      unfold cfg_DR cfg_AL
      rw [encRight_mod1 0 c1 [], encRight_zero, encRight_nil, encLeft_zero_sep0]
      execute 3
    · refine
        ⟨cfg_DR ((0, 0) :: L) ((0, 0) :: R''), ?_, Or.inl ⟨.DR, (0, 0) :: L, (0, 0) :: R'', rfl⟩⟩
      have h_eq : cfg_DR L ((0, c1) :: (0,
        c2) :: R'') = cfg_DR L (pushZeros 1 ((0, 0) :: R'')) := by
        unfold cfg_DR; rw [encRight_mod1 0 c1 _, encRight_zero, encRight_mod1 0 c2 R'']; rfl
      rw [h_eq]
      exact walkR_DR_zeros 0 L R''
    · refine ⟨cfg_BR ((0, 0) :: (1, 0) :: L) R'', ?_, Or.inl ⟨.BR, (0, 0) :: (1, 0) :: L, R'', rfl⟩⟩
      unfold cfg_DR cfg_BR
      rw [encRight_mod1 0 c1 _, encRight_zero, encRight_mod1 1 c2 R'', encRight_one,
        encLeft_zero_sep0, encLeft_one_sep0]
      execute 7
    · have h1 : (cfg_DR L ((0, c1) :: (2, c2) :: R'')) [target_tm]⊢⁺
          evalLocalCfg .AL ((1, 0) :: L) [(0, 1)] R'' := by
        dsimp only [cfg_DR, evalLocalCfg]
        rw [encRight_mod1 0 c1 _, encRight_zero, encRight_mod1 2 c2 R'', encRight_two,
          encLeft_one_sep0, encP_zero_one, encP_nil]
        execute 8
      have hv : ValidP .AL ((1, 0) :: L) [(0, 1)] :=
        validP_AL (by simp) (by intro hd; simp at hd)
      obtain ⟨cfg', h2, h3⟩ := local_P_run .AL ((1, 0) :: L) [(0, 1)] R'' hv
      exact ⟨cfg', stepPlus_trans h1 h2, h3⟩
    · refine
        ⟨cfg_AL ((0, 0) :: (1, 0) :: L) ((d2', 0) :: R''), ?_, Or.inl
          ⟨.AL, (0, 0) :: (1, 0) :: L, (d2', 0) :: R'', rfl⟩⟩
      unfold cfg_DR cfg_AL
      rw [encRight_mod1 0 c1 _, encRight_zero, encRight_mod1 (d2' + 3) c2 R'',
        encRight_succ (d2' + 2) 0 R'', encRight_succ (d2' + 1) 0 R'', encRight_succ d2' 0 R'',
          encLeft_zero_sep0, encLeft_one_sep0]
      execute 6
  · refine
      ⟨⟨some E,
        ⟨1, (0 : Fin 2) >> encLeft L,
          ((([1] : List (Fin 2)) ^ d1') +> ((([0] : List (Fin 2)) ^ 1) +> encRight R'))⟩⟩, ?_,
            Or.inr rfl⟩
    unfold cfg_DR
    rw [encRight_mod1 (d1' + 1) c1 R', encRight_succ d1' 0 R', encRight_cons_simp d1' 0 R']
    execute 1

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | AL => exact mode_AL_closed L R
  | BR => exact mode_BR_closed L R
  | DR => exact mode_DR_closed L R

-- ============================================================================
-- Audit Obligations for `IsStackCryptid`
-- ============================================================================

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.AL, [(2, 0)], [(0, 0), (1, 0), (0, 0)], ?_, by decide,
    ⟨(2, 0), by decide, by decide⟩⟩
  rw [init_nil]
  dsimp only [evalStackCfg, cfg_AL]
  rw [encLeft_two_sep0, encLeft_nil, zero_cons_default,
    encRight_zero, encRight_one, encRight_zero, encRight_nil]
  execute 36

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
  · rw [encLeft_succ, encLeft_cons_simp] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp at h1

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
  · rw [encRight_succ, encRight_cons_simp] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp at h1

private theorem valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | AL => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | BR => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | DR => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩

-- ============================================================================
-- Multi-Step Contractions, Return-Mode Non-Halting Closures & ValidStack394
-- ============================================================================

private def push10_394 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | k + 1, L => (1, 0) :: push10_394 k L

private def iterBump00_394 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, R => R
  | k + 1, R => iterBump00_394 k ((0, 0) :: bumpHead R)

private def iterBump2_394 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | k + 1, L => iterBump2_394 k ((0, 0) :: bumpHead (bumpHead L))

private theorem step_AL_one_s0 (L R : List (ℕ × ℕ)) :
    (cfg_AL ((1, 0) :: L) R) [target_tm]⊢⁺ cfg_AL ((0, 0) :: L) (bumpHead R) := by
  unfold cfg_AL
  rw [encLeft_one_sep0, encLeft_zero_sep0]
  execute 9

private theorem step_AL_one_s0_sweep (L R : List (ℕ × ℕ)) :
    (cfg_AL ((1, 0) :: L) R) [target_tm]⊢⁺ cfg_AL L ((0, 0) :: bumpHead R) :=
  stepPlus_trans (step_AL_one_s0 L R) (step_AL_zero_zero L (bumpHead R))

private theorem drain_AL_ones_s0 (k : ℕ) : ∀ (L R : List (ℕ × ℕ)),
    (cfg_AL (push10_394 (k + 1) L) R) [target_tm]⊢⁺
    cfg_AL L (iterBump00_394 (k + 1) R) := by
  induction k with
  | zero =>
    intro L R
    simp only [push10_394, iterBump00_394]
    exact step_AL_one_s0_sweep L R
  | succ k ih =>
    intro L R
    simp only [push10_394, iterBump00_394]
    exact stepPlus_trans (step_AL_one_s0_sweep (push10_394 (k + 1) L) R)
      (ih L ((0, 0) :: bumpHead R))

private theorem step_BR_double_zero (L R : List (ℕ × ℕ)) :
    (cfg_BR L ((0, 0) :: (0, 0) :: R)) [target_tm]⊢⁺
    cfg_BR ((0, 0) :: bumpHead (bumpHead L)) R := by
  unfold cfg_BR
  rw [encRight_zero ((0, 0) :: R), encRight_zero R, encLeft_zero_sep0]
  execute 4

private theorem drain_BR_double_zeros (k : ℕ) : ∀ (L R : List (ℕ × ℕ)),
    (cfg_BR L (pushZeros (2 * (k + 1)) R)) [target_tm]⊢⁺
    cfg_BR (iterBump2_394 (k + 1) L) R := by
  induction k with
  | zero =>
    intro L R
    simp only [pushZeros, iterBump2_394]
    exact step_BR_double_zero L R
  | succ k ih =>
    intro L R
    have heq : 2 * (k + 1 + 1) = (2 * (k + 1)) + 1 + 1 := by omega
    rw [heq, pushZeros_succ, pushZeros_succ]
    simp only [iterBump2_394]
    exact stepPlus_trans (step_BR_double_zero L (pushZeros (2 * (k + 1)) R))
      (ih ((0, 0) :: bumpHead (bumpHead L)) R)

private theorem mode_AL_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AL L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨_ | _ | a', b⟩, L'⟩
  · refine ⟨cfg_BR [(0, 0)] R, ?_, ⟨.BR, [(0, 0)], R, rfl⟩⟩
    unfold cfg_AL cfg_BR
    rw [encLeft_nil, encLeft_zero_sep0]
    execute 1
  · have hm := encLeft_mod2 0 b L'
    rcases mod2_cases b with hb | hb
    · refine ⟨cfg_AL L' ((0, 0) :: R), ?_, ⟨.AL, L', (0, 0) :: R, rfl⟩⟩
      have h_eq : cfg_AL ((0, b) :: L') R = cfg_AL (pushZeros 1 L') R := by
        unfold cfg_AL; rw [hm, hb]; rfl
      rw [h_eq]
      exact walkL_AL_zeros 0 L' R
    · refine ⟨cfg_BR (bumpHead L') ((0, 0) :: R), ?_, ⟨.BR, bumpHead L', (0, 0) :: R, rfl⟩⟩
      unfold cfg_AL cfg_BR
      rw [hm, hb, encLeft_zero_sep1, encRight_zero]
      execute 3
  · have hm := encLeft_mod2 1 b L'
    rcases mod2_cases b with hb | hb
    · refine ⟨cfg_AL ((0, 0) :: L') (bumpHead R), ?_, ⟨.AL, (0, 0) :: L', bumpHead R, rfl⟩⟩
      unfold cfg_AL
      rw [hm, hb, encLeft_one_sep0, encLeft_zero_sep0]
      execute 9
    · refine ⟨cfg_AL (push01 L') (bumpHead R), ?_, ⟨.AL, push01 L', bumpHead R, rfl⟩⟩
      unfold cfg_AL
      rw [hm, hb, encLeft_one_sep1, ← encLeft_push01]
      execute 9
  · rcases a' with _ | a''
    · have hm := encLeft_mod2 2 b L'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_DR ((0, 0) :: L') ((0, 0) :: R), ?_, ⟨.DR, (0, 0) :: L', (0, 0) :: R, rfl⟩⟩
        unfold cfg_AL cfg_DR
        rw [hm, hb, encLeft_two_sep0, encLeft_zero_sep0, encRight_zero]
        execute 5
      · refine ⟨cfg_DR (push01 L') ((0, 0) :: R), ?_, ⟨.DR, push01 L', (0, 0) :: R, rfl⟩⟩
        unfold cfg_AL cfg_DR
        rw [hm, hb, encLeft_two_sep1, ← encLeft_push01, encRight_zero]
        execute 5
    · refine
        ⟨cfg_DR ((a'' + 1, b) :: L') ((0, 0) :: R), ?_, ⟨.DR, (a'' + 1, b) :: L', (0, 0) :: R, rfl⟩⟩
      unfold cfg_AL cfg_DR
      rw [encLeft_succ (a'' + 2) b L', encLeft_succ (a'' + 1) b L',
        encLeft_cons_simp (a'' + 1) b L', encRight_zero]
      execute 5

private def SafeBR394 (R : List (ℕ × ℕ)) : Prop :=
  ∀ c1 c2 R'', R ≠ (0, c1) :: (1, c2) :: R''

private theorem mode_BR_safe_nonhalting (L R : List (ℕ × ℕ)) (hR : SafeBR394 R) :
    ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨_ | d1', c1⟩, R'⟩
  · refine ⟨cfg_DR L [], ?_, ⟨.DR, L, [], rfl⟩⟩
    unfold cfg_BR cfg_DR
    rw [encRight_nil]
    execute 2
  · rcases R' with _ | ⟨⟨_ | _ | d2', c2⟩, R''⟩
    · refine ⟨cfg_DR (bumpHead L) [], ?_, ⟨.DR, bumpHead L, [], rfl⟩⟩
      unfold cfg_BR cfg_DR
      rw [encRight_mod1 0 c1 [], encRight_zero, encRight_nil]
      execute 1
    · refine
        ⟨cfg_BR ((0, 0) :: bumpHead (bumpHead L)) R'', ?_,
          ⟨.BR, (0, 0) :: bumpHead (bumpHead L), R'', rfl⟩⟩
      unfold cfg_BR
      rw [encRight_mod1 0 c1 _, encRight_zero, encRight_mod1 0 c2 R'', encRight_zero,
        encLeft_zero_sep0]
      execute 4
    · exact False.elim (hR c1 c2 R'' rfl)
    · refine ⟨cfg_AL ((0, 0) :: bumpHead (bumpHead L)) ((d2', 0) :: R''), ?_,
        ⟨.AL, (0, 0) :: bumpHead (bumpHead L), (d2', 0) :: R'', rfl⟩⟩
      unfold cfg_BR cfg_AL
      rw [encRight_mod1 0 c1 _, encRight_zero, encRight_mod1 (d2' + 2) c2 R'',
        encRight_succ (d2' + 1) 0 R'', encRight_succ d2' 0 R'', encLeft_zero_sep0]
      execute 3
  · refine ⟨cfg_DR (bumpHead L) ((d1', 0) :: R'), ?_, ⟨.DR, bumpHead L, (d1', 0) :: R', rfl⟩⟩
    unfold cfg_BR cfg_DR
    rw [encRight_mod1 (d1' + 1) c1 R', encRight_succ d1' 0 R']
    execute 1

private def AllSep2_394 (L : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ L, p.2 < 2

private def AllSep1_394 (R : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ R, p.2 < 1

private def normL394 : List (ℕ × ℕ) → List (ℕ × ℕ) :=
  List.map (fun p => (p.1, p.2 % 2))

private def normR394 : List (ℕ × ℕ) → List (ℕ × ℕ) :=
  List.map (fun p => (p.1, p.2 % 1))

private theorem encLeft_normL394 (L : List (ℕ × ℕ)) : encLeft (normL394 L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    change encLeft ((a, b % 2) :: normL394 L') = encLeft ((a, b) :: L')
    simp only [encLeft_cons, Nat.mod_mod, ih]

private theorem encRight_normR394 (R : List (ℕ × ℕ)) : encRight (normR394 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    change encRight ((d, b % 1) :: normR394 R') = encRight ((d, b) :: R')
    simp only [encRight_cons, Nat.mod_mod, ih]

private theorem evalStackCfg_norm394 (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m (normL394 L) (normR394 R) = evalStackCfg m L R := by
  cases m <;> simp [evalStackCfg, cfg_AL, cfg_BR, cfg_DR,
    encLeft_normL394, encRight_normR394]

private theorem allSep2_normL394 (L : List (ℕ × ℕ)) : AllSep2_394 (normL394 L) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  exact Nat.mod_lt q.2 (by decide)

private theorem allSep1_normR394 (R : List (ℕ × ℕ)) : AllSep1_394 (normR394 R) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  exact Nat.mod_lt q.2 (by decide)

private theorem allSep2_bumpHead394 {L : List (ℕ × ℕ)} (h : AllSep2_394 L) :
    AllSep2_394 (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · decide
    · cases hp'
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h (a, b) (List.Mem.head _)
    · exact h p (List.Mem.tail _ hp')

private theorem allSep1_bumpHead394 {R : List (ℕ × ℕ)} (h : AllSep1_394 R) :
    AllSep1_394 (bumpHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · decide
    · cases hp'
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h (d, b) (List.Mem.head _)
    · exact h p (List.Mem.tail _ hp')

private def ValidStack394 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R ∧ AllSep2_394 L ∧ AllSep1_394 R

private theorem validStack394_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack394 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_to_validStack394 (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem
  cfg) :
    ValidStack394 cfg := by
  rcases h with ⟨m, L, R, rfl⟩
  exact ⟨m, normL394 L, normR394 R, (evalStackCfg_norm394 m L R).symm,
    allSep2_normL394 L, allSep1_normR394 R⟩

private theorem init_reaches_validStack394 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack394 cfg₀ := by
  obtain ⟨m₀, L₀, R₀, hstep, _, _⟩ := init_reaches_stack_system
  exact ⟨evalStackCfg m₀ L₀ R₀, hstep,
    isInStackSystem_to_validStack394 _ ⟨m₀, L₀, R₀, rfl⟩⟩

private theorem validStack394_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack394 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack394 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hstep, hmem | hhalt⟩ := stack_system_closed cfg (validStack394_subset cfg h)
  · exact ⟨cfg', hstep, Or.inl (isInStackSystem_to_validStack394 cfg' hmem)⟩
  · exact ⟨cfg', hstep, Or.inr hhalt⟩

private def SafeDR394 (R : List (ℕ × ℕ)) : Prop :=
  (∀ d1' c1 R', R ≠ (d1' + 1, c1) :: R') ∧
  (∀ c1 c2 R'', R ≠ (0, c1) :: (2, c2) :: R'')

private theorem mode_DR_safe_nonhalting (L R : List (ℕ × ℕ)) (hR : SafeDR394 R) :
    ∃ cfg', ((cfg_DR L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨_ | d1', c1⟩, R'⟩
  · refine ⟨cfg_DR L [(0, 0)], ?_, ⟨.DR, L, [(0, 0)], rfl⟩⟩
    unfold cfg_DR
    rw [encRight_nil, encRight_zero, encRight_nil]
    execute 2
  · rcases R' with _ | ⟨⟨_ | _ | _ | d2', c2⟩, R''⟩
    · refine ⟨cfg_AL ((0, 0) :: L) [(0, 0)], ?_, ⟨.AL, (0, 0) :: L, [(0, 0)], rfl⟩⟩
      unfold cfg_DR cfg_AL
      rw [encRight_mod1 0 c1 [], encRight_zero, encRight_nil, encLeft_zero_sep0]
      execute 3
    · refine ⟨cfg_DR ((0, 0) :: L) ((0, 0) :: R''), ?_, ⟨.DR, (0, 0) :: L, (0, 0) :: R'', rfl⟩⟩
      have h_eq : cfg_DR L ((0, c1) :: (0,
        c2) :: R'') = cfg_DR L (pushZeros 1 ((0, 0) :: R'')) := by
        unfold cfg_DR; rw [encRight_mod1 0 c1 _, encRight_zero, encRight_mod1 0 c2 R'']; rfl
      rw [h_eq]
      exact walkR_DR_zeros 0 L R''
    · refine ⟨cfg_BR ((0, 0) :: (1, 0) :: L) R'', ?_, ⟨.BR, (0, 0) :: (1, 0) :: L, R'', rfl⟩⟩
      unfold cfg_DR cfg_BR
      rw [encRight_mod1 0 c1 _, encRight_zero, encRight_mod1 1 c2 R'', encRight_one,
        encLeft_zero_sep0, encLeft_one_sep0]
      execute 7
    · exact False.elim (hR.2 c1 c2 R'' rfl)
    · refine ⟨cfg_AL ((0, 0) :: (1, 0) :: L) ((d2', 0) :: R''), ?_,
        ⟨.AL, (0, 0) :: (1, 0) :: L, (d2', 0) :: R'', rfl⟩⟩
      unfold cfg_DR cfg_AL
      rw [encRight_mod1 0 c1 _, encRight_zero, encRight_mod1 (d2' + 3) c2 R'',
          encRight_succ (d2' + 2) 0 R'', encRight_succ (d2' + 1) 0 R'', encRight_succ d2' 0 R'',
          encLeft_zero_sep0, encLeft_one_sep0]
      execute 6
  · exact False.elim (hR.1 d1' c1 R' rfl)

private theorem mode_DR_empty_turnaround (L : List (ℕ × ℕ)) :
    (cfg_DR L []) [target_tm]⊢⁺ cfg_AL ((0, 0) :: L) [(0, 0)] := by
  have h1 : (cfg_DR L []) [target_tm]⊢⁺ cfg_DR L [(0, 0)] := by
    unfold cfg_DR
    rw [encRight_nil, encRight_zero, encRight_nil]
    execute 2
  have h2 : (cfg_DR L [(0, 0)]) [target_tm]⊢⁺ cfg_AL ((0, 0) :: L) [(0, 0)] := by
    unfold cfg_DR cfg_AL
    rw [encRight_zero, encRight_nil, encLeft_zero_sep0]
    execute 3
  exact stepPlus_trans h1 h2

private theorem mode_BR_empty_turnaround (L : List (ℕ × ℕ)) :
    (cfg_BR L []) [target_tm]⊢⁺ cfg_AL ((0, 0) :: L) [(0, 0)] := by
  have h1 : (cfg_BR L []) [target_tm]⊢⁺ cfg_DR L [] := by
    unfold cfg_BR cfg_DR
    rw [encRight_nil]
    execute 2
  exact stepPlus_trans h1 (mode_DR_empty_turnaround L)

private theorem mode_DR_halt (L : List (ℕ × ℕ)) (d1' c1 : ℕ) (R' : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DR L ((d1' + 1, c1) :: R')) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  refine ⟨⟨some E, ⟨1, (0 : Fin 2) >> encLeft L,
    ((([1] : List (Fin 2)) ^ d1') +> ((([0] : List (Fin 2)) ^ 1) +> encRight R'))⟩⟩, ?_, rfl⟩
  unfold cfg_DR
  rw [encRight_mod1 (d1' + 1) c1 R', encRight_succ d1' 0 R', encRight_cons_simp d1' 0 R']
  execute 1

private theorem mode_BR_succ_succ_halt (L : List (ℕ × ℕ)) (d1' c1 : ℕ) (R' : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR L ((d1' + 2, c1) :: R')) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  have h1 : (cfg_BR L ((d1' + 2, c1) :: R')) [target_tm]⊢⁺
      cfg_DR (bumpHead L) ((d1' + 1, 0) :: R') := by
    unfold cfg_BR cfg_DR
    rw [encRight_mod1 (d1' + 2) c1 R', encRight_succ (d1' + 1) 0 R']
    execute 1
  obtain ⟨cfg', h2, hhalt⟩ := mode_DR_halt (bumpHead L) d1' 0 R'
  exact ⟨cfg', stepPlus_trans h1 h2, hhalt⟩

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
  refine Or.inl ⟨.AL, .AL, (0, 0), id, (fun R => (0, 0) :: R), (fun s => by simp), ?_⟩
  intro z L R
  exact step_AL_zero_zero (z :: L) R
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    ⟨1, 1, 1, 2, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.AL, .BR, .DR], by decide, ?_⟩,
    valid_stack_modes,
    fun cfg => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer, stack_system_closed⟩
  intro m; cases m <;> decide

end BusyBeaver.M_1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RFHHH_1LA0LB
