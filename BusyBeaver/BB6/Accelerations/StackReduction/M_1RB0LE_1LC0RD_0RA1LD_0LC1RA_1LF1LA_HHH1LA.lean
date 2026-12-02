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
# Busy Beaver Holdout `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA`

Formal `HasStackReduction` proof for `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA`,
a 6-mode asymmetric `(1, 2)`-separator pair-stack (`dSym = 1, sSym = 0`) featuring
inductive full left-stack peeling sweeps (`al_peel_all`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_HHH1LA

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 0, Stmt.write 1 Dir.left)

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
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)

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

private theorem encLeft_mod1 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, 0) :: L) := by
  simp only [encLeft_cons, Nat.mod_one]

private theorem encLeft_zero (b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((0, b) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := by
  rw [encLeft_mod1]; rfl

private theorem encLeft_zero_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_one (b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((1, b) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := by
  rw [encLeft_mod1]; rfl

private theorem encLeft_one_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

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

private def cfg_C1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft L, [0] +> encRight R⟩⟩

private def cfg_D0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_E1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, encLeft L, [0] +> encRight R⟩⟩

private def cfg_AL (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{A}} (encRight R)

private inductive StackMode
  | A0
  | B0
  | C1
  | D0
  | E1
  | AL
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .A0, L, R => cfg_A0 L R
  | .B0, L, R => cfg_B0 L R
  | .C1, L, R => cfg_C1 L R
  | .D0, L, R => cfg_D0 L R
  | .E1, L, R => cfg_E1 L R
  | .AL, L, R => cfg_AL L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- Mode Closure Lemmas
-- ============================================================================

private theorem mode_A0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_A0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨d, c⟩, R'⟩
  · refine ⟨cfg_B0 (bumpHead L) [], ?_, Or.inl ⟨.B0, bumpHead L, [], rfl⟩⟩
    unfold cfg_A0 cfg_B0
    execute 1
  · rcases d with _ | ⟨_ | ⟨_ | d'⟩⟩
    · have hm := encRight_mod2 0 c R'
      rcases mod2_cases c with hc | hc
      · refine ⟨cfg_C1 (bumpHead L) R', ?_, Or.inl ⟨.C1, bumpHead L, R', rfl⟩⟩
        unfold cfg_A0 cfg_C1
        rw [hm, hc, encRight_zero_sep0]
        execute 3
      · refine ⟨cfg_B0 ((0, 0) :: bumpHead L) R', ?_, Or.inl ⟨.B0, (0, 0) :: bumpHead L, R', rfl⟩⟩
        unfold cfg_A0 cfg_B0
        rw [hm, hc, encRight_zero_sep1, encLeft_zero_sep0]
        execute 5
    · have hm := encRight_mod2 1 c R'
      rcases mod2_cases c with hc | hc
      · refine ⟨cfg_A0 ((0, 0) :: bumpHead L) R', ?_, Or.inl ⟨.A0, (0, 0) :: bumpHead L, R', rfl⟩⟩
        unfold cfg_A0
        rw [hm, hc, encRight_one_sep0, encLeft_zero_sep0]
        execute 3
      · refine ⟨cfg_B0 ((1, 0) :: bumpHead L) R', ?_, Or.inl ⟨.B0, (1, 0) :: bumpHead L, R', rfl⟩⟩
        unfold cfg_A0 cfg_B0
        rw [hm, hc, encRight_one_sep1, encLeft_one_sep0]
        execute 4
    · have hm := encRight_mod2 2 c R'
      rcases mod2_cases c with hc | hc
      · refine ⟨cfg_A0 (bumpHead L) ((0, 1) :: R'), ?_, Or.inl ⟨.A0, bumpHead L, (0, 1) :: R', rfl⟩⟩
        unfold cfg_A0
        rw [hm, hc, encRight_two_sep0, encRight_zero_sep1]
        execute 5
      · refine
          ⟨cfg_D0 (bumpHead (bumpHead L)) ((1, 0) :: R'), ?_, Or.inl
            ⟨.D0, bumpHead (bumpHead L), (1, 0) :: R', rfl⟩⟩
        unfold cfg_A0 cfg_D0
        rw [hm, hc, encRight_two_sep1, encRight_one_sep0]
        execute 12
    · refine
        ⟨cfg_A0 (bumpHead L) ((0, 0) :: (d', c) :: R'), ?_, Or.inl
          ⟨.A0, bumpHead L, (0, 0) :: (d', c) :: R', rfl⟩⟩
      unfold cfg_A0
      rw [encRight_succ (d' + 2) c R', encRight_succ (d' + 1) c R', encRight_succ d' c R',
        encRight_zero_sep0 ((d', c) :: R')]
      execute 5

private theorem mode_C1_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C1 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨d, c⟩, R'⟩
  · refine ⟨cfg_B0 ((0, 0) :: L) [], ?_, Or.inl ⟨.B0, (0, 0) :: L, [], rfl⟩⟩
    unfold cfg_C1 cfg_B0
    rw [encLeft_zero_sep0]
    execute 2
  · rcases d with _ | ⟨_ | ⟨_ | d'⟩⟩
    · have hm := encRight_mod2 0 c R'
      rcases mod2_cases c with hc | hc
      · refine ⟨cfg_C1 ((0, 0) :: L) R', ?_, Or.inl ⟨.C1, (0, 0) :: L, R', rfl⟩⟩
        unfold cfg_C1
        rw [hm, hc, encRight_zero_sep0, encLeft_zero_sep0]
        execute 4
      · refine ⟨cfg_B0 ((0, 0) :: (0, 0) :: L) R', ?_, Or.inl ⟨.B0, (0, 0) :: (0, 0) :: L, R', rfl⟩⟩
        unfold cfg_C1 cfg_B0
        rw [hm, hc, encRight_zero_sep1, encLeft_zero_sep0 ((0, 0) :: L), encLeft_zero_sep0 L]
        execute 6
    · have hm := encRight_mod2 1 c R'
      rcases mod2_cases c with hc | hc
      · refine ⟨cfg_A0 ((0, 0) :: (0, 0) :: L) R', ?_, Or.inl ⟨.A0, (0, 0) :: (0, 0) :: L, R', rfl⟩⟩
        unfold cfg_C1 cfg_A0
        rw [hm, hc, encRight_one_sep0, encLeft_zero_sep0 ((0, 0) :: L), encLeft_zero_sep0 L]
        execute 4
      · refine ⟨cfg_B0 ((1, 0) :: (0, 0) :: L) R', ?_, Or.inl ⟨.B0, (1, 0) :: (0, 0) :: L, R', rfl⟩⟩
        unfold cfg_C1 cfg_B0
        rw [hm, hc, encRight_one_sep1, encLeft_one_sep0 ((0, 0) :: L), encLeft_zero_sep0 L]
        execute 5
    · have hm := encRight_mod2 2 c R'
      rcases mod2_cases c with hc | hc
      · refine
          ⟨cfg_A0 ((0, 0) :: L) ((0, 1) :: R'), ?_, Or.inl ⟨.A0, (0, 0) :: L, (0, 1) :: R', rfl⟩⟩
        unfold cfg_C1 cfg_A0
        rw [hm, hc, encRight_two_sep0, encRight_zero_sep1, encLeft_zero_sep0 L]
        execute 6
      · refine
          ⟨cfg_D0 ((1, 0) :: L) ((1, 0) :: R'), ?_, Or.inl ⟨.D0, (1, 0) :: L, (1, 0) :: R', rfl⟩⟩
        unfold cfg_C1 cfg_D0
        rw [hm, hc, encRight_two_sep1, encRight_one_sep0, encLeft_one_sep0 L]
        execute 13
    · refine
        ⟨cfg_A0 ((0, 0) :: L) ((0, 0) :: (d', c) :: R'), ?_, Or.inl
          ⟨.A0, (0, 0) :: L, (0, 0) :: (d', c) :: R', rfl⟩⟩
      unfold cfg_C1 cfg_A0
      rw [encRight_succ (d' + 2) c R', encRight_succ (d' + 1) c R', encRight_succ d' c R',
        encRight_zero_sep0 ((d', c) :: R'), encLeft_zero_sep0 L]
      execute 6

private theorem mode_B0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_B0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨cfg_E1 [] R, ?_, Or.inl ⟨.E1, [], R, rfl⟩⟩
    unfold cfg_B0 cfg_E1
    execute 3
  · rcases a with _ | ⟨_ | a'⟩
    · refine ⟨cfg_D0 L' (bumpHead (bumpHead R)), ?_, Or.inl ⟨.D0, L', bumpHead (bumpHead R), rfl⟩⟩
      unfold cfg_B0 cfg_D0
      rw [encLeft_zero b L']
      execute 2
    · refine ⟨cfg_A0 L' ((0, 0) :: bumpHead R), ?_, Or.inl ⟨.A0, L', (0, 0) :: bumpHead R, rfl⟩⟩
      unfold cfg_B0 cfg_A0
      rw [encLeft_one b L', encRight_zero_sep0 (bumpHead R)]
      execute 5
    · refine
        ⟨cfg_AL ((a', b) :: L') ((0, 0) :: bumpHead R), ?_, Or.inl
          ⟨.AL, (a', b) :: L', (0, 0) :: bumpHead R, rfl⟩⟩
      unfold cfg_B0 cfg_AL
      rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encRight_zero_sep0 (bumpHead R)]
      execute 5

private theorem mode_D0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_D0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨cfg_C1 [] R, ?_, Or.inl ⟨.C1, [], R, rfl⟩⟩
    unfold cfg_D0 cfg_C1
    execute 1
  · rcases a with _ | ⟨_ | a'⟩
    · refine ⟨cfg_D0 L' ((0, 0) :: R), ?_, Or.inl ⟨.D0, L', (0, 0) :: R, rfl⟩⟩
      unfold cfg_D0
      rw [encLeft_zero b L', encRight_zero_sep0 R]
      execute 2
    · refine ⟨cfg_A0 L' ((0, 1) :: R), ?_, Or.inl ⟨.A0, L', (0, 1) :: R, rfl⟩⟩
      unfold cfg_D0 cfg_A0
      rw [encLeft_one b L', encRight_zero_sep1 R]
      execute 5
    · refine
        ⟨cfg_AL ((a', b) :: L') ((0, 1) :: R), ?_, Or.inl ⟨.AL, (a', b) :: L', (0, 1) :: R, rfl⟩⟩
      unfold cfg_D0 cfg_AL
      rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encRight_zero_sep1 R]
      execute 5

private theorem mode_E1_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_E1 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨⟨some F, ⟨0, default, encRight ((0, 0) :: R)⟩⟩, ?_, Or.inr rfl⟩
    unfold cfg_E1
    rw [encLeft_nil, encRight_zero_sep0 R]
    execute 1
  · rcases a with _ | a'
    · refine ⟨cfg_A0 L' ((1, 0) :: R), ?_, Or.inl ⟨.A0, L', (1, 0) :: R, rfl⟩⟩
      unfold cfg_E1 cfg_A0
      rw [encLeft_zero b L', encRight_one_sep0 R]
      execute 2
    · refine
        ⟨cfg_AL ((a', b) :: L') ((1, 0) :: R), ?_, Or.inl ⟨.AL, (a', b) :: L', (1, 0) :: R, rfl⟩⟩
      unfold cfg_E1 cfg_AL
      rw [encLeft_succ a' b L', encRight_one_sep0 R]
      execute 2

private def pushZero (R : List (ℕ × ℕ)) : List (ℕ × ℕ) := (0, 0) :: R

private theorem al_peel_step (L' : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a' b : ℕ) :
    ((cfg_AL ((a' + 1 + 1, b) :: L') R) [target_tm]⊢⁺ cfg_AL ((a', b) :: L') (pushZero R)) := by
  unfold cfg_AL pushZero
  rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encRight_zero_sep0 R]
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
  · exact mode_A0_closed [] R
  · rcases a with _ | ⟨_ | a'⟩
    · refine ⟨cfg_E1 L' R, ?_, Or.inl ⟨.E1, L', R, rfl⟩⟩
      unfold cfg_AL cfg_E1
      rw [encLeft_zero b L']
      execute 1
    · refine ⟨cfg_A0 L' ((0, 0) :: R), ?_, Or.inl ⟨.A0, L', (0, 0) :: R, rfl⟩⟩
      unfold cfg_AL cfg_A0
      rw [encLeft_one b L', encRight_zero_sep0 R]
      execute 2
    · refine
        ⟨cfg_AL ((a', b) :: L') ((0, 0) :: R), al_peel_all_step L' R a' b 0, Or.inl
          ⟨.AL, (a', b) :: L', (0, 0) :: R, rfl⟩⟩

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | A0 => exact mode_A0_closed L R
  | B0 => exact mode_B0_closed L R
  | C1 => exact mode_C1_closed L R
  | D0 => exact mode_D0_closed L R
  | E1 => exact mode_E1_closed L R
  | AL => exact mode_AL_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.A0, [(0, 0), (0, 0)], [(0, 1), (1, 0)], ?_, by decide,
    ⟨(1, 0), by decide, by decide⟩⟩
  rw [init_nil]
  dsimp only [evalStackCfg, cfg_A0]
  rw [encLeft_zero, encLeft_zero, encLeft_nil, zero_cons_default,
    encRight_zero_sep1, encRight_one_sep0, encRight_nil]
  execute 52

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
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_zero] at h
    rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
    · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
      simp at h2
    · have h1 := congrArg (fun s => s.tail.tail.head) h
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
  | C1 => exact ⟨C, .id [], .id [0], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | D0 => exact ⟨D, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | E1 => exact ⟨E, .id [], .id [0], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | AL => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

-- ============================================================================
-- Section 7B: Step-Closed Left-Separator Invariant, Halt-Free Modes & Contractions
-- ============================================================================

private def AllLeftSepZero : List (ℕ × ℕ) → Prop
  | [] => True
  | (_, b) :: L => b = 0 ∧ AllLeftSepZero L

private theorem bumpHead_preserves_allLeftSepZero (L : List (ℕ × ℕ)) (hL : AllLeftSepZero L) :
    AllLeftSepZero (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact ⟨rfl, trivial⟩
  · exact hL

/-- Step-closed invariant for ``. -/
private def Inv161 (_m : StackMode) (L _R : List (ℕ × ℕ)) : Prop :=
  AllLeftSepZero L

private theorem init_reaches_inv161 :
    ((init []) [target_tm]⊢⁺ evalStackCfg .B0 [(0, 0)] []) ∧ Inv161 .B0 [(0, 0)] [] := by
  refine ⟨?_, ⟨rfl, trivial⟩⟩
  rw [init_nil]
  dsimp only [evalStackCfg]
  unfold cfg_B0
  rw [encLeft_zero_sep0, encLeft_nil, zero_cons_default, encRight_nil]
  execute 1

/-- Mode `A0` is 100% halt-free and preserves `Inv161`. -/
private theorem mode_A0_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv161 .A0 L R) :
    ∃ m' L' R', ((cfg_A0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv161 m' L' R' := by
  have hB : AllLeftSepZero (bumpHead L) := bumpHead_preserves_allLeftSepZero L hInv
  rcases R with _ | ⟨⟨d, c⟩, R'⟩
  · refine ⟨.B0, bumpHead L, [], ?_, hB⟩
    dsimp only [evalStackCfg]
    unfold cfg_A0 cfg_B0
    execute 1
  · rcases d with _ | ⟨_ | ⟨_ | d'⟩⟩
    · have hm := encRight_mod2 0 c R'
      rcases mod2_cases c with hc | hc
      · refine ⟨.C1, bumpHead L, R', ?_, hB⟩
        dsimp only [evalStackCfg]
        unfold cfg_A0 cfg_C1
        rw [hm, hc, encRight_zero_sep0]
        execute 3
      · refine ⟨.B0, (0, 0) :: bumpHead L, R', ?_, ⟨rfl, hB⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_A0 cfg_B0
        rw [hm, hc, encRight_zero_sep1, encLeft_zero_sep0]
        execute 5
    · have hm := encRight_mod2 1 c R'
      rcases mod2_cases c with hc | hc
      · refine ⟨.A0, (0, 0) :: bumpHead L, R', ?_, ⟨rfl, hB⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_A0
        rw [hm, hc, encRight_one_sep0, encLeft_zero_sep0]
        execute 3
      · refine ⟨.B0, (1, 0) :: bumpHead L, R', ?_, ⟨rfl, hB⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_A0 cfg_B0
        rw [hm, hc, encRight_one_sep1, encLeft_one_sep0]
        execute 4
    · have hm := encRight_mod2 2 c R'
      rcases mod2_cases c with hc | hc
      · refine ⟨.A0, bumpHead L, (0, 1) :: R', ?_, hB⟩
        dsimp only [evalStackCfg]
        unfold cfg_A0
        rw [hm, hc, encRight_two_sep0, encRight_zero_sep1]
        execute 5
      · refine
          ⟨.D0, bumpHead (bumpHead L), (1, 0) :: R',
            ?_, bumpHead_preserves_allLeftSepZero (bumpHead L) hB⟩
        dsimp only [evalStackCfg]
        unfold cfg_A0 cfg_D0
        rw [hm, hc, encRight_two_sep1, encRight_one_sep0]
        execute 12
    · refine ⟨.A0, bumpHead L, (0, 0) :: (d', c) :: R', ?_, hB⟩
      dsimp only [evalStackCfg]
      unfold cfg_A0
      rw [encRight_succ (d' + 2) c R', encRight_succ (d' + 1) c R', encRight_succ d' c R',
        encRight_zero_sep0 ((d', c) :: R')]
      execute 5

/-- Mode `C1` is 100% halt-free and preserves `Inv161`. -/
private theorem mode_C1_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv161 .C1 L R) :
    ∃ m' L' R', ((cfg_C1 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv161 m' L' R' := by
  rcases R with _ | ⟨⟨d, c⟩, R'⟩
  · refine ⟨.B0, (0, 0) :: L, [], ?_, ⟨rfl, hInv⟩⟩
    dsimp only [evalStackCfg]
    unfold cfg_C1 cfg_B0
    rw [encLeft_zero_sep0]
    execute 2
  · rcases d with _ | ⟨_ | ⟨_ | d'⟩⟩
    · have hm := encRight_mod2 0 c R'
      rcases mod2_cases c with hc | hc
      · refine ⟨.C1, (0, 0) :: L, R', ?_, ⟨rfl, hInv⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_C1
        rw [hm, hc, encRight_zero_sep0, encLeft_zero_sep0]
        execute 4
      · refine ⟨.B0, (0, 0) :: (0, 0) :: L, R', ?_, ⟨rfl, rfl, hInv⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_C1 cfg_B0
        rw [hm, hc, encRight_zero_sep1, encLeft_zero_sep0 ((0, 0) :: L), encLeft_zero_sep0 L]
        execute 6
    · have hm := encRight_mod2 1 c R'
      rcases mod2_cases c with hc | hc
      · refine ⟨.A0, (0, 0) :: (0, 0) :: L, R', ?_, ⟨rfl, rfl, hInv⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_C1 cfg_A0
        rw [hm, hc, encRight_one_sep0, encLeft_zero_sep0 ((0, 0) :: L), encLeft_zero_sep0 L]
        execute 4
      · refine ⟨.B0, (1, 0) :: (0, 0) :: L, R', ?_, ⟨rfl, rfl, hInv⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_C1 cfg_B0
        rw [hm, hc, encRight_one_sep1, encLeft_one_sep0 ((0, 0) :: L), encLeft_zero_sep0 L]
        execute 5
    · have hm := encRight_mod2 2 c R'
      rcases mod2_cases c with hc | hc
      · refine ⟨.A0, (0, 0) :: L, (0, 1) :: R', ?_, ⟨rfl, hInv⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_C1 cfg_A0
        rw [hm, hc, encRight_two_sep0, encRight_zero_sep1, encLeft_zero_sep0 L]
        execute 6
      · refine ⟨.D0, (1, 0) :: L, (1, 0) :: R', ?_, ⟨rfl, hInv⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_C1 cfg_D0
        rw [hm, hc, encRight_two_sep1, encRight_one_sep0, encLeft_one_sep0 L]
        execute 13
    · refine ⟨.A0, (0, 0) :: L, (0, 0) :: (d', c) :: R', ?_, ⟨rfl, hInv⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_C1 cfg_A0
      rw [encRight_succ (d' + 2) c R', encRight_succ (d' + 1) c R', encRight_succ d' c R',
        encRight_zero_sep0 ((d', c) :: R'), encLeft_zero_sep0 L]
      execute 6

/-- Mode `B0` is 100% halt-free and preserves `Inv161`. -/
private theorem mode_B0_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv161 .B0 L R) :
    ∃ m' L' R', ((cfg_B0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv161 m' L' R' := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨.E1, [], R, ?_, trivial⟩
    dsimp only [evalStackCfg]
    unfold cfg_B0 cfg_E1
    execute 3
  · obtain ⟨hb, hL'⟩ := hInv
    rcases a with _ | ⟨_ | a'⟩
    · refine ⟨.D0, L', bumpHead (bumpHead R), ?_, hL'⟩
      dsimp only [evalStackCfg]
      unfold cfg_B0 cfg_D0
      rw [encLeft_zero b L']
      execute 2
    · refine ⟨.A0, L', (0, 0) :: bumpHead R, ?_, hL'⟩
      dsimp only [evalStackCfg]
      unfold cfg_B0 cfg_A0
      rw [encLeft_one b L', encRight_zero_sep0 (bumpHead R)]
      execute 5
    · refine ⟨.AL, (a', b) :: L', (0, 0) :: bumpHead R, ?_, ⟨hb, hL'⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_B0 cfg_AL
      rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encRight_zero_sep0 (bumpHead R)]
      execute 5

/-- Mode `D0` is 100% halt-free and preserves `Inv161`. -/
private theorem mode_D0_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv161 .D0 L R) :
    ∃ m' L' R', ((cfg_D0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv161 m' L' R' := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨.C1, [], R, ?_, trivial⟩
    dsimp only [evalStackCfg]
    unfold cfg_D0 cfg_C1
    execute 1
  · obtain ⟨hb, hL'⟩ := hInv
    rcases a with _ | ⟨_ | a'⟩
    · refine ⟨.D0, L', (0, 0) :: R, ?_, hL'⟩
      dsimp only [evalStackCfg]
      unfold cfg_D0
      rw [encLeft_zero b L', encRight_zero_sep0 R]
      execute 2
    · refine ⟨.A0, L', (0, 1) :: R, ?_, hL'⟩
      dsimp only [evalStackCfg]
      unfold cfg_D0 cfg_A0
      rw [encLeft_one b L', encRight_zero_sep1 R]
      execute 5
    · refine ⟨.AL, (a', b) :: L', (0, 1) :: R, ?_, ⟨hb, hL'⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_D0 cfg_AL
      rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encRight_zero_sep1 R]
      execute 5

/-- Mode `AL` is 100% halt-free and preserves `Inv161`. -/
private theorem mode_AL_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv161 .AL L R) :
    ∃ m' L' R', ((cfg_AL L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv161 m' L' R' := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact mode_A0_nonhalting_of_inv [] R trivial
  · obtain ⟨hb, hL'⟩ := hInv
    rcases a with _ | ⟨_ | a'⟩
    · refine ⟨.E1, L', R, ?_, hL'⟩
      dsimp only [evalStackCfg]
      unfold cfg_AL cfg_E1
      rw [encLeft_zero b L']
      execute 1
    · refine ⟨.A0, L', (0, 0) :: R, ?_, hL'⟩
      dsimp only [evalStackCfg]
      unfold cfg_AL cfg_A0
      rw [encLeft_one b L', encRight_zero_sep0 R]
      execute 2
    · refine ⟨.AL, (a', b) :: L', (0, 0) :: R, ?_, ⟨hb, hL'⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_AL
      rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encRight_zero_sep0 R]
      execute 2

/-- Mode `E1` is 100% halt-free on any non-empty `L = (a, b) :: L'` and preserves `Inv161`. -/
private theorem mode_E1_cons_nonhalting_of_inv (a b : ℕ) (L' R : List (ℕ × ℕ))
    (hInv : Inv161 .E1 ((a, b) :: L') R) :
    ∃ m' L'' R', ((cfg_E1 ((a, b) :: L') R) [target_tm]⊢⁺ evalStackCfg m' L'' R') ∧
      Inv161 m' L'' R' := by
  obtain ⟨hb, hL'⟩ := hInv
  rcases a with _ | a'
  · refine ⟨.A0, L', (1, 0) :: R, ?_, hL'⟩
    dsimp only [evalStackCfg]
    unfold cfg_E1 cfg_A0
    rw [encLeft_zero b L', encRight_one_sep0 R]
    execute 2
  · refine ⟨.AL, (a', b) :: L', (1, 0) :: R, ?_, ⟨hb, hL'⟩⟩
    dsimp only [evalStackCfg]
    unfold cfg_E1 cfg_AL
    rw [encLeft_succ a' b L', encRight_one_sep0 R]
    execute 2

/-- Single-step contraction in `AL` for `a + 2 ≥ 2`. -/
private theorem al_step_contraction (a b : ℕ) (L R : List (ℕ × ℕ)) :
    ((cfg_AL ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_AL ((a, b) :: L) ((0, 0) :: R)) := by
  unfold cfg_AL
  rw [encLeft_succ (a + 1) b L, encLeft_succ a b L, encRight_zero_sep0 R]
  execute 2

/-- 2-step contraction in `AL` for `a + 4 ≥ 4`. -/
private theorem al_two_steps (a b : ℕ) (L R : List (ℕ × ℕ)) :
    ((cfg_AL ((a + 4, b) :: L) R) [target_tm]⊢⁺ cfg_AL ((a, b) :: L) ((0, 0) :: (0, 0) :: R)) :=
  stepPlus_trans (al_step_contraction (a + 2) b L R) (al_step_contraction a b L ((0, 0) :: R))

/-- 2-step `B0 → AL → AL` contraction for `a + 4 ≥ 4`. -/
private theorem b0_al_two_steps (a b : ℕ) (L R : List (ℕ × ℕ)) :
    ((cfg_B0 ((a + 4, b) :: L) R) [target_tm]⊢⁺ cfg_AL ((a, b) :: L) ((0, 0) :: (0,
      0) :: bumpHead R)) := by
  have h1 : ((cfg_B0 ((a + 4, b) :: L) R) [target_tm]⊢⁺ cfg_AL ((a + 2, b) :: L) ((0,
    0) :: bumpHead R)) := by
    unfold cfg_B0 cfg_AL
    rw [encLeft_succ (a + 3) b L, encLeft_succ (a + 2) b L, encRight_zero_sep0 (bumpHead R)]
    execute 5
  exact stepPlus_trans h1 (al_step_contraction a b L ((0, 0) :: bumpHead R))

/-- 2-step `D0` zero-drain contraction across two `(0, b)` blocks on `L`. -/
private theorem d0_zero_two_steps (b1 b2 : ℕ) (L R : List (ℕ × ℕ)) :
    ((cfg_D0 ((0, b1) :: (0, b2) :: L) R) [target_tm]⊢⁺ cfg_D0 L ((0, 0) :: (0, 0) :: R)) := by
  have h1 : ((cfg_D0 ((0, b1) :: (0, b2) :: L) R) [target_tm]⊢⁺ cfg_D0 ((0, b2) :: L) ((0,
    0) :: R)) := by
    unfold cfg_D0
    rw [encLeft_zero b1 ((0, b2) :: L), encRight_zero_sep0 R]
    execute 2
  have h2 : ((cfg_D0 ((0, b2) :: L) ((0, 0) :: R)) [target_tm]⊢⁺ cfg_D0 L ((0, 0) :: (0,
    0) :: R)) := by
    unfold cfg_D0
    rw [encLeft_zero b2 L, encRight_zero_sep0 ((0, 0) :: R)]
    execute 2
  exact stepPlus_trans h1 h2

-- ============================================================================
-- Section 7C: ValidStack161, Boundary Turnaround Shields & Halting Preimages
-- ============================================================================

/-- Step-closed configuration predicate combining `IsInStackSystem` and `Inv161`. -/
private def ValidStack161 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R ∧ Inv161 m L R

private theorem validStack161_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack161 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem init_reaches_validStack161 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack161 cfg₀ := by
  obtain ⟨hstep, hinv⟩ := init_reaches_inv161
  exact ⟨evalStackCfg .B0 [(0, 0)] [], hstep, ⟨.B0, [(0, 0)], [], rfl, hinv⟩⟩

/-- `ValidStack161` is step-closed, with the sole halting exit at `cfg_E1 [] R`. -/
private theorem validStack161_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack161 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack161 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl, hinv⟩
  cases m with
  | A0 =>
    obtain ⟨m', L', R', hstep, hinv'⟩ := mode_A0_nonhalting_of_inv L R hinv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', rfl, hinv'⟩⟩
  | B0 =>
    obtain ⟨m', L', R', hstep, hinv'⟩ := mode_B0_nonhalting_of_inv L R hinv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', rfl, hinv'⟩⟩
  | C1 =>
    obtain ⟨m', L', R', hstep, hinv'⟩ := mode_C1_nonhalting_of_inv L R hinv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', rfl, hinv'⟩⟩
  | D0 =>
    obtain ⟨m', L', R', hstep, hinv'⟩ := mode_D0_nonhalting_of_inv L R hinv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', rfl, hinv'⟩⟩
  | AL =>
    obtain ⟨m', L', R', hstep, hinv'⟩ := mode_AL_nonhalting_of_inv L R hinv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', rfl, hinv'⟩⟩
  | E1 =>
    rcases L with _ | ⟨⟨a, b⟩, L'⟩
    · refine ⟨⟨some F, ⟨0, default, encRight ((0, 0) :: R)⟩⟩, ?_, Or.inr rfl⟩
      dsimp only [evalStackCfg]
      unfold cfg_E1
      rw [encLeft_nil, encRight_zero_sep0 R]
      execute 1
    · obtain ⟨m', L'', R', hstep, hinv'⟩ := mode_E1_cons_nonhalting_of_inv a b L' R hinv
      exact ⟨evalStackCfg m' L'' R', hstep, Or.inl ⟨m', L'', R', rfl, hinv'⟩⟩

/-- Safe non-empty left-stack predicate for `ModeB0` avoiding the `B0 [] R → E1 [] R` exit. -/
private def SafeModeB0_161 (L : List (ℕ × ℕ)) : Prop := L ≠ []

private theorem bumpHead_safeModeB0_161 (L : List (ℕ × ℕ)) : SafeModeB0_161 (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩ <;> simp [bumpHead, SafeModeB0_161]

/-- Under `SafeModeB0_161 L`, `cfg_B0 L R` steps to `.D0`, `.A0`, or `.AL` (never `.E1`). -/
private theorem mode_B0_safe_avoids_E1 (L R : List (ℕ × ℕ)) (hinv : Inv161 .B0 L R)
    (hsafe : SafeModeB0_161 L) :
    ∃ m' L' R', m' ≠ .E1 ∧ ((cfg_B0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧
      Inv161 m' L' R' := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact False.elim (hsafe rfl)
  · rcases hinv with ⟨rfl, hL'⟩
    rcases a with _ | ⟨_ | a'⟩
    · refine ⟨.D0, L', bumpHead (bumpHead R), by decide, ?_, hL'⟩
      dsimp only [evalStackCfg]; unfold cfg_B0 cfg_D0
      rw [encLeft_zero 0 L']
      execute 2
    · refine ⟨.A0, L', (0, 0) :: bumpHead R, by decide, ?_, hL'⟩
      dsimp only [evalStackCfg]; unfold cfg_B0 cfg_A0
      rw [encLeft_one 0 L', encRight_zero_sep0 (bumpHead R)]
      execute 5
    · refine ⟨.AL, (a', 0) :: L', (0, 0) :: bumpHead R, by decide, ?_, ⟨rfl, hL'⟩⟩
      dsimp only [evalStackCfg]; unfold cfg_B0 cfg_AL
      rw [encLeft_succ (a' + 1) 0 L', encLeft_succ a' 0 L', encRight_zero_sep0 (bumpHead R)]
      execute 5

/-- Turnaround `A0 L [] ⊢⁺ B0 (bumpHead L) []` always enters `SafeModeB0_161`. -/
private theorem turnaround_A0_nil_safe161 (L : List (ℕ × ℕ)) (hinv : Inv161 .A0 L []) :
    ((cfg_A0 L []) [target_tm]⊢⁺ cfg_B0 (bumpHead L) []) ∧
    ValidStack161 (cfg_B0 (bumpHead L) []) ∧ SafeModeB0_161 (bumpHead L) := by
  refine ⟨?_, ⟨.B0, bumpHead L, [], rfl, bumpHead_preserves_allLeftSepZero L hinv⟩,
    bumpHead_safeModeB0_161 L⟩
  unfold cfg_A0 cfg_B0
  execute 1

/-- Constructive halting witness in `ValidStack161` at `cfg_E1 [] R` (1 step). -/
private theorem validStack161_halt_E1_nil (R : List (ℕ × ℕ)) :
    ValidStack161 (cfg_E1 [] R) ∧
    ∃ cfg', ((cfg_E1 [] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨.E1, [], R, rfl, trivial⟩, ⟨some F, ⟨0, default, encRight ((0, 0) :: R)⟩⟩, ?_, rfl⟩
  unfold cfg_E1
  rw [encLeft_nil, encRight_zero_sep0 R]
  execute 1

/-- Constructive halting preimage in `ValidStack161` at `cfg_B0 [] R` (4 steps via `cfg_E1 []
  R`). -/
private theorem validStack161_halt_B0_nil (R : List (ℕ × ℕ)) :
    ValidStack161 (cfg_B0 [] R) ∧
    ∃ cfg', ((cfg_B0 [] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have h1 : ((cfg_B0 [] R) [target_tm]⊢⁺ cfg_E1 [] R) := by
    unfold cfg_B0 cfg_E1
    execute 3
  obtain ⟨_, cfg', h2, hhalt⟩ := validStack161_halt_E1_nil R
  exact ⟨⟨.B0, [], R, rfl, trivial⟩, cfg', stepPlus_trans h1 h2, hhalt⟩

/-- Constructive halting preimage in `ValidStack161` at `cfg_AL [(0, 0)] R` (2 steps via `cfg_E1 []
  R`). -/
private theorem validStack161_halt_AL_zero_singleton (R : List (ℕ × ℕ)) :
    ValidStack161 (cfg_AL [(0, 0)] R) ∧
    ∃ cfg', ((cfg_AL [(0, 0)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have h1 : ((cfg_AL [(0, 0)] R) [target_tm]⊢⁺ cfg_E1 [] R) := by
    unfold cfg_AL cfg_E1
    rw [encLeft_zero 0 []]
    execute 1
  obtain ⟨_, cfg', h2, hhalt⟩ := validStack161_halt_E1_nil R
  exact ⟨⟨.AL, [(0, 0)], R, rfl, ⟨rfl, trivial⟩⟩, cfg', stepPlus_trans h1 h2, hhalt⟩

/-- Constructive halting preimage in `ValidStack161` at `cfg_E1 [(1, 0)] R` (4 steps via `AL [(0,
  0)] → E1 []`). -/
private theorem validStack161_halt_E1_one_singleton (R : List (ℕ × ℕ)) :
    ValidStack161 (cfg_E1 [(1, 0)] R) ∧
    ∃ cfg', ((cfg_E1 [(1, 0)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have h1 : ((cfg_E1 [(1, 0)] R) [target_tm]⊢⁺ cfg_AL [(0, 0)] ((1, 0) :: R)) := by
    unfold cfg_E1 cfg_AL
    rw [encLeft_succ 0 0 [], encRight_one_sep0 R]
    execute 2
  obtain ⟨_, cfg', h2, hhalt⟩ := validStack161_halt_AL_zero_singleton ((1, 0) :: R)
  exact ⟨⟨.E1, [(1, 0)], R, rfl, ⟨rfl, trivial⟩⟩, cfg', stepPlus_trans h1 h2, hhalt⟩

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
  refine Or.inr ⟨.C1, .C1, (0, 0), id, (fun L => (0, 0) :: L), (fun s => by simp), ?_⟩
  intro z L R
  dsimp only [evalStackCfg, cfg_C1]
  rw [encRight_zero_sep0, encLeft_zero]
  execute 4
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩,
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    ⟨1, 1, 1, 1, 1, 1, 1, 2, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.A0, .B0, .C1, .D0, .E1, .AL], by decide, by intro m; cases m <;> decide⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_HHH1LA
