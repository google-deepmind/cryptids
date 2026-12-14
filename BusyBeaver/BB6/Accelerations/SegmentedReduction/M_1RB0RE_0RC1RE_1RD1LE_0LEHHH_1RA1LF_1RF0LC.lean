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
public import BusyBeaver.WordRunStack
public import BusyBeaver.Calculi.Compat

/-!
# Busy Beaver Machine `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

private lemma mod2_cases (b : ℕ) : b % 2 = 0 ∨ b % 2 = 1 := by omega

namespace BusyBeaver.M_1RB0RE_0RC1RE_1RD1LE_0LEHHH_1RA1LF_1RF0LC

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => none
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

def A : Fin 6 := 0
def D : Fin 6 := 3
def E : Fin 6 := 4

@[simp] lemma multiStep_zero (M : Machine Γ Λ) (c : Cfg Γ Λ) : multiStep M c 0 = some c := rfl

@[simp] lemma pow_succ_list (u : List (Fin 2)) (n : Nat) : u ^ (n + 1) = u ++ u ^ n := rfl
@[simp] lemma nil_append_list (l : List (Fin 2)) : ([] : List (Fin 2)) ++ l = l := rfl
@[simp] lemma cons_append_list (x : Fin 2) (xs ys : List (Fin 2)) :
    (x :: xs) ++ ys = x :: (xs ++ ys) := rfl
@[simp] lemma listblank_append_nil (b : ListBlank (Fin 2)) : ([] : List (Fin 2)) +> b = b := rfl
@[simp] lemma listblank_append_cons (x : Fin 2) (xs : List (Fin 2)) (b : ListBlank (Fin 2)) :
    (x :: xs) +> b = x >> (xs +> b) := rfl
@[simp] lemma zero_cons_default : (0 : Fin 2) >> default = default := by
  apply Turing.ListBlank.ext; intro i; cases i <;> rfl
@[simp] lemma default_head : (default : ListBlank (Fin 2)).head = 0 := rfl
@[simp] lemma default_tail : (default : ListBlank (Fin 2)).tail = default := rfl
@[simp] lemma init_nil :
    (init ([] : List (Fin 2)) : Cfg (Fin 2) (Fin 6)) = ⟨some A, ⟨0, default, default⟩⟩ := rfl


-- ============================================================================
-- Run-Separated Pair-Stack Encoding & 2-Region Segmented Representation
-- ============================================================================

def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
      (([0] : List (Fin 2)) ^ (a + 1)) +> ((([1] : List (Fin 2)) ^ (1 + b % 2)) +> encLeft L)

def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
      (([0] : List (Fin 2)) ^ (d + 1)) +> ((([1] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)

@[simp] lemma encLeft_nil : encLeft [] = default := rfl
@[simp] lemma encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) =
      (([0] : List (Fin 2)) ^ (a + 1)) +> ((([1] : List (Fin 2)) ^ (1 + b % 2)) +> encLeft L) := rfl
@[simp] lemma encRight_nil : encRight [] = default := rfl
@[simp] lemma encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) =
      (([0] : List (Fin 2)) ^ (d + 1)) +> ((([1] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R) := rfl

lemma encLeft_eq_encRight : ∀ S : List (ℕ × ℕ), encLeft S = encRight S
  | [] => rfl
  | (a, b) :: S' => by simp only [encLeft_cons, encRight_cons, encLeft_eq_encRight S']

macro "finish" : tactic =>
  `(tactic| (refine ⟨0, ?_⟩; simp only [zero_cons_default, encLeft_nil, encRight_nil, multiStep_zero]; try rfl))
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

inductive SegMode
  | ER
  | ER_Step
deriving DecidableEq

abbrev SegState := SegMode × List (ℕ × ℕ) × List (ℕ × ℕ)

@[simp] def modeOf (s : SegState) : SegMode := s.1

def ValidSeg : SegState → Prop
  | _ => True

def toFrames : List (ℕ × ℕ) → List (List (Fin 2) × ℕ)
  | [] => []
  | (a, b) :: S => ([0], a + 1) :: ([1], 1 + b % 2) :: toFrames S

/-- Left half-tape: 2-region decomposition (head run frame + remaining `wordRun` stack). -/
def segsL : SegState → List (SegRegionKind (Fin 2))
  | (_, (a, b) :: L', _) => [.wordRun [([0], a + 1), ([1], 1 + b % 2)], .wordRun (toFrames L')]
  | (_, [], _) => []

/-- Right half-tape: 2-region decomposition (head run frame + remaining `wordRun` stack). -/
def segsR : SegState → List (SegRegionKind (Fin 2))
  | (_, _, (d, b) :: R') => [.wordRun [([0], d + 1), ([1], 1 + b % 2)], .wordRun (toFrames R')]
  | (_, _, []) => []

lemma evalSegRegion_toFrames :
    ∀ S : List (ℕ × ℕ), evalSegmentedHalf [.wordRun (toFrames S)] = encRight S
  | [] => by simp [toFrames, evalSegmentedHalf, evalSegRegion]
  | (a, b) :: S' => by
    have ih := evalSegRegion_toFrames S'
    simp only [toFrames, evalSegmentedHalf, evalSegRegion, listblank_append_right_assoc] at ih ⊢
    rw [ih]
    rfl

lemma evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encRight s.2.2 := by
  rcases s with ⟨m, L, R⟩
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [segsR, evalSegmentedHalf]
  · have h := evalSegRegion_toFrames R'
    simp only [segsR, evalSegmentedHalf, evalSegRegion, listblank_append_right_assoc] at h ⊢
    rw [h]
    rfl

lemma evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encLeft s.2.1 := by
  rcases s with ⟨m, L, R⟩
  rw [encLeft_eq_encRight]
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [segsL, evalSegmentedHalf]
  · have h := evalSegRegion_toFrames L'
    simp only [segsL, evalSegmentedHalf, evalSegRegion, listblank_append_right_assoc] at h ⊢
    rw [h]
    rfl

def cfg_ER (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L).tail {{E}}> (encRight R).tail

def evalCfg : SegState → Cfg (Fin 2) (Fin 6)
  | (.ER, L, R) => cfg_ER L R
  | (.ER_Step, L, R) => ((0 : Fin 2) >> (1 : Fin 2) >> (encLeft L).tail) {{E}}> encRight R

def incHead : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: L => (a + 1, b) :: L

lemma encLeft_zero_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

lemma encLeft_zero_sep1 (L : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

lemma encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (0 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

lemma encRight_zero_sep0 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

lemma encRight_zero_sep1 (R : List (ℕ × ℕ)) :
    encRight ((0, 1) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

lemma encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (0 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

lemma zero_cons_encRight (R : List (ℕ × ℕ)) :
    (0 : Fin 2) >> encRight R = encRight (incHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [incHead]
  · exact (encRight_succ d b R').symm

lemma encLeft_mod2 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 2) :: L) := by
  simp [encLeft_cons]

lemma encRight_mod2 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = encRight ((d, b % 2) :: R) := by
  simp [encRight_cons]

theorem encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) : (encLeft ((a, b) :: L)).head = 0 := by
  simp only [encLeft_cons]
  rw [list_pow_succ]; simp

theorem encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) : (encRight ((d, b) :: R)).head = 0 := by
  simp only [encRight_cons]
  rw [list_pow_succ]; simp

lemma encLeft_tail_zero_sep0 (L : List (ℕ × ℕ)) :
    (encLeft ((0, 0) :: L)).tail = (1 : Fin 2) >> encLeft L := by
  rw [encLeft_zero_sep0, Turing.ListBlank.tail_cons]

lemma encLeft_tail_zero_sep1 (L : List (ℕ × ℕ)) :
    (encLeft ((0, 1) :: L)).tail = (1 : Fin 2) >> (1 : Fin 2) >> encLeft L := by
  rw [encLeft_zero_sep1, Turing.ListBlank.tail_cons]

lemma encLeft_tail_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a + 1, b) :: L)).tail = encLeft ((a, b) :: L) := by
  rw [encLeft_succ, Turing.ListBlank.tail_cons]

lemma encLeft_incHead_tail (L : List (ℕ × ℕ)) :
    (encLeft (incHead L)).tail = encLeft L := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · rfl
  · exact encLeft_tail_succ a b L'

lemma encLeft_eq_zero_cons_tail (L : List (ℕ × ℕ)) :
    encLeft L = (0 : Fin 2) >> (encLeft L).tail := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp
  · nth_rw 1 [← Turing.ListBlank.cons_head_tail (encLeft ((a, b) :: L'))]
    rw [encLeft_head]

lemma encRight_tail_zero_sep0 (R : List (ℕ × ℕ)) :
    (encRight ((0, 0) :: R)).tail = (1 : Fin 2) >> encRight R := by
  rw [encRight_zero_sep0, Turing.ListBlank.tail_cons]

lemma encRight_tail_zero_sep1 (R : List (ℕ × ℕ)) :
    (encRight ((0, 1) :: R)).tail = (1 : Fin 2) >> (1 : Fin 2) >> encRight R := by
  rw [encRight_zero_sep1, Turing.ListBlank.tail_cons]

lemma encRight_tail_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((d + 1, b) :: R)).tail = encRight ((d, b) :: R) := by
  rw [encRight_succ, Turing.ListBlank.tail_cons]

lemma encRight_eq_zero_cons_tail (R : List (ℕ × ℕ)) :
    encRight R = (0 : Fin 2) >> (encRight R).tail := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp
  · nth_rw 1 [← Turing.ListBlank.cons_head_tail (encRight ((d, b) :: R'))]
    rw [encRight_head]

-- ============================================================================
-- Bilateral Nowhere-Dense Witnesses (`Or.inl` on BOTH `segsL` and `segsR`)
-- ============================================================================

lemma encRight_nth_zero (S : List (ℕ × ℕ)) : (encRight S).nth 0 = 0 := by
  rw [encRight_eq_zero_cons_tail, WordRunStack.nth_cons_zero]

lemma noFactor_111_zeroPow (a : ℕ) {t : ListBlank (Fin 2)}
    (ht : WordRunStack.NoFactor [1, 1, 1] t) :
    WordRunStack.NoFactor [1, 1, 1] ((([0] : List (Fin 2)) ^ a) +> t) := by
  induction a with
  | zero => exact ht
  | succ a' ih =>
    rw [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]
    exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] 0 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

lemma noFactor_111_encRight :
    ∀ S : List (ℕ × ℕ), WordRunStack.NoFactor [1, 1, 1] (encRight S)
  | [] => WordRunStack.noFactor_default [1, 1, 1] 0 (by decide) (by decide)
  | (a, b) :: S' => by
    have ih := noFactor_111_encRight S'
    have h0 : (encRight S').nth 0 = 0 := encRight_nth_zero S'
    have h1 : WordRunStack.NoFactor [1, 1, 1] ((1 : Fin 2) >> encRight S') :=
      WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] 1 _ ih 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, h0]; decide)
    have h11 : WordRunStack.NoFactor [1, 1, 1] ((1 : Fin 2) >> (1 : Fin 2) >> encRight S') :=
      WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] 1 _ h1 2 (by decide)
        (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, h0]; decide)
    rw [encRight_cons]
    apply noFactor_111_zeroPow (a + 1)
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0]; exact h1
    · rw [hb1]; exact h11

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [1, 1, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL, encLeft_eq_encRight]
      exact noFactor_111_encRight s.2.1)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [1, 1, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_111_encRight s.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  rcases s with ⟨m, L, R⟩
  constructor
  · cases L <;> simp [segsL]
  · cases R <;> simp [segsR]

theorem valid_seg_modes (m : SegMode) :
    ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨(0 : Fin 2),
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  cases m with
  | ER =>
    refine ⟨E, .tail [], .tail [], by decide, by decide, ?_⟩
    intro s _ hm
    rcases s with ⟨m', L, R⟩
    dsimp only [modeOf] at hm; subst hm
    exact Or.inr (Or.inr (by
      rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
      rfl))
  | ER_Step =>
    refine ⟨E, .tail [0, 1], .id [], by decide, by decide, ?_⟩
    intro s _ hm
    rcases s with ⟨m', L, R⟩
    dsimp only [modeOf] at hm; subst hm
    exact Or.inr (Or.inr (by
      rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
      rfl))

-- ============================================================================
-- Right-Excursion Return Forms & Live `List.rec` Unwinding (`bounce_R`)
-- ============================================================================

def Ret0_1 (W : ListBlank (Fin 2)) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  W {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> encRight R)

def Ret1_0 (W : ListBlank (Fin 2)) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> encRight R)

def Ret1_1 (W : ListBlank (Fin 2)) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> encRight R)

def Ret2_1 (W : ListBlank (Fin 2)) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> encRight R)

def ReachesRet (W : ListBlank (Fin 2)) (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
    ((step target_tm cfg').isNone ∨
     (∃ R', cfg' = Ret0_1 W R' ∨ cfg' = Ret1_0 W R' ∨ cfg' = Ret1_1 W R' ∨ cfg' = Ret2_1 W R'))

lemma reachesRet_stepPlus {W : ListBlank (Fin 2)} {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : ReachesRet W c₂) :
    ReachesRet W c₁ := by
  rcases h₂ with ⟨cfg', hplus, hret⟩
  exact ⟨cfg', stepPlus_trans h₁ hplus, hret⟩

lemma raw_base_five_zeros (W Z : ListBlank (Fin 2)) :
    (W {{E}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 9

lemma raw_base_0_1 (W Z : ListBlank (Fin 2)) :
    (W {{E}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 6

lemma raw_base_1_1 (W Z : ListBlank (Fin 2)) :
    (W {{E}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 6

lemma raw_base_2_1 (W Z : ListBlank (Fin 2)) :
    (W {{E}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 10

lemma raw_halt_3 (W Z : ListBlank (Fin 2)) :
    (W {{E}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) {{D}}> ((1 : Fin 2) >> Z)) := by
  execute 4

lemma raw_step_0_0 (W Z : ListBlank (Fin 2)) :
    (W {{E}}> ((0 : Fin 2) >> (1 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((0 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> Z) := by
  execute 2

lemma raw_step_1_0 (W Z : ListBlank (Fin 2)) :
    (W {{E}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> Z) := by
  execute 3

lemma raw_step_2_0 (W Z : ListBlank (Fin 2)) :
    (W {{E}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> Z) := by
  execute 6

lemma raw_u01_Ret0_1 (W Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 4

lemma raw_u01_Ret1_0 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 4

lemma raw_u01_Ret1_1 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 4

lemma raw_u01_Ret2_1 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 15

lemma raw_u111_Ret0_1 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 3

lemma raw_u111_Ret1_0 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 3

lemma raw_u111_Ret1_1 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 3

lemma raw_u111_Ret2_1 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 3

lemma raw_u11_Ret1_0 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 3

lemma isNone_step_D_one (L R : ListBlank (Fin 2)) :
    (step target_tm (L {{D}}> ((1 : Fin 2) >> R))).isNone = true := by
  simp [step, D, target_tm]

lemma unwind_01 {W : ListBlank (Fin 2)} {cfg : Cfg (Fin 2) (Fin 6)}
    (h : ReachesRet ((0 : Fin 2) >> (1 : Fin 2) >> W) cfg) :
    ReachesRet W cfg := by
  rcases h with ⟨cfg', hplus, hhalt | ⟨R', h0 | h10 | h11 | h2⟩⟩
  · exact ⟨cfg', hplus, Or.inl hhalt⟩
  · subst h0
    have hs : (Ret0_1 ((0 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret0_1 W ((0, 0) :: R') := by
      unfold Ret0_1
      rw [encRight_zero_sep0, encRight_eq_zero_cons_tail R']
      exact raw_u01_Ret0_1 W (encRight R').tail
    exact ⟨Ret0_1 W ((0, 0) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 0) :: R', Or.inl rfl⟩⟩
  · subst h10
    have hs : (Ret1_0 ((0 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_0 W ((0, 0) :: R') := by
      unfold Ret1_0
      rw [encRight_zero_sep0, encRight_eq_zero_cons_tail R']
      exact raw_u01_Ret1_0 W (encRight R').tail
    exact ⟨Ret1_0 W ((0, 0) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 0) :: R', Or.inr (Or.inl rfl)⟩⟩
  · subst h11
    have hs : (Ret1_1 ((0 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_0 W ((0, 1) :: R') := by
      unfold Ret1_1 Ret1_0
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u01_Ret1_1 W (encRight R').tail
    exact ⟨Ret1_0 W ((0, 1) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 1) :: R', Or.inr (Or.inl rfl)⟩⟩
  · subst h2
    have hs : (Ret2_1 ((0 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_1 W ((0, 0) :: incHead R') := by
      unfold Ret2_1 Ret1_1
      rw [encRight_zero_sep0, ← zero_cons_encRight R', encRight_eq_zero_cons_tail R']
      exact raw_u01_Ret2_1 W (encRight R').tail
    exact ⟨Ret1_1 W ((0, 0) :: incHead R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 0) :: incHead R', Or.inr (Or.inr (Or.inl rfl))⟩⟩

lemma unwind_111 {W : ListBlank (Fin 2)} {cfg : Cfg (Fin 2) (Fin 6)}
    (h : ReachesRet ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) cfg) :
    ReachesRet W cfg := by
  rcases h with ⟨cfg', hplus, hhalt | ⟨R', h0 | h10 | h11 | h2⟩⟩
  · exact ⟨cfg', hplus, Or.inl hhalt⟩
  · subst h0
    have hs : (Ret0_1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret0_1 W ((0, 1) :: R') := by
      unfold Ret0_1
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret0_1 W (encRight R').tail
    exact ⟨Ret0_1 W ((0, 1) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 1) :: R', Or.inl rfl⟩⟩
  · subst h10
    have hs : (Ret1_0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_1 W ((0, 0) :: R') := by
      unfold Ret1_0 Ret1_1
      rw [encRight_zero_sep0, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret1_0 W (encRight R').tail
    exact ⟨Ret1_1 W ((0, 0) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 0) :: R', Or.inr (Or.inr (Or.inl rfl))⟩⟩
  · subst h11
    have hs : (Ret1_1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_1 W ((0, 1) :: R') := by
      unfold Ret1_1
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret1_1 W (encRight R').tail
    exact ⟨Ret1_1 W ((0, 1) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 1) :: R', Or.inr (Or.inr (Or.inl rfl))⟩⟩
  · subst h2
    have hs : (Ret2_1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret2_1 W ((0, 1) :: R') := by
      unfold Ret2_1
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret2_1 W (encRight R').tail
    exact ⟨Ret2_1 W ((0, 1) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 1) :: R', Or.inr (Or.inr (Or.inr rfl))⟩⟩

lemma unwind_11 {W : ListBlank (Fin 2)} {cfg : Cfg (Fin 2) (Fin 6)}
    (h : ReachesRet ((1 : Fin 2) >> (1 : Fin 2) >> W) cfg) :
    ReachesRet W cfg := by
  rcases h with ⟨cfg', hplus, hhalt | ⟨R', h0 | h10 | h11 | h2⟩⟩
  · exact ⟨cfg', hplus, Or.inl hhalt⟩
  · subst h0
    exact ⟨Ret2_1 W R', hplus, Or.inr ⟨R', Or.inr (Or.inr (Or.inr rfl))⟩⟩
  · subst h10
    have hs : (Ret1_0 ((1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret0_1 W ((0, 0) :: R') := by
      unfold Ret1_0 Ret0_1
      rw [encRight_zero_sep0, encRight_eq_zero_cons_tail R']
      exact raw_u11_Ret1_0 W (encRight R').tail
    exact ⟨Ret0_1 W ((0, 0) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 0) :: R', Or.inl rfl⟩⟩
  · subst h11
    have hs : (Ret1_1 ((1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret0_1 W ((0, 1) :: R') := by
      unfold Ret1_1 Ret0_1
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret0_1 W (encRight R').tail
    exact ⟨Ret0_1 W ((0, 1) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 1) :: R', Or.inl rfl⟩⟩
  · subst h2
    have hs : (Ret2_1 ((1 : Fin 2) >> (1 : Fin 2) >> W) R') [target_tm]⊢⁺ Ret1_1 W ((0, 1) :: R') := by
      unfold Ret2_1 Ret1_1
      rw [encRight_zero_sep1, encRight_eq_zero_cons_tail R']
      exact raw_u111_Ret1_1 W (encRight R').tail
    exact ⟨Ret1_1 W ((0, 1) :: R'), stepPlus_trans hplus hs,
      Or.inr ⟨(0, 1) :: R', Or.inr (Or.inr (Or.inl rfl))⟩⟩

theorem bounce_R (R : List (ℕ × ℕ)) (W : ListBlank (Fin 2)) :
    ∃ cfg', ((W {{E}}> encRight R) [target_tm]⊢⁺ cfg') ∧
      ((step target_tm cfg').isNone ∨
       (∃ R', cfg' = Ret0_1 W R' ∨ cfg' = Ret1_0 W R' ∨ cfg' = Ret1_1 W R' ∨ cfg' = Ret2_1 W R')) := by
  induction R generalizing W with
  | nil =>
    have hs : (W {{E}}> encRight []) [target_tm]⊢⁺ Ret1_1 W [] := by
      simpa [Ret1_1, encRight] using raw_base_five_zeros W default
    exact ⟨Ret1_1 W [], hs, Or.inr ⟨[], Or.inr (Or.inr (Or.inl rfl))⟩⟩
  | cons hd R₁ ih =>
    rcases hd with ⟨d, b⟩
    rw [encRight_mod2]
    rcases d with _ | _ | _ | _ | d'
    · rcases mod2_cases b with hb0 | hb1
      · rw [hb0, encRight_zero_sep0]
        exact unwind_01 (reachesRet_stepPlus (raw_step_0_0 W (encRight R₁))
          (ih ((0 : Fin 2) >> (1 : Fin 2) >> W)))
      · rw [hb1]
        have hs : (W {{E}}> encRight ((0, 1) :: R₁)) [target_tm]⊢⁺ Ret0_1 W (incHead R₁) := by
          unfold Ret0_1
          rw [encRight_zero_sep1, ← zero_cons_encRight R₁, encRight_eq_zero_cons_tail R₁]
          exact raw_base_0_1 W (encRight R₁).tail
        exact ⟨Ret0_1 W (incHead R₁), hs, Or.inr ⟨incHead R₁, Or.inl rfl⟩⟩
    · rcases mod2_cases b with hb0 | hb1
      · rw [hb0, encRight_succ, encRight_zero_sep0]
        exact unwind_111 (reachesRet_stepPlus (raw_step_1_0 W (encRight R₁))
          (ih ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W)))
      · rw [hb1]
        have hs : (W {{E}}> encRight ((1, 1) :: R₁)) [target_tm]⊢⁺ Ret0_1 W ((0, 0) :: R₁) := by
          unfold Ret0_1
          rw [encRight_succ, encRight_zero_sep1, encRight_zero_sep0, encRight_eq_zero_cons_tail R₁]
          exact raw_base_1_1 W (encRight R₁).tail
        exact ⟨Ret0_1 W ((0, 0) :: R₁), hs, Or.inr ⟨(0, 0) :: R₁, Or.inl rfl⟩⟩
    · rcases mod2_cases b with hb0 | hb1
      · rw [hb0, encRight_succ, encRight_succ, encRight_zero_sep0]
        exact unwind_11 (unwind_01 (reachesRet_stepPlus (raw_step_2_0 W (encRight R₁))
          (ih ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W))))
      · rw [hb1]
        have hs : (W {{E}}> encRight ((2, 1) :: R₁)) [target_tm]⊢⁺ Ret2_1 W (incHead R₁) := by
          unfold Ret2_1
          rw [encRight_succ, encRight_succ, encRight_zero_sep1, ← zero_cons_encRight R₁,
            encRight_eq_zero_cons_tail R₁]
          exact raw_base_2_1 W (encRight R₁).tail
        exact ⟨Ret2_1 W (incHead R₁), hs, Or.inr ⟨incHead R₁, Or.inr (Or.inr (Or.inr rfl))⟩⟩
    · rcases mod2_cases b with hb0 | hb1
      · rw [hb0, encRight_succ, encRight_succ, encRight_succ, encRight_zero_sep0]
        exact ⟨_, raw_halt_3 W (encRight R₁), Or.inl (isNone_step_D_one _ _)⟩
      · rw [hb1, encRight_succ, encRight_succ, encRight_succ, encRight_zero_sep1]
        exact ⟨_, raw_halt_3 W ((1 : Fin 2) >> encRight R₁), Or.inl (isNone_step_D_one _ _)⟩
    · have hs : (W {{E}}> encRight ((d' + 4, b % 2) :: R₁)) [target_tm]⊢⁺
          Ret1_1 W ((d' + 1, b % 2) :: R₁) := by
        unfold Ret1_1
        rw [encRight_succ (d' + 3), encRight_succ (d' + 2), encRight_succ (d' + 1),
          encRight_succ d', encRight_eq_zero_cons_tail ((d', b % 2) :: R₁)]
        exact raw_base_five_zeros W (encRight ((d', b % 2) :: R₁)).tail
      exact ⟨Ret1_1 W ((d' + 1, b % 2) :: R₁), hs,
        Or.inr ⟨(d' + 1, b % 2) :: R₁, Or.inr (Or.inr (Or.inl rfl))⟩⟩

-- ============================================================================
-- Closing `ReachesRet ((encLeft L).tail)` & Direct `R = (0, b) :: R₁` Leaves
-- ============================================================================

lemma reachesRet_closes_ER (L : List (ℕ × ℕ)) {cfg : Cfg (Fin 2) (Fin 6)}
    (h : ReachesRet (encLeft L).tail cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨cfg', hplus, hhalt | ⟨R', h0 | h10 | h11 | h2⟩⟩
  · exact ⟨cfg', hplus, Or.inr hhalt⟩
  · subst h0
    have heq : Ret0_1 (encLeft L).tail R' = cfg_ER L ((0, 1) :: R') := by
      unfold Ret0_1 cfg_ER; rw [encRight_tail_zero_sep1]
    rw [heq] at hplus
    exact ⟨cfg_ER L ((0, 1) :: R'), hplus, Or.inl ⟨(.ER, L, (0, 1) :: R'), trivial, rfl⟩⟩
  · subst h10
    rcases L with _ | ⟨⟨_ | a, bL⟩, L₁⟩
    · have heq : Ret1_0 (encLeft []).tail R' = cfg_ER [(0, 0)] ((0, 0) :: R') := by
        unfold Ret1_0 cfg_ER; rw [encLeft_tail_zero_sep0, encRight_tail_zero_sep0]; simp
      rw [heq] at hplus
      exact ⟨cfg_ER [(0, 0)] ((0, 0) :: R'), hplus,
        Or.inl ⟨(.ER, [(0, 0)], (0, 0) :: R'), trivial, rfl⟩⟩
    · rw [encLeft_mod2] at hplus
      rcases mod2_cases bL with hb0 | hb1
      · rw [hb0] at hplus
        have heq : Ret1_0 (encLeft ((0, 0) :: L₁)).tail R' = cfg_ER ((0, 1) :: L₁) ((0, 0) :: R') := by
          unfold Ret1_0 cfg_ER; rw [encLeft_tail_zero_sep0, encLeft_tail_zero_sep1, encRight_tail_zero_sep0]
        rw [heq] at hplus
        exact ⟨cfg_ER ((0, 1) :: L₁) ((0, 0) :: R'), hplus,
          Or.inl ⟨(.ER, (0, 1) :: L₁, (0, 0) :: R'), trivial, rfl⟩⟩
      · rw [hb1] at hplus
        have hs : (Ret1_0 (encLeft ((0, 1) :: L₁)).tail R') [target_tm]⊢⁺
            cfg_ER (incHead L₁) ((0, 1) :: (0, 0) :: R') := by
          unfold Ret1_0 cfg_ER
          rw [encLeft_tail_zero_sep1, encLeft_incHead_tail, encRight_tail_zero_sep1, encRight_zero_sep0,
            encRight_eq_zero_cons_tail R']
          exact raw_u11_Ret1_0 (encLeft L₁) (encRight R').tail
        exact ⟨cfg_ER (incHead L₁) ((0, 1) :: (0, 0) :: R'), stepPlus_trans hplus hs,
          Or.inl ⟨(.ER, incHead L₁, (0, 1) :: (0, 0) :: R'), trivial, rfl⟩⟩
    · have heq : Ret1_0 (encLeft ((a + 1, bL) :: L₁)).tail R' =
          cfg_ER ((0, 0) :: (a, bL) :: L₁) ((0, 0) :: R') := by
        unfold Ret1_0 cfg_ER; rw [encLeft_tail_succ, encLeft_tail_zero_sep0, encRight_tail_zero_sep0]
      rw [heq] at hplus
      exact ⟨cfg_ER ((0, 0) :: (a, bL) :: L₁) ((0, 0) :: R'), hplus,
        Or.inl ⟨(.ER, (0, 0) :: (a, bL) :: L₁, (0, 0) :: R'), trivial, rfl⟩⟩
  · subst h11
    rcases L with _ | ⟨⟨_ | a, bL⟩, L₁⟩
    · have heq : Ret1_1 (encLeft []).tail R' = cfg_ER [(0, 0)] ((0, 1) :: R') := by
        unfold Ret1_1 cfg_ER; rw [encLeft_tail_zero_sep0, encRight_tail_zero_sep1]; simp
      rw [heq] at hplus
      exact ⟨cfg_ER [(0, 0)] ((0, 1) :: R'), hplus,
        Or.inl ⟨(.ER, [(0, 0)], (0, 1) :: R'), trivial, rfl⟩⟩
    · rw [encLeft_mod2] at hplus
      rcases mod2_cases bL with hb0 | hb1
      · rw [hb0] at hplus
        have heq : Ret1_1 (encLeft ((0, 0) :: L₁)).tail R' = cfg_ER ((0, 1) :: L₁) ((0, 1) :: R') := by
          unfold Ret1_1 cfg_ER; rw [encLeft_tail_zero_sep0, encLeft_tail_zero_sep1, encRight_tail_zero_sep1]
        rw [heq] at hplus
        exact ⟨cfg_ER ((0, 1) :: L₁) ((0, 1) :: R'), hplus,
          Or.inl ⟨(.ER, (0, 1) :: L₁, (0, 1) :: R'), trivial, rfl⟩⟩
      · rw [hb1] at hplus
        have hs : (Ret1_1 (encLeft ((0, 1) :: L₁)).tail R') [target_tm]⊢⁺
            cfg_ER (incHead L₁) ((0, 1) :: (0, 1) :: R') := by
          unfold Ret1_1 cfg_ER
          rw [encLeft_tail_zero_sep1, encLeft_incHead_tail, encRight_tail_zero_sep1, encRight_zero_sep1,
            encRight_eq_zero_cons_tail R']
          exact raw_u111_Ret0_1 (encLeft L₁) (encRight R').tail
        exact ⟨cfg_ER (incHead L₁) ((0, 1) :: (0, 1) :: R'), stepPlus_trans hplus hs,
          Or.inl ⟨(.ER, incHead L₁, (0, 1) :: (0, 1) :: R'), trivial, rfl⟩⟩
    · have heq : Ret1_1 (encLeft ((a + 1, bL) :: L₁)).tail R' =
          cfg_ER ((0, 0) :: (a, bL) :: L₁) ((0, 1) :: R') := by
        unfold Ret1_1 cfg_ER; rw [encLeft_tail_succ, encLeft_tail_zero_sep0, encRight_tail_zero_sep1]
      rw [heq] at hplus
      exact ⟨cfg_ER ((0, 0) :: (a, bL) :: L₁) ((0, 1) :: R'), hplus,
        Or.inl ⟨(.ER, (0, 0) :: (a, bL) :: L₁, (0, 1) :: R'), trivial, rfl⟩⟩
  · subst h2
    rcases L with _ | ⟨⟨_ | a, bL⟩, L₁⟩
    · have heq : Ret2_1 (encLeft []).tail R' = cfg_ER [(0, 1)] ((0, 1) :: R') := by
        unfold Ret2_1 cfg_ER; rw [encLeft_tail_zero_sep1, encRight_tail_zero_sep1]; simp
      rw [heq] at hplus
      exact ⟨cfg_ER [(0, 1)] ((0, 1) :: R'), hplus,
        Or.inl ⟨(.ER, [(0, 1)], (0, 1) :: R'), trivial, rfl⟩⟩
    · rw [encLeft_mod2] at hplus
      rcases mod2_cases bL with hb0 | hb1
      · rw [hb0] at hplus
        have hs : (Ret2_1 (encLeft ((0, 0) :: L₁)).tail R') [target_tm]⊢⁺
            cfg_ER (incHead L₁) ((0, 1) :: (0, 1) :: R') := by
          unfold Ret2_1 cfg_ER
          rw [encLeft_tail_zero_sep0, encLeft_incHead_tail, encRight_tail_zero_sep1, encRight_zero_sep1,
            encRight_eq_zero_cons_tail R']
          exact raw_u111_Ret0_1 (encLeft L₁) (encRight R').tail
        exact ⟨cfg_ER (incHead L₁) ((0, 1) :: (0, 1) :: R'), stepPlus_trans hplus hs,
          Or.inl ⟨(.ER, incHead L₁, (0, 1) :: (0, 1) :: R'), trivial, rfl⟩⟩
      · rw [hb1] at hplus
        have hs : (Ret2_1 (encLeft ((0, 1) :: L₁)).tail R') [target_tm]⊢⁺
            cfg_ER ((0, 0) :: L₁) ((0, 1) :: (0, 1) :: R') := by
          unfold Ret2_1 cfg_ER
          rw [encLeft_tail_zero_sep1, encLeft_tail_zero_sep0, encRight_tail_zero_sep1, encRight_zero_sep1,
            encRight_eq_zero_cons_tail R']
          exact raw_u111_Ret1_1 (encLeft L₁) (encRight R').tail
        exact ⟨cfg_ER ((0, 0) :: L₁) ((0, 1) :: (0, 1) :: R'), stepPlus_trans hplus hs,
          Or.inl ⟨(.ER, (0, 0) :: L₁, (0, 1) :: (0, 1) :: R'), trivial, rfl⟩⟩
    · have heq : Ret2_1 (encLeft ((a + 1, bL) :: L₁)).tail R' =
          cfg_ER ((0, 1) :: (a, bL) :: L₁) ((0, 1) :: R') := by
        unfold Ret2_1 cfg_ER; rw [encLeft_tail_succ, encLeft_tail_zero_sep1, encRight_tail_zero_sep1]
      rw [heq] at hplus
      exact ⟨cfg_ER ((0, 1) :: (a, bL) :: L₁) ((0, 1) :: R'), hplus,
        Or.inl ⟨(.ER, (0, 1) :: (a, bL) :: L₁, (0, 1) :: R'), trivial, rfl⟩⟩

lemma raw_d0_L00 (W Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> (0 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 4

lemma raw_d0_b1_L00 (W Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> (0 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 4

lemma raw_d0_L01 (W Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 4

lemma raw_d0_b1_L01 (W Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> (1 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 4

lemma raw_d0_L10 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (0 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 4

lemma raw_d0_b1_L10 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (0 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 4

lemma raw_d0_L110 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 3

lemma raw_d0_b1_L110 (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> W) {{E}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (W {{E}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 3

theorem close_d0 (L : List (ℕ × ℕ)) (b : ℕ) (R₁ : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ER L ((0, b) :: R₁)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  have hmod : cfg_ER L ((0, b) :: R₁) = cfg_ER L ((0, b % 2) :: R₁) := by
    unfold cfg_ER; rw [encRight_mod2]
  rw [hmod]
  rcases L with _ | ⟨⟨_ | _ | a, bL⟩, L₁⟩
  · rcases mod2_cases b with hb0 | hb1
    · rw [hb0]
      have hs : (cfg_ER [] ((0, 0) :: R₁)) [target_tm]⊢⁺ cfg_ER [] ((1, 0) :: incHead R₁) := by
        unfold cfg_ER
        rw [encRight_tail_zero_sep0, encRight_tail_succ, encRight_zero_sep0, ← zero_cons_encRight R₁,
          encRight_eq_zero_cons_tail R₁]
        simpa using raw_d0_L00 default (encRight R₁).tail
      exact ⟨cfg_ER [] ((1, 0) :: incHead R₁), hs,
        Or.inl ⟨(.ER, [], (1, 0) :: incHead R₁), trivial, rfl⟩⟩
    · rw [hb1]
      have hs : (cfg_ER [] ((0, 1) :: R₁)) [target_tm]⊢⁺ cfg_ER [] ((1, 0) :: (0, 0) :: R₁) := by
        unfold cfg_ER
        rw [encRight_tail_zero_sep1, encRight_tail_succ, encRight_zero_sep0, encRight_zero_sep0,
          encRight_eq_zero_cons_tail R₁]
        simpa using raw_d0_b1_L00 default (encRight R₁).tail
      exact ⟨cfg_ER [] ((1, 0) :: (0, 0) :: R₁), hs,
        Or.inl ⟨(.ER, [], (1, 0) :: (0, 0) :: R₁), trivial, rfl⟩⟩
  · have hmodL : cfg_ER ((0, bL) :: L₁) ((0, b % 2) :: R₁) =
        cfg_ER ((0, bL % 2) :: L₁) ((0, b % 2) :: R₁) := by
      unfold cfg_ER; rw [encLeft_mod2]
    rw [hmodL]
    rcases mod2_cases bL with hbL0 | hbL1
    · rw [hbL0]
      rcases mod2_cases b with hb0 | hb1
      · rw [hb0]
        have hs : (cfg_ER ((0, 0) :: L₁) ((0, 0) :: R₁)) [target_tm]⊢⁺
            cfg_ER L₁ ((0, 0) :: (0, 0) :: R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_zero_sep0, encLeft_eq_zero_cons_tail L₁, Turing.ListBlank.tail_cons,
            encRight_tail_zero_sep0, encRight_tail_zero_sep0, encRight_zero_sep0,
            encRight_eq_zero_cons_tail R₁]
          exact raw_d0_L10 (encLeft L₁).tail (encRight R₁).tail
        exact ⟨cfg_ER L₁ ((0, 0) :: (0, 0) :: R₁), hs,
          Or.inl ⟨(.ER, L₁, (0, 0) :: (0, 0) :: R₁), trivial, rfl⟩⟩
      · rw [hb1]
        have hs : (cfg_ER ((0, 0) :: L₁) ((0, 1) :: R₁)) [target_tm]⊢⁺
            cfg_ER L₁ ((0, 0) :: (0, 1) :: R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_zero_sep0, encLeft_eq_zero_cons_tail L₁, Turing.ListBlank.tail_cons,
            encRight_tail_zero_sep1, encRight_tail_zero_sep0, encRight_zero_sep1,
            encRight_eq_zero_cons_tail R₁]
          exact raw_d0_b1_L10 (encLeft L₁).tail (encRight R₁).tail
        exact ⟨cfg_ER L₁ ((0, 0) :: (0, 1) :: R₁), hs,
          Or.inl ⟨(.ER, L₁, (0, 0) :: (0, 1) :: R₁), trivial, rfl⟩⟩
    · rw [hbL1]
      rcases mod2_cases b with hb0 | hb1
      · rw [hb0]
        have hs : (cfg_ER ((0, 1) :: L₁) ((0, 0) :: R₁)) [target_tm]⊢⁺
            cfg_ER L₁ ((1, 0) :: (0, 0) :: R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_zero_sep1, encLeft_eq_zero_cons_tail L₁, Turing.ListBlank.tail_cons,
            encRight_tail_zero_sep0, encRight_tail_succ, encRight_zero_sep0, encRight_zero_sep0,
            encRight_eq_zero_cons_tail R₁]
          exact raw_d0_L110 (encLeft L₁).tail (encRight R₁).tail
        exact ⟨cfg_ER L₁ ((1, 0) :: (0, 0) :: R₁), hs,
          Or.inl ⟨(.ER, L₁, (1, 0) :: (0, 0) :: R₁), trivial, rfl⟩⟩
      · rw [hb1]
        have hs : (cfg_ER ((0, 1) :: L₁) ((0, 1) :: R₁)) [target_tm]⊢⁺
            cfg_ER L₁ ((1, 0) :: (0, 1) :: R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_zero_sep1, encLeft_eq_zero_cons_tail L₁, Turing.ListBlank.tail_cons,
            encRight_tail_zero_sep1, encRight_tail_succ, encRight_zero_sep0, encRight_zero_sep1,
            encRight_eq_zero_cons_tail R₁]
          exact raw_d0_b1_L110 (encLeft L₁).tail (encRight R₁).tail
        exact ⟨cfg_ER L₁ ((1, 0) :: (0, 1) :: R₁), hs,
          Or.inl ⟨(.ER, L₁, (1, 0) :: (0, 1) :: R₁), trivial, rfl⟩⟩
  · have hmodL : cfg_ER ((1, bL) :: L₁) ((0, b % 2) :: R₁) =
        cfg_ER ((1, bL % 2) :: L₁) ((0, b % 2) :: R₁) := by
      unfold cfg_ER; rw [encLeft_mod2]
    rw [hmodL]
    rcases mod2_cases bL with hbL0 | hbL1
    · rw [hbL0]
      rcases mod2_cases b with hb0 | hb1
      · rw [hb0]
        have hs : (cfg_ER ((1, 0) :: L₁) ((0, 0) :: R₁)) [target_tm]⊢⁺
            cfg_ER (incHead L₁) ((0, 1) :: incHead R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_succ, encLeft_zero_sep0, encLeft_incHead_tail, encRight_tail_zero_sep0,
            encRight_tail_zero_sep1, ← zero_cons_encRight R₁, encRight_eq_zero_cons_tail R₁]
          exact raw_d0_L01 (encLeft L₁) (encRight R₁).tail
        exact ⟨cfg_ER (incHead L₁) ((0, 1) :: incHead R₁), hs,
          Or.inl ⟨(.ER, incHead L₁, (0, 1) :: incHead R₁), trivial, rfl⟩⟩
      · rw [hb1]
        have hs : (cfg_ER ((1, 0) :: L₁) ((0, 1) :: R₁)) [target_tm]⊢⁺
            cfg_ER (incHead L₁) ((0, 1) :: (0, 0) :: R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_succ, encLeft_zero_sep0, encLeft_incHead_tail, encRight_tail_zero_sep1,
            encRight_tail_zero_sep1, encRight_zero_sep0, encRight_eq_zero_cons_tail R₁]
          exact raw_d0_b1_L01 (encLeft L₁) (encRight R₁).tail
        exact ⟨cfg_ER (incHead L₁) ((0, 1) :: (0, 0) :: R₁), hs,
          Or.inl ⟨(.ER, incHead L₁, (0, 1) :: (0, 0) :: R₁), trivial, rfl⟩⟩
    · rw [hbL1]
      rcases mod2_cases b with hb0 | hb1
      · rw [hb0]
        have hs : (cfg_ER ((1, 1) :: L₁) ((0, 0) :: R₁)) [target_tm]⊢⁺
            cfg_ER ((0, 0) :: L₁) ((0, 1) :: incHead R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_succ, encLeft_zero_sep1, encLeft_tail_zero_sep0, encRight_tail_zero_sep0,
            encRight_tail_zero_sep1, ← zero_cons_encRight R₁, encRight_eq_zero_cons_tail R₁]
          exact raw_d0_L01 ((1 : Fin 2) >> encLeft L₁) (encRight R₁).tail
        exact ⟨cfg_ER ((0, 0) :: L₁) ((0, 1) :: incHead R₁), hs,
          Or.inl ⟨(.ER, (0, 0) :: L₁, (0, 1) :: incHead R₁), trivial, rfl⟩⟩
      · rw [hb1]
        have hs : (cfg_ER ((1, 1) :: L₁) ((0, 1) :: R₁)) [target_tm]⊢⁺
            cfg_ER ((0, 0) :: L₁) ((0, 1) :: (0, 0) :: R₁) := by
          unfold cfg_ER
          rw [encLeft_tail_succ, encLeft_zero_sep1, encLeft_tail_zero_sep0, encRight_tail_zero_sep1,
            encRight_tail_zero_sep1, encRight_zero_sep0, encRight_eq_zero_cons_tail R₁]
          exact raw_d0_b1_L01 ((1 : Fin 2) >> encLeft L₁) (encRight R₁).tail
        exact ⟨cfg_ER ((0, 0) :: L₁) ((0, 1) :: (0, 0) :: R₁), hs,
          Or.inl ⟨(.ER, (0, 0) :: L₁, (0, 1) :: (0, 0) :: R₁), trivial, rfl⟩⟩
  · rcases mod2_cases b with hb0 | hb1
    · rw [hb0]
      have hs : (cfg_ER ((a + 2, bL) :: L₁) ((0, 0) :: R₁)) [target_tm]⊢⁺
          cfg_ER ((a, bL) :: L₁) ((1, 0) :: incHead R₁) := by
        unfold cfg_ER
        rw [encLeft_tail_succ (a + 1), encLeft_succ a, encLeft_eq_zero_cons_tail ((a, bL) :: L₁),
          Turing.ListBlank.tail_cons, encRight_tail_zero_sep0, encRight_tail_succ,
          encRight_zero_sep0, ← zero_cons_encRight R₁, encRight_eq_zero_cons_tail R₁]
        exact raw_d0_L00 (encLeft ((a, bL) :: L₁)).tail (encRight R₁).tail
      exact ⟨cfg_ER ((a, bL) :: L₁) ((1, 0) :: incHead R₁), hs,
        Or.inl ⟨(.ER, (a, bL) :: L₁, (1, 0) :: incHead R₁), trivial, rfl⟩⟩
    · rw [hb1]
      have hs : (cfg_ER ((a + 2, bL) :: L₁) ((0, 1) :: R₁)) [target_tm]⊢⁺
          cfg_ER ((a, bL) :: L₁) ((1, 0) :: (0, 0) :: R₁) := by
        unfold cfg_ER
        rw [encLeft_tail_succ (a + 1), encLeft_succ a, encLeft_eq_zero_cons_tail ((a, bL) :: L₁),
          Turing.ListBlank.tail_cons, encRight_tail_zero_sep1, encRight_tail_succ,
          encRight_zero_sep0, encRight_zero_sep0, encRight_eq_zero_cons_tail R₁]
        exact raw_d0_b1_L00 (encLeft ((a, bL) :: L₁)).tail (encRight R₁).tail
      exact ⟨cfg_ER ((a, bL) :: L₁) ((1, 0) :: (0, 0) :: R₁), hs,
        Or.inl ⟨(.ER, (a, bL) :: L₁, (1, 0) :: (0, 0) :: R₁), trivial, rfl⟩⟩

theorem segmented_step_sound (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, L, R⟩
  cases m with
  | ER =>
    dsimp only [evalCfg]
    rcases R with _ | ⟨⟨_ | d, b⟩, R₁⟩
    · exact reachesRet_closes_ER L (bounce_R [] (encLeft L).tail)
    · exact close_d0 L b R₁
    · have heq : cfg_ER L ((d + 1, b) :: R₁) = ((encLeft L).tail {{E}}> encRight ((d, b) :: R₁)) := by
        unfold cfg_ER; rw [encRight_tail_succ]
      rw [heq]
      exact reachesRet_closes_ER L (bounce_R ((d, b) :: R₁) (encLeft L).tail)
  | ER_Step =>
    dsimp only [evalCfg]
    exact reachesRet_closes_ER L
      (unwind_01 (bounce_R R ((0 : Fin 2) >> (1 : Fin 2) >> (encLeft L).tail)))

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s hv

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg (.ER, [(1, 1), (0, 0), (0, 0)], [(0, 0)]) := by
  rw [init_nil]
  dsimp only [evalCfg, cfg_ER]
  rw [encLeft_tail_succ, encLeft_zero_sep1, encLeft_zero_sep0, encLeft_zero_sep0, encLeft_nil,
    encRight_tail_zero_sep0, encRight_nil]
  execute 21

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

private theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm := by
  exact WordRunStack.isSegmentedCryptid_of_google3 SegState SegMode ValidSeg modeOf segsL segsR evalCfg
    ⟨[.ER, .ER_Step], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨(.ER, [(1, 1), (0, 0), (0, 0)], [(0, 0)]), trivial, init_reaches_segmented_system⟩
    segmented_system_closed


/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` admits a verified `HasSegmentedReduction`. -/
theorem has_segmented_reduction : HasSegmentedReduction target :=
  target_eq_target_tm ▸ has_segmented_reduction_tm

end BusyBeaver.M_1RB0RE_0RC1RE_1RD1LE_0LEHHH_1RA1LF_1RF0LC
