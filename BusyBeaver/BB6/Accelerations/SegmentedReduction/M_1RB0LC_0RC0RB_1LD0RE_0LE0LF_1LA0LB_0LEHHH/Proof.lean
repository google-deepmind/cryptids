/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack

/-!
# Busy Beaver Machine `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LEHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

open Counter

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "step1" : tactic => `(tactic| try (any_goals (first | finish | gstep)))
local macro "execute" : tactic =>
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1))

/-- Six head modes of Holdout `#441` (`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---`). -/
inductive SegMode where
  | mD
  | mAR
  | mCR
  | mBR
  | mAL
  | mCL
deriving DecidableEq, Repr

/-- Right half-tape word-stack alphabet: `L2 = [0, 1]`, `L3 = [0, 1, 1]`, `L3b = [0, 0, 1]`. -/
inductive TokR where
  | L2
  | L3
  | L3b
deriving DecidableEq, Repr

/-- Left half-tape parameterized zero-run word `0^k ++ [1]`. -/
@[simp]
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k

@[simp]
def wordR : TokR → List (Fin 2)
  | .L2 => [0, 1]
  | .L3 => [0, 1, 1]
  | .L3b => [0, 0, 1]

@[simp]
def encLeft : List ℕ → zB
  | [] => default
  | k :: L => zWord k +> encLeft L

@[simp]
def encRight : List TokR → zB
  | [] => default
  | t :: R => wordR t +> encRight R

@[simp]
def pfxL : SegMode → List (Fin 2)
  | .mD => []
  | .mAR => []
  | .mCR => []
  | .mBR => []
  | .mAL => [0]
  | .mCL => [0, 0]

abbrev SegState := SegMode × List ℕ × List TokR

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.gadget (pfxL s.1), .finWord (s.2.1.map zWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map wordR)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_zWord (L : List ℕ) :
    evalSegRegion (.finWord (L.map zWord)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons k rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (zWord k) (evalSegRegion (.finWord (rest.map zWord))) default

theorem evalSegRegion_wordR (R : List TokR) :
    evalSegRegion (.finWord (R.map wordR)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons t rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (wordR t) (evalSegRegion (.finWord (rest.map wordR))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List ℕ) (R : List TokR) :
    evalSegmentedHalf (segsL (m, L, R)) = applyView (.id (pfxL m)) (encLeft L) := by
  simp only [segsL, evalSegmentedHalf, evalSegRegion, applyView, evalSegRegion_zWord]

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List ℕ) (R : List TokR) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_wordR R

/-- The factor `0001` never occurs in `encRight R`: every `wordR` word starts with `0`
    followed within `3` cells by a `1`, so `000` only occurs in the blank tail
    (`encRight` is strictly sub-universal at every depth, not just at the head cell). -/
theorem noFactor_0001_encRight : ∀ R : List TokR, WordRunStack.NoFactor [0, 0, 0, 1] (encRight R)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  | t :: R => by
    have ih := noFactor_0001_encRight R
    cases t with
    | L2 =>
      simp only [encRight, wordR, ListBlank.append]
      have h1 := WordRunStack.noFactor_cons_of_nth_ne _ (1 : Fin 2) _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne _ (0 : Fin 2) _ h1 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    | L3 =>
      simp only [encRight, wordR, ListBlank.append]
      have h1 := WordRunStack.noFactor_cons_of_nth_ne _ (1 : Fin 2) _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
      have h2 := WordRunStack.noFactor_cons_of_nth_ne _ (1 : Fin 2) _ h1 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne _ (0 : Fin 2) _ h2 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    | L3b =>
      simp only [encRight, wordR, ListBlank.append]
      have h1 := WordRunStack.noFactor_cons_of_nth_ne _ (1 : Fin 2) _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
      have h2 := WordRunStack.noFactor_cons_of_nth_ne _ (0 : Fin 2) _ h1 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne _ (0 : Fin 2) _ h2 2 (by decide)
        (by rw [WordRunStack.nth_cons_two, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 0, 1]
    (fun ⟨_, L, R⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_0001_encRight R)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List ℕ → List TokR → Cfg (Fin 2) (Fin 6)
  | .mD, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [0, 1]) (encRight R))
  | .mAR, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id [0, 1]) (encRight R))
  | .mCR, L, R => (applyView (.id []) (encLeft L)) <{{1}} (applyView (.id [0, 0, 1]) (encRight R))
  | .mBR, L, R => (applyView (.id []) (encLeft L)) <{{0}} (applyView (.id [1, 0, 1, 1]) (encRight R))
  | .mAL, L, R => (applyView (.id [0]) (encLeft L)) {{4}}> (applyView (.id []) (encRight R))
  | .mCL, L, R => (applyView (.id [0, 0]) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))

@[simp]
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

theorem valid_seg_modes :
    ∀ m : SegMode, ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨0,
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  intro m
  cases m with
  | mD =>
    refine ⟨2, .id [], .id [0, 1], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mAR =>
    refine ⟨4, .id [], .id [0, 1], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mCR =>
    refine ⟨1, .id [], .id [0, 0, 1], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mBR =>
    refine ⟨0, .id [], .id [1, 0, 1, 1], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mAL =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mCL =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)

theorem segsL_boundary_aligned :
    ∀ s : SegState, ValidSeg s → ∃ q vR,
      (evalCfg s = ⟨some q, ⟨0, evalSegmentedHalf (segsL s), vR⟩⟩) ∨
      (evalCfg s = (evalSegmentedHalf (segsL s)) <{{q}} vR) ∨
      (evalCfg s = (evalSegmentedHalf (segsL s)) {{q}}> vR) := by
  rintro ⟨m, L, R⟩ _
  rw [evalSegmentedHalf_segsL]
  cases m with
  | mD => exact ⟨2, applyView (.id [0, 1]) (encRight R), Or.inr (Or.inl rfl)⟩
  | mAR => exact ⟨4, applyView (.id [0, 1]) (encRight R), Or.inr (Or.inl rfl)⟩
  | mCR => exact ⟨1, applyView (.id [0, 0, 1]) (encRight R), Or.inr (Or.inl rfl)⟩
  | mBR => exact ⟨0, applyView (.id [1, 0, 1, 1]) (encRight R), Or.inr (Or.inl rfl)⟩
  | mAL => exact ⟨4, applyView (.id []) (encRight R), Or.inr (Or.inr rfl)⟩
  | mCL => exact ⟨1, applyView (.id []) (encRight R), Or.inr (Or.inr rfl)⟩

@[simp]
def stepAL : List ℕ → List TokR → SegState
  | L, [] => (.mAR, 1 :: L, [])
  | L, .L2 :: R => (.mCL, 0 :: L, R)
  | L, .L3 :: R => (.mCL, 1 :: L, R)
  | L, .L3b :: R => stepAL (2 :: L) R

@[simp]
def stepMacro : SegMode → List ℕ → List TokR → Option SegState
  | .mD, [], R => some (.mAR, [], .L2 :: R)
  | .mD, 0 :: L, R => some (.mAL, L, .L2 :: R)
  | .mD, [1], R => some (.mCR, [0, 0], .L2 :: R)
  | .mD, 1 :: 0 :: _, _ => none
  | .mD, [1, 1], R => some (.mAR, [], .L3b :: .L2 :: R)
  | .mD, [1, 1, 0], R => some (.mCR, [], .L2 :: R)
  | .mD, 1 :: 1 :: 0 :: k :: L, R => some (.mCR, (k + 2) :: L, .L2 :: R)
  | .mD, 1 :: 1 :: (k + 1) :: L, R => some (.mAR, k :: L, .L3b :: .L2 :: R)
  | .mD, 1 :: 2 :: L, R => some (.mD, L, .L3b :: .L2 :: R)
  | .mD, 1 :: (k + 3) :: L, R => some (.mCR, 0 :: 0 :: k :: L, .L2 :: R)
  | .mD, (k + 2) :: L, R => some (.mAR, k :: L, .L2 :: R)
  | .mAR, [], R => some (.mAL, [2], R)
  | .mAR, 0 :: L, R => some (.mCR, L, R)
  | .mAR, 1 :: L, R => some (.mD, L, .L2 :: R)
  | .mAR, (k + 2) :: L, R => some (.mAL, 2 :: k :: L, R)
  | .mCR, [], R => some (.mAR, [], .L2 :: R)
  | .mCR, 0 :: L, R => some (.mBR, L, R)
  | .mCR, (k + 1) :: L, R => some (.mAR, k :: L, .L2 :: R)
  | .mBR, [], R => some (.mAR, [2], R)
  | .mBR, 0 :: L, R => some (.mD, L, .L3 :: R)
  | .mBR, (k + 1) :: L, R => some (.mAR, 2 :: k :: L, R)
  | .mAL, L, R => some (stepAL L R)
  | .mCL, [], [] => some (.mAR, [], [])
  | .mCL, k :: L, [] => some (.mAR, (k + 2) :: L, [])
  | .mCL, [], .L2 :: R => some (.mAL, [], R)
  | .mCL, k :: L, .L2 :: R => some (.mAL, (k + 3) :: L, R)
  | .mCL, [], .L3 :: R => some (.mAR, [], R)
  | .mCL, k :: L, .L3 :: R => some (.mAR, (k + 3) :: L, R)
  | .mCL, [], .L3b :: R => some (.mBR, [], R)
  | .mCL, k :: L, .L3b :: R => some (.mBR, (k + 1) :: L, R)

@[simp]
def s₀ : SegState := (.mD, [], [])

theorem stepMacro_none_iff (m : SegMode) (L : List ℕ) (R : List TokR) :
    stepMacro m L R = none ↔ (m = .mD ∧ ∃ L', L = 1 :: 0 :: L') := by
  constructor
  · intro h
    cases m with
    | mD =>
      refine ⟨rfl, ?_⟩
      cases L with
      | nil => simp [stepMacro] at h
      | cons l1 ls1 =>
        cases l1 with
        | zero => simp [stepMacro] at h
        | succ l1' =>
          cases l1' with
          | zero =>
            cases ls1 with
            | nil => simp [stepMacro] at h
            | cons l2 ls2 =>
              cases l2 with
              | zero => exact ⟨ls2, rfl⟩
              | succ l2' =>
                cases l2' with
                | zero =>
                  cases ls2 with
                  | nil => simp [stepMacro] at h
                  | cons l3 ls3 =>
                    cases l3 with
                    | zero => cases ls3 <;> simp [stepMacro] at h
                    | succ k => simp [stepMacro] at h
                | succ l2'' =>
                  cases l2'' <;> simp [stepMacro] at h
          | succ k => simp [stepMacro] at h
    | mAR =>
      cases L with
      | nil => simp [stepMacro] at h
      | cons l1 ls1 =>
        cases l1 with
        | zero => simp [stepMacro] at h
        | succ l1' => cases l1' <;> simp [stepMacro] at h
    | mCR =>
      cases L with
      | nil => simp [stepMacro] at h
      | cons l1 ls1 => cases l1 <;> simp [stepMacro] at h
    | mBR =>
      cases L with
      | nil => simp [stepMacro] at h
      | cons l1 ls1 => cases l1 <;> simp [stepMacro] at h
    | mAL => simp [stepMacro] at h
    | mCL =>
      cases R with
      | nil => cases L <;> simp [stepMacro] at h
      | cons rt rs => cases rt <;> cases L <;> simp [stepMacro] at h
  · rintro ⟨rfl, L', rfl⟩
    rfl

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mD [] [] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mD_nil (R : List TokR) :
    (evalSegCfg .mD [] R) [target_tm]⊢⁺ evalSegCfg .mAR [] (.L2 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_0 (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mD (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mAL L (.L2 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_nil (R : List TokR) :
    (evalSegCfg .mD [1] R) [target_tm]⊢⁺ evalSegCfg .mCR [0, 0] (.L2 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_1_nil (R : List TokR) :
    (evalSegCfg .mD [1, 1] R) [target_tm]⊢⁺ evalSegCfg .mAR [] (.L3b :: .L2 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_1_0_nil (R : List TokR) :
    (evalSegCfg .mD [1, 1, 0] R) [target_tm]⊢⁺ evalSegCfg .mCR [] (.L2 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_1_0_cons (k : ℕ) (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mD (1 :: 1 :: 0 :: k :: L) R) [target_tm]⊢⁺
      evalSegCfg .mCR ((k + 2) :: L) (.L2 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_1_succ (k : ℕ) (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mD (1 :: 1 :: (k + 1) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mAR (k :: L) (.L3b :: .L2 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_2 (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mD (1 :: 2 :: L) R) [target_tm]⊢⁺
      evalSegCfg .mD L (.L3b :: .L2 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_succ3 (k : ℕ) (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mD (1 :: (k + 3) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mCR (0 :: 0 :: k :: L) (.L2 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_succ2 (k : ℕ) (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mD ((k + 2) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAR (k :: L) (.L2 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_nil (R : List TokR) :
    (evalSegCfg .mAR [] R) [target_tm]⊢⁺ evalSegCfg .mAL [2] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_0 (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mAR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCR L R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_1 (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mAR (1 :: L) R) [target_tm]⊢⁺ evalSegCfg .mD L (.L2 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_succ2 (k : ℕ) (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mAR ((k + 2) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mAL (2 :: k :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_nil (R : List TokR) :
    (evalSegCfg .mCR [] R) [target_tm]⊢⁺ evalSegCfg .mAR [] (.L2 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_0 (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mCR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mBR L R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_succ (k : ℕ) (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mCR ((k + 1) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mAR (k :: L) (.L2 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_nil (R : List TokR) :
    (evalSegCfg .mBR [] R) [target_tm]⊢⁺ evalSegCfg .mAR [2] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_0 (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mBR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mD L (.L3 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_succ (k : ℕ) (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mBR ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAR (2 :: k :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_nil (L : List ℕ) :
    (evalSegCfg .mAL L []) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_L2 (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mAL L (.L2 :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_L3 (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mAL L (.L3 :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (1 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_L3b (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mAL L (.L3b :: R)) [target_tm]⊢⁺ evalSegCfg .mAL (2 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem stepAL_sound (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mAL L R) [target_tm]⊢⁺ evalCfg (stepAL L R) := by
  induction R generalizing L with
  | nil => exact step_mAL_nil L
  | cons rt rs ih =>
    cases rt with
    | L2 => exact step_mAL_L2 L rs
    | L3 => exact step_mAL_L3 L rs
    | L3b => exact stepPlus_trans (step_mAL_L3b L rs) (ih (2 :: L))

theorem step_mCL_nil_nil :
    (evalSegCfg .mCL [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_cons_nil (k : ℕ) (L : List ℕ) :
    (evalSegCfg .mCL (k :: L) []) [target_tm]⊢⁺ evalSegCfg .mAR ((k + 2) :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_nil_L2 (R : List TokR) :
    (evalSegCfg .mCL [] (.L2 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL [] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_cons_L2 (k : ℕ) (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mCL (k :: L) (.L2 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL ((k + 3) :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_nil_L3 (R : List TokR) :
    (evalSegCfg .mCL [] (.L3 :: R)) [target_tm]⊢⁺ evalSegCfg .mAR [] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_cons_L3 (k : ℕ) (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mCL (k :: L) (.L3 :: R)) [target_tm]⊢⁺ evalSegCfg .mAR ((k + 3) :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_nil_L3b (R : List TokR) :
    (evalSegCfg .mCL [] (.L3b :: R)) [target_tm]⊢⁺ evalSegCfg .mBR [] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_cons_L3b (k : ℕ) (L : List ℕ) (R : List TokR) :
    (evalSegCfg .mCL (k :: L) (.L3b :: R)) [target_tm]⊢⁺ evalSegCfg .mBR ((k + 1) :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_0_halts (L' : List ℕ) (R : List TokR) :
    ∃ cfg_h, ((evalSegCfg .mD (1 :: 0 :: L') R) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mD (1 :: 0 :: L') R) [target_tm]⊢⁺
      ((ListBlank.cons (1 : Fin 2) (encLeft L')) <{{5}}
        (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (encRight R)))))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, zWord, wordR,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem segmented_step_sound (m : SegMode) (L : List ℕ) (R : List TokR)
    (m' : SegMode) (L' : List ℕ) (R' : List TokR)
    (h : stepMacro m L R = some (m', L', R')) :
    (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R' := by
  cases m with
  | mD =>
    cases L with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_nil R
    | cons l1 ls1 =>
      cases l1 with
      | zero =>
        simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_0 ls1 R
      | succ l1' =>
        cases l1' with
        | zero =>
          cases ls1 with
          | nil =>
            simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_nil R
          | cons l2 ls2 =>
            cases l2 with
            | zero => simp [stepMacro] at h
            | succ l2' =>
              cases l2' with
              | zero =>
                cases ls2 with
                | nil =>
                  simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_1_nil R
                | cons l3 ls3 =>
                  cases l3 with
                  | zero =>
                    cases ls3 with
                    | nil =>
                      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
                      exact step_mD_1_1_0_nil R
                    | cons k ls4 =>
                      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
                      exact step_mD_1_1_0_cons k ls4 R
                  | succ k =>
                    simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
                    exact step_mD_1_1_succ k ls3 R
              | succ l2'' =>
                cases l2'' with
                | zero =>
                  simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
                  exact step_mD_1_2 ls2 R
                | succ k =>
                  simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
                  exact step_mD_1_succ3 k ls2 R
        | succ k =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
          exact step_mD_succ2 k ls1 R
  | mAR =>
    cases L with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_nil R
    | cons l1 ls1 =>
      cases l1 with
      | zero =>
        simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_0 ls1 R
      | succ l1' =>
        cases l1' with
        | zero =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_1 ls1 R
        | succ k =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
          exact step_mAR_succ2 k ls1 R
  | mCR =>
    cases L with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_nil R
    | cons l1 ls1 =>
      cases l1 with
      | zero =>
        simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_0 ls1 R
      | succ k =>
        simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact step_mCR_succ k ls1 R
  | mBR =>
    cases L with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_nil R
    | cons l1 ls1 =>
      cases l1 with
      | zero =>
        simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_0 ls1 R
      | succ k =>
        simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact step_mBR_succ k ls1 R
  | mAL =>
    simp only [stepMacro, Option.some.injEq] at h
    have h_al := stepAL_sound L R
    rw [h] at h_al
    exact h_al
  | mCL =>
    cases R with
    | nil =>
      cases L with
      | nil =>
        simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_nil
      | cons k ls =>
        simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_cons_nil k ls
    | cons rt rs =>
      cases rt with
      | L2 =>
        cases L with
        | nil =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_L2 rs
        | cons k ls =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_cons_L2 k ls rs
      | L3 =>
        cases L with
        | nil =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_L3 rs
        | cons k ls =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_cons_L3 k ls rs
      | L3b =>
        cases L with
        | nil =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_L3b rs
        | cons k ls =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_cons_L3b k ls rs

theorem segmented_system_closed (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, L, R⟩
  cases hsm : stepMacro m L R with
  | some s' =>
    rcases s' with ⟨m', L', R'⟩
    exact ⟨evalCfg (m', L', R'), segmented_step_sound m L R m' L' R' hsm,
      Or.inl ⟨(m', L', R'), trivial, rfl⟩⟩
  | none =>
    rcases (stepMacro_none_iff m L R).mp hsm with ⟨rfl, L', rfl⟩
    rcases step_mD_1_0_halts L' R with ⟨cfg_h, hplus, hhalt⟩
    exact ⟨cfg_h, hplus, Or.inr hhalt⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem is_segmented_cryptid_tm : IsSegmentedCryptid target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState
    SegMode
    ValidSeg
    modeOf
    segsL
    segsR
    evalCfg
    ⟨[.mD, .mAR, .mCR, .mBR, .mAL, .mCL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inr segsR_nowhere_dense)
    (Or.inr segsL_boundary_aligned)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LEHHH
