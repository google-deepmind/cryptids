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
# Busy Beaver Machine `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LBHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.left)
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

/-- Six head modes of Holdout `#727` (`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---`). -/
inductive SegMode where
  | mD
  | mAR
  | mCR
  | mBR
  | mAL
  | mCL
deriving DecidableEq, Repr

/-- Right half-tape parameterized one-run word `0 :: 1^(m+1)`. -/
@[simp]
def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: oWord m

@[simp]
def oneWord (m : ℕ) : List (Fin 2) := 0 :: oWord m

/-- Left half-tape parameterized zero-run word `0^k ++ [1]`. -/
@[simp]
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k

@[simp]
def encLeft : List ℕ → zB
  | [] => default
  | k :: L => zWord k +> encLeft L

@[simp]
def encRight : List ℕ → zB
  | [] => default
  | m :: R => oneWord m +> encRight R

@[simp]
def pfxL : SegMode → List (Fin 2)
  | .mD => []
  | .mAR => []
  | .mCR => []
  | .mBR => []
  | .mAL => [0]
  | .mCL => [0]

abbrev SegState := SegMode × List ℕ × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.gadget (pfxL s.1), .finWord (s.2.1.map zWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map oneWord)]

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

theorem evalSegRegion_oneWord (R : List ℕ) :
    evalSegRegion (.finWord (R.map oneWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons m rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (oneWord m) (evalSegRegion (.finWord (rest.map oneWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, R)) = applyView (.id (pfxL m)) (encLeft L) := by
  simp only [segsL, evalSegmentedHalf, evalSegRegion, applyView, evalSegRegion_zWord]

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_oneWord R

/-- `oWord m = 1^(m+1)` keeps the factor `001` forbidden: every cell it prepends is `1`. -/
theorem noFactor_001_oWord (m : ℕ) (t : zB) (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] (oWord m +> t) := by
  induction m with
  | zero =>
    simp only [oWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ ht 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ m ih =>
    simp only [oWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

/-- The factor `001` never occurs in `encRight R`: adjacent `0`s only occur in the blank tail
    (`encRight` is strictly sub-universal at every depth, not just at the head cell). -/
theorem noFactor_001_encRight : ∀ R : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encRight R)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | m :: R => by
    simp only [encRight, oneWord, ListBlank.append]
    refine WordRunStack.noFactor_cons_of_nth_ne _ _ _
      (noFactor_001_oWord m _ (noFactor_001_encRight R)) 1 (by decide) ?_
    rw [WordRunStack.nth_cons_one]
    cases m <;> simp only [oWord, ListBlank.append, WordRunStack.nth_cons_zero] <;> decide

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 1]
    (fun ⟨_, L, R⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_001_encRight R)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mD, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [0, 1]) (encRight R))
  | .mAR, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id [0, 1]) (encRight R))
  | .mCR, L, R => (applyView (.id []) (encLeft L)) <{{1}} (applyView (.id [0]) (encRight R))
  | .mBR, L, R => (applyView (.id []) (encLeft L)) <{{0}} (applyView (.id [1]) (encRight R))
  | .mAL, L, R => (applyView (.id [0]) (encLeft L)) {{4}}> (applyView (.id []) (encRight R))
  | .mCL, L, R => (applyView (.id [0]) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))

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
    refine ⟨1, .id [], .id [0], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mBR =>
    refine ⟨0, .id [], .id [1], by decide, by decide, ?_⟩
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
  | mCR => exact ⟨1, applyView (.id [0]) (encRight R), Or.inr (Or.inl rfl)⟩
  | mBR => exact ⟨0, applyView (.id [1]) (encRight R), Or.inr (Or.inl rfl)⟩
  | mAL => exact ⟨4, applyView (.id []) (encRight R), Or.inr (Or.inr rfl)⟩
  | mCL => exact ⟨1, applyView (.id []) (encRight R), Or.inr (Or.inr rfl)⟩

@[simp]
def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mD, [], R => some (.mAR, [], 0 :: R)
  | .mD, 0 :: L, R => some (.mAL, L, 0 :: R)
  | .mD, [1], R => some (.mBR, [], 2 :: 0 :: R)
  | .mD, 1 :: 0 :: _, _ => none
  | .mD, [1, 1], R => some (.mAR, [0], R)
  | .mD, 1 :: 1 :: k :: L, R => some (.mCL, k :: L, 1 :: 0 :: R)
  | .mD, 1 :: 2 :: L, R => some (.mCR, L, 2 :: 0 :: R)
  | .mD, 1 :: (k + 3) :: L, R => some (.mBR, k :: L, 2 :: 0 :: R)
  | .mD, (k + 2) :: L, R => some (.mAR, k :: L, 0 :: R)
  | .mAR, [], R => some (.mBR, [], 0 :: R)
  | .mAR, 0 :: L, R => some (.mCR, L, 0 :: R)
  | .mAR, (k + 1) :: L, R => some (.mBR, k :: L, 0 :: R)
  | .mCR, [], [] => some (.mAR, [], [])
  | .mCR, [], 0 :: R => some (.mD, [], R)
  | .mCR, [], (m + 1) :: R => some (.mAR, [], (m + 1) :: R)
  | .mCR, 0 :: L, [] => some (.mBR, L, [0])
  | .mCR, 0 :: L, m :: R => some (.mBR, L, (m + 1) :: R)
  | .mCR, (k + 1) :: L, [] => some (.mAR, k :: L, [])
  | .mCR, (k + 1) :: L, 0 :: R => some (.mD, (k + 2) :: L, R)
  | .mCR, (k + 1) :: L, (m + 1) :: R => some (.mAR, k :: L, (m + 1) :: R)
  | .mBR, 0 :: L, R => some (.mD, L, R)
  | .mBR, [], [] => some (.mAR, [1], [])
  | .mBR, [], 0 :: R => some (.mAL, [2], R)
  | .mBR, [], 1 :: R => some (.mCR, [3], R)
  | .mBR, [], (m + 2) :: R => some (.mBR, [1], (m + 1) :: R)
  | .mBR, (k + 1) :: L, [] => some (.mAR, 1 :: k :: L, [])
  | .mBR, (k + 1) :: L, 0 :: R => some (.mAL, 2 :: k :: L, R)
  | .mBR, (k + 1) :: L, 1 :: R => some (.mCR, 3 :: k :: L, R)
  | .mBR, (k + 1) :: L, (m + 2) :: R => some (.mBR, 1 :: k :: L, (m + 1) :: R)
  | .mAL, L, [] => some (.mCL, 0 :: L, [])
  | .mAL, L, m :: R => some (.mCL, (m + 1) :: L, R)
  | .mCL, [], [] => some (.mAR, [], [])
  | .mCL, k :: L, [] => some (.mAR, (k + 1) :: L, [])
  | .mCL, [], 0 :: R => some (.mAL, [], R)
  | .mCL, k :: L, 0 :: R => some (.mAL, (k + 2) :: L, R)
  | .mCL, [], 1 :: R => some (.mCR, [], R)
  | .mCL, k :: L, 1 :: R => some (.mCR, (k + 3) :: L, R)
  | .mCL, [], (m + 2) :: R => some (.mBR, [], (m + 1) :: R)
  | .mCL, k :: L, (m + 2) :: R => some (.mBR, (k + 1) :: L, (m + 1) :: R)

@[simp]
def s₀ : SegState := (.mD, [], [])

theorem stepMacro_none_iff (m : SegMode) (L R : List ℕ) :
    stepMacro m L R = none ↔ (m = .mD ∧ ∃ L', L = 1 :: 0 :: L') := by
  rcases R with _ | ⟨_ | _ | mR, R⟩ <;>
    rcases L with _ | ⟨_ | _ | kL, _ | ⟨_ | _ | _ | l2, _ | ⟨l3, L⟩⟩⟩ <;>
    cases m <;> simp [stepMacro]

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mD [] [] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mD_nil (R : List ℕ) :
    (evalSegCfg .mD [] R) [target_tm]⊢⁺ evalSegCfg .mAR [] (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_0 (L R : List ℕ) :
    (evalSegCfg .mD (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mAL L (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_nil (R : List ℕ) :
    (evalSegCfg .mD [1] R) [target_tm]⊢⁺ evalSegCfg .mBR [] (2 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_1_nil (R : List ℕ) :
    (evalSegCfg .mD [1, 1] R) [target_tm]⊢⁺ evalSegCfg .mAR [0] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_1_cons (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mD (1 :: 1 :: k :: L) R) [target_tm]⊢⁺
      evalSegCfg .mCL (k :: L) (1 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_2 (L R : List ℕ) :
    (evalSegCfg .mD (1 :: 2 :: L) R) [target_tm]⊢⁺
      evalSegCfg .mCR L (2 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_succ3 (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mD (1 :: (k + 3) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mBR (k :: L) (2 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_succ2 (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mD ((k + 2) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mAR (k :: L) (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_nil (R : List ℕ) :
    (evalSegCfg .mAR [] R) [target_tm]⊢⁺ evalSegCfg .mBR [] (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_0 (L R : List ℕ) :
    (evalSegCfg .mAR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCR L (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mAR ((k + 1) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mBR (k :: L) (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_nil_nil :
    (evalSegCfg .mCR [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_nil_0 (R : List ℕ) :
    (evalSegCfg .mCR [] (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mD [] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_nil_succ (m : ℕ) (R : List ℕ) :
    (evalSegCfg .mCR [] ((m + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mAR [] ((m + 1) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_0_nil (L : List ℕ) :
    (evalSegCfg .mCR (0 :: L) []) [target_tm]⊢⁺ evalSegCfg .mBR L [0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_0_cons (m : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCR (0 :: L) (m :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR L ((m + 1) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_succ_nil (k : ℕ) (L : List ℕ) :
    (evalSegCfg .mCR ((k + 1) :: L) []) [target_tm]⊢⁺ evalSegCfg .mAR (k :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_succ_0 (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCR ((k + 1) :: L) (0 :: R)) [target_tm]⊢⁺
      evalSegCfg .mD ((k + 2) :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_succ_succ (k m : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCR ((k + 1) :: L) ((m + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mAR (k :: L) ((m + 1) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_0 (L R : List ℕ) :
    (evalSegCfg .mBR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mD L R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_nil_nil :
    (evalSegCfg .mBR [] []) [target_tm]⊢⁺ evalSegCfg .mAR [1] [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_nil_0 (R : List ℕ) :
    (evalSegCfg .mBR [] (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL [2] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_nil_1 (R : List ℕ) :
    (evalSegCfg .mBR [] (1 :: R)) [target_tm]⊢⁺ evalSegCfg .mCR [3] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_nil_succ2 (m : ℕ) (R : List ℕ) :
    (evalSegCfg .mBR [] ((m + 2) :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR [1] ((m + 1) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_succ_nil (k : ℕ) (L : List ℕ) :
    (evalSegCfg .mBR ((k + 1) :: L) []) [target_tm]⊢⁺
      evalSegCfg .mAR (1 :: k :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_succ_0 (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mBR ((k + 1) :: L) (0 :: R)) [target_tm]⊢⁺
      evalSegCfg .mAL (2 :: k :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_succ_1 (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mBR ((k + 1) :: L) (1 :: R)) [target_tm]⊢⁺
      evalSegCfg .mCR (3 :: k :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_succ_succ2 (k m : ℕ) (L R : List ℕ) :
    (evalSegCfg .mBR ((k + 1) :: L) ((m + 2) :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR (1 :: k :: L) ((m + 1) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_nil (L : List ℕ) :
    (evalSegCfg .mAL L []) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_E_oWord (m k : ℕ) (L R : List ℕ) :
    ((ListBlank.cons (0 : Fin 2) (zWord k +> encLeft L)) {{1}}> (oWord m +> encRight R)) [target_tm]⊢⁺
      evalSegCfg .mCL ((m + k + 1) :: L) R := by
  induction m generalizing k with
  | zero =>
    simp only [oWord, Nat.zero_add, evalSegCfg, applyView, encLeft, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  | succ m ih =>
    have h1 : ((ListBlank.cons (0 : Fin 2) (zWord k +> encLeft L)) {{1}}> (oWord (m + 1) +> encRight R)) [target_tm]⊢⁺
        ((ListBlank.cons (0 : Fin 2) (zWord (k + 1) +> encLeft L)) {{1}}> (oWord m +> encRight R)) := by
      simp only [oWord, zWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        zero_cons_default, default_head, default_tail]
      execute
    have h2 := ih (k + 1)
    rw [show m + (k + 1) + 1 = m + 1 + k + 1 by omega] at h2
    exact stepPlus_trans h1 h2

theorem step_mAL_succ (m : ℕ) (L R : List ℕ) :
    (evalSegCfg .mAL L (m :: R)) [target_tm]⊢⁺ evalSegCfg .mCL ((m + 1) :: L) R := by
  have h1 : (evalSegCfg .mAL L (m :: R)) [target_tm]⊢⁺
      ((ListBlank.cons (0 : Fin 2) (zWord 0 +> encLeft L)) {{1}}> (oWord m +> encRight R)) := by
    simp only [evalSegCfg, applyView, encRight, oneWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  exact stepPlus_trans h1 (step_E_oWord m 0 L R)

theorem step_mCL_nil_nil :
    (evalSegCfg .mCL [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_cons_nil (k : ℕ) (L : List ℕ) :
    (evalSegCfg .mCL (k :: L) []) [target_tm]⊢⁺ evalSegCfg .mAR ((k + 1) :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_nil_0 (R : List ℕ) :
    (evalSegCfg .mCL [] (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL [] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_cons_0 (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCL (k :: L) (0 :: R)) [target_tm]⊢⁺
      evalSegCfg .mAL ((k + 2) :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_nil_1 (R : List ℕ) :
    (evalSegCfg .mCL [] (1 :: R)) [target_tm]⊢⁺ evalSegCfg .mCR [] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_cons_1 (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCL (k :: L) (1 :: R)) [target_tm]⊢⁺
      evalSegCfg .mCR ((k + 3) :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_nil_succ2 (m : ℕ) (R : List ℕ) :
    (evalSegCfg .mCL [] ((m + 2) :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR [] ((m + 1) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_cons_succ2 (k m : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCL (k :: L) ((m + 2) :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR ((k + 1) :: L) ((m + 1) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_0_halts (L' R : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mD (1 :: 0 :: L') R) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mD (1 :: 0 :: L') R) [target_tm]⊢⁺
      ((ListBlank.cons (1 : Fin 2) (encLeft L')) <{{5}}
        (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (encRight R)))))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem segmented_step_sound (m : SegMode) (L R : List ℕ)
    (m' : SegMode) (L' R' : List ℕ)
    (h : stepMacro m L R = some (m', L', R')) :
    (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R' := by
  cases m with
  | mD =>
    rcases L with _ | ⟨_ | _ | kL, L⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_nil R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_0 L R
    · rcases L with _ | ⟨_ | _ | _ | l2, _ | ⟨l3, L⟩⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_nil R
      · simp [stepMacro] at h
      · simp [stepMacro] at h
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_1_nil R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_1_cons l3 L R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_2 [] R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_2 (l3 :: L) R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_succ3 l2 [] R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_succ3 l2 (l3 :: L) R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_succ2 kL L R
  | mAR =>
    rcases L with _ | ⟨_ | kL, L⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_nil R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_0 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_succ kL L R
  | mCR =>
    rcases L with _ | ⟨_ | kL, L⟩ <;> rcases R with _ | ⟨_ | mR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_nil_nil
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_nil_0 R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_nil_succ mR R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_0_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_0_cons 0 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_0_cons (mR + 1) L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_succ_nil kL L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_succ_0 kL L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_succ_succ kL mR L R
  | mBR =>
    rcases L with _ | ⟨_ | kL, L⟩ <;> rcases R with _ | ⟨_ | _ | mR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_nil_nil
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_nil_0 R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_nil_1 R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_nil_succ2 mR R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_0 L []
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_0 L (0 :: R)
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_0 L (1 :: R)
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_0 L ((mR + 2) :: R)
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_succ_nil kL L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_succ_0 kL L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_succ_1 kL L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_succ_succ2 kL mR L R
  | mAL =>
    rcases R with _ | ⟨mR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_succ mR L R
  | mCL =>
    rcases L with _ | ⟨kL, L⟩ <;> rcases R with _ | ⟨_ | _ | mR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_nil
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_0 R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_1 R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_succ2 mR R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_cons_nil kL L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_cons_0 kL L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_cons_1 kL L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_cons_succ2 kL mR L R

theorem stepOut_trans {cfg₁ cfg₂} (h12 : cfg₁ [target_tm]⊢⁺ cfg₂)
    (res : ∃ cfg', (cfg₂ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) :
    ∃ cfg', (cfg₁ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases res with ⟨cfg', h23, hout⟩
  exact ⟨cfg', stepPlus_trans h12 h23, hout⟩

theorem step_mCR_zeroR_drain (L R : List ℕ) :
    ∃ cfg', ((evalSegCfg .mCR L (0 :: R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction L generalizing R with
  | nil =>
    exact ⟨_, step_mCR_nil_0 R, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩
  | cons d Lt ih =>
    rcases d with _ | _ | kL
    · exact ⟨_, step_mCR_0_cons 0 Lt R, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩
    · exact stepOut_trans
        (stepPlus_trans (step_mCR_succ_0 0 Lt R)
          (stepPlus_trans (step_mD_succ2 0 Lt R) (step_mAR_0 Lt (0 :: R))))
        (ih (0 :: R))
    · exact ⟨_, step_mCR_succ_0 (kL + 1) Lt R, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, L, R⟩
  cases hm : m with
  | mCR =>
    rcases R with _ | ⟨_ | mR, Rt⟩
    · rcases L with _ | ⟨_ | kL, Lt⟩
      · exact ⟨_, step_mCR_nil_nil, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩
      · exact ⟨_, step_mCR_0_nil Lt, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩
      · exact ⟨_, step_mCR_succ_nil kL Lt, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩
    · exact step_mCR_zeroR_drain L Rt
    · rcases L with _ | ⟨_ | kL, Lt⟩
      · exact ⟨_, step_mCR_nil_succ mR Rt, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩
      · exact ⟨_, step_mCR_0_cons (mR + 1) Lt Rt, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩
      · exact ⟨_, step_mCR_succ_succ kL mR Lt Rt, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩
  | _ =>
    rw [← hm]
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

end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LBHHH
