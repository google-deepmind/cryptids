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
# Busy Beaver Machine `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RCHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 2, Stmt.write 0 Dir.right)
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

/-- Six head modes of Holdout `#460` (`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---`). -/
inductive SegMode where
  | mD
  | mAR
  | mCR
  | mBR
  | mAL
  | mCL
deriving DecidableEq, Repr

/-- Left half-tape parameterized one-run word `0 :: 1^(m+1)`. -/
@[simp]
def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: oWord m

@[simp]
def oneWord (m : ℕ) : List (Fin 2) := 0 :: oWord m

/-- Right half-tape parameterized zero-run word `0^k ++ [1]`. -/
@[simp]
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k

@[simp]
def encLeft : List ℕ → zB
  | [] => default
  | m :: L => oneWord m +> encLeft L

@[simp]
def encRight : List ℕ → zB
  | [] => default
  | k :: R => zWord k +> encRight R

@[simp]
def pfxR : SegMode → List (Fin 2)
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
  [.finWord (s.2.1.map oneWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.gadget (pfxR s.1), .finWord (s.2.2.map zWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_oneWord (L : List ℕ) :
    evalSegRegion (.finWord (L.map oneWord)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons m rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (oneWord m) (evalSegRegion (.finWord (rest.map oneWord))) default

theorem evalSegRegion_zWord (R : List ℕ) :
    evalSegRegion (.finWord (R.map zWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons k rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (zWord k) (evalSegRegion (.finWord (rest.map zWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L :=
  evalSegRegion_oneWord L

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, R)) = applyView (.id (pfxR m)) (encRight R) := by
  simp only [segsR, evalSegmentedHalf, evalSegRegion, applyView, evalSegRegion_zWord]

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

/-- The factor `001` never occurs in `encLeft L`: adjacent `0`s only occur in the blank tail
    (`encLeft` is strictly sub-universal at every depth, not just at the head cell). -/
theorem noFactor_001_encLeft : ∀ L : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encLeft L)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | m :: L => by
    simp only [encLeft, oneWord, ListBlank.append]
    refine WordRunStack.noFactor_cons_of_nth_ne _ _ _
      (noFactor_001_oWord m _ (noFactor_001_encLeft L)) 1 (by decide) ?_
    rw [WordRunStack.nth_cons_one]
    cases m <;> simp only [oWord, ListBlank.append, WordRunStack.nth_cons_zero] <;> decide

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 1]
    (fun ⟨_, L, R⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_001_encLeft L)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mD, L, R => (applyView (.id [0, 1]) (encLeft L)) {{3}}> (applyView (.id []) (encRight R))
  | .mAR, L, R => (applyView (.id [0, 1]) (encLeft L)) {{0}}> (applyView (.id []) (encRight R))
  | .mCR, L, R => (applyView (.id [0]) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))
  | .mBR, L, R => (applyView (.id [1]) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))
  | .mAL, L, R => (applyView (.id []) (encLeft L)) <{{0}} (applyView (.id [0]) (encRight R))
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [0]) (encRight R))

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
    refine ⟨3, .id [0, 1], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mAR =>
    refine ⟨0, .id [0, 1], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mCR =>
    refine ⟨2, .id [0], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mBR =>
    refine ⟨1, .id [1], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mAL =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mCL =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

theorem segsR_boundary_aligned :
    ∀ s : SegState, ValidSeg s → ∃ q vL,
      (evalCfg s = ⟨some q, ⟨0, vL, evalSegmentedHalf (segsR s)⟩⟩) ∨
      (evalCfg s = vL <{{q}} (evalSegmentedHalf (segsR s))) ∨
      (evalCfg s = vL {{q}}> (evalSegmentedHalf (segsR s))) := by
  rintro ⟨m, L, R⟩ _
  rw [evalSegmentedHalf_segsR]
  cases m with
  | mD => exact ⟨3, applyView (.id [0, 1]) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mAR => exact ⟨0, applyView (.id [0, 1]) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mCR => exact ⟨2, applyView (.id [0]) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mBR => exact ⟨1, applyView (.id [1]) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mAL => exact ⟨0, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩
  | mCL => exact ⟨2, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩

@[simp]
def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mD, L, [] => some (.mAR, 0 :: L, [])
  | .mD, L, 0 :: R => some (.mAL, 0 :: L, R)
  | .mD, L, [1] => some (.mBR, 2 :: 0 :: L, [])
  | .mD, _, 1 :: 0 :: _ => none
  | .mD, L, [1, 1] => some (.mAR, L, [0])
  | .mD, L, 1 :: 1 :: k :: R => some (.mCL, 1 :: 0 :: L, k :: R)
  | .mD, L, 1 :: 2 :: R => some (.mCR, 2 :: 0 :: L, R)
  | .mD, L, 1 :: (k + 3) :: R => some (.mBR, 2 :: 0 :: L, k :: R)
  | .mD, L, (k + 2) :: R => some (.mAR, 0 :: L, k :: R)
  | .mAR, L, [] => some (.mBR, 0 :: L, [])
  | .mAR, L, 0 :: R => some (.mCR, 0 :: L, R)
  | .mAR, L, (k + 1) :: R => some (.mBR, 0 :: L, k :: R)
  | .mCR, [], [] => some (.mAR, [], [])
  | .mCR, 0 :: L, [] => some (.mD, L, [])
  | .mCR, (m + 1) :: L, [] => some (.mAR, (m + 1) :: L, [])
  | .mCR, [], 0 :: R => some (.mBR, [0], R)
  | .mCR, m :: L, 0 :: R => some (.mBR, (m + 1) :: L, R)
  | .mCR, [], (k + 1) :: R => some (.mAR, [], k :: R)
  | .mCR, 0 :: L, (k + 1) :: R => some (.mD, L, (k + 2) :: R)
  | .mCR, (m + 1) :: L, (k + 1) :: R => some (.mAR, (m + 1) :: L, k :: R)
  | .mBR, L, 0 :: R => some (.mD, L, R)
  | .mBR, [], [] => some (.mAR, [], [1])
  | .mBR, 0 :: L, [] => some (.mAL, L, [2])
  | .mBR, 1 :: L, [] => some (.mCR, L, [3])
  | .mBR, (m + 2) :: L, [] => some (.mBR, (m + 1) :: L, [1])
  | .mBR, [], (k + 1) :: R => some (.mAR, [], 1 :: k :: R)
  | .mBR, 0 :: L, (k + 1) :: R => some (.mAL, L, 2 :: k :: R)
  | .mBR, 1 :: L, (k + 1) :: R => some (.mCR, L, 3 :: k :: R)
  | .mBR, (m + 2) :: L, (k + 1) :: R => some (.mBR, (m + 1) :: L, 1 :: k :: R)
  | .mAL, [], R => some (.mCL, [], 0 :: R)
  | .mAL, m :: L, R => some (.mCL, L, (m + 1) :: R)
  | .mCL, [], [] => some (.mAR, [], [])
  | .mCL, [], k :: R => some (.mAR, [], (k + 1) :: R)
  | .mCL, 0 :: L, [] => some (.mAL, L, [])
  | .mCL, 0 :: L, k :: R => some (.mAL, L, (k + 2) :: R)
  | .mCL, 1 :: L, [] => some (.mCR, L, [])
  | .mCL, 1 :: L, k :: R => some (.mCR, L, (k + 3) :: R)
  | .mCL, (m + 2) :: L, [] => some (.mBR, (m + 1) :: L, [])
  | .mCL, (m + 2) :: L, k :: R => some (.mBR, (m + 1) :: L, (k + 1) :: R)

@[simp]
def s₀ : SegState := (.mBR, [], [])

theorem stepMacro_none_iff (m : SegMode) (L R : List ℕ) :
    stepMacro m L R = none ↔ (m = .mD ∧ ∃ R', R = 1 :: 0 :: R') := by
  rcases L with _ | ⟨_ | _ | mL, L⟩ <;>
    rcases R with _ | ⟨_ | _ | kR, _ | ⟨_ | _ | _ | r2, _ | ⟨r3, R⟩⟩⟩ <;>
    cases m <;> simp [stepMacro]

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mBR [] [] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mD_nil (L : List ℕ) :
    (evalSegCfg .mD L []) [target_tm]⊢⁺ evalSegCfg .mAR (0 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_0 (L R : List ℕ) :
    (evalSegCfg .mD L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL (0 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_nil (L : List ℕ) :
    (evalSegCfg .mD L [1]) [target_tm]⊢⁺ evalSegCfg .mBR (2 :: 0 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_1_nil (L : List ℕ) :
    (evalSegCfg .mD L [1, 1]) [target_tm]⊢⁺ evalSegCfg .mAR L [0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_1_cons (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mD L (1 :: 1 :: k :: R)) [target_tm]⊢⁺
      evalSegCfg .mCL (1 :: 0 :: L) (k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_2 (L R : List ℕ) :
    (evalSegCfg .mD L (1 :: 2 :: R)) [target_tm]⊢⁺
      evalSegCfg .mCR (2 :: 0 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_succ3 (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mD L (1 :: (k + 3) :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR (2 :: 0 :: L) (k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_succ2 (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mD L ((k + 2) :: R)) [target_tm]⊢⁺
      evalSegCfg .mAR (0 :: L) (k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_nil (L : List ℕ) :
    (evalSegCfg .mAR L []) [target_tm]⊢⁺ evalSegCfg .mBR (0 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_0 (L R : List ℕ) :
    (evalSegCfg .mAR L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mCR (0 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mAR L ((k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR (0 :: L) (k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_nil_nil :
    (evalSegCfg .mCR [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_0_nil (L : List ℕ) :
    (evalSegCfg .mCR (0 :: L) []) [target_tm]⊢⁺ evalSegCfg .mD L [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_succ_nil (m : ℕ) (L : List ℕ) :
    (evalSegCfg .mCR ((m + 1) :: L) []) [target_tm]⊢⁺
      evalSegCfg .mAR ((m + 1) :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_nil_0 (R : List ℕ) :
    (evalSegCfg .mCR [] (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mBR [0] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_cons_0 (m : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCR (m :: L) (0 :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR ((m + 1) :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_nil_succ (k : ℕ) (R : List ℕ) :
    (evalSegCfg .mCR [] ((k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mAR [] (k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_0_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCR (0 :: L) ((k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mD L ((k + 2) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_succ_succ (m k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCR ((m + 1) :: L) ((k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mAR ((m + 1) :: L) (k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_0 (L R : List ℕ) :
    (evalSegCfg .mBR L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mD L R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_nil_nil :
    (evalSegCfg .mBR [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] [1] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_0_nil (L : List ℕ) :
    (evalSegCfg .mBR (0 :: L) []) [target_tm]⊢⁺ evalSegCfg .mAL L [2] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_1_nil (L : List ℕ) :
    (evalSegCfg .mBR (1 :: L) []) [target_tm]⊢⁺ evalSegCfg .mCR L [3] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_succ2_nil (m : ℕ) (L : List ℕ) :
    (evalSegCfg .mBR ((m + 2) :: L) []) [target_tm]⊢⁺
      evalSegCfg .mBR ((m + 1) :: L) [1] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_nil_succ (k : ℕ) (R : List ℕ) :
    (evalSegCfg .mBR [] ((k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mAR [] (1 :: k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_0_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mBR (0 :: L) ((k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mAL L (2 :: k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_1_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mBR (1 :: L) ((k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mCR L (3 :: k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_succ2_succ (m k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mBR ((m + 2) :: L) ((k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR ((m + 1) :: L) (1 :: k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_nil (R : List ℕ) :
    (evalSegCfg .mAL [] R) [target_tm]⊢⁺ evalSegCfg .mCL [] (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_E_oWord (m k : ℕ) (L R : List ℕ) :
    ((oWord m +> encLeft L) <{{2}} (ListBlank.cons (0 : Fin 2) (zWord k +> encRight R))) [target_tm]⊢⁺
      evalSegCfg .mCL L ((m + k + 1) :: R) := by
  induction m generalizing k with
  | zero =>
    simp only [oWord, Nat.zero_add, evalSegCfg, applyView, encRight, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  | succ m ih =>
    have h1 : ((oWord (m + 1) +> encLeft L) <{{2}} (ListBlank.cons (0 : Fin 2) (zWord k +> encRight R))) [target_tm]⊢⁺
        ((oWord m +> encLeft L) <{{2}} (ListBlank.cons (0 : Fin 2) (zWord (k + 1) +> encRight R))) := by
      simp only [oWord, zWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        zero_cons_default, default_head, default_tail]
      execute
    have h2 := ih (k + 1)
    rw [show m + (k + 1) + 1 = m + 1 + k + 1 by omega] at h2
    exact stepPlus_trans h1 h2

theorem step_mAL_succ (m : ℕ) (L R : List ℕ) :
    (evalSegCfg .mAL (m :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL L ((m + 1) :: R) := by
  have h1 : (evalSegCfg .mAL (m :: L) R) [target_tm]⊢⁺
      ((oWord m +> encLeft L) <{{2}} (ListBlank.cons (0 : Fin 2) (zWord 0 +> encRight R))) := by
    simp only [evalSegCfg, applyView, encLeft, oneWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  exact stepPlus_trans h1 (step_E_oWord m 0 L R)

theorem step_mCL_nil_nil :
    (evalSegCfg .mCL [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_nil_cons (k : ℕ) (R : List ℕ) :
    (evalSegCfg .mCL [] (k :: R)) [target_tm]⊢⁺ evalSegCfg .mAR [] ((k + 1) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_0_nil (L : List ℕ) :
    (evalSegCfg .mCL (0 :: L) []) [target_tm]⊢⁺ evalSegCfg .mAL L [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_0_cons (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCL (0 :: L) (k :: R)) [target_tm]⊢⁺
      evalSegCfg .mAL L ((k + 2) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_1_nil (L : List ℕ) :
    (evalSegCfg .mCL (1 :: L) []) [target_tm]⊢⁺ evalSegCfg .mCR L [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_1_cons (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCL (1 :: L) (k :: R)) [target_tm]⊢⁺
      evalSegCfg .mCR L ((k + 3) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_succ2_nil (m : ℕ) (L : List ℕ) :
    (evalSegCfg .mCL ((m + 2) :: L) []) [target_tm]⊢⁺
      evalSegCfg .mBR ((m + 1) :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_succ2_cons (m k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCL ((m + 2) :: L) (k :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR ((m + 1) :: L) ((k + 1) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_0_halts (L R' : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mD L (1 :: 0 :: R')) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mD L (1 :: 0 :: R')) [target_tm]⊢⁺
      ((ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (encLeft L))))) {{5}}>
        (ListBlank.cons (1 : Fin 2) (encRight R'))) := by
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
    rcases R with _ | ⟨_ | _ | kR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_0 L R
    · rcases R with _ | ⟨_ | _ | _ | r2, _ | ⟨r3, R⟩⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_nil L
      · simp [stepMacro] at h
      · simp [stepMacro] at h
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_1_nil L
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_1_cons r3 L R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_2 L []
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_2 L (r3 :: R)
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_succ3 r2 L []
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_succ3 r2 L (r3 :: R)
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_succ2 kR L R
  | mAR =>
    rcases R with _ | ⟨_ | kR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_0 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_succ kR L R
  | mCR =>
    rcases L with _ | ⟨_ | mL, L⟩ <;> rcases R with _ | ⟨_ | kR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_nil_nil
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_nil_0 R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_nil_succ kR R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_0_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_cons_0 0 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_0_succ kR L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_succ_nil mL L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_cons_0 (mL + 1) L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_succ_succ mL kR L R
  | mBR =>
    rcases L with _ | ⟨_ | _ | mL, L⟩ <;> rcases R with _ | ⟨_ | kR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_nil_nil
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_0 [] R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_nil_succ kR R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_0_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_0 (0 :: L) R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_0_succ kR L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_1_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_0 (1 :: L) R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_1_succ kR L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_succ2_nil mL L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_0 ((mL + 2) :: L) R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_succ2_succ mL kR L R
  | mAL =>
    rcases L with _ | ⟨mL, L⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_nil R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_succ mL L R
  | mCL =>
    rcases L with _ | ⟨_ | _ | mL, L⟩ <;> rcases R with _ | ⟨kR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_nil
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_cons kR R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_0_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_0_cons kR L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_1_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_1_cons kR L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_succ2_nil mL L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_succ2_cons mL kR L R

theorem stepOut_trans {cfg₁ cfg₂} (h12 : cfg₁ [target_tm]⊢⁺ cfg₂)
    (res : ∃ cfg', (cfg₂ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) :
    ∃ cfg', (cfg₁ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases res with ⟨cfg', h23, hout⟩
  exact ⟨cfg', stepPlus_trans h12 h23, hout⟩

theorem step_mCR_zeroL_drain (L R : List ℕ) :
    ∃ cfg', ((evalSegCfg .mCR (0 :: L) R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction R generalizing L with
  | nil =>
    exact ⟨_, step_mCR_0_nil L, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩
  | cons d Rt ih =>
    rcases d with _ | _ | kR
    · exact ⟨_, step_mCR_cons_0 0 L Rt, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩
    · exact stepOut_trans
        (stepPlus_trans (step_mCR_0_succ 0 L Rt)
          (stepPlus_trans (step_mD_succ2 0 L Rt) (step_mAR_0 (0 :: L) Rt)))
        (ih (0 :: L))
    · exact ⟨_, step_mCR_0_succ (kR + 1) L Rt, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, L, R⟩
  cases hm : m with
  | mCR =>
    rcases L with _ | ⟨_ | mL, Lt⟩
    · rcases R with _ | ⟨_ | kR, Rt⟩
      · exact ⟨_, step_mCR_nil_nil, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩
      · exact ⟨_, step_mCR_nil_0 Rt, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩
      · exact ⟨_, step_mCR_nil_succ kR Rt, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩
    · exact step_mCR_zeroL_drain Lt R
    · rcases R with _ | ⟨_ | kR, Rt⟩
      · exact ⟨_, step_mCR_succ_nil mL Lt, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩
      · exact ⟨_, step_mCR_cons_0 (mL + 1) Lt Rt, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩
      · exact ⟨_, step_mCR_succ_succ mL kR Lt Rt, Or.inl ⟨(_, _, _), trivial, rfl⟩⟩
  | _ =>
    rw [← hm]
    cases hsm : stepMacro m L R with
    | some s' =>
      rcases s' with ⟨m', L', R'⟩
      exact ⟨evalCfg (m', L', R'), segmented_step_sound m L R m' L' R' hsm,
        Or.inl ⟨(m', L', R'), trivial, rfl⟩⟩
    | none =>
      rcases (stepMacro_none_iff m L R).mp hsm with ⟨rfl, R', rfl⟩
      rcases step_mD_1_0_halts L R' with ⟨cfg_h, hplus, hhalt⟩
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
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inr segsR_boundary_aligned)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RCHHH
