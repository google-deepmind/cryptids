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
# Busy Beaver Machine `1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LC_1LC0RF_0LF1LD_0LEHHH_1RF1LC_1LE0RA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 5, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => none
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 0, Stmt.write 0 Dir.right)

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

/-- Five head modes of Holdout `#586` (`1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA`). -/
inductive SegMode where
  | mBR
  | mFR
  | mCL
  | mEL0
  | mEL1
deriving DecidableEq, Repr

/-- Left half-tape parameterized zero-run word `0^k ++ [1]`. -/
@[simp]
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k

/-- Right half-tape parameterized one-run word `0 :: 1^(m+1)`. -/
@[simp]
def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: oWord m

@[simp]
def oneWord (m : ℕ) : List (Fin 2) := 0 :: oWord m

@[simp]
def encLeft : List ℕ → zB
  | [] => default
  | k :: L => zWord k +> encLeft L

@[simp]
def encRight : List ℕ → zB
  | [] => default
  | m :: R => oneWord m +> encRight R

@[simp]
def push0L : List ℕ → List ℕ
  | [] => []
  | k :: L => (k + 1) :: L

@[simp]
def bumpR : List ℕ → List ℕ
  | [] => [0]
  | m :: R => (m + 1) :: R

abbrev SegState := SegMode × List ℕ × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map zWord)]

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
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L :=
  evalSegRegion_zWord L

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

/-- The factor `001` never occurs in `encRight R`: adjacent `0`s only occur in the blank tail. -/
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
    (fun ⟨_, _, R⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_001_encRight R)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mBR, L, R => (applyView (.id []) (encLeft L)) {{1}}> (applyView (.tail []) (encRight R))
  | .mFR, L, R => (applyView (.id []) (encLeft L)) {{5}}> (applyView (.tail []) (encRight R))
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.tail []) (encRight R))
  | .mEL0, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id []) (encRight R))
  | .mEL1, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.tail []) (encRight R))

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
  | mBR =>
    refine ⟨1, .id [], .tail [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mFR =>
    refine ⟨5, .id [], .tail [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mCL =>
    refine ⟨2, .id [], .tail [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mEL0 =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mEL1 =>
    refine ⟨4, .id [], .tail [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

theorem segsL_boundary_aligned :
    ∀ s : SegState, ValidSeg s → ∃ q vR,
      (evalCfg s = ⟨some q, ⟨0, evalSegmentedHalf (segsL s), vR⟩⟩) ∨
      (evalCfg s = (evalSegmentedHalf (segsL s)) <{{q}} vR) ∨
      (evalCfg s = (evalSegmentedHalf (segsL s)) {{q}}> vR) := by
  rintro ⟨m, L, R⟩ _
  rw [evalSegmentedHalf_segsL]
  cases m with
  | mBR => exact ⟨1, applyView (.tail []) (encRight R), Or.inr (Or.inr rfl)⟩
  | mFR => exact ⟨5, applyView (.tail []) (encRight R), Or.inr (Or.inr rfl)⟩
  | mCL => exact ⟨2, applyView (.tail []) (encRight R), Or.inr (Or.inl rfl)⟩
  | mEL0 => exact ⟨4, applyView (.id []) (encRight R), Or.inr (Or.inl rfl)⟩
  | mEL1 => exact ⟨4, applyView (.tail []) (encRight R), Or.inr (Or.inl rfl)⟩

@[simp]
def stepBR : List ℕ → List ℕ → SegState
  | L, [] => (.mCL, L, [0])
  | L, 0 :: R => (.mFR, 0 :: L, bumpR R)
  | L, 1 :: R => stepBR (0 :: push0L (push0L L)) R
  | L, (m + 2) :: R => (.mFR, push0L L, (m + 1) :: R)

@[simp]
def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mBR, L, R => some (stepBR L R)
  | .mFR, L, [] => some (.mEL1, L, [0])
  | .mFR, L, 0 :: R => some (.mBR, 0 :: push0L L, R)
  | .mFR, L, (m + 1) :: R => some (.mCL, push0L L, m :: R)
  | .mCL, [], R => some (.mEL1, [], 0 :: R)
  | .mCL, [0], R => some (.mEL0, [], bumpR R)
  | .mCL, 0 :: 0 :: _, _ => none
  | .mCL, 0 :: (k + 1) :: L, R => some (.mEL0, k :: L, bumpR R)
  | .mCL, 1 :: L, R => some (.mBR, 0 :: push0L L, R)
  | .mCL, (k + 2) :: L, R => some (.mEL1, k :: L, 0 :: R)
  | .mEL0, [], R => some (.mEL1, [0], bumpR R)
  | .mEL0, 0 :: L, R => some (.mCL, L, 0 :: R)
  | .mEL0, (k + 1) :: L, R => some (.mEL1, 0 :: k :: L, bumpR R)
  | .mEL1, [], R => some (.mFR, [0], R)
  | .mEL1, 0 :: L, R => some (.mCL, L, bumpR R)
  | .mEL1, (k + 1) :: L, R => some (.mFR, 0 :: k :: L, R)

@[simp]
def s₀ : SegState := (.mBR, [0], [])

theorem stepMacro_none_iff (m : SegMode) (L R : List ℕ) :
    stepMacro m L R = none ↔ (m = .mCL ∧ ∃ L', L = 0 :: 0 :: L') := by
  rcases L with _ | ⟨_ | _ | kL, _ | ⟨_ | k2, L⟩⟩ <;>
    rcases R with _ | ⟨_ | mR, R⟩ <;>
    cases m <;> simp [stepMacro]

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mBR [0] [] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mBR_nil (L : List ℕ) :
    (evalSegCfg .mBR L []) [target_tm]⊢⁺ evalSegCfg .mCL L [0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_0 (L R : List ℕ) :
    (evalSegCfg .mBR L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mFR (0 :: L) (bumpR R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, bumpR,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mBR_succ (m : ℕ) (L R : List ℕ) :
    (evalSegCfg .mBR L ((m + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mFR (push0L L) (m :: R) := by
  cases L <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0L,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mFR_nil (L : List ℕ) :
    (evalSegCfg .mFR L []) [target_tm]⊢⁺ evalSegCfg .mEL1 L [0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mFR_0 (L R : List ℕ) :
    (evalSegCfg .mFR L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (0 :: push0L L) R := by
  cases L <;> cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0L,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mFR_succ (m : ℕ) (L R : List ℕ) :
    (evalSegCfg .mFR L ((m + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (push0L L) (m :: R) := by
  cases L <;> cases m <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0L,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mBR_1 (L R : List ℕ) :
    (evalSegCfg .mBR L (1 :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (0 :: push0L (push0L L)) R :=
  stepPlus_trans (step_mBR_succ 0 L R) (step_mFR_0 (push0L L) R)

theorem stepBR_sound (L R : List ℕ) :
    (evalSegCfg .mBR L R) [target_tm]⊢⁺ evalCfg (stepBR L R) := by
  induction R generalizing L with
  | nil => exact step_mBR_nil L
  | cons m R ih =>
    rcases m with _ | _ | m
    · exact step_mBR_0 L R
    · exact stepPlus_trans (step_mBR_1 L R) (ih (0 :: push0L (push0L L)))
    · exact step_mBR_succ (m + 1) L R

theorem step_mCL_nil (R : List ℕ) :
    (evalSegCfg .mCL [] R) [target_tm]⊢⁺ evalSegCfg .mEL1 [] (0 :: R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCL_0_nil (R : List ℕ) :
    (evalSegCfg .mCL [0] R) [target_tm]⊢⁺ evalSegCfg .mEL0 [] (bumpR R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, bumpR,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCL_0_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCL (0 :: (k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mEL0 (k :: L) (bumpR R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, bumpR,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCL_1 (L R : List ℕ) :
    (evalSegCfg .mCL (1 :: L) R) [target_tm]⊢⁺ evalSegCfg .mBR (0 :: push0L L) R := by
  cases L <;> cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0L,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCL_succ2 (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCL ((k + 2) :: L) R) [target_tm]⊢⁺ evalSegCfg .mEL1 (k :: L) (0 :: R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mEL0_nil (R : List ℕ) :
    (evalSegCfg .mEL0 [] R) [target_tm]⊢⁺ evalSegCfg .mEL1 [0] (bumpR R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, bumpR,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mEL0_0 (L R : List ℕ) :
    (evalSegCfg .mEL0 (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL L (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mEL0_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mEL0 ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mEL1 (0 :: k :: L) (bumpR R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, bumpR,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mEL1_nil (R : List ℕ) :
    (evalSegCfg .mEL1 [] R) [target_tm]⊢⁺ evalSegCfg .mFR [0] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mEL1_0 (L R : List ℕ) :
    (evalSegCfg .mEL1 (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL L (bumpR R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, bumpR,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mEL1_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mEL1 ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mFR (0 :: k :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_0_0_halts (L R : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mCL (0 :: 0 :: L) R) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mCL (0 :: 0 :: L) R) [target_tm]⊢⁺
      ((ListBlank.cons (1 : Fin 2) (encLeft L)) <{{3}} (ListBlank.cons (1 : Fin 2) (applyView (.tail []) (encRight R)))) := by
    cases R <;> (
      simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
        ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        zero_cons_default, default_head, default_tail]; execute)
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem segmented_step_sound (m : SegMode) (L R : List ℕ)
    (m' : SegMode) (L' R' : List ℕ)
    (h : stepMacro m L R = some (m', L', R')) :
    (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R' := by
  cases m with
  | mBR =>
    simp only [stepMacro, Option.some.injEq] at h
    have h_br := stepBR_sound L R
    rw [h] at h_br
    exact h_br
  | mFR =>
    rcases R with _ | ⟨_ | mR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mFR_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mFR_0 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mFR_succ mR L R
  | mCL =>
    rcases L with _ | ⟨_ | _ | kL, L⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil R
    · rcases L with _ | ⟨_ | k2, L⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_0_nil R
      · simp [stepMacro] at h
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_0_succ k2 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_1 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_succ2 kL L R
  | mEL0 =>
    rcases L with _ | ⟨_ | kL, L⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mEL0_nil R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mEL0_0 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mEL0_succ kL L R
  | mEL1 =>
    rcases L with _ | ⟨_ | kL, L⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mEL1_nil R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mEL1_0 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mEL1_succ kL L R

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
    rcases step_mCL_0_0_halts L' R with ⟨cfg_h, hplus, hhalt⟩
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
    ⟨[.mBR, .mFR, .mCL, .mEL0, .mEL1], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inr segsR_nowhere_dense)
    (Or.inr segsL_boundary_aligned)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1LC_1LC0RF_0LF1LD_0LEHHH_1RF1LC_1LE0RA
