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
public import BusyBeaver.Calculi.ProofKit
public import BusyBeaver.WordRunStack

/-!
# Busy Beaver Machine `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.ProofKit`, `BusyBeaver.WordRunStack`
and defines `target_tm` for `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LDHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---`. -/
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
  | 5, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

open Counter

local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "step1" : tactic => `(tactic| try (any_goals (first | finish | gstep)))
local macro "execute" : tactic =>
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1))

/-- Seven head modes of Holdout `#621` (`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---`). -/
inductive SegMode where
  | mD
  | mER
  | mAR
  | mCR
  | mBR
  | mAL
  | mCL
deriving DecidableEq, Repr

/-- Right half-tape parameterized one-run word `0 :: 1^n`. -/
@[simp]
def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: oWord m

@[simp]
def wWord : ℕ → List (Fin 2)
  | 0 => [0]
  | m + 1 => 0 :: oWord m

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
  | n :: R => wWord n +> encRight R

@[simp]
def pfxL : SegMode → List (Fin 2)
  | .mD => []
  | .mER => []
  | .mAR => []
  | .mCR => []
  | .mBR => []
  | .mAL => [0]
  | .mCL => [0]

abbrev SegState := SegMode × List ℕ × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- `true` iff the `wWord` stack never carries two adjacent isolated-`0` tokens (`0 :: 0`). -/
def noAdjZero : List ℕ → Bool
  | 0 :: 0 :: _ => false
  | _ :: L => noAdjZero L
  | [] => true

/-- `true` iff the stack does not start with a `wWord 0` token. -/
def headNonzero : List ℕ → Bool
  | 0 :: _ => false
  | _ => true

/-- Mode `.mER` pushes a fresh `wWord 0` token, so it may only be entered with a nonzero top. -/
def validMode : SegMode → List ℕ → Bool
  | .mER, W => headNonzero W
  | _, _ => true

/-- Structural invariant of the segmented system: the `wWord` stack has no two adjacent `0`
    tokens (so `encRight` avoids the factor `0001`), and mode `.mER` never sees a `0` on top. -/
def ValidSeg (s : SegState) : Prop :=
  noAdjZero s.2.2 = true ∧ validMode s.1 s.2.2 = true

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.gadget (pfxL s.1), .finWord (s.2.1.map zWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map wWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_zWord (L : List ℕ) :
    evalSegRegion (.finWord (L.map zWord)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons n tl ih =>
    simp only [List.map_cons, evalSegRegion, encLeft]
    rw [append_assoc_blank]
    congr

theorem evalSegRegion_wWord (L : List ℕ) :
    evalSegRegion (.finWord (L.map wWord)) +> (default : zB) = encRight L := by
  induction L with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons n tl ih =>
    simp only [List.map_cons, evalSegRegion, encRight]
    rw [append_assoc_blank]
    congr

theorem evalSegmentedHalf_segsL (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, R)) = applyView (.id (pfxL m)) (encLeft L) := by
  simp only [segsL, evalSegmentedHalf, evalSegRegion, applyView, evalSegRegion_zWord]

theorem evalSegmentedHalf_segsR (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R := by
  simp only [segsR, evalSegmentedHalf, evalSegRegion, evalSegRegion_wWord]

/-- `oWord m = 1^(m+1)` keeps the factor `0001` forbidden: every cell it prepends is `1`. -/
theorem noFactor_0001_oWord (m : ℕ) (t : zB) (ht : WordRunStack.NoFactor [0, 0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 0, 1] (oWord m +> t) := by
  induction m with
  | zero =>
    simp only [oWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ ht 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ m ih =>
    simp only [oWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

/-- Under `noAdjZero`, the factor `0001` never occurs in `encRight R`: an isolated `0` is always
    followed by `0 1^(n+1)` or by the blank tail, so `000` only occurs in the blank tail. -/
theorem noFactor_0001_encRight :
    ∀ R : List ℕ, noAdjZero R = true → WordRunStack.NoFactor [0, 0, 0, 1] (encRight R)
  | [], _ => WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  | [0], _ => by
    simp only [encRight, wWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _
      (WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)) 3 (by decide)
      (by rw [WordRunStack.nth_cons_three, WordRunStack.nth_default]; decide)
  | 0 :: 0 :: _, h => by simp [noAdjZero] at h
  | 0 :: (n + 1) :: R, h => by
    have ih := noFactor_0001_encRight ((n + 1) :: R) (by simpa [noAdjZero] using h)
    simp only [encRight, wWord, ListBlank.append] at ih ⊢
    refine WordRunStack.noFactor_cons_of_nth_ne _ _ _ ih 2 (by decide) ?_
    rw [WordRunStack.nth_cons_two, WordRunStack.nth_cons_one]
    cases n <;> simp only [oWord, ListBlank.append, WordRunStack.nth_cons_zero] <;> decide
  | (n + 1) :: R, h => by
    have ih := noFactor_0001_encRight R (by simpa [noAdjZero] using h)
    simp only [encRight, wWord, ListBlank.append]
    refine WordRunStack.noFactor_cons_of_nth_ne _ _ _ (noFactor_0001_oWord n _ ih) 1
      (by decide) ?_
    rw [WordRunStack.nth_cons_one]
    cases n <;> simp only [oWord, ListBlank.append, WordRunStack.nth_cons_zero] <;> decide

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 0, 1]
    (fun ⟨_, L, R⟩ hs => by rw [evalSegmentedHalf_segsR]; exact noFactor_0001_encRight R hs.1)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mD, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id []) (encRight R))
  | .mER, L, R => (applyView (.id []) (encLeft L)) <{{3}} (applyView (.id []) (encRight R))
  | .mAR, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id []) (encRight R))
  | .mCR, L, R => (applyView (.id []) (encLeft L)) <{{1}} (applyView (.id []) (encRight R))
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
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mER =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mAR =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mCR =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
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
  | mD => exact ⟨2, applyView (.id []) (encRight R), Or.inr (Or.inl rfl)⟩
  | mER => exact ⟨3, applyView (.id []) (encRight R), Or.inr (Or.inl rfl)⟩
  | mAR => exact ⟨4, applyView (.id []) (encRight R), Or.inr (Or.inl rfl)⟩
  | mCR => exact ⟨1, applyView (.id []) (encRight R), Or.inr (Or.inl rfl)⟩
  | mBR => exact ⟨0, applyView (.id [1]) (encRight R), Or.inr (Or.inl rfl)⟩
  | mAL => exact ⟨4, applyView (.id []) (encRight R), Or.inr (Or.inr rfl)⟩
  | mCL => exact ⟨1, applyView (.id []) (encRight R), Or.inr (Or.inr rfl)⟩

@[simp]
def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mD, [], R => some (.mAR, [], 1 :: R)
  | .mD, 0 :: L, R => some (.mAL, L, R)
  | .mD, [1], R => some (.mER, [], 2 :: R)
  | .mD, 1 :: 0 :: _, _ => none
  | .mD, 1 :: (k + 1) :: L, R => some (.mER, k :: L, 2 :: R)
  | .mD, (k + 2) :: L, R => some (.mAR, k :: L, 1 :: R)
  | .mER, [], R => some (.mAR, [], 0 :: R)
  | .mER, [0], R => some (.mER, [], 1 :: R)
  | .mER, 0 :: 0 :: _, _ => none
  | .mER, 0 :: (k + 1) :: L, R => some (.mER, k :: L, 1 :: R)
  | .mER, (k + 1) :: L, R => some (.mAR, k :: L, 0 :: R)
  | .mAR, [], R => some (.mBR, [], R)
  | .mAR, 0 :: L, R => some (.mCR, L, 0 :: R)
  | .mAR, (k + 1) :: L, R => some (.mBR, k :: L, R)
  | .mCR, [], [] => some (.mAR, [], [1])
  | .mCR, [], n :: R => some (.mAR, [], (n + 1) :: R)
  | .mCR, 0 :: L, R => some (.mCL, L, R)
  | .mCR, (k + 1) :: L, [] => some (.mAR, k :: L, [1])
  | .mCR, (k + 1) :: L, n :: R => some (.mAR, k :: L, (n + 1) :: R)
  | .mBR, [], R => some (.mCL, [0], R)
  | .mBR, 0 :: L, R => some (.mD, L, 1 :: R)
  | .mBR, (k + 1) :: L, R => some (.mCL, 0 :: k :: L, R)
  | .mAL, L, [] => some (.mCL, 0 :: L, [])
  | .mAL, L, 0 :: R => some (.mCL, 0 :: L, R)
  | .mAL, L, (m + 1) :: R => some (.mCL, (m + 1) :: L, R)
  | .mCL, [], [] => some (.mAR, [], [1])
  | .mCL, k :: L, [] => some (.mAR, (k + 1) :: L, [1])
  | .mCL, [], [0] => some (.mAR, [], [1])
  | .mCL, k :: L, [0] => some (.mAR, (k + 1) :: L, [1])
  | .mCL, [], 0 :: n :: R => some (.mAR, [], (n + 1) :: R)
  | .mCL, k :: L, 0 :: n :: R => some (.mAR, (k + 1) :: L, (n + 1) :: R)
  | .mCL, [], 1 :: R => some (.mAL, [], R)
  | .mCL, k :: L, 1 :: R => some (.mAL, (k + 2) :: L, R)
  | .mCL, [], 2 :: R => some (.mCR, [], 0 :: R)
  | .mCL, k :: L, 2 :: R => some (.mCR, (k + 3) :: L, 0 :: R)
  | .mCL, [], (m + 3) :: R => some (.mBR, [], (m + 2) :: R)
  | .mCL, k :: L, (m + 3) :: R => some (.mBR, (k + 1) :: L, (m + 2) :: R)

@[simp]
def s₀ : SegState := (.mAR, [0], [1])

/-- `stepMacro .mAR` with the transient `0 :: 0` configuration (`.mAR, L, 0 :: R`) fused with
    its one or two successors, which immediately absorb the duplicated `0`. -/
def fuseAR (L R : List ℕ) : Option SegState :=
  match R with
  | 0 :: R' =>
    match L with
    | [0] => some (.mAR, [], 1 :: 0 :: R')
    | [0, 0] => some (.mAR, [], 1 :: R')
    | 0 :: 0 :: k :: L' => some (.mAR, (k + 1) :: L', 1 :: R')
    | 0 :: (k + 1) :: L' => some (.mAR, k :: L', 1 :: 0 :: R')
    | _ => stepMacro .mAR L R
  | _ => stepMacro .mAR L R

/-- `stepMacro .mCL` with the transient `0 :: 0` configuration (`.mCL, L, 2 :: 0 :: R`) fused with
    its successor. -/
def fuseCL (L R : List ℕ) : Option SegState :=
  match R with
  | 2 :: 0 :: R' =>
    match L with
    | [] => some (.mAR, [], 1 :: 0 :: R')
    | k :: L' => some (.mAR, (k + 2) :: L', 1 :: 0 :: R')
  | _ => stepMacro .mCL L R

/-- The invariant-preserving macro step: `stepMacro` with the two transient `0 :: 0`
    configurations fused into their successors. -/
def stepMacroV (m : SegMode) (L R : List ℕ) : Option SegState :=
  match m with
  | .mAR => fuseAR L R
  | .mCL => fuseCL L R
  | _ => stepMacro m L R

theorem noAdjZero_cons_zero (L : List ℕ) (h : headNonzero L = true) :
    noAdjZero (0 :: L) = noAdjZero L := by
  cases L with
  | nil => rfl
  | cons x xs =>
    cases x with
    | zero => contradiction
    | succ m => rfl

theorem noAdjZero_tail (x : ℕ) (L : List ℕ) (h : noAdjZero (x :: L) = true) :
    noAdjZero L = true := by
  cases x with
  | zero =>
    cases L with
    | nil => rfl
    | cons y ys =>
      cases y with
      | zero => contradiction
      | succ m => exact h
  | succ n =>
    exact h

theorem stepMacro_none_iff (m : SegMode) (L R : List ℕ) :
    stepMacro m L R = none ↔
      (m = .mD ∧ ∃ L', L = 1 :: 0 :: L') ∨ (m = .mER ∧ ∃ L', L = 0 :: 0 :: L') := by
  rcases R with _ | ⟨_ | _ | _ | mR, _ | ⟨nR, R⟩⟩ <;>
    rcases L with _ | ⟨_ | _ | kL, _ | ⟨_ | _ | l2, L⟩⟩ <;>
    cases m <;> simp [stepMacro]

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mAR [0] [1] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mD_nil (R : List ℕ) :
    (evalSegCfg .mD [] R) [target_tm]⊢⁺ evalSegCfg .mAR [] (1 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_0 (L R : List ℕ) :
    (evalSegCfg .mD (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mAL L R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_nil (R : List ℕ) :
    (evalSegCfg .mD [1] R) [target_tm]⊢⁺ evalSegCfg .mER [] (2 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mD (1 :: (k + 1) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mER (k :: L) (2 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_succ2 (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mD ((k + 2) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mAR (k :: L) (1 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mER_nil (R : List ℕ) :
    (evalSegCfg .mER [] R) [target_tm]⊢⁺ evalSegCfg .mAR [] (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mER_0_nil (R : List ℕ) :
    (evalSegCfg .mER [0] R) [target_tm]⊢⁺ evalSegCfg .mER [] (1 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mER_0_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mER (0 :: (k + 1) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mER (k :: L) (1 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mER_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mER ((k + 1) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mAR (k :: L) (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_nil (R : List ℕ) :
    (evalSegCfg .mAR [] R) [target_tm]⊢⁺ evalSegCfg .mBR [] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_0 (L R : List ℕ) :
    (evalSegCfg .mAR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCR L (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mAR ((k + 1) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mBR (k :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_nil_nil :
    (evalSegCfg .mCR [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] [1] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_nil_cons (n : ℕ) (R : List ℕ) :
    (evalSegCfg .mCR [] (n :: R)) [target_tm]⊢⁺ evalSegCfg .mAR [] ((n + 1) :: R) := by
  cases n <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCR_0 (L R : List ℕ) :
    (evalSegCfg .mCR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL L R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_succ_nil (k : ℕ) (L : List ℕ) :
    (evalSegCfg .mCR ((k + 1) :: L) []) [target_tm]⊢⁺ evalSegCfg .mAR (k :: L) [1] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_succ_cons (k n : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCR ((k + 1) :: L) (n :: R)) [target_tm]⊢⁺
      evalSegCfg .mAR (k :: L) ((n + 1) :: R) := by
  cases n <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mBR_nil (R : List ℕ) :
    (evalSegCfg .mBR [] R) [target_tm]⊢⁺ evalSegCfg .mCL [0] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_0 (L R : List ℕ) :
    (evalSegCfg .mBR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mD L (1 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mBR ((k + 1) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: k :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_nil (L : List ℕ) :
    (evalSegCfg .mAL L []) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_0 (L R : List ℕ) :
    (evalSegCfg .mAL L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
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
    (evalSegCfg .mAL L ((m + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL ((m + 1) :: L) R := by
  have h1 : (evalSegCfg .mAL L ((m + 1) :: R)) [target_tm]⊢⁺
      ((ListBlank.cons (0 : Fin 2) (zWord 0 +> encLeft L)) {{1}}> (oWord m +> encRight R)) := by
    simp only [evalSegCfg, applyView, encRight, wWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  exact stepPlus_trans h1 (step_E_oWord m 0 L R)

theorem step_mCL_nil_nil :
    (evalSegCfg .mCL [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] [1] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_cons_nil (k : ℕ) (L : List ℕ) :
    (evalSegCfg .mCL (k :: L) []) [target_tm]⊢⁺ evalSegCfg .mAR ((k + 1) :: L) [1] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_nil_0_nil :
    (evalSegCfg .mCL [] [0]) [target_tm]⊢⁺ evalSegCfg .mAR [] [1] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_cons_0_nil (k : ℕ) (L : List ℕ) :
    (evalSegCfg .mCL (k :: L) [0]) [target_tm]⊢⁺ evalSegCfg .mAR ((k + 1) :: L) [1] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_nil_0_cons (n : ℕ) (R : List ℕ) :
    (evalSegCfg .mCL [] (0 :: n :: R)) [target_tm]⊢⁺ evalSegCfg .mAR [] ((n + 1) :: R) := by
  cases n <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCL_cons_0_cons (k n : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCL (k :: L) (0 :: n :: R)) [target_tm]⊢⁺
      evalSegCfg .mAR ((k + 1) :: L) ((n + 1) :: R) := by
  cases n <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCL_nil_1 (R : List ℕ) :
    (evalSegCfg .mCL [] (1 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL [] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_cons_1 (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCL (k :: L) (1 :: R)) [target_tm]⊢⁺
      evalSegCfg .mAL ((k + 2) :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_nil_2 (R : List ℕ) :
    (evalSegCfg .mCL [] (2 :: R)) [target_tm]⊢⁺ evalSegCfg .mCR [] (0 :: R) := by
  rcases R with _ | ⟨_ | n, R⟩ <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCL_cons_2 (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCL (k :: L) (2 :: R)) [target_tm]⊢⁺
      evalSegCfg .mCR ((k + 3) :: L) (0 :: R) := by
  rcases R with _ | ⟨_ | n, R⟩ <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCL_nil_succ3 (m : ℕ) (R : List ℕ) :
    (evalSegCfg .mCL [] ((m + 3) :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR [] ((m + 2) :: R) := by
  cases m <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCL_cons_succ3 (k m : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCL (k :: L) ((m + 3) :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR ((k + 1) :: L) ((m + 2) :: R) := by
  cases m <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mD_1_0_halts (L' R : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mD (1 :: 0 :: L') R) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mD (1 :: 0 :: L') R) [target_tm]⊢⁺
      ((ListBlank.cons (1 : Fin 2) (encLeft L')) <{{5}}
        (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (encRight R)))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem step_mER_0_0_halts (L' R : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mER (0 :: 0 :: L') R) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mER (0 :: 0 :: L') R) [target_tm]⊢⁺
      ((ListBlank.cons (1 : Fin 2) (encLeft L')) <{{5}}
        (ListBlank.cons (1 : Fin 2) (encRight R))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem raw_step_sound (m : SegMode) (L R : List ℕ)
    (m' : SegMode) (L' R' : List ℕ)
    (h : stepMacro m L R = some (m', L', R')) :
    (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R' := by
  cases m with
  | mD =>
    rcases L with _ | ⟨_ | _ | kL, L⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_nil R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_0 L R
    · rcases L with _ | ⟨_ | l2, L⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_nil R
      · simp [stepMacro] at h
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_succ l2 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_succ2 kL L R
  | mER =>
    rcases L with _ | ⟨_ | kL, L⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mER_nil R
    · rcases L with _ | ⟨_ | l2, L⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mER_0_nil R
      · simp [stepMacro] at h
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mER_0_succ l2 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mER_succ kL L R
  | mAR =>
    rcases L with _ | ⟨_ | kL, L⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_nil R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_0 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_succ kL L R
  | mCR =>
    rcases L with _ | ⟨_ | kL, L⟩ <;> rcases R with _ | ⟨nR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_nil_nil
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_nil_cons nR R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_0 L []
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_0 L (nR :: R)
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_succ_nil kL L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_succ_cons kL nR L R
  | mBR =>
    rcases L with _ | ⟨_ | kL, L⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_nil R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_0 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_succ kL L R
  | mAL =>
    rcases R with _ | ⟨_ | mR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_0 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_succ mR L R
  | mCL =>
    rcases L with _ | ⟨kL, L⟩ <;> rcases R with _ | ⟨_ | _ | _ | mR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_nil
    · rcases R with _ | ⟨nR, R⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_0_nil
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_0_cons nR R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_1 R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_2 R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_succ3 mR R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_cons_nil kL L
    · rcases R with _ | ⟨nR, R⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_cons_0_nil kL L
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_cons_0_cons kL nR L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_cons_1 kL L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_cons_2 kL L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_cons_succ3 kL mR L R

theorem segmented_step_sound (m : SegMode) (L R : List ℕ)
    (m' : SegMode) (L' R' : List ℕ)
    (h : stepMacroV m L R = some (m', L', R')) :
    (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R' := by
  cases m with
  | mAR =>
    change fuseAR L R = some (m', L', R') at h
    rcases R with _ | ⟨_ | nR, R⟩
    · exact raw_step_sound _ _ _ _ _ _ h
    · rcases L with _ | ⟨_ | kL, L⟩
      · exact raw_step_sound _ _ _ _ _ _ h
      · rcases L with _ | ⟨_ | kL2, L⟩
        · simp only [fuseAR, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact stepPlus_trans (step_mAR_0 [] (0 :: R)) (step_mCR_nil_cons 0 (0 :: R))
        · rcases L with _ | ⟨kL3, L⟩
          · simp only [fuseAR, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            exact stepPlus_trans (step_mAR_0 [0] (0 :: R))
              (stepPlus_trans (step_mCR_0 [] (0 :: 0 :: R)) (step_mCL_nil_0_cons 0 R))
          · simp only [fuseAR, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            exact stepPlus_trans (step_mAR_0 (0 :: kL3 :: L) (0 :: R))
              (stepPlus_trans (step_mCR_0 (kL3 :: L) (0 :: 0 :: R))
                (step_mCL_cons_0_cons kL3 0 L R))
        · simp only [fuseAR, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact stepPlus_trans (step_mAR_0 ((kL2 + 1) :: L) (0 :: R))
            (step_mCR_succ_cons kL2 0 L (0 :: R))
      · exact raw_step_sound _ _ _ _ _ _ h
    · exact raw_step_sound _ _ _ _ _ _ h
  | mCL =>
    change fuseCL L R = some (m', L', R') at h
    cases R with
    | nil => exact raw_step_sound _ _ _ _ _ _ h
    | cons x xs =>
      cases x with
      | zero => exact raw_step_sound _ _ _ _ _ _ h
      | succ x =>
        cases x with
        | zero => exact raw_step_sound _ _ _ _ _ _ h
        | succ x =>
          cases x with
          | zero =>
            cases xs with
            | nil => exact raw_step_sound _ _ _ _ _ _ h
            | cons y ys =>
              cases y with
              | zero =>
                cases L with
                | nil =>
                  simp only [fuseCL, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  exact stepPlus_trans (step_mCL_nil_2 (0 :: ys)) (step_mCR_nil_cons 0 (0 :: ys))
                | cons kL L =>
                  simp only [fuseCL, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  exact stepPlus_trans (step_mCL_cons_2 kL L (0 :: ys))
                    (step_mCR_succ_cons (kL + 2) 0 L (0 :: ys))
              | succ y => exact raw_step_sound _ _ _ _ _ _ h
          | succ x => exact raw_step_sound _ _ _ _ _ _ h
  | mD => exact raw_step_sound _ _ _ _ _ _ h
  | mER => exact raw_step_sound _ _ _ _ _ _ h
  | mCR => exact raw_step_sound _ _ _ _ _ _ h
  | mBR => exact raw_step_sound _ _ _ _ _ _ h
  | mAL => exact raw_step_sound _ _ _ _ _ _ h

theorem fuseAR_none (L R : List ℕ) (h : fuseAR L R = none) :
    stepMacro .mAR L R = none := by
  rcases R with _ | ⟨_ | nR, R⟩
  · exact h
  · rcases L with _ | ⟨_ | kL, L⟩
    · exact h
    · rcases L with _ | ⟨_ | kL2, L⟩
      · contradiction
      · rcases L with _ | ⟨kL3, L⟩
        · contradiction
        · contradiction
      · contradiction
    · exact h
  · exact h

theorem fuseCL_none (L R : List ℕ) (h : fuseCL L R = none) :
    stepMacro .mCL L R = none := by
  cases R with
  | nil => exact h
  | cons x xs =>
    cases x with
    | zero => exact h
    | succ x =>
      cases x with
      | zero => exact h
      | succ x =>
        cases x with
        | zero =>
          cases xs with
          | nil => exact h
          | cons y ys =>
            cases y with
            | zero => cases L <;> contradiction
            | succ y => exact h
        | succ x => exact h

theorem stepMacroV_none (m : SegMode) (L R : List ℕ) (h : stepMacroV m L R = none) :
    stepMacro m L R = none := by
  cases m with
  | mAR => exact fuseAR_none L R h
  | mCL => exact fuseCL_none L R h
  | _ => exact h

/-- The fused step preserves the structural invariant. -/
theorem stepMacroV_valid (m : SegMode) (L R : List ℕ) (m' : SegMode) (L' R' : List ℕ)
    (hv : ValidSeg (m, L, R)) (h : stepMacroV m L R = some (m', L', R')) :
    ValidSeg (m', L', R') := by
  cases m with
  | mD =>
    rcases L with _ | ⟨_ | _ | kL, L⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · rcases L with _ | ⟨_ | l2, L⟩
      · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · simp [stepMacroV, stepMacro] at h
      · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
  | mBR =>
    rcases L with _ | ⟨_ | kL, L⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
  | mAL =>
    rcases R with _ | ⟨_ | mR, R⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail 0 _ hv.1, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
  | mER =>
    rcases L with _ | ⟨_ | kL, L⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, validMode]
      rw [noAdjZero_cons_zero R hv.2]
      exact ⟨hv.1, rfl⟩
    · rcases L with _ | ⟨_ | l2, L⟩
      · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · simp [stepMacroV, stepMacro] at h
      · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, validMode]
      rw [noAdjZero_cons_zero R hv.2]
      exact ⟨hv.1, rfl⟩
  | mCR =>
    rcases L with _ | ⟨_ | kL, L⟩ <;> rcases R with _ | ⟨nR, R⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail nR R hv.1, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail nR R hv.1, rfl⟩
  | mAR =>
    change fuseAR L R = some (m', L', R') at h
    rcases R with _ | ⟨_ | nR, R⟩
    · rcases L with _ | ⟨_ | kL, L⟩
      · simp [fuseAR, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · simp [fuseAR, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · simp [fuseAR, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · rcases L with _ | ⟨_ | kL, L⟩
      · simp [fuseAR, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · rcases L with _ | ⟨_ | kL2, L⟩
        · simp [fuseAR] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
        · rcases L with _ | ⟨kL3, L⟩
          · simp [fuseAR] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail 0 R hv.1, rfl⟩
          · simp [fuseAR] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail 0 R hv.1, rfl⟩
        · simp [fuseAR] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · simp [fuseAR, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · rcases L with _ | ⟨_ | kL, L⟩
      · simp [fuseAR, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · simp [fuseAR, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · simp [fuseAR, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
  | mCL =>
    change fuseCL L R = some (m', L', R') at h
    rcases R with _ | ⟨_ | _ | _ | nR, R⟩
    · rcases L with _ | ⟨kL, L⟩
      · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rcases R with _ | ⟨nR2, R⟩
      · rcases L with _ | ⟨kL, L⟩
        · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
        · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rcases L with _ | ⟨kL, L⟩
        · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail nR2 R (noAdjZero_tail 0 (nR2 :: R) hv.1), rfl⟩
        · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail nR2 R (noAdjZero_tail 0 (nR2 :: R) hv.1), rfl⟩
    · rcases L with _ | ⟨kL, L⟩
      · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail 1 R hv.1, rfl⟩
      · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail 1 R hv.1, rfl⟩
    · rcases R with _ | ⟨_ | nR2, R⟩
      · rcases L with _ | ⟨kL, L⟩
        · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
        · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · rcases L with _ | ⟨kL, L⟩
        · simp [fuseCL] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail 2 (0 :: R) hv.1, rfl⟩
        · simp [fuseCL] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail 2 (0 :: R) hv.1, rfl⟩
      · rcases L with _ | ⟨kL, L⟩
        · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
        · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · rcases L with _ | ⟨kL, L⟩
      · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩

theorem stepOut_trans {cfg₁ cfg₂} (h12 : cfg₁ [target_tm]⊢⁺ cfg₂)
    (res : ∃ cfg', (cfg₂ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) :
    ∃ cfg', (cfg₁ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases res with ⟨cfg', h23, hout⟩
  exact ⟨cfg', stepPlus_trans h12 h23, hout⟩

theorem step_mER_zero_drain (Lt R : List ℕ) (hs : ValidSeg (.mER, 0 :: Lt, R)) :
    ∃ cfg', ((evalSegCfg .mER (0 :: Lt) R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction Lt generalizing R with
  | nil =>
    exact ⟨evalCfg (.mER, [], 1 :: R),
      segmented_step_sound .mER [0] R .mER [] (1 :: R) rfl,
      Or.inl ⟨(.mER, [], 1 :: R), stepMacroV_valid .mER [0] R .mER [] (1 :: R) hs rfl, rfl⟩⟩
  | cons d Ltt ih =>
    rcases d with _ | _ | kL
    · rcases step_mER_0_0_halts Ltt R with ⟨cfg_h, hplus, hhalt⟩
      exact ⟨cfg_h, hplus, Or.inr hhalt⟩
    · exact stepOut_trans
        (segmented_step_sound .mER (0 :: 1 :: Ltt) R .mER (0 :: Ltt) (1 :: R) rfl)
        (ih (1 :: R) (stepMacroV_valid .mER (0 :: 1 :: Ltt) R .mER (0 :: Ltt) (1 :: R) hs rfl))
    · exact ⟨evalCfg (.mER, (kL + 1) :: Ltt, 1 :: R),
        segmented_step_sound .mER (0 :: (kL + 2) :: Ltt) R .mER ((kL + 1) :: Ltt) (1 :: R) rfl,
        Or.inl ⟨(.mER, (kL + 1) :: Ltt, 1 :: R),
          stepMacroV_valid .mER (0 :: (kL + 2) :: Ltt) R .mER ((kL + 1) :: Ltt) (1 :: R) hs rfl, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, L, R⟩
  cases hm : m with
  | mER =>
    rw [hm] at hs
    rcases L with _ | ⟨_ | kL, Lt⟩
    · exact ⟨evalCfg (.mAR, [], 0 :: R),
        segmented_step_sound .mER [] R .mAR [] (0 :: R) rfl,
        Or.inl ⟨(.mAR, [], 0 :: R), stepMacroV_valid .mER [] R .mAR [] (0 :: R) hs rfl, rfl⟩⟩
    · exact step_mER_zero_drain Lt R hs
    · exact ⟨evalCfg (.mAR, kL :: Lt, 0 :: R),
        segmented_step_sound .mER ((kL + 1) :: Lt) R .mAR (kL :: Lt) (0 :: R) rfl,
        Or.inl ⟨(.mAR, kL :: Lt, 0 :: R),
          stepMacroV_valid .mER ((kL + 1) :: Lt) R .mAR (kL :: Lt) (0 :: R) hs rfl, rfl⟩⟩
  | _ =>
    rw [← hm]
    cases hsm : stepMacroV m L R with
    | some s' =>
      rcases s' with ⟨m', L', R'⟩
      exact ⟨evalCfg (m', L', R'), segmented_step_sound m L R m' L' R' hsm,
        Or.inl ⟨(m', L', R'), stepMacroV_valid m L R m' L' R' hs hsm, rfl⟩⟩
    | none =>
      rcases (stepMacro_none_iff m L R).mp (stepMacroV_none m L R hsm) with
        ⟨rfl, L', rfl⟩ | ⟨rfl, L', rfl⟩
      · rcases step_mD_1_0_halts L' R with ⟨cfg_h, hplus, hhalt⟩
        exact ⟨cfg_h, hplus, Or.inr hhalt⟩
      · rcases step_mER_0_0_halts L' R with ⟨cfg_h, hplus, hhalt⟩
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
    ⟨[.mD, .mER, .mAR, .mCR, .mBR, .mAL, .mCL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inr segsR_nowhere_dense)
    (Or.inr segsL_boundary_aligned)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, ⟨by decide, by decide⟩, init_reaches_segmented_system⟩
    segmented_system_closed
end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LDHHH
