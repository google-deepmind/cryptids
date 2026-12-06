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
# Busy Beaver Machine `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.ProofKit`, `BusyBeaver.WordRunStack`
and defines `target_tm` for `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0REHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---`. -/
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
  | 5, 0 => some (some 4, Stmt.write 0 Dir.right)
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

/-- Seven head modes of Holdout `#628` (`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---`). -/
inductive SegMode where
  | mD
  | mER
  | mAR
  | mCR
  | mBR
  | mAL
  | mCL
deriving DecidableEq, Repr

/-- Left half-tape parameterized one-run word `0 :: 1^n`. -/
@[simp]
def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: oWord m

@[simp]
def wWord : ℕ → List (Fin 2)
  | 0 => [0]
  | m + 1 => 0 :: oWord m

/-- Right half-tape parameterized zero-run word `0^k ++ [1]`. -/
@[simp]
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k

@[simp]
def encLeft : List ℕ → zB
  | [] => default
  | n :: L => wWord n +> encLeft L

@[simp]
def encRight : List ℕ → zB
  | [] => default
  | k :: R => zWord k +> encRight R

@[simp]
def pfxR : SegMode → List (Fin 2)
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
    tokens (so `encLeft` avoids the factor `0001`), and mode `.mER` never sees a `0` on top. -/
def ValidSeg (s : SegState) : Prop :=
  noAdjZero s.2.1 = true ∧ validMode s.1 s.2.1 = true

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map wWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.gadget (pfxR s.1), .finWord (s.2.2.map zWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_wWord (L : List ℕ) :
    evalSegRegion (.finWord (L.map wWord)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons n rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (wWord n) (evalSegRegion (.finWord (rest.map wWord))) default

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
  evalSegRegion_wWord L

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, R)) = applyView (.id (pfxR m)) (encRight R) := by
  simp only [segsR, evalSegmentedHalf, evalSegRegion, applyView, evalSegRegion_zWord]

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

/-- Under `noAdjZero`, the factor `0001` never occurs in `encLeft L`: an isolated `0` is always
    followed by `0 1^(n+1)` or by the blank tail, so `000` only occurs in the blank tail. -/
theorem noFactor_0001_encLeft :
    ∀ L : List ℕ, noAdjZero L = true → WordRunStack.NoFactor [0, 0, 0, 1] (encLeft L)
  | [], _ => WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  | [0], _ => by
    simp only [encLeft, wWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _
      (WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)) 3 (by decide)
      (by rw [WordRunStack.nth_cons_three, WordRunStack.nth_default]; decide)
  | 0 :: 0 :: _, h => by simp [noAdjZero] at h
  | 0 :: (n + 1) :: L, h => by
    have ih := noFactor_0001_encLeft ((n + 1) :: L) (by simpa [noAdjZero] using h)
    simp only [encLeft, wWord, ListBlank.append] at ih ⊢
    refine WordRunStack.noFactor_cons_of_nth_ne _ _ _ ih 2 (by decide) ?_
    rw [WordRunStack.nth_cons_two, WordRunStack.nth_cons_one]
    cases n <;> simp only [oWord, ListBlank.append, WordRunStack.nth_cons_zero] <;> decide
  | (n + 1) :: L, h => by
    have ih := noFactor_0001_encLeft L (by simpa [noAdjZero] using h)
    simp only [encLeft, wWord, ListBlank.append]
    refine WordRunStack.noFactor_cons_of_nth_ne _ _ _ (noFactor_0001_oWord n _ ih) 1
      (by decide) ?_
    rw [WordRunStack.nth_cons_one]
    cases n <;> simp only [oWord, ListBlank.append, WordRunStack.nth_cons_zero] <;> decide

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 1]
    (fun ⟨_, L, R⟩ hs => by rw [evalSegmentedHalf_segsL]; exact noFactor_0001_encLeft L hs.1)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mD, L, R => (applyView (.id []) (encLeft L)) {{3}}> (applyView (.id []) (encRight R))
  | .mER, L, R => (applyView (.id []) (encLeft L)) {{4}}> (applyView (.id []) (encRight R))
  | .mAR, L, R => (applyView (.id []) (encLeft L)) {{0}}> (applyView (.id []) (encRight R))
  | .mCR, L, R => (applyView (.id []) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))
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
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mER =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mAR =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mCR =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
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
  | mD => exact ⟨3, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mER => exact ⟨4, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mAR => exact ⟨0, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mCR => exact ⟨2, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mBR => exact ⟨1, applyView (.id [1]) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mAL => exact ⟨0, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩
  | mCL => exact ⟨2, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩

@[simp]
def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mD, L, [] => some (.mAR, 1 :: L, [])
  | .mD, L, 0 :: R => some (.mAL, L, R)
  | .mD, L, [1] => some (.mER, 2 :: L, [])
  | .mD, _, 1 :: 0 :: _ => none
  | .mD, L, 1 :: (k + 1) :: R => some (.mER, 2 :: L, k :: R)
  | .mD, L, (k + 2) :: R => some (.mAR, 1 :: L, k :: R)
  | .mER, L, [] => some (.mAR, 0 :: L, [])
  | .mER, L, [0] => some (.mER, 1 :: L, [])
  | .mER, _, 0 :: 0 :: _ => none
  | .mER, L, 0 :: (k + 1) :: R => some (.mER, 1 :: L, k :: R)
  | .mER, L, (k + 1) :: R => some (.mAR, 0 :: L, k :: R)
  | .mAR, L, [] => some (.mBR, L, [])
  | .mAR, L, 0 :: R => some (.mCR, 0 :: L, R)
  | .mAR, L, (k + 1) :: R => some (.mBR, L, k :: R)
  | .mCR, [], [] => some (.mAR, [1], [])
  | .mCR, n :: L, [] => some (.mAR, (n + 1) :: L, [])
  | .mCR, L, 0 :: R => some (.mCL, L, R)
  | .mCR, [], (k + 1) :: R => some (.mAR, [1], k :: R)
  | .mCR, n :: L, (k + 1) :: R => some (.mAR, (n + 1) :: L, k :: R)
  | .mBR, L, [] => some (.mCL, L, [0])
  | .mBR, L, 0 :: R => some (.mD, 1 :: L, R)
  | .mBR, L, (k + 1) :: R => some (.mCL, L, 0 :: k :: R)
  | .mAL, [], R => some (.mCL, [], 0 :: R)
  | .mAL, 0 :: L, R => some (.mCL, L, 0 :: R)
  | .mAL, (m + 1) :: L, R => some (.mCL, L, (m + 1) :: R)
  | .mCL, [], [] => some (.mAR, [1], [])
  | .mCL, [], k :: R => some (.mAR, [1], (k + 1) :: R)
  | .mCL, [0], [] => some (.mAR, [1], [])
  | .mCL, [0], k :: R => some (.mAR, [1], (k + 1) :: R)
  | .mCL, 0 :: n :: L, [] => some (.mAR, (n + 1) :: L, [])
  | .mCL, 0 :: n :: L, k :: R => some (.mAR, (n + 1) :: L, (k + 1) :: R)
  | .mCL, 1 :: L, [] => some (.mAL, L, [])
  | .mCL, 1 :: L, k :: R => some (.mAL, L, (k + 2) :: R)
  | .mCL, 2 :: L, [] => some (.mCR, 0 :: L, [])
  | .mCL, 2 :: L, k :: R => some (.mCR, 0 :: L, (k + 3) :: R)
  | .mCL, (m + 3) :: L, [] => some (.mBR, (m + 2) :: L, [])
  | .mCL, (m + 3) :: L, k :: R => some (.mBR, (m + 2) :: L, (k + 1) :: R)

@[simp]
def s₀ : SegState := (.mBR, [], [])

/-- `stepMacro .mAR` with the transient `0 :: 0` configuration (`.mAR, 0 :: L, 0 :: R`) fused with
    its one or two successors, which immediately absorb the duplicated `0`. -/
def fuseAR : List ℕ → List ℕ → Option SegState
  | 0 :: L, [0] => some (.mAR, 1 :: 0 :: L, [])
  | 0 :: L, [0, 0] => some (.mAR, 1 :: L, [])
  | 0 :: L, 0 :: 0 :: k :: R => some (.mAR, 1 :: L, (k + 1) :: R)
  | 0 :: L, 0 :: (k + 1) :: R => some (.mAR, 1 :: 0 :: L, k :: R)
  | L, R => stepMacro .mAR L R

/-- `stepMacro .mCL` with the transient `0 :: 0` configuration (`.mCL, 2 :: 0 :: L, R`) fused with
    its successor. -/
def fuseCL : List ℕ → List ℕ → Option SegState
  | 2 :: 0 :: L, [] => some (.mAR, 1 :: 0 :: L, [])
  | 2 :: 0 :: L, k :: R => some (.mAR, 1 :: 0 :: L, (k + 2) :: R)
  | L, R => stepMacro .mCL L R

/-- The invariant-preserving macro step: `stepMacro` with the two transient `0 :: 0`
    configurations fused into their successors. -/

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

def stepMacroV (m : SegMode) (L R : List ℕ) : Option SegState :=
  match m with
  | .mAR => fuseAR L R
  | .mCL => fuseCL L R
  | _ => stepMacro m L R

theorem stepMacro_none_iff (m : SegMode) (L R : List ℕ) :
    stepMacro m L R = none ↔
      (m = .mD ∧ ∃ R', R = 1 :: 0 :: R') ∨ (m = .mER ∧ ∃ R', R = 0 :: 0 :: R') := by
  rcases L with _ | ⟨_ | _ | _ | mL, _ | ⟨nL, L⟩⟩ <;>
    rcases R with _ | ⟨_ | _ | kR, _ | ⟨_ | _ | r2, R⟩⟩ <;>
    cases m <;> simp [stepMacro]

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mBR [] [] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mD_nil (L : List ℕ) :
    (evalSegCfg .mD L []) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_0 (L R : List ℕ) :
    (evalSegCfg .mD L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL L R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_nil (L : List ℕ) :
    (evalSegCfg .mD L [1]) [target_tm]⊢⁺ evalSegCfg .mER (2 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mD L (1 :: (k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mER (2 :: L) (k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_succ2 (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mD L ((k + 2) :: R)) [target_tm]⊢⁺
      evalSegCfg .mAR (1 :: L) (k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mER_nil (L : List ℕ) :
    (evalSegCfg .mER L []) [target_tm]⊢⁺ evalSegCfg .mAR (0 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mER_0_nil (L : List ℕ) :
    (evalSegCfg .mER L [0]) [target_tm]⊢⁺ evalSegCfg .mER (1 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mER_0_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mER L (0 :: (k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mER (1 :: L) (k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mER_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mER L ((k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mAR (0 :: L) (k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_nil (L : List ℕ) :
    (evalSegCfg .mAR L []) [target_tm]⊢⁺ evalSegCfg .mBR L [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_0 (L R : List ℕ) :
    (evalSegCfg .mAR L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mCR (0 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mAR L ((k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR L (k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_nil_nil :
    (evalSegCfg .mCR [] []) [target_tm]⊢⁺ evalSegCfg .mAR [1] [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_cons_nil (n : ℕ) (L : List ℕ) :
    (evalSegCfg .mCR (n :: L) []) [target_tm]⊢⁺ evalSegCfg .mAR ((n + 1) :: L) [] := by
  cases n <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCR_0 (L R : List ℕ) :
    (evalSegCfg .mCR L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mCL L R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_nil_succ (k : ℕ) (R : List ℕ) :
    (evalSegCfg .mCR [] ((k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mAR [1] (k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_cons_succ (n k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCR (n :: L) ((k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mAR ((n + 1) :: L) (k :: R) := by
  cases n <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mBR_nil (L : List ℕ) :
    (evalSegCfg .mBR L []) [target_tm]⊢⁺ evalSegCfg .mCL L [0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_0 (L R : List ℕ) :
    (evalSegCfg .mBR L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mD (1 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mBR L ((k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mCL L (0 :: k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_nil (R : List ℕ) :
    (evalSegCfg .mAL [] R) [target_tm]⊢⁺ evalSegCfg .mCL [] (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_0 (L R : List ℕ) :
    (evalSegCfg .mAL (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL L (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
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
    (evalSegCfg .mAL ((m + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL L ((m + 1) :: R) := by
  have h1 : (evalSegCfg .mAL ((m + 1) :: L) R) [target_tm]⊢⁺
      ((oWord m +> encLeft L) <{{2}} (ListBlank.cons (0 : Fin 2) (zWord 0 +> encRight R))) := by
    simp only [evalSegCfg, applyView, encLeft, wWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  exact stepPlus_trans h1 (step_E_oWord m 0 L R)

theorem step_mCL_nil_nil :
    (evalSegCfg .mCL [] []) [target_tm]⊢⁺ evalSegCfg .mAR [1] [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_nil_cons (k : ℕ) (R : List ℕ) :
    (evalSegCfg .mCL [] (k :: R)) [target_tm]⊢⁺ evalSegCfg .mAR [1] ((k + 1) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_0_nil_nil :
    (evalSegCfg .mCL [0] []) [target_tm]⊢⁺ evalSegCfg .mAR [1] [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_0_nil_cons (k : ℕ) (R : List ℕ) :
    (evalSegCfg .mCL [0] (k :: R)) [target_tm]⊢⁺ evalSegCfg .mAR [1] ((k + 1) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_0_cons_nil (n : ℕ) (L : List ℕ) :
    (evalSegCfg .mCL (0 :: n :: L) []) [target_tm]⊢⁺ evalSegCfg .mAR ((n + 1) :: L) [] := by
  cases n <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCL_0_cons_cons (n k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCL (0 :: n :: L) (k :: R)) [target_tm]⊢⁺
      evalSegCfg .mAR ((n + 1) :: L) ((k + 1) :: R) := by
  cases n <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCL_1_nil (L : List ℕ) :
    (evalSegCfg .mCL (1 :: L) []) [target_tm]⊢⁺ evalSegCfg .mAL L [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_1_cons (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCL (1 :: L) (k :: R)) [target_tm]⊢⁺
      evalSegCfg .mAL L ((k + 2) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_2_nil (L : List ℕ) :
    (evalSegCfg .mCL (2 :: L) []) [target_tm]⊢⁺ evalSegCfg .mCR (0 :: L) [] := by
  rcases L with _ | ⟨_ | n, L⟩ <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCL_2_cons (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCL (2 :: L) (k :: R)) [target_tm]⊢⁺
      evalSegCfg .mCR (0 :: L) ((k + 3) :: R) := by
  rcases L with _ | ⟨_ | n, L⟩ <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCL_succ3_nil (m : ℕ) (L : List ℕ) :
    (evalSegCfg .mCL ((m + 3) :: L) []) [target_tm]⊢⁺
      evalSegCfg .mBR ((m + 2) :: L) [] := by
  cases m <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCL_succ3_cons (m k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mCL ((m + 3) :: L) (k :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR ((m + 2) :: L) ((k + 1) :: R) := by
  cases m <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mD_1_0_halts (L R' : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mD L (1 :: 0 :: R')) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mD L (1 :: 0 :: R')) [target_tm]⊢⁺
      ((ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (encLeft L))) {{5}}>
        (ListBlank.cons (1 : Fin 2) (encRight R'))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, wWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem step_mER_0_0_halts (L R' : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mER L (0 :: 0 :: R')) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mER L (0 :: 0 :: R')) [target_tm]⊢⁺
      ((ListBlank.cons (1 : Fin 2) (encLeft L)) {{5}}>
        (ListBlank.cons (1 : Fin 2) (encRight R'))) := by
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
    rcases R with _ | ⟨_ | _ | kR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_0 L R
    · rcases R with _ | ⟨_ | r2, R⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_nil L
      · simp [stepMacro] at h
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_succ r2 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_succ2 kR L R
  | mER =>
    rcases R with _ | ⟨_ | kR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mER_nil L
    · rcases R with _ | ⟨_ | r2, R⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mER_0_nil L
      · simp [stepMacro] at h
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mER_0_succ r2 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mER_succ kR L R
  | mAR =>
    rcases R with _ | ⟨_ | kR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_0 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_succ kR L R
  | mCR =>
    rcases L with _ | ⟨nL, L⟩ <;> rcases R with _ | ⟨_ | kR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_nil_nil
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_0 [] R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_nil_succ kR R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_cons_nil nL L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_0 (nL :: L) R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_cons_succ nL kR L R
  | mBR =>
    rcases R with _ | ⟨_ | kR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_0 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_succ kR L R
  | mAL =>
    rcases L with _ | ⟨_ | mL, L⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_nil R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_0 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_succ mL L R
  | mCL =>
    rcases L with _ | ⟨_ | _ | _ | mL, L⟩ <;> rcases R with _ | ⟨kR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_nil
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_cons kR R
    · rcases L with _ | ⟨nL, L⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_0_nil_nil
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_0_cons_nil nL L
    · rcases L with _ | ⟨nL, L⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_0_nil_cons kR R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_0_cons_cons nL kR L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_1_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_1_cons kR L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_2_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_2_cons kR L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_succ3_nil mL L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_succ3_cons mL kR L R

theorem segmented_step_sound (m : SegMode) (L R : List ℕ)
    (m' : SegMode) (L' R' : List ℕ)
    (h : stepMacroV m L R = some (m', L', R')) :
    (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R' := by
  cases m with
  | mAR =>
    change fuseAR L R = some (m', L', R') at h
    rcases L with _ | ⟨_ | nL, L⟩
    · exact raw_step_sound _ _ _ _ _ _ h
    · rcases R with _ | ⟨_ | kR, R⟩
      · exact raw_step_sound _ _ _ _ _ _ h
      · rcases R with _ | ⟨_ | kR2, R⟩
        · simp only [fuseAR, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact stepPlus_trans (step_mAR_0 (0 :: L) []) (step_mCR_cons_nil 0 (0 :: L))
        · rcases R with _ | ⟨kR3, R⟩
          · simp only [fuseAR, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            exact stepPlus_trans (step_mAR_0 (0 :: L) [0])
              (stepPlus_trans (step_mCR_0 (0 :: 0 :: L) []) (step_mCL_0_cons_nil 0 L))
          · simp only [fuseAR, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            exact stepPlus_trans (step_mAR_0 (0 :: L) (0 :: kR3 :: R))
              (stepPlus_trans (step_mCR_0 (0 :: 0 :: L) (kR3 :: R))
                (step_mCL_0_cons_cons 0 kR3 L R))
        · simp only [fuseAR, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact stepPlus_trans (step_mAR_0 (0 :: L) ((kR2 + 1) :: R))
            (step_mCR_cons_succ 0 kR2 (0 :: L) R)
      · exact raw_step_sound _ _ _ _ _ _ h
    · exact raw_step_sound _ _ _ _ _ _ h
  | mCL =>
    change fuseCL L R = some (m', L', R') at h
    rcases L with _ | ⟨_ | _ | _ | nL, _ | ⟨_ | nL2, L⟩⟩ <;>
      first
      | exact raw_step_sound _ _ _ _ _ _ h
      | (rcases R with _ | ⟨kR, R⟩
         · simp only [fuseCL, Option.some.injEq, Prod.mk.injEq] at h
           rcases h with ⟨rfl, rfl, rfl⟩
           exact stepPlus_trans (step_mCL_2_nil (0 :: L)) (step_mCR_cons_nil 0 (0 :: L))
         · simp only [fuseCL, Option.some.injEq, Prod.mk.injEq] at h
           rcases h with ⟨rfl, rfl, rfl⟩
           exact stepPlus_trans (step_mCL_2_cons kR (0 :: L) R)
             (step_mCR_cons_succ 0 (kR + 2) (0 :: L) R))
  | mD => exact raw_step_sound _ _ _ _ _ _ h
  | mER => exact raw_step_sound _ _ _ _ _ _ h
  | mCR => exact raw_step_sound _ _ _ _ _ _ h
  | mBR => exact raw_step_sound _ _ _ _ _ _ h
  | mAL => exact raw_step_sound _ _ _ _ _ _ h

/-- The fused step only halts where `stepMacro` halts. -/
theorem fuseAR_none (L R : List ℕ) (h : fuseAR L R = none) :
    stepMacro .mAR L R = none := by
  rcases L with _ | ⟨_ | nL, L⟩
  · exact h
  · rcases R with _ | ⟨_ | kR, R⟩
    · exact h
    · rcases R with _ | ⟨_ | kR2, R⟩
      · contradiction
      · rcases R with _ | ⟨kR3, R⟩
        · contradiction
        · contradiction
      · contradiction
    · exact h
  · exact h

theorem fuseCL_none (L R : List ℕ) (h : fuseCL L R = none) :
    stepMacro .mCL L R = none := by
  cases L with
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
            | zero => cases R <;> contradiction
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
    rcases R with _ | ⟨_ | _ | kR, R⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · rcases R with _ | ⟨_ | r2, R⟩
      · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · simp [stepMacroV, stepMacro] at h
      · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
  | mBR =>
    rcases R with _ | ⟨_ | kR, R⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
  | mAL =>
    rcases L with _ | ⟨_ | mL, L⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail 0 _ hv.1, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
  | mER =>
    rcases R with _ | ⟨_ | kR, R⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, validMode]
      rw [noAdjZero_cons_zero L hv.2]
      exact ⟨hv.1, rfl⟩
    · rcases R with _ | ⟨_ | r2, R⟩
      · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · simp [stepMacroV, stepMacro] at h
      · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, validMode]
      rw [noAdjZero_cons_zero L hv.2]
      exact ⟨hv.1, rfl⟩
  | mCR =>
    rcases L with _ | ⟨nL, L⟩ <;> rcases R with _ | ⟨_ | kR, R⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail nL L hv.1, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · simp [stepMacroV, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail nL L hv.1, rfl⟩
  | mAR =>
    change fuseAR L R = some (m', L', R') at h
    rcases L with _ | ⟨_ | nL, L⟩
    · rcases R with _ | ⟨_ | kR, R⟩
      · simp [fuseAR, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · simp [fuseAR, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · simp [fuseAR, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · rcases R with _ | ⟨_ | kR, R⟩
      · simp [fuseAR, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · rcases R with _ | ⟨_ | kR2, R⟩
        · simp [fuseAR] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
        · rcases R with _ | ⟨kR3, R⟩
          · simp [fuseAR] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail 0 L hv.1, rfl⟩
          · simp [fuseAR] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail 0 L hv.1, rfl⟩
        · simp [fuseAR] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · simp [fuseAR, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · rcases R with _ | ⟨_ | kR, R⟩
      · simp [fuseAR, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · simp [fuseAR, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · simp [fuseAR, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
  | mCL =>
    change fuseCL L R = some (m', L', R') at h
    rcases L with _ | ⟨_ | _ | _ | nL, L⟩
    · rcases R with _ | ⟨kR, R⟩
      · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rcases L with _ | ⟨nL2, L⟩
      · rcases R with _ | ⟨kR, R⟩
        · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
        · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rcases R with _ | ⟨kR, R⟩
        · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail nL2 L (noAdjZero_tail 0 (nL2 :: L) hv.1), rfl⟩
        · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail nL2 L (noAdjZero_tail 0 (nL2 :: L) hv.1), rfl⟩
    · rcases R with _ | ⟨kR, R⟩
      · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail 1 L hv.1, rfl⟩
      · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨noAdjZero_tail 1 L hv.1, rfl⟩
    · rcases L with _ | ⟨_ | nL2, L⟩
      · rcases R with _ | ⟨kR, R⟩
        · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
        · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · rcases R with _ | ⟨kR, R⟩
        · simp [fuseCL] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
        · simp [fuseCL] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · rcases R with _ | ⟨kR, R⟩
        · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
        · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
    · rcases R with _ | ⟨kR, R⟩
      · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩
      · simp [fuseCL, stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hv.1, rfl⟩

theorem stepOut_trans {cfg₁ cfg₂} (h12 : cfg₁ [target_tm]⊢⁺ cfg₂)
    (res : ∃ cfg', (cfg₂ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) :
    ∃ cfg', (cfg₁ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases res with ⟨cfg', h23, hout⟩
  exact ⟨cfg', stepPlus_trans h12 h23, hout⟩

theorem step_mER_zero_drain (L Rt : List ℕ) (hs : ValidSeg (.mER, L, 0 :: Rt)) :
    ∃ cfg', ((evalSegCfg .mER L (0 :: Rt)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction Rt generalizing L with
  | nil =>
    exact ⟨evalCfg (.mER, 1 :: L, []),
      segmented_step_sound .mER L [0] .mER (1 :: L) [] rfl,
      Or.inl ⟨(.mER, 1 :: L, []), stepMacroV_valid .mER L [0] .mER (1 :: L) [] hs rfl, rfl⟩⟩
  | cons d Rtt ih =>
    rcases d with _ | _ | kR
    · rcases step_mER_0_0_halts L Rtt with ⟨cfg_h, hplus, hhalt⟩
      exact ⟨cfg_h, hplus, Or.inr hhalt⟩
    · exact stepOut_trans
        (segmented_step_sound .mER L (0 :: 1 :: Rtt) .mER (1 :: L) (0 :: Rtt) rfl)
        (ih (1 :: L) (stepMacroV_valid .mER L (0 :: 1 :: Rtt) .mER (1 :: L) (0 :: Rtt) hs rfl))
    · exact ⟨evalCfg (.mER, 1 :: L, (kR + 1) :: Rtt),
        segmented_step_sound .mER L (0 :: (kR + 2) :: Rtt) .mER (1 :: L) ((kR + 1) :: Rtt) rfl,
        Or.inl ⟨(.mER, 1 :: L, (kR + 1) :: Rtt),
          stepMacroV_valid .mER L (0 :: (kR + 2) :: Rtt) .mER (1 :: L) ((kR + 1) :: Rtt) hs rfl, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, L, R⟩
  cases hm : m with
  | mER =>
    rw [hm] at hs
    rcases R with _ | ⟨_ | kR, Rt⟩
    · exact ⟨evalCfg (.mAR, 0 :: L, []),
        segmented_step_sound .mER L [] .mAR (0 :: L) [] rfl,
        Or.inl ⟨(.mAR, 0 :: L, []), stepMacroV_valid .mER L [] .mAR (0 :: L) [] hs rfl, rfl⟩⟩
    · exact step_mER_zero_drain L Rt hs
    · exact ⟨evalCfg (.mAR, 0 :: L, kR :: Rt),
        segmented_step_sound .mER L ((kR + 1) :: Rt) .mAR (0 :: L) (kR :: Rt) rfl,
        Or.inl ⟨(.mAR, 0 :: L, kR :: Rt),
          stepMacroV_valid .mER L ((kR + 1) :: Rt) .mAR (0 :: L) (kR :: Rt) hs rfl, rfl⟩⟩
  | _ =>
    rw [← hm]
    cases hsm : stepMacroV m L R with
    | some s' =>
      rcases s' with ⟨m', L', R'⟩
      exact ⟨evalCfg (m', L', R'), segmented_step_sound m L R m' L' R' hsm,
        Or.inl ⟨(m', L', R'), stepMacroV_valid m L R m' L' R' hs hsm, rfl⟩⟩
    | none =>
      rcases (stepMacro_none_iff m L R).mp (stepMacroV_none m L R hsm) with
        ⟨rfl, R', rfl⟩ | ⟨rfl, R', rfl⟩
      · rcases step_mD_1_0_halts L R' with ⟨cfg_h, hplus, hhalt⟩
        exact ⟨cfg_h, hplus, Or.inr hhalt⟩
      · rcases step_mER_0_0_halts L R' with ⟨cfg_h, hplus, hhalt⟩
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
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inr segsR_boundary_aligned)
    ⟨s₀, ⟨by decide, by decide⟩, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0REHHH
