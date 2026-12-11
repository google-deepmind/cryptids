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
# Busy Beaver Machine `1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RCHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 2, Stmt.write 1 Dir.right)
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
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1))

/-- Four head modes of `target_tm`. -/
inductive SegMode where
  | mCL
  | mDL
  | mDR
  | mER
deriving DecidableEq, Repr

/-- Left half-tape parameterized one-run word `1^(k+1) ++ [0]`. -/
@[simp]
def lWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | k + 1 => 1 :: lWord k

/-- Right half-tape one-run suffix `1^(o+1) ++ [0]`. -/
@[simp]
def oWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | o + 1 => 1 :: oWord o

/-- Right half-tape parameterized run-pair word `0^z ++ 1^(o+1) ++ [0]`. -/
@[simp]
def rWord : ℕ × ℕ → List (Fin 2)
  | (0, o) => oWord o
  | (z + 1, o) => 0 :: rWord (z, o)

@[simp]
def encLeft : List ℕ → zB
  | [] => default
  | k :: L => lWord k +> encLeft L

@[simp]
def encRight : List (ℕ × ℕ) → zB
  | [] => default
  | p :: R => rWord p +> encRight R

@[simp]
def bumpL : List ℕ → List ℕ
  | [] => [0]
  | k :: L => (k + 1) :: L

@[simp]
def push0R : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (z, o) :: R => (z + 1, o) :: R

@[simp]
def push1R : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (0, o) :: R => (0, o + 1) :: R
  | (z + 1, o) :: R => (0, 0) :: (z, o) :: R

abbrev SegState := SegMode × List ℕ × List (ℕ × ℕ)

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map lWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_lWord (L : List ℕ) :
    evalSegRegion (.finWord (L.map lWord)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons k rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (lWord k) (evalSegRegion (.finWord (rest.map lWord))) default

theorem evalSegRegion_rWord (R : List (ℕ × ℕ)) :
    evalSegRegion (.finWord (R.map rWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (rWord p) (evalSegRegion (.finWord (rest.map rWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List ℕ) (R : List (ℕ × ℕ)) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L :=
  evalSegRegion_lWord L

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List ℕ) (R : List (ℕ × ℕ)) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_rWord R

theorem noFactor_001_lWord (k : ℕ) (L : List ℕ)
    (hL : WordRunStack.NoFactor [0, 0, 1] (encLeft L)) :
    WordRunStack.NoFactor [0, 0, 1] (lWord k +> encLeft L) := by
  induction k with
  | zero =>
    simp only [lWord, ListBlank.append]
    refine WordRunStack.noFactor_cons_of_nth_ne _ _ _ ?_ 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
    cases L with
    | nil =>
      rw [encLeft, zero_cons_default]
      exact WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
    | cons k' L' =>
      refine WordRunStack.noFactor_cons_of_nth_ne _ _ _ hL 1 (by decide) ?_
      rw [WordRunStack.nth_cons_one]
      cases k' <;> simp only [encLeft, lWord, ListBlank.append, WordRunStack.nth_cons_zero] <;> decide
  | succ k ih =>
    simp only [lWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_encLeft : ∀ L : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encLeft L)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | k :: L => noFactor_001_lWord k L (noFactor_001_encLeft L)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 1]
    (fun ⟨_, L, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_001_encLeft L)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List ℕ → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{1}} (applyView (.id []) (encRight R))
  | .mDL, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id []) (encRight R))
  | .mDR, L, R => (applyView (.id []) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))
  | .mER, L, R => (applyView (.id []) (encLeft L)) {{3}}> (applyView (.id []) (encRight R))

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
  | mCL =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mDL =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mDR =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mER =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)

theorem segsR_boundary_aligned :
    ∀ s : SegState, ValidSeg s → ∃ q vL,
      (evalCfg s = ⟨some q, ⟨0, vL, evalSegmentedHalf (segsR s)⟩⟩) ∨
      (evalCfg s = vL <{{q}} (evalSegmentedHalf (segsR s))) ∨
      (evalCfg s = vL {{q}}> (evalSegmentedHalf (segsR s))) := by
  rintro ⟨m, L, R⟩ _
  rw [evalSegmentedHalf_segsR]
  cases m with
  | mCL => exact ⟨1, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩
  | mDL => exact ⟨2, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩
  | mDR => exact ⟨2, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mER => exact ⟨3, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩

theorem cons_one_encLeft (L : List ℕ) :
    ((1 : Fin 2) >> encLeft L) = encLeft (bumpL L) := by
  cases L with
  | nil => simp [encLeft, bumpL, lWord, ListBlank.append, zero_cons_default]
  | cons k L => rfl

theorem cons_zero_encRight (R : List (ℕ × ℕ)) :
    ((0 : Fin 2) >> encRight R) = encRight (push0R R) := by
  rcases R with _ | ⟨⟨z, o⟩, R⟩
  · simp [encRight, push0R, zero_cons_default]
  · simp [encRight, push0R, rWord, ListBlank.append]

theorem cons_one_encRight (R : List (ℕ × ℕ)) :
    ((1 : Fin 2) >> encRight R) = encRight (push1R R) := by
  rcases R with _ | ⟨⟨_ | z, o⟩, R⟩
  · simp [encRight, push1R, rWord, oWord, ListBlank.append, zero_cons_default]
  · simp [encRight, push1R, rWord, oWord, ListBlank.append]
  · simp [encRight, push1R, rWord, oWord, ListBlank.append]

@[simp]
def stepER : List ℕ → List (ℕ × ℕ) → Option SegState
  | L, [] => some (.mDL, bumpL (bumpL (bumpL L)), [(0, 0)])
  | L, (0, 0) :: R => some (.mDR, bumpL L, push0R R)
  | L, (0, o + 1) :: R => some (.mDR, bumpL L, (0, o) :: R)
  | L, (1, 0) :: R => some (.mDR, 0 :: bumpL L, R)
  | _, (1, _ + 1) :: _ => none
  | L, (2, 0) :: R => stepER (0 :: bumpL (bumpL L)) R
  | L, (2, 1) :: R => some (.mDL, 0 :: bumpL (bumpL L), push0R R)
  | L, (2, o + 2) :: R => some (.mDL, 0 :: bumpL (bumpL L), (0, o) :: R)
  | L, (3, 0) :: R => some (.mCL, bumpL (bumpL (bumpL (bumpL L))), push0R R)
  | L, (3, o + 1) :: R => some (.mCL, bumpL (bumpL (bumpL (bumpL L))), (0, o) :: R)
  | L, (z + 4, o) :: R => some (.mDL, bumpL (bumpL (bumpL L)), push1R ((z, o) :: R))

@[simp]
def stepMacro : SegMode → List ℕ → List (ℕ × ℕ) → Option SegState
  | .mCL, [], R => some (.mDL, [], push1R R)
  | .mCL, 0 :: L, R => some (.mCL, bumpL (bumpL L), R)
  | .mCL, 1 :: L, R => some (.mER, bumpL L, (0, 0) :: R)
  | .mCL, (k + 2) :: L, R => some (.mDL, k :: L, (0, 0) :: R)
  | .mDL, [], R => some (.mER, [0], R)
  | .mDL, [0], R => some (.mCL, [], push0R R)
  | .mDL, 0 :: k' :: L, R => some (.mDL, k' :: L, (0, 0) :: R)
  | .mDL, (k + 1) :: L, R => some (.mCL, k :: L, push0R R)
  | .mDR, L, [] => some (.mER, bumpL L, [])
  | .mDR, L, (0, 0) :: R => some (.mCL, L, push0R (push0R R))
  | .mDR, L, (0, o + 1) :: R => some (.mCL, L, (1, o) :: R)
  | .mDR, L, (z + 1, o) :: R => some (.mER, bumpL L, (z, o) :: R)
  | .mER, L, R => stepER L R

@[simp]
def s₀ : SegState := (.mDL, [0], [(0, 0)])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mDL [0] [(0, 0)] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, oWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mCL_nil (R : List (ℕ × ℕ)) :
    (evalSegCfg .mCL [] R) [target_tm]⊢⁺ evalSegCfg .mDL [] (push1R R) := by
  dsimp only [evalSegCfg, applyView]; rw [← cons_one_encRight]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mCL_0 (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mCL (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL (bumpL (bumpL L)) R := by
  dsimp only [evalSegCfg, applyView]; rw [← cons_one_encLeft, ← cons_one_encLeft]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mCL_1 (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mCL (1 :: L) R) [target_tm]⊢⁺ evalSegCfg .mER (bumpL L) ((0, 0) :: R) := by
  dsimp only [evalSegCfg, applyView]; rw [← cons_one_encLeft]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mCL_succ2 (k : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mCL ((k + 2) :: L) R) [target_tm]⊢⁺ evalSegCfg .mDL (k :: L) ((0, 0) :: R) := by
  dsimp only [evalSegCfg, applyView]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mDL_nil (R : List (ℕ × ℕ)) :
    (evalSegCfg .mDL [] R) [target_tm]⊢⁺ evalSegCfg .mER [0] R := by
  dsimp only [evalSegCfg, applyView]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mDL_0_nil (R : List (ℕ × ℕ)) :
    (evalSegCfg .mDL [0] R) [target_tm]⊢⁺ evalSegCfg .mCL [] (push0R R) := by
  dsimp only [evalSegCfg, applyView]; rw [← cons_zero_encRight]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mDL_0_cons (k' : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mDL (0 :: k' :: L) R) [target_tm]⊢⁺ evalSegCfg .mDL (k' :: L) ((0, 0) :: R) := by
  dsimp only [evalSegCfg, applyView]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mDL_succ (k : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mDL ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL (k :: L) (push0R R) := by
  dsimp only [evalSegCfg, applyView]; rw [← cons_zero_encRight]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mDR_nil (L : List ℕ) :
    (evalSegCfg .mDR L []) [target_tm]⊢⁺ evalSegCfg .mER (bumpL L) [] := by
  dsimp only [evalSegCfg, applyView]; rw [← cons_one_encLeft]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mDR_0_0 (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mDR L ((0, 0) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL L (push0R (push0R R)) := by
  dsimp only [evalSegCfg, applyView]; rw [← cons_zero_encRight, ← cons_zero_encRight]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mDR_0_succ (o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mDR L ((0, o + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL L ((1, o) :: R) := by
  dsimp only [evalSegCfg, applyView]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mDR_succ (z o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mDR L ((z + 1, o) :: R)) [target_tm]⊢⁺ evalSegCfg .mER (bumpL L) ((z, o) :: R) := by
  dsimp only [evalSegCfg, applyView]; rw [← cons_one_encLeft]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mER_nil (L : List ℕ) :
    (evalSegCfg .mER L []) [target_tm]⊢⁺ evalSegCfg .mDL (bumpL (bumpL (bumpL L))) [(0, 0)] := by
  dsimp only [evalSegCfg, applyView]; rw [← cons_one_encLeft, ← cons_one_encLeft, ← cons_one_encLeft]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mER_0_0 (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mER L ((0, 0) :: R)) [target_tm]⊢⁺ evalSegCfg .mDR (bumpL L) (push0R R) := by
  dsimp only [evalSegCfg, applyView]; rw [← cons_one_encLeft, ← cons_zero_encRight]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mER_0_succ (o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mER L ((0, o + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mDR (bumpL L) ((0, o) :: R) := by
  dsimp only [evalSegCfg, applyView]; rw [← cons_one_encLeft]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mER_1_0 (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mER L ((1, 0) :: R)) [target_tm]⊢⁺ evalSegCfg .mDR (0 :: bumpL L) R := by
  dsimp only [evalSegCfg, applyView]
  simp only [encLeft, lWord, ListBlank.append]
  rw [← cons_one_encLeft]
  simp only [encRight, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mER_2_0 (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mER L ((2, 0) :: R)) [target_tm]⊢⁺ evalSegCfg .mER (0 :: bumpL (bumpL L)) R := by
  dsimp only [evalSegCfg, applyView]
  simp only [encLeft, lWord, ListBlank.append]
  rw [← cons_one_encLeft, ← cons_one_encLeft]
  simp only [encRight, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mER_2_1 (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mER L ((2, 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mDL (0 :: bumpL (bumpL L)) (push0R R) := by
  dsimp only [evalSegCfg, applyView]
  simp only [encLeft, lWord, ListBlank.append]
  rw [← cons_one_encLeft, ← cons_one_encLeft, ← cons_zero_encRight]
  simp only [encRight, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mER_2_succ2 (o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mER L ((2, o + 2) :: R)) [target_tm]⊢⁺ evalSegCfg .mDL (0 :: bumpL (bumpL L)) ((0, o) :: R) := by
  dsimp only [evalSegCfg, applyView]
  simp only [encLeft, lWord, ListBlank.append]
  rw [← cons_one_encLeft, ← cons_one_encLeft]
  simp only [encRight, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mER_3_0 (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mER L ((3, 0) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (bumpL (bumpL (bumpL (bumpL L)))) (push0R R) := by
  dsimp only [evalSegCfg, applyView]
  rw [← cons_one_encLeft, ← cons_one_encLeft, ← cons_one_encLeft, ← cons_one_encLeft, ← cons_zero_encRight]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mER_3_succ (o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mER L ((3, o + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (bumpL (bumpL (bumpL (bumpL L)))) ((0, o) :: R) := by
  dsimp only [evalSegCfg, applyView]
  rw [← cons_one_encLeft, ← cons_one_encLeft, ← cons_one_encLeft, ← cons_one_encLeft]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mER_succ4 (z o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mER L ((z + 4, o) :: R)) [target_tm]⊢⁺
      evalSegCfg .mDL (bumpL (bumpL (bumpL L))) (push1R ((z, o) :: R)) := by
  dsimp only [evalSegCfg, applyView]
  rw [← cons_one_encLeft, ← cons_one_encLeft, ← cons_one_encLeft, ← cons_one_encRight]
  simp only [encLeft, encRight, lWord, rWord, oWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mER_1_succ_halts (o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) :
    ∃ cfg_h, ((evalSegCfg .mER L ((1, o + 1) :: R)) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mER L ((1, o + 1) :: R)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (1 : Fin 2) >> encLeft L) {{5}}> (oWord o +> encRight R)) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, oWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  cases o <;> simp [oWord, ListBlank.append, step, target_tm, Turing.ListBlank.head_cons]

theorem stepER_some_sound (L : List ℕ) (R : List (ℕ × ℕ)) (s' : SegState)
    (h : stepER L R = some s') :
    (evalSegCfg .mER L R) [target_tm]⊢⁺ evalCfg s' := by
  induction R generalizing L with
  | nil =>
    simp [stepER] at h; rcases h with ⟨rfl, rfl, rfl⟩
    exact step_mER_nil L
  | cons p R ih =>
    rcases p with ⟨_ | _ | _ | _ | z, o⟩
    · cases o with
      | zero => simp [stepER] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mER_0_0 L R
      | succ o => simp [stepER] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mER_0_succ o L R
    · cases o with
      | zero => simp [stepER] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mER_1_0 L R
      | succ o => simp [stepER] at h
    · rcases o with _ | _ | o
      · simp only [stepER] at h
        exact stepPlus_trans (step_mER_2_0 L R) (ih (0 :: bumpL (bumpL L)) h)
      · simp [stepER] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mER_2_1 L R
      · simp [stepER] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mER_2_succ2 o L R
    · cases o with
      | zero => simp [stepER] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mER_3_0 L R
      | succ o => simp [stepER] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mER_3_succ o L R
    · simp [stepER] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mER_succ4 z o L R

theorem stepER_none_halts (L : List ℕ) (R : List (ℕ × ℕ))
    (h : stepER L R = none) :
    ∃ cfg_h, ((evalSegCfg .mER L R) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone := by
  induction R generalizing L with
  | nil => simp [stepER] at h
  | cons p R ih =>
    rcases p with ⟨_ | _ | _ | _ | z, o⟩
    · cases o <;> simp [stepER] at h
    · cases o with
      | zero => simp [stepER] at h
      | succ o => exact step_mER_1_succ_halts o L R
    · rcases o with _ | _ | o
      · simp only [stepER] at h
        rcases ih (0 :: bumpL (bumpL L)) h with ⟨cfg_h, hplus, hhalt⟩
        exact ⟨cfg_h, stepPlus_trans (step_mER_2_0 L R) hplus, hhalt⟩
      · simp [stepER] at h
      · simp [stepER] at h
    · cases o <;> simp [stepER] at h
    · simp [stepER] at h

theorem segmented_step_sound (m : SegMode) (L : List ℕ) (R : List (ℕ × ℕ))
    (m' : SegMode) (L' : List ℕ) (R' : List (ℕ × ℕ))
    (h : stepMacro m L R = some (m', L', R')) :
    (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R' := by
  cases m with
  | mCL =>
    rcases L with _ | ⟨_ | _ | k, L⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_0 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_1 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_succ2 k L R
  | mDL =>
    rcases L with _ | ⟨_ | k, L⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDL_nil R
    · rcases L with _ | ⟨k', L⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDL_0_nil R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDL_0_cons k' L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDL_succ k L R
  | mDR =>
    rcases R with _ | ⟨⟨_ | z, _ | o⟩, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDR_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDR_0_0 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDR_0_succ o L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDR_succ z 0 L R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDR_succ z (o + 1) L R
  | mER =>
    simp only [stepMacro] at h
    exact stepER_some_sound L R (m', L', R') h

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
    cases m with
    | mCL => rcases L with _ | ⟨_ | _ | k, L⟩ <;> simp [stepMacro] at hsm
    | mDL => rcases L with _ | ⟨_ | k, _ | ⟨k', L⟩⟩ <;> simp [stepMacro] at hsm
    | mDR => rcases R with _ | ⟨⟨_ | z, _ | o⟩, R⟩ <;> simp [stepMacro] at hsm
    | mER =>
      simp only [stepMacro] at hsm
      rcases stepER_none_halts L R hsm with ⟨cfg_h, hplus, hhalt⟩
      exact ⟨cfg_h, hplus, Or.inr hhalt⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState
    SegMode
    ValidSeg
    modeOf
    segsL
    segsR
    evalCfg
    ⟨[.mCL, .mDL, .mDR, .mER], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inr segsR_boundary_aligned)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RCHHH
