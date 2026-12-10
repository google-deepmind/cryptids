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
# Busy Beaver Machine `1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LA_0RCHHH_1RD0LE_0LC0RE_1RF0RB_1LA1RD

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => none
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 3, Stmt.write 1 Dir.right)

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
local macro "execute" : tactic => `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1))

/-- Three zero-separator widths `{1, 2, 3}` for left half-tape runs. -/
inductive Sep3 where
  | s0
  | s1
  | s2
deriving DecidableEq, Repr

/-- Four reachable directional head modes of `target_tm`. -/
inductive SegMode where
  | mAL
  | mCR0
  | mCR000
  | mFR10
deriving DecidableEq, Repr

/-- Left half-tape word `1^(d+1) ++ 0^(1+b)` (`b ∈ {0, 1, 2}`), forbidding `[0, 0, 0, 0, 1]`. -/
@[simp]
def lWord : ℕ × Sep3 → List (Fin 2)
  | (0, .s0) => [1, 0]
  | (0, .s1) => [1, 0, 0]
  | (0, .s2) => [1, 0, 0, 0]
  | (d + 1, b) => 1 :: lWord (d, b)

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
def encLeft : List (ℕ × Sep3) → zB
  | [] => default
  | p :: L => lWord p +> encLeft L

@[simp]
def encRight : List (ℕ × ℕ) → zB
  | [] => default
  | p :: R => rWord p +> encRight R

@[simp]
def bumpL : List (ℕ × Sep3) → List (ℕ × Sep3)
  | [] => [(0, .s0)]
  | (d, b) :: L => (d + 1, b) :: L

@[simp]
def push100L : List (ℕ × Sep3) → List (ℕ × Sep3)
  | [] => [(0, .s0)]
  | p :: L => (0, .s1) :: p :: L

@[simp]
def push1000L : List (ℕ × Sep3) → List (ℕ × Sep3)
  | [] => [(0, .s0)]
  | p :: L => (0, .s2) :: p :: L

@[simp]
def push0R : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (z, o) :: R => (z + 1, o) :: R

@[simp]
def push1R : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (0, o) :: R => (0, o + 1) :: R
  | (z + 1, o) :: R => (0, 0) :: (z, o) :: R

@[simp]
def push0RN : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, R => R
  | d + 1, R => push0RN d (push0R R)

/-- Full-run compaction of `(0, 1)` frames (`[1, 1, 0]`) into `(1, .s0)` left frames in `.mFR10`. -/
@[simp]
def peel01 : List (ℕ × ℕ) → List (ℕ × Sep3) → List (ℕ × Sep3) × List (ℕ × ℕ)
  | (0, 1) :: Rt, L => peel01 Rt ((1, .s0) :: L)
  | R, L => (L, R)

abbrev SegState := SegMode × List (ℕ × Sep3) × List (ℕ × ℕ)

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def isSep0 : Sep3 → Bool
  | .s0 => true
  | _ => false

@[simp]
def lead1s0Or2 : List (ℕ × Sep3) → Bool
  | [] => false
  | (0, _) :: _ => false
  | (1, .s0) :: Lt => lead1s0Or2 Lt
  | (1, _) :: _ => false
  | (2, _) :: _ => true
  | (_ + 3, _) :: _ => false

@[simp]
def lead1s0Before2 : List (ℕ × Sep3) → Bool
  | (1, .s0) :: Lt => lead1s0Or2 Lt
  | _ => false

@[simp]
def lTail22 : List (ℕ × Sep3) → Bool
  | [] => true
  | (d, b) :: Lt => decide (d ≤ 2) && (isSep0 b || !lead1s0Or2 Lt) && lTail22 Lt

@[simp]
def allZLe2 : List (ℕ × ℕ) → Bool
  | [] => true
  | (z, _) :: Rt => decide (z ≤ 2) && allZLe2 Rt

def rBounded4 : List (ℕ × ℕ) → Bool
  | [] => true
  | (z, _) :: Rt => decide (z ≤ 4) && allZLe2 Rt

def lHeadLe1Ok : List (ℕ × Sep3) → Bool
  | [] => true
  | (d, b) :: Lt =>
    decide (d ≤ 1) && lTail22 Lt && (isSep0 b || !lead1s0Or2 Lt) && !lead1s0Before2 ((d, b) :: Lt)

def lALOk : List (ℕ × Sep3) → Bool
  | [] => true
  | (d0, b0) :: Lt =>
    decide (d0 ≤ 4) && lTail22 Lt && (isSep0 b0 || !lead1s0Or2 Lt) &&
      !lead1s0Before2 ((d0, b0) :: Lt)

@[simp]
def validSegB : SegMode → List (ℕ × Sep3) → List (ℕ × ℕ) → Bool
  | .mAL, L, R =>
    match R with
    | [] => false
    | (z0, _) :: Rt => decide (z0 = 0) && allZLe2 Rt && lALOk L
  | .mCR0, L, R =>
    rBounded4 R &&
    match L with
    | [] => true
    | (d0, b0) :: Lt =>
      lTail22 Lt && (isSep0 b0 || !lead1s0Or2 Lt) &&
      (if d0 = 3 then
        match R with
        | [] => false
        | (z0, _) :: _ => decide (z0 ≠ 1)
      else
        decide (d0 ≤ 2) && !(decide (d0 = 0) && isSep0 b0 && lead1s0Or2 Lt))
  | .mCR000, L, R => rBounded4 R && lHeadLe1Ok L
  | .mFR10, L, R => allZLe2 R && lHeadLe1Ok L

@[simp]
def ValidSeg (s : SegState) : Prop :=
  validSegB s.1 s.2.1 s.2.2 = true

@[simp]
def segsL : SegState → List (SegRegionKind (Fin 2))
  | (.mFR10, L, _) => [.gadget [1, 0], .finWord (L.map lWord)]
  | (_, L, _) => [.finWord (L.map lWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

theorem evalSegRegion_lWord (L : List (ℕ × Sep3)) :
    evalSegRegion (.finWord (L.map lWord)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact listblank_append_right_assoc (lWord p) (evalSegRegion (.finWord (rest.map lWord))) default

theorem evalSegRegion_rWord (R : List (ℕ × ℕ)) :
    evalSegRegion (.finWord (R.map rWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact listblank_append_right_assoc (rWord p) (evalSegRegion (.finWord (rest.map rWord))) default

theorem evalSegmentedHalf_segsL_mFR10 (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) :
    evalSegmentedHalf (segsL (.mFR10, L, R)) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := by
  simp only [segsL, evalSegmentedHalf, evalSegRegion, evalSegRegion_lWord, ListBlank.append]

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_rWord R

-- 1. Left Nowhere-Dense Proof (`NoFactor [0, 0, 0, 0, 1]`)

theorem encLeft_nth_zero (p : ℕ × Sep3) (L : List (ℕ × Sep3)) :
    (encLeft (p :: L)).nth 0 = 1 := by
  rcases p with ⟨_ | d, _ | _ | _⟩ <;>
    simp only [encLeft, lWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_00001_lWord_nil (d : ℕ) (b : Sep3) :
    WordRunStack.NoFactor [0, 0, 0, 0, 1] (lWord (d, b) +> (default : zB)) := by
  have hd : WordRunStack.NoFactor [0, 0, 0, 0, 1] (default : zB) :=
    WordRunStack.noFactor_default [0, 0, 0, 0, 1] 4 (by decide) (by decide)
  induction d with
  | zero =>
    cases b <;> (
      simp only [lWord, ListBlank.append, zero_cons_default]
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (1 : Fin 2) default hd 0
        (by decide) (by rw [WordRunStack.nth_cons_zero]; decide))
  | succ d ih =>
    simp only [lWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_00001_lWord_cons (d : ℕ) (b : Sep3) (t : zB) (ht0 : t.nth 0 = 1)
    (ht : WordRunStack.NoFactor [0, 0, 0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 0, 0, 1] (lWord (d, b) +> t) := by
  induction d with
  | zero =>
    cases b with
    | s0 =>
      simp only [lWord, ListBlank.append]
      have h0 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (1 : Fin 2) _ h0 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    | s1 =>
      simp only [lWord, ListBlank.append]
      have h0 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
      have h00 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (0 : Fin 2) _ h0 2 (by decide)
          (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, ht0]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (1 : Fin 2) _ h00 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    | s2 =>
      simp only [lWord, ListBlank.append]
      have h0 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
      have h00 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (0 : Fin 2) _ h0 2 (by decide)
          (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, ht0]; decide)
      have h000 : WordRunStack.NoFactor [0, 0, 0, 0, 1]
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (0 : Fin 2) _ h00 3 (by decide)
          (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
                WordRunStack.nth_cons_succ, ht0]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (1 : Fin 2) _ h000 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ d ih =>
    simp only [lWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_00001_encLeft :
    ∀ L : List (ℕ × Sep3), WordRunStack.NoFactor [0, 0, 0, 0, 1] (encLeft L)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 0, 1] 4 (by decide) (by decide)
  | [(d, b)] => noFactor_00001_lWord_nil d b
  | (d, b) :: p :: L =>
    noFactor_00001_lWord_cons d b (encLeft (p :: L)) (encLeft_nth_zero p L)
      (noFactor_00001_encLeft (p :: L))

theorem cons_10_encLeft (L : List (ℕ × Sep3)) :
    ((1 : Fin 2) >> (0 : Fin 2) >> encLeft L) = encLeft ((0, .s0) :: L) := by
  simp [encLeft, lWord, ListBlank.append]

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 0, 1]
    (fun ⟨m, L, R⟩ _ => by
      cases m with
      | mFR10 =>
        rw [evalSegmentedHalf_segsL_mFR10, cons_10_encLeft]
        exact noFactor_00001_encLeft ((0, .s0) :: L)
      | mAL =>
        change WordRunStack.NoFactor [0, 0, 0, 0, 1]
          (evalSegRegion (.finWord (L.map lWord)) +> default)
        rw [evalSegRegion_lWord]; exact noFactor_00001_encLeft L
      | mCR0 =>
        change WordRunStack.NoFactor [0, 0, 0, 0, 1]
          (evalSegRegion (.finWord (L.map lWord)) +> default)
        rw [evalSegRegion_lWord]; exact noFactor_00001_encLeft L
      | mCR000 =>
        change WordRunStack.NoFactor [0, 0, 0, 0, 1]
          (evalSegRegion (.finWord (L.map lWord)) +> default)
        rw [evalSegRegion_lWord]; exact noFactor_00001_encLeft L)

-- 2. Right Nowhere-Dense Proof (`NoFactor [0, 0, 0, 0, 0, 1]`)

theorem oWord_nth_zero (o : ℕ) (t : zB) : (oWord o +> t).nth 0 = 1 := by
  cases o <;> simp only [oWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_000001_zero_cons_encRight (Rt : List (ℕ × ℕ)) (hRt : allZLe2 Rt = true)
    (ht : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (encRight Rt)) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] ((0 : Fin 2) >> encRight Rt) := by
  rcases Rt with _ | ⟨⟨_ | _ | _ | z1, o1⟩, Rt2⟩
  · simpa only [encRight, zero_cons_default] using
      WordRunStack.noFactor_default [0, 0, 0, 0, 0, 1] 5 (by decide) (by decide)
  · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1] (0 : Fin 2) _ ht 1 (by decide)
      (by simp only [WordRunStack.nth_cons_succ, encRight, rWord, ListBlank.append, oWord_nth_zero]; decide)
  · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1] (0 : Fin 2) _ ht 2 (by decide)
      (by simp only [WordRunStack.nth_cons_succ, encRight, rWord, ListBlank.append, oWord_nth_zero]; decide)
  · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1] (0 : Fin 2) _ ht 3 (by decide)
      (by simp only [WordRunStack.nth_cons_succ, encRight, rWord, ListBlank.append, oWord_nth_zero]; decide)
  · simp [allZLe2] at hRt

theorem noFactor_000001_oWord (o : ℕ) (Rt : List (ℕ × ℕ)) (hRt : allZLe2 Rt = true)
    (ht : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (encRight Rt)) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (oWord o +> encRight Rt) := by
  induction o with
  | zero =>
    simp only [oWord, ListBlank.append]
    have h0 := noFactor_000001_zero_cons_encRight Rt hRt ht
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1] (1 : Fin 2) _ h0 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ o ih =>
    simp only [oWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_000001_rWord_le4 (z o : ℕ) (t : zB) (hz : z ≤ 4)
    (ho : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (oWord o +> t)) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (rWord (z, o) +> t) := by
  have h1 : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (rWord (1, o) +> t) := by
    simp only [rWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1] (0 : Fin 2) _ ho 1 (by decide)
      (by rw [WordRunStack.nth_cons_succ, oWord_nth_zero]; decide)
  have h2 : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (rWord (2, o) +> t) := by
    simp only [rWord, ListBlank.append] at h1 ⊢
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1] (0 : Fin 2) _ h1 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, oWord_nth_zero]; decide)
  have h3 : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (rWord (3, o) +> t) := by
    simp only [rWord, ListBlank.append] at h2 ⊢
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1] (0 : Fin 2) _ h2 3 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
              WordRunStack.nth_cons_succ, oWord_nth_zero]; decide)
  have h4 : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (rWord (4, o) +> t) := by
    simp only [rWord, ListBlank.append] at h3 ⊢
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1] (0 : Fin 2) _ h3 4 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
              WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, oWord_nth_zero]; decide)
  rcases z with _ | _ | _ | _ | _ | z
  · simpa only [rWord] using ho
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · omega

theorem noFactor_000001_allZLe2 :
    ∀ Rt : List (ℕ × ℕ), allZLe2 Rt = true →
      WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (encRight Rt)
  | [], _ => WordRunStack.noFactor_default [0, 0, 0, 0, 0, 1] 5 (by decide) (by decide)
  | (z, o) :: Rt, h => by
    simp only [allZLe2, Bool.and_eq_true, decide_eq_true_eq] at h
    exact noFactor_000001_rWord_le4 z o (encRight Rt) (by omega)
      (noFactor_000001_oWord o Rt h.2 (noFactor_000001_allZLe2 Rt h.2))

theorem validSeg_rBounded4 (s : SegState) (hV : ValidSeg s) : rBounded4 s.2.2 = true := by
  rcases s with ⟨_ | _ | _ | _, L, R⟩
  · rcases R with _ | ⟨⟨z0, o0⟩, Rt⟩
    · simp [ValidSeg, validSegB] at hV
    · simp only [ValidSeg, validSegB, Bool.and_eq_true, decide_eq_true_eq] at hV
      rcases hV with ⟨⟨rfl, hRt⟩, _⟩
      simp [rBounded4, hRt]
  · simp only [ValidSeg, validSegB, Bool.and_eq_true] at hV; exact hV.1
  · simp only [ValidSeg, validSegB, Bool.and_eq_true] at hV; exact hV.1
  · rcases R with _ | ⟨⟨z0, o0⟩, Rt⟩
    · rfl
    · simp only [ValidSeg, validSegB, allZLe2, Bool.and_eq_true, decide_eq_true_eq] at hV
      rcases hV with ⟨⟨hz0, hRt⟩, _⟩
      simp [rBounded4, hRt]; omega

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 0, 0, 0, 1]
    (fun s hV => by
      have hB := validSeg_rBounded4 s hV
      rcases s with ⟨m, L, R⟩
      rw [evalSegmentedHalf_segsR]
      rcases R with _ | ⟨⟨z0, o0⟩, Rt⟩
      · exact WordRunStack.noFactor_default [0, 0, 0, 0, 0, 1] 5 (by decide) (by decide)
      · simp only [rBounded4, Bool.and_eq_true, decide_eq_true_eq] at hB
        exact noFactor_000001_rWord_le4 z0 o0 (encRight Rt) hB.1
          (noFactor_000001_oWord o0 Rt hB.2 (noFactor_000001_allZLe2 Rt hB.2)))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  rcases s with ⟨_ | _ | _ | _, L, R⟩ <;> simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List (ℕ × Sep3) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .mAL, L, R => (applyView (.id []) (encLeft L)) <{{0}} (applyView (.id []) (encRight R))
  | .mCR0, L, R => (applyView (.id [0]) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))
  | .mCR000, L, R => (applyView (.id [0, 0, 0]) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))
  | .mFR10, L, R => (applyView (.id [1, 0]) (encLeft L)) {{5}}> (applyView (.id []) (encRight R))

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
  | mAL =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    change _ ∨ (evalSegCfg .mAL L R = (applyView (.id []) (evalSegRegion (.finWord (L.map lWord)) +> default))
      <{{0}} (applyView (.id []) (evalSegmentedHalf (segsR (.mAL, L, R))))) ∨ _
    rw [evalSegRegion_lWord, evalSegmentedHalf_segsR]; exact Or.inr (Or.inl rfl)
  | mCR0 =>
    refine ⟨2, .id [0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    change _ ∨ _ ∨ (evalSegCfg .mCR0 L R = (applyView (.id [0]) (evalSegRegion (.finWord (L.map lWord)) +> default))
      {{2}}> (applyView (.id []) (evalSegmentedHalf (segsR (.mCR0, L, R)))))
    rw [evalSegRegion_lWord, evalSegmentedHalf_segsR]; exact Or.inr (Or.inr rfl)
  | mCR000 =>
    refine ⟨2, .id [0, 0, 0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    change _ ∨ _ ∨ (evalSegCfg .mCR000 L R = (applyView (.id [0, 0, 0]) (evalSegRegion (.finWord (L.map lWord)) +> default))
      {{2}}> (applyView (.id []) (evalSegmentedHalf (segsR (.mCR000, L, R)))))
    rw [evalSegRegion_lWord, evalSegmentedHalf_segsR]; exact Or.inr (Or.inr rfl)
  | mFR10 =>
    refine ⟨5, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL_mFR10, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)

theorem cons_one_encLeft (L : List (ℕ × Sep3)) :
    ((1 : Fin 2) >> encLeft L) = encLeft (bumpL L) := by
  rcases L with _ | ⟨⟨_ | d, b⟩, L⟩
  · simp [bumpL, encLeft, lWord, ListBlank.append, zero_cons_default]
  · cases b <;> simp [bumpL, encLeft, lWord, ListBlank.append]
  · simp [bumpL, encLeft, lWord, ListBlank.append]

theorem cons_110_encLeft (L : List (ℕ × Sep3)) :
    ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L) = encLeft ((1, .s0) :: L) := by
  simp [encLeft, lWord, ListBlank.append]

theorem cons_100_encLeft (L : List (ℕ × Sep3)) :
    ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L) = encLeft (push100L L) := by
  rcases L with _ | ⟨p, L⟩
  · simp [push100L, encLeft, lWord, ListBlank.append, zero_cons_default]
  · simp [push100L, encLeft, lWord, ListBlank.append]

theorem cons_1000_encLeft (L : List (ℕ × Sep3)) :
    ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L) =
      encLeft (push1000L L) := by
  rcases L with _ | ⟨p, L⟩
  · simp [push1000L, encLeft, lWord, ListBlank.append, zero_cons_default]
  · simp [push1000L, encLeft, lWord, ListBlank.append]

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

/-- Shared right-moving state-`B` dispatch, halting on `(0, o) :: R` at `(1, 1)`. -/
@[simp]
def stepB (mC : SegMode) (L : List (ℕ × Sep3)) : List (ℕ × ℕ) → Option SegState
  | [] => some (mC, L, [])
  | (0, _) :: _ => none
  | (z + 1, o) :: R => some (mC, L, (z, o) :: R)

@[simp]
def stepCCommon (L₁ L₂ : List (ℕ × Sep3)) : List (ℕ × ℕ) → Option SegState
  | [] => some (.mAL, L₁, [(0, 0)])
  | (0, o) :: R => some (.mAL, L₁, (0, o) :: R)
  | (1, 0) :: R => some (.mFR10, L₂, R)
  | (1, 1) :: R => some (.mCR000, L₂, R)
  | (1, _ + 2) :: _ => none
  | (z + 2, o) :: R => some (.mAL, L₁, (0, 0) :: (z, o) :: R)

@[simp]
def stepMacro : SegMode → List (ℕ × Sep3) → List (ℕ × ℕ) → Option SegState
  | .mAL, [], R => stepB .mCR0 [(0, .s0)] R
  | .mAL, (d, .s0) :: L, R => stepB .mCR0 (bumpL L) (push0RN (d + 1) R)
  | .mAL, (d, .s1) :: L, R => stepB .mCR0 ((0, .s0) :: L) (push0RN (d + 1) R)
  | .mAL, (d, .s2) :: L, R => stepB .mCR0 (push100L L) (push0RN (d + 1) R)
  | .mCR0, L, R => stepCCommon (bumpL L) ((0, .s0) :: L) R
  | .mCR000, L, R => stepCCommon (push100L L) (push1000L L) R
  | .mFR10, L, [] => some (.mAL, (0, .s0) :: L, [(0, 0)])
  | .mFR10, L, (0, 0) :: R => some (.mCR000, L, push0R R)
  | .mFR10, L, (0, 1) :: R => some (.mFR10, (peel01 R ((1, .s0) :: L)).1, (peel01 R ((1, .s0) :: L)).2)
  | .mFR10, L, (0, 2) :: R => stepB .mCR000 ((1, .s0) :: L) (push0R R)
  | .mFR10, _, (0, _ + 3) :: _ => none
  | .mFR10, L, (z + 1, o) :: R => some (.mAL, (0, .s0) :: L, push1R ((z, o) :: R))

@[simp]
def s₀ : SegState := (.mCR0, [(0, .s0)], [])

theorem valid_s₀ : ValidSeg s₀ := rfl

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalCfg, s₀, evalSegCfg, applyView, encLeft, encRight, lWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_B_some (pfx : List (Fin 2)) (mC : SegMode) (L : List (ℕ × Sep3))
    (hm : ∀ R', evalSegCfg mC L R' = (applyView (.id (0 :: pfx)) (encLeft L)) {{2}}> encRight R')
    (R : List (ℕ × ℕ)) (m' : SegMode) (L' : List (ℕ × Sep3)) (R' : List (ℕ × ℕ))
    (h : stepB mC L R = some (m', L', R')) :
    ((applyView (.id pfx) (encLeft L)) {{1}}> encRight R) [target_tm]⊢⁺ evalSegCfg m' L' R' := by
  rcases R with _ | ⟨⟨_ | z, o⟩, R⟩
  · simp only [stepB, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
    rw [hm]; dsimp only [applyView, ListBlank.append]
    simp only [encRight, ListBlank.append, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
    execute
  · simp [stepB] at h
  · simp only [stepB, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
    rw [hm]; dsimp only [applyView, ListBlank.append]
    cases o <;> (
      simp only [encRight, rWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute)

theorem step_B_none (tL : zB) (mC : SegMode) (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ))
    (h : stepB mC L R = none) :
    (step target_tm (tL {{1}}> encRight R)).isNone := by
  rcases R with _ | ⟨⟨_ | z, _ | o⟩, R⟩ <;>
    simp [stepB, step, target_tm, encRight, rWord, oWord, ListBlank.append,
      Turing.ListBlank.head_cons] at h ⊢

theorem step_AL_nil (R : List (ℕ × ℕ)) :
    (evalSegCfg .mAL [] R) [target_tm]⊢⁺
      ((applyView (.id []) (encLeft [(0, .s0)])) {{1}}> encRight R) := by
  dsimp only [evalSegCfg, applyView]
  simp only [encLeft, lWord, ListBlank.append, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_AL_0_s0 (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mAL ((0, .s0) :: L) R) [target_tm]⊢⁺
      ((applyView (.id []) (encLeft (bumpL L))) {{1}}> encRight (push0R R)) := by
  dsimp only [evalSegCfg, applyView]; rw [← cons_one_encLeft, ← cons_zero_encRight]
  simp only [encLeft, lWord, ListBlank.append, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_AL_0_s1 (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mAL ((0, .s1) :: L) R) [target_tm]⊢⁺
      ((applyView (.id []) (encLeft ((0, .s0) :: L))) {{1}}> encRight (push0R R)) := by
  dsimp only [evalSegCfg, applyView]; rw [← cons_10_encLeft, ← cons_zero_encRight]
  simp only [encLeft, lWord, ListBlank.append, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_AL_0_s2 (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mAL ((0, .s2) :: L) R) [target_tm]⊢⁺
      ((applyView (.id []) (encLeft (push100L L))) {{1}}> encRight (push0R R)) := by
  dsimp only [evalSegCfg, applyView]; rw [← cons_100_encLeft, ← cons_zero_encRight]
  simp only [encLeft, lWord, ListBlank.append, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_AL_succ (d : ℕ) (b : Sep3) (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mAL ((d + 1, b) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mAL ((d, b) :: L) (push0R R) := by
  cases b <;> (
    dsimp only [evalSegCfg, applyView]; rw [← cons_zero_encRight]
    simp only [encLeft, lWord, ListBlank.append, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
    execute)

theorem step_AL_sweep_s0 (d : ℕ) (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mAL ((d, .s0) :: L) R) [target_tm]⊢⁺
      ((applyView (.id []) (encLeft (bumpL L))) {{1}}> encRight (push0RN (d + 1) R)) := by
  induction d generalizing R with
  | zero => exact step_AL_0_s0 L R
  | succ d ih => exact stepPlus_trans (step_AL_succ d .s0 L R) (ih (push0R R))

theorem step_AL_sweep_s1 (d : ℕ) (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mAL ((d, .s1) :: L) R) [target_tm]⊢⁺
      ((applyView (.id []) (encLeft ((0, .s0) :: L))) {{1}}> encRight (push0RN (d + 1) R)) := by
  induction d generalizing R with
  | zero => exact step_AL_0_s1 L R
  | succ d ih => exact stepPlus_trans (step_AL_succ d .s1 L R) (ih (push0R R))

theorem step_AL_sweep_s2 (d : ℕ) (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mAL ((d, .s2) :: L) R) [target_tm]⊢⁺
      ((applyView (.id []) (encLeft (push100L L))) {{1}}> encRight (push0RN (d + 1) R)) := by
  induction d generalizing R with
  | zero => exact step_AL_0_s2 L R
  | succ d ih => exact stepPlus_trans (step_AL_succ d .s2 L R) (ih (push0R R))

theorem step_CCommon_some (tL : zB) (L₁ L₂ : List (ℕ × Sep3))
    (h1 : ((1 : Fin 2) >> tL) = encLeft L₁)
    (h10 : ((1 : Fin 2) >> (0 : Fin 2) >> tL) = encLeft L₂)
    (R : List (ℕ × ℕ)) (m' : SegMode) (L' : List (ℕ × Sep3)) (R' : List (ℕ × ℕ))
    (h : stepCCommon L₁ L₂ R = some (m', L', R')) :
    (((0 : Fin 2) >> tL) {{2}}> encRight R) [target_tm]⊢⁺ evalSegCfg m' L' R' := by
  rcases R with _ | ⟨⟨_ | _ | z, _ | _ | o⟩, R⟩
  · simp only [stepCCommon, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
    dsimp only [evalSegCfg, applyView, ListBlank.append]; rw [← h1]
    simp only [encRight, rWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
    execute
  · simp only [stepCCommon, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
    dsimp only [evalSegCfg, applyView, ListBlank.append]; rw [← h1]
    simp only [encRight, rWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
    execute
  · simp only [stepCCommon, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
    dsimp only [evalSegCfg, applyView, ListBlank.append]; rw [← h1]
    simp only [encRight, rWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
    execute
  · simp only [stepCCommon, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
    dsimp only [evalSegCfg, applyView, ListBlank.append]; rw [← h1]
    simp only [encRight, rWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
    execute
  · simp only [stepCCommon, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
    dsimp only [evalSegCfg, applyView, ListBlank.append]; rw [← h10]
    simp only [encRight, rWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
    execute
  · simp only [stepCCommon, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
    dsimp only [evalSegCfg, applyView, ListBlank.append]; rw [← h10]
    simp only [encRight, rWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
    execute
  · simp [stepCCommon] at h
  all_goals (
    simp only [stepCCommon, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
    dsimp only [evalSegCfg, applyView, ListBlank.append]; rw [← h1]
    simp only [encRight, rWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
    execute)

theorem step_CCommon_halts (tL : zB) (o : ℕ) (R : List (ℕ × ℕ)) :
    ∃ cfg', ((((0 : Fin 2) >> tL) {{2}}> encRight ((1, o + 2) :: R)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases o with _ | o'
  · refine ⟨⟨some 1, ⟨1, (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> tL,
        (0 : Fin 2) >> encRight R⟩⟩, ?_, ?_⟩
    · simp only [encRight, rWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · simp [step, target_tm]
  · refine ⟨⟨some 1, ⟨1, (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> tL,
        oWord o' +> encRight R⟩⟩, ?_, ?_⟩
    · simp only [encRight, rWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · simp [step, target_tm]

theorem step_FR10_0_1 (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mFR10 L ((0, 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mFR10 ((1, .s0) :: L) R := by
  dsimp only [evalSegCfg, applyView, ListBlank.append]; rw [← cons_110_encLeft]
  simp only [encRight, rWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

/-- Full `List`-inductive multi-frame sweep compacting `(0, 1)` blocks on `R` in `.mFR10`. -/
theorem sweep_mFR10_01 (Rt : List (ℕ × ℕ)) : ∀ (L : List (ℕ × Sep3)),
    (evalSegCfg .mFR10 L ((0, 1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mFR10 (peel01 Rt ((1, .s0) :: L)).1 (peel01 Rt ((1, .s0) :: L)).2 := by
  induction Rt with
  | nil => intro L; exact step_FR10_0_1 L []
  | cons p Rrest ih =>
    intro L
    rcases p with ⟨_ | z, _ | _ | o⟩
    · exact step_FR10_0_1 L ((0, 0) :: Rrest)
    · exact stepPlus_trans (step_FR10_0_1 L ((0, 1) :: Rrest)) (ih ((1, .s0) :: L))
    · exact step_FR10_0_1 L ((0, o + 2) :: Rrest)
    · exact step_FR10_0_1 L ((z + 1, 0) :: Rrest)
    · exact step_FR10_0_1 L ((z + 1, 1) :: Rrest)
    · exact step_FR10_0_1 L ((z + 1, o + 2) :: Rrest)

theorem step_FR10_0_2 (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mFR10 L ((0, 2) :: R)) [target_tm]⊢⁺
      ((applyView (.id [0, 0]) (encLeft ((1, .s0) :: L))) {{1}}> encRight (push0R R)) := by
  dsimp only [evalSegCfg, applyView, ListBlank.append]
  rw [← cons_110_encLeft, ← cons_zero_encRight]
  simp only [encRight, rWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_FR10_0_succ3_halts (L : List (ℕ × Sep3)) (o : ℕ) (R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalSegCfg .mFR10 L ((0, o + 3) :: R)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases o with _ | o'
  · refine ⟨⟨some 1, ⟨1, (0 : Fin 2) >> (0 : Fin 2) >> encLeft ((1, .s0) :: L),
        (0 : Fin 2) >> encRight R⟩⟩, ?_, ?_⟩
    · dsimp only [evalSegCfg, applyView, ListBlank.append]; rw [← cons_110_encLeft]
      simp only [encRight, rWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · simp [step, target_tm]
  · refine ⟨⟨some 1, ⟨1, (0 : Fin 2) >> (0 : Fin 2) >> encLeft ((1, .s0) :: L),
        oWord o' +> encRight R⟩⟩, ?_, ?_⟩
    · dsimp only [evalSegCfg, applyView, ListBlank.append]; rw [← cons_110_encLeft]
      simp only [encRight, rWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · simp [step, target_tm]

theorem segmented_step_sound (m : SegMode) (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ))
    (m' : SegMode) (L' : List (ℕ × Sep3)) (R' : List (ℕ × ℕ))
    (h : stepMacro m L R = some (m', L', R')) :
    (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R' := by
  cases m with
  | mAL =>
    rcases L with _ | ⟨⟨d, _ | _ | _⟩, L⟩
    · simp only [stepMacro] at h
      exact stepPlus_trans (step_AL_nil R)
        (step_B_some [] .mCR0 [(0, .s0)] (fun _ => rfl) R m' L' R' h)
    · simp only [stepMacro] at h
      exact stepPlus_trans (step_AL_sweep_s0 d L R)
        (step_B_some [] .mCR0 (bumpL L) (fun _ => rfl) _ m' L' R' h)
    · simp only [stepMacro] at h
      exact stepPlus_trans (step_AL_sweep_s1 d L R)
        (step_B_some [] .mCR0 ((0, .s0) :: L) (fun _ => rfl) _ m' L' R' h)
    · simp only [stepMacro] at h
      exact stepPlus_trans (step_AL_sweep_s2 d L R)
        (step_B_some [] .mCR0 (push100L L) (fun _ => rfl) _ m' L' R' h)
  | mCR0 =>
    dsimp only [evalSegCfg, applyView, ListBlank.append]
    exact step_CCommon_some (encLeft L) (bumpL L) ((0, .s0) :: L)
      (cons_one_encLeft L) (cons_10_encLeft L) R m' L' R' h
  | mCR000 =>
    dsimp only [evalSegCfg, applyView, ListBlank.append]
    exact step_CCommon_some ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L) (push100L L) (push1000L L)
      (cons_100_encLeft L) (cons_1000_encLeft L) R m' L' R' h
  | mFR10 =>
    rcases R with _ | ⟨⟨_ | z, _ | _ | _ | o⟩, R⟩
    · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp only [evalSegCfg, applyView, ListBlank.append]; rw [← cons_10_encLeft]
      simp only [encRight, rWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp only [evalSegCfg, applyView, ListBlank.append]; rw [← cons_zero_encRight]
      simp only [encRight, rWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      exact sweep_mFR10_01 R L
    · simp only [stepMacro] at h
      exact stepPlus_trans (step_FR10_0_2 L R)
        (step_B_some [0, 0] .mCR000 ((1, .s0) :: L) (fun _ => rfl) _ m' L' R' h)
    · simp [stepMacro] at h
    all_goals (
      simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp only [evalSegCfg, applyView, ListBlank.append]
      rw [← cons_10_encLeft, ← cons_one_encRight]
      simp only [encRight, rWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute)

-- 3. Invariant Preservation (`stepMacro_preserves_valid`)

theorem push0RN_cons (n z o : ℕ) (Rt : List (ℕ × ℕ)) :
    push0RN n ((z, o) :: Rt) = (z + n, o) :: Rt := by
  induction n generalizing z with
  | zero => simp [push0RN]
  | succ n ih =>
    simp only [push0RN, push0R, ih (z + 1)]
    rw [show z + 1 + n = z + (n + 1) by omega]

theorem lHeadLe1Ok_not_lead1s0Or2 {L : List (ℕ × Sep3)} (hL : lHeadLe1Ok L = true) :
    lead1s0Or2 L = false := by
  rcases L with _ | ⟨⟨_ | _ | d, _ | _ | _⟩, Lt⟩ <;>
    simp_all [lHeadLe1Ok, lead1s0Or2, lead1s0Before2]

theorem lHeadLe1Ok_lTail22 {L : List (ℕ × Sep3)} (hL : lHeadLe1Ok L = true) :
    lTail22 L = true := by
  rcases L with _ | ⟨⟨_ | _ | d, _ | _ | _⟩, Lt⟩ <;>
    simp_all [lHeadLe1Ok, lTail22]

theorem lHeadLe1Ok_cons_1_s0 {L : List (ℕ × Sep3)} (hL : lHeadLe1Ok L = true) :
    lHeadLe1Ok ((1, .s0) :: L) = true := by
  simp [lHeadLe1Ok, lHeadLe1Ok_lTail22 hL, lHeadLe1Ok_not_lead1s0Or2 hL, isSep0, lead1s0Before2]

theorem lHeadLe1Ok_push100L {L : List (ℕ × Sep3)} (hL : lHeadLe1Ok L = true) :
    lHeadLe1Ok (push100L L) = true := by
  have h1 := lHeadLe1Ok_lTail22 hL
  have h2 := lHeadLe1Ok_not_lead1s0Or2 hL
  rcases L with _ | ⟨⟨d, b⟩, Lt⟩
  · rfl
  · simp only [push100L, lHeadLe1Ok, isSep0, lead1s0Before2, h1, h2]
    decide

theorem lHeadLe1Ok_push1000L {L : List (ℕ × Sep3)} (hL : lHeadLe1Ok L = true) :
    lHeadLe1Ok (push1000L L) = true := by
  have h1 := lHeadLe1Ok_lTail22 hL
  have h2 := lHeadLe1Ok_not_lead1s0Or2 hL
  rcases L with _ | ⟨⟨d, b⟩, Lt⟩
  · rfl
  · simp only [push1000L, lHeadLe1Ok, isSep0, lead1s0Before2, h1, h2]
    decide

theorem peel01_preserves (Rt : List (ℕ × ℕ)) : ∀ (L : List (ℕ × Sep3)),
    allZLe2 Rt = true → lHeadLe1Ok L = true →
    allZLe2 (peel01 Rt L).2 = true ∧ lHeadLe1Ok (peel01 Rt L).1 = true := by
  induction Rt with
  | nil => intro L hR hL; exact ⟨hR, hL⟩
  | cons p Rrest ih =>
    intro L hR hL
    rcases p with ⟨_ | z, _ | _ | o⟩
    · exact ⟨hR, hL⟩
    · simp only [allZLe2, Bool.and_eq_true] at hR
      exact ih ((1, .s0) :: L) hR.2 (lHeadLe1Ok_cons_1_s0 hL)
    · exact ⟨hR, hL⟩
    · exact ⟨hR, hL⟩
    · exact ⟨hR, hL⟩
    · exact ⟨hR, hL⟩

theorem stepMacro_preserves_valid (m : SegMode) (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ))
    (m' : SegMode) (L' : List (ℕ × Sep3)) (R' : List (ℕ × ℕ))
    (hV : ValidSeg (m, L, R)) (h : stepMacro m L R = some (m', L', R')) :
    ValidSeg (m', L', R') := by
  cases m with
  | mAL =>
    rcases R with _ | ⟨⟨z0, o0⟩, Rt⟩
    · simp [ValidSeg, validSegB] at hV
    · simp only [ValidSeg, validSegB, Bool.and_eq_true, decide_eq_true_eq] at hV
      rcases hV with ⟨⟨rfl, hRt⟩, hL⟩
      rcases L with _ | ⟨⟨d, b⟩, Lt⟩
      · simp [stepMacro, stepB] at h
      · simp only [lALOk] at hL
        cases b with
        | s0 =>
          simp only [stepMacro, push0RN_cons, Nat.zero_add, stepB,
            Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hL
          rcases hL with ⟨⟨⟨hd, hLt⟩, _⟩, hnb⟩
          have hR' : rBounded4 ((d, o0) :: Rt) = true := by simp [rBounded4, hd, hRt]
          rcases Lt with _ | ⟨⟨_ | _ | _ | d1, b1⟩, Lt2⟩
          · simp [ValidSeg, validSegB, bumpL, hR']
          · simp only [lTail22, Bool.and_eq_true] at hLt
            simp only [ValidSeg, validSegB, bumpL, hR', hLt.2, hLt.1.2]; rfl
          · simp only [lTail22, Bool.and_eq_true] at hLt
            simp only [ValidSeg, validSegB, bumpL, hR', hLt.2, hLt.1.2]; rfl
          · simp only [lTail22, Bool.and_eq_true] at hLt
            have hd_ne1 : decide (d ≠ 1) = true := by
              rw [decide_eq_true_eq]
              rintro rfl
              simp [lead1s0Before2, lead1s0Or2] at hnb
            simp only [ValidSeg, validSegB, bumpL, hR', hLt.2, hLt.1.2, hd_ne1]; rfl
          · simp [lTail22] at hLt
        | s1 =>
          simp only [stepMacro, push0RN_cons, Nat.zero_add, stepB,
            Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          simp only [isSep0, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true'] at hL
          rcases hL with ⟨⟨⟨hd, hLt⟩, hno2⟩, _⟩
          simp [ValidSeg, validSegB, rBounded4, hd, hRt, hLt, hno2, isSep0]
        | s2 =>
          simp only [stepMacro, push0RN_cons, Nat.zero_add, stepB,
            Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          simp only [isSep0, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true'] at hL
          rcases hL with ⟨⟨⟨hd, hLt⟩, hno2⟩, _⟩
          have hR' : rBounded4 ((d, o0) :: Rt) = true := by simp [rBounded4, hd, hRt]
          rcases Lt with _ | ⟨p, Lt2⟩
          · simp [ValidSeg, validSegB, push100L, hR']
          · simp only [ValidSeg, validSegB, push100L, hR', hLt, hno2, isSep0]; rfl
  | mCR0 =>
    simp only [ValidSeg, validSegB, Bool.and_eq_true] at hV
    rcases hV with ⟨hR, hL⟩
    have hbump_ok : lALOk (bumpL L) = true := by
      rcases L with _ | ⟨⟨_ | _ | _ | _ | d0, _ | _ | _⟩, Lt⟩
      · rfl
      all_goals (
        simp only [bumpL, lALOk]
        try simp_all [isSep0, lead1s0Before2, lead1s0Or2])
    rcases R with _ | ⟨⟨_ | _ | z, _ | _ | o⟩, Rt⟩
    · simp only [stepMacro, stepCCommon, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [ValidSeg, validSegB, allZLe2, hbump_ok]; rfl
    · simp only [stepMacro, stepCCommon, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [rBounded4, Bool.and_eq_true] at hR
      simp only [ValidSeg, validSegB, hR.2, hbump_ok]; rfl
    · simp only [stepMacro, stepCCommon, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [rBounded4, Bool.and_eq_true] at hR
      simp only [ValidSeg, validSegB, hR.2, hbump_ok]; rfl
    · simp only [stepMacro, stepCCommon, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [rBounded4, Bool.and_eq_true] at hR
      simp only [ValidSeg, validSegB, hR.2, hbump_ok]; rfl
    · simp only [stepMacro, stepCCommon, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [rBounded4, Bool.and_eq_true] at hR
      have hL' : lHeadLe1Ok ((0, .s0) :: L) = true := by
        rcases L with _ | ⟨⟨_ | _ | _ | _ | d0, _ | _ | _⟩, Lt⟩ <;>
          simp_all [lHeadLe1Ok, lTail22, isSep0, lead1s0Before2]
      simp only [ValidSeg, validSegB, hR.2, hL']; rfl
    · simp only [stepMacro, stepCCommon, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [rBounded4, Bool.and_eq_true] at hR
      have hR' : rBounded4 Rt = true := by
        rcases Rt with _ | ⟨⟨z1, o1⟩, Rt2⟩
        · rfl
        · simp only [allZLe2, Bool.and_eq_true, decide_eq_true_eq] at hR
          simp [rBounded4, hR.2.2]; omega
      have hL' : lHeadLe1Ok ((0, .s0) :: L) = true := by
        rcases L with _ | ⟨⟨_ | _ | _ | _ | d0, _ | _ | _⟩, Lt⟩ <;>
          simp_all [lHeadLe1Ok, lTail22, isSep0, lead1s0Before2]
      simp only [ValidSeg, validSegB, hR', hL']; rfl
    · simp [stepMacro, stepCCommon] at h
    all_goals (
      simp only [stepMacro, stepCCommon, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [rBounded4, Bool.and_eq_true, decide_eq_true_eq] at hR
      have hz : decide (z ≤ 2) = true := by rw [decide_eq_true_eq]; omega
      simp only [ValidSeg, validSegB, allZLe2, hz, hR.2, hbump_ok]; rfl)
  | mCR000 =>
    simp only [ValidSeg, validSegB, Bool.and_eq_true] at hV
    rcases hV with ⟨hR, hL⟩
    have h100 := lHeadLe1Ok_push100L hL
    have h1000 := lHeadLe1Ok_push1000L hL
    have h100_al : lALOk (push100L L) = true := by
      rcases h1 : push100L L with _ | ⟨⟨d0, b0⟩, Lt⟩
      · rfl
      · rw [h1] at h100
        simp only [lHeadLe1Ok, Bool.and_eq_true, decide_eq_true_eq] at h100
        rcases h100 with ⟨⟨⟨hd0, hLt⟩, hsep⟩, hnb⟩
        simp only [lALOk, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨by omega, hLt⟩, hsep⟩, hnb⟩
    rcases R with _ | ⟨⟨_ | _ | z, _ | _ | o⟩, Rt⟩
    · simp only [stepMacro, stepCCommon, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [ValidSeg, validSegB, allZLe2, h100_al]; rfl
    · simp only [stepMacro, stepCCommon, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [rBounded4, Bool.and_eq_true] at hR
      simp only [ValidSeg, validSegB, hR.2, h100_al]; rfl
    · simp only [stepMacro, stepCCommon, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [rBounded4, Bool.and_eq_true] at hR
      simp only [ValidSeg, validSegB, hR.2, h100_al]; rfl
    · simp only [stepMacro, stepCCommon, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [rBounded4, Bool.and_eq_true] at hR
      simp only [ValidSeg, validSegB, hR.2, h100_al]; rfl
    · simp only [stepMacro, stepCCommon, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [rBounded4, Bool.and_eq_true] at hR
      simp only [ValidSeg, validSegB, hR.2, h1000]; rfl
    · simp only [stepMacro, stepCCommon, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [rBounded4, Bool.and_eq_true] at hR
      have hR' : rBounded4 Rt = true := by
        rcases Rt with _ | ⟨⟨z1, o1⟩, Rt2⟩
        · rfl
        · simp only [allZLe2, Bool.and_eq_true, decide_eq_true_eq] at hR
          simp [rBounded4, hR.2.2]; omega
      simp only [ValidSeg, validSegB, hR', h1000]; rfl
    · simp [stepMacro, stepCCommon] at h
    all_goals (
      simp only [stepMacro, stepCCommon, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [rBounded4, Bool.and_eq_true, decide_eq_true_eq] at hR
      have hz : decide (z ≤ 2) = true := by rw [decide_eq_true_eq]; omega
      simp only [ValidSeg, validSegB, allZLe2, hz, hR.2, h100_al]; rfl)
  | mFR10 =>
    simp only [ValidSeg, validSegB, Bool.and_eq_true] at hV
    rcases hV with ⟨hR, hL⟩
    have h0s0_al : lALOk ((0, .s0) :: L) = true := by
      simp [lALOk, lHeadLe1Ok_lTail22 hL, isSep0, lead1s0Before2]
    rcases R with _ | ⟨⟨_ | z, _ | _ | _ | o⟩, Rt⟩
    · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [ValidSeg, validSegB, allZLe2, h0s0_al]; rfl
    · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [allZLe2, Bool.and_eq_true] at hR
      have hR' : rBounded4 (push0R Rt) = true := by
        rcases Rt with _ | ⟨⟨z1, o1⟩, Rt2⟩
        · rfl
        · simp only [allZLe2, Bool.and_eq_true, decide_eq_true_eq] at hR
          simp [push0R, rBounded4, hR.2.2]; omega
      simp only [ValidSeg, validSegB, hR', hL]; rfl
    · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [allZLe2, Bool.and_eq_true] at hR
      have hp := peel01_preserves Rt ((1, .s0) :: L) hR.2 (lHeadLe1Ok_cons_1_s0 hL)
      simp only [ValidSeg, validSegB, hp.1, hp.2]; rfl
    · simp only [allZLe2, Bool.and_eq_true] at hR
      have hL1 := lHeadLe1Ok_cons_1_s0 hL
      rcases Rt with _ | ⟨⟨z1, o1⟩, Rt2⟩
      · simp only [stepMacro, push0R, stepB, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [ValidSeg, validSegB, rBounded4, hL1]; rfl
      · simp only [stepMacro, push0R, stepB, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [allZLe2, Bool.and_eq_true, decide_eq_true_eq] at hR
        have hz1 : decide (z1 ≤ 4) = true := by rw [decide_eq_true_eq]; omega
        simp only [ValidSeg, validSegB, rBounded4, hz1, hR.2.2, hL1]; rfl
    · simp [stepMacro] at h
    all_goals (
      simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [allZLe2, Bool.and_eq_true, decide_eq_true_eq] at hR
      rcases z with _ | _ | z
      · simp only [ValidSeg, validSegB, push1R, hR.2, h0s0_al]; rfl
      · simp only [ValidSeg, validSegB, push1R, allZLe2, hR.2, h0s0_al]; rfl
      · omega)

theorem segmented_system_closed (s : SegState) (hV : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, L, R⟩
  cases hsm : stepMacro m L R with
  | some s' =>
    rcases s' with ⟨m', L', R'⟩
    exact ⟨evalCfg (m', L', R'), segmented_step_sound m L R m' L' R' hsm,
      Or.inl ⟨(m', L', R'), stepMacro_preserves_valid m L R m' L' R' hV hsm, rfl⟩⟩
  | none =>
    cases m with
    | mAL =>
      rcases L with _ | ⟨⟨d, _ | _ | _⟩, L⟩
      · simp only [stepMacro] at hsm
        exact ⟨_, step_AL_nil R, Or.inr (step_B_none _ .mCR0 [(0, .s0)] R hsm)⟩
      · simp only [stepMacro] at hsm
        exact ⟨_, step_AL_sweep_s0 d L R, Or.inr (step_B_none _ .mCR0 _ _ hsm)⟩
      · simp only [stepMacro] at hsm
        exact ⟨_, step_AL_sweep_s1 d L R, Or.inr (step_B_none _ .mCR0 _ _ hsm)⟩
      · simp only [stepMacro] at hsm
        exact ⟨_, step_AL_sweep_s2 d L R, Or.inr (step_B_none _ .mCR0 _ _ hsm)⟩
    | mCR0 =>
      rcases R with _ | ⟨⟨_ | _ | z, _ | _ | o⟩, R⟩
      · simp [stepMacro, stepCCommon] at hsm
      · simp [stepMacro, stepCCommon] at hsm
      · simp [stepMacro, stepCCommon] at hsm
      · simp [stepMacro, stepCCommon] at hsm
      · simp [stepMacro, stepCCommon] at hsm
      · simp [stepMacro, stepCCommon] at hsm
      · rcases step_CCommon_halts (encLeft L) o R with ⟨cfg', h1, h2⟩
        exact ⟨cfg', h1, Or.inr h2⟩
      all_goals simp [stepMacro, stepCCommon] at hsm
    | mCR000 =>
      rcases R with _ | ⟨⟨_ | _ | z, _ | _ | o⟩, R⟩
      · simp [stepMacro, stepCCommon] at hsm
      · simp [stepMacro, stepCCommon] at hsm
      · simp [stepMacro, stepCCommon] at hsm
      · simp [stepMacro, stepCCommon] at hsm
      · simp [stepMacro, stepCCommon] at hsm
      · simp [stepMacro, stepCCommon] at hsm
      · rcases step_CCommon_halts ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L) o R with ⟨cfg', h1, h2⟩
        exact ⟨cfg', h1, Or.inr h2⟩
      all_goals simp [stepMacro, stepCCommon] at hsm
    | mFR10 =>
      rcases R with _ | ⟨⟨_ | z, _ | _ | _ | o⟩, R⟩
      · simp [stepMacro] at hsm
      · simp [stepMacro] at hsm
      · simp [stepMacro] at hsm
      · simp only [stepMacro] at hsm
        exact ⟨_, step_FR10_0_2 L R, Or.inr (step_B_none _ .mCR000 _ _ hsm)⟩
      · rcases step_FR10_0_succ3_halts L o R with ⟨cfg', h1, h2⟩
        exact ⟨cfg', h1, Or.inr h2⟩
      all_goals simp [stepMacro] at hsm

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
    ⟨[.mAL, .mCR0, .mCR000, .mFR10], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LA_0RCHHH_1RD0LE_0LC0RE_1RF0RB_1LA1RD
