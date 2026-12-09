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
# Busy Beaver Machine `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB1RE

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 1 => none
  | 5, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 4, Stmt.write 1 Dir.right)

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
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1))

/-- Four boundary-aligned head modes of Holdout `#283` (`1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE`). -/
inductive SegMode where
  | mEL
  | mAL
  | mBR
  | mCR
deriving DecidableEq, Repr

/-- Left half-tape word `1^(d+1) ++ (if b then [0, 0] else [0])`, forbidding `[0, 0, 0, 1]`. -/
@[simp]
def lWord : ℕ × Bool → List (Fin 2)
  | (0, false) => [1, 0]
  | (0, true) => [1, 0, 0]
  | (d + 1, b) => 1 :: lWord (d, b)

/-- Non-empty zero-run word `0^(z+1)`. -/
@[simp]
def zRun : ℕ → List (Fin 2)
  | 0 => [0]
  | z + 1 => 0 :: zRun z

/-- Right half-tape word `1^(a+1) ++ 0^(z+1)`. -/
@[simp]
def rWord : ℕ × ℕ → List (Fin 2)
  | (0, z) => 1 :: zRun z
  | (a + 1, z) => 1 :: rWord (a, z)

@[simp]
def encLeft : List (ℕ × Bool) → zB
  | [] => default
  | p :: L => lWord p +> encLeft L

@[simp]
def encRight : List (ℕ × ℕ) → zB
  | [] => default
  | p :: R => rWord p +> encRight R

abbrev SegState := SegMode × List (ℕ × Bool) × List (ℕ × ℕ)

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map lWord)]

theorem evalSegRegion_lWord (L : List (ℕ × Bool)) :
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

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) :
    evalSegmentedHalf (segsL (m, L, R)) = encRight R :=
  evalSegRegion_rWord R

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) :
    evalSegmentedHalf (segsR (m, L, R)) = encLeft L :=
  evalSegRegion_lWord L

theorem encLeft_nth_zero (p : ℕ × Bool) (L : List (ℕ × Bool)) :
    (encLeft (p :: L)).nth 0 = 1 := by
  rcases p with ⟨_ | d, _ | _⟩ <;>
    simp only [encLeft, lWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_0001_lWord_nil (d : ℕ) (b : Bool) :
    WordRunStack.NoFactor [0, 0, 0, 1] (lWord (d, b) +> (default : zB)) := by
  have hd : WordRunStack.NoFactor [0, 0, 0, 1] (default : zB) :=
    WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  induction d with
  | zero =>
    cases b <;> (
      simp only [lWord, ListBlank.append, zero_cons_default]
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) default hd 0
        (by decide) (by rw [WordRunStack.nth_cons_zero]; decide))
  | succ d ih =>
    simp only [lWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_0001_lWord_cons (d : ℕ) (b : Bool) (t : zB) (ht0 : t.nth 0 = 1)
    (ht : WordRunStack.NoFactor [0, 0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 0, 1] (lWord (d, b) +> t) := by
  induction d with
  | zero =>
    cases b with
    | false =>
      simp only [lWord, ListBlank.append]
      have h0 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ h0 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    | true =>
      simp only [lWord, ListBlank.append]
      have h0 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
      have h00 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (0 : Fin 2) _ h0 2 (by decide)
          (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, ht0]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ h00 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ d ih =>
    simp only [lWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_0001_encLeft :
    ∀ L : List (ℕ × Bool), WordRunStack.NoFactor [0, 0, 0, 1] (encLeft L)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  | [(d, b)] => noFactor_0001_lWord_nil d b
  | (d, b) :: p :: L =>
    noFactor_0001_lWord_cons d b (encLeft (p :: L)) (encLeft_nth_zero p L)
      (noFactor_0001_encLeft (p :: L))

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 0, 1]
    (fun ⟨_, L, _⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_0001_encLeft L)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List (ℕ × Bool) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .mEL, L, R => (applyView (.id []) (encRight R)) {{0}}> (applyView (.id []) (encLeft L))
  | .mAL, L, R => (applyView (.id []) (encRight R)) {{1}}> (applyView (.id []) (encLeft L))
  | .mBR, L, R => (applyView (.id []) (encRight R)) <{{2}} (applyView (.id []) (encLeft L))
  | .mCR, L, R => (applyView (.id []) (encRight R)) <{{3}} (applyView (.id []) (encLeft L))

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
  | mEL =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mAL =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mBR =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mCR =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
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
  | mEL => exact ⟨0, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mAL => exact ⟨1, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mBR => exact ⟨2, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩
  | mCR => exact ⟨3, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩

@[simp]
def bumpL : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => [(0, false)]
  | (d, b) :: L => (d + 1, b) :: L

@[simp]
def bumpR : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (a, z) :: R => (a + 1, z) :: R

@[simp]
def bumpRN : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, R => R
  | k + 1, R => bumpRN k (bumpR R)

@[simp]
def cfgHalt (L : List (ℕ × Bool)) (a2 z2 : ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encRight ((a2, z2) :: R)) <{{4}} (encLeft L)

@[simp]
def s₀ : SegState := (.mAL, [], [(0, 0)])

theorem one_cons_encLeft (L : List (ℕ × Bool)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpL L) := by
  rcases L with _ | ⟨⟨_ | d, b⟩, L⟩
  · simp [bumpL, encLeft, lWord, ListBlank.append, zero_cons_default]
  · cases b <;> simp [bumpL, encLeft, lWord, ListBlank.append]
  · simp [bumpL, encLeft, lWord, ListBlank.append]

theorem one_cons_encRight (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bumpR R) := by
  rcases R with _ | ⟨⟨_ | a, z⟩, R⟩
  · simp [bumpR, encRight, rWord, zRun, ListBlank.append, zero_cons_default]
  · simp [bumpR, encRight, rWord, ListBlank.append]
  · simp [bumpR, encRight, rWord, ListBlank.append]

@[simp]
theorem zRun_append_default (z : ℕ) : zRun z +> (default : zB) = default := by
  induction z with
  | zero => simp [zRun, ListBlank.append, zero_cons_default]
  | succ z ih => simp [zRun, ListBlank.append, ih, zero_cons_default]

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mAL [] [(0, 0)] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

-- Mode mEL transitions
theorem step_mEL_nil (R : List (ℕ × ℕ)) :
    (evalSegCfg .mEL [] R) [target_tm]⊢⁺ evalSegCfg .mAL [] (bumpR R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, encLeft,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mEL_0_false (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mEL ((0, false) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mAL L (bumpR (bumpR R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, encLeft, lWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mEL_0_true (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mEL ((0, true) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mBR (bumpL L) (bumpR (bumpR R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← one_cons_encRight, encLeft, lWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mEL_succ (d : ℕ) (b : Bool) (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mEL ((d + 1, b) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mEL ((d, b) :: L) (bumpR R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, encLeft, lWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mEL_false (d : ℕ) (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mEL ((d, false) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mAL L (bumpRN d (bumpR (bumpR R))) := by
  induction d generalizing R with
  | zero => exact step_mEL_0_false L R
  | succ d ih => exact stepPlus_trans (step_mEL_succ d false L R) (ih (bumpR R))

theorem step_mEL_true (d : ℕ) (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mEL ((d, true) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mBR (bumpL L) (bumpRN d (bumpR (bumpR R))) := by
  induction d generalizing R with
  | zero => exact step_mEL_0_true L R
  | succ d ih => exact stepPlus_trans (step_mEL_succ d true L R) (ih (bumpR R))

-- Mode mAL transitions
theorem step_mAL_nil (R : List (ℕ × ℕ)) :
    (evalSegCfg .mAL [] R) [target_tm]⊢⁺ evalSegCfg .mBR [(0, false)] R := by
  simp only [evalSegCfg, applyView, encLeft, lWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_0_false_nil (L : List (ℕ × Bool)) :
    (evalSegCfg .mAL ((0, false) :: L) []) [target_tm]⊢⁺ evalSegCfg .mCR L [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_0_false_cons (L : List (ℕ × Bool)) (aR zR : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mAL ((0, false) :: L) ((aR, zR) :: R)) [target_tm]⊢⁺
      evalSegCfg .mEL L ((0, 0) :: (aR, zR) :: R) := by
  cases aR <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mAL_0_true_nil (L : List (ℕ × Bool)) :
    (evalSegCfg .mAL ((0, true) :: L) []) [target_tm]⊢⁺
      evalSegCfg .mEL ((0, false) :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_0_true_cons (L : List (ℕ × Bool)) (aR zR : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mAL ((0, true) :: L) ((aR, zR) :: R)) [target_tm]⊢⁺
      evalSegCfg .mAL L ((1, 0) :: (aR, zR) :: R) := by
  cases aR <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mAL_1_nilR (b : Bool) (L : List (ℕ × Bool)) :
    (evalSegCfg .mAL ((1, b) :: L) []) [target_tm]⊢⁺
      evalSegCfg .mBR ((0, b) :: L) [(3, 0)] := by
  cases b <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mAL_1_false_0 (L : List (ℕ × Bool)) (zR : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mAL ((1, false) :: L) ((0, zR) :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR (bumpL L) ((1, zR + 1) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, encLeft, encRight, lWord, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_1_false_succ (L : List (ℕ × Bool)) (aR zR : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mAL ((1, false) :: L) ((aR + 1, zR) :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR (bumpL L) ((1, 0) :: (aR, zR) :: R) := by
  cases aR <;> (
    simp only [evalSegCfg, applyView, ← one_cons_encLeft, encLeft, encRight, lWord, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mAL_1_true_0 (L : List (ℕ × Bool)) (zR : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mAL ((1, true) :: L) ((0, zR) :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR ((0, false) :: L) ((1, zR + 1) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_1_true_succ (L : List (ℕ × Bool)) (aR zR : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mAL ((1, true) :: L) ((aR + 1, zR) :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR ((0, false) :: L) ((1, 0) :: (aR, zR) :: R) := by
  cases aR <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mAL_succ2 (d : ℕ) (b : Bool) (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mAL ((d + 2, b) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mCR ((d, b) :: L) ((0, 0) :: R) := by
  rcases d with _ | d
  · cases b <;> (
      simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun,
        ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        zero_cons_default, default_head, default_tail]; execute)
  · simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute

-- Mode mBR transitions
theorem step_mBR_nil (L : List (ℕ × Bool)) :
    (evalSegCfg .mBR L []) [target_tm]⊢⁺ evalSegCfg .mCR (bumpL L) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_0_nil (z : ℕ) (L : List (ℕ × Bool)) :
    (evalSegCfg .mBR L [(0, z)]) [target_tm]⊢⁺ evalSegCfg .mBR (bumpL (bumpL L)) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight, rWord, zRun_append_default,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_0_0_cons (L : List (ℕ × Bool)) (a2 z2 : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mBR L ((0, 0) :: (a2, z2) :: R)) [target_tm]⊢⁺
      evalSegCfg .mBR (bumpL (bumpL L)) ((a2, z2) :: R) := by
  cases a2 <;> (
    simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mBR_0_1_cons (L : List (ℕ × Bool)) (a2 z2 : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mBR L ((0, 1) :: (a2, z2) :: R)) [target_tm]⊢⁺
      evalSegCfg .mCR (bumpL (bumpL (bumpL L))) ((a2, z2) :: R) := by
  cases a2 <;> (
    simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mBR_0_2_cons_halt (L : List (ℕ × Bool)) (a2 z2 : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mBR L ((0, 2) :: (a2, z2) :: R)) [target_tm]⊢⁺
      cfgHalt (bumpL (bumpL (bumpL (bumpL L)))) a2 z2 R := by
  cases a2 <;> (
    simp only [evalSegCfg, cfgHalt, applyView, ← one_cons_encLeft, encRight, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_cfgHalt_isNone (L : List (ℕ × Bool)) (a2 z2 : ℕ) (R : List (ℕ × ℕ)) :
    (step target_tm (cfgHalt L a2 z2 R)).isNone := by
  cases a2 <;> simp [cfgHalt, encRight, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, step, target_tm]

theorem step_mBR_0_succ3_cons (z : ℕ) (L : List (ℕ × Bool)) (a2 z2 : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mBR L ((0, z + 3) :: (a2, z2) :: R)) [target_tm]⊢⁺
      evalSegCfg .mEL (bumpL (bumpL (bumpL L))) ((0, z) :: (a2, z2) :: R) := by
  cases z <;> (
    simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mBR_1_nil (z : ℕ) (L : List (ℕ × Bool)) :
    (evalSegCfg .mBR L [(1, z)]) [target_tm]⊢⁺ evalSegCfg .mAL (bumpL (bumpL L)) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight, rWord, zRun_append_default,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_1_cons (z : ℕ) (L : List (ℕ × Bool)) (a2 z2 : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mBR L ((1, z) :: (a2, z2) :: R)) [target_tm]⊢⁺
      evalSegCfg .mCR L ((0, z + 1) :: (a2, z2) :: R) := by
  simp only [evalSegCfg, applyView, encRight, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_succ2 (a z : ℕ) (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mBR L ((a + 2, z) :: R)) [target_tm]⊢⁺
      evalSegCfg .mAL (bumpL (bumpL L)) ((a, z) :: R) := by
  cases a <;> (
    simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight, rWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

-- Mode mCR transitions
theorem step_mCR_nil (L : List (ℕ × Bool)) :
    (evalSegCfg .mCR L []) [target_tm]⊢⁺ evalSegCfg .mEL (bumpL L) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_0_nil (z : ℕ) (L : List (ℕ × Bool)) :
    (evalSegCfg .mCR L [(0, z)]) [target_tm]⊢⁺ evalSegCfg .mBR ((0, true) :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun_append_default,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_0_z0_0_nil (z2 : ℕ) (L : List (ℕ × Bool)) :
    (evalSegCfg .mCR L ((0, 0) :: [(0, z2)])) [target_tm]⊢⁺
      evalSegCfg .mAL ((0, true) :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun, zRun_append_default,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_0_z0_0_cons (z2 : ℕ) (L : List (ℕ × Bool)) (p3 : ℕ × ℕ) (Rt3 : List (ℕ × ℕ)) :
    (evalSegCfg .mCR L ((0, 0) :: (0, z2) :: p3 :: Rt3)) [target_tm]⊢⁺
      evalSegCfg .mAL L ((1, z2 + 1) :: p3 :: Rt3) := by
  simp only [evalSegCfg, applyView, encRight, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_0_z0_succ (a2 z2 : ℕ) (L : List (ℕ × Bool)) (Rt2 : List (ℕ × ℕ)) :
    (evalSegCfg .mCR L ((0, 0) :: (a2 + 1, z2) :: Rt2)) [target_tm]⊢⁺
      evalSegCfg .mAL ((0, true) :: L) ((a2, z2) :: Rt2) := by
  cases a2 <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCR_0_z1_cons (L : List (ℕ × Bool)) (p2 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) :
    (evalSegCfg .mCR L ((0, 1) :: p2 :: Rt2)) [target_tm]⊢⁺
      evalSegCfg .mBR ((0, true) :: L) (p2 :: Rt2) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_0_z2_cons (L : List (ℕ × Bool)) (p2 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) :
    (evalSegCfg .mCR L ((0, 2) :: p2 :: Rt2)) [target_tm]⊢⁺
      evalSegCfg .mCR ((1, true) :: L) (p2 :: Rt2) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_0_z3_cons_halt (L : List (ℕ × Bool)) (a2 z2 : ℕ) (Rt2 : List (ℕ × ℕ)) :
    (evalSegCfg .mCR L ((0, 3) :: (a2, z2) :: Rt2)) [target_tm]⊢⁺
      cfgHalt ((2, true) :: L) a2 z2 Rt2 := by
  simp only [evalSegCfg, cfgHalt, applyView, encLeft, encRight, lWord, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_0_z4_cons (z : ℕ) (L : List (ℕ × Bool)) (p2 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) :
    (evalSegCfg .mCR L ((0, z + 4) :: p2 :: Rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL ((1, true) :: L) ((0, z) :: p2 :: Rt2) := by
  cases z <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCR_succ_nil (a z : ℕ) (Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mCR [] ((a + 1, z) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAL [] ((0, 0) :: (a, z) :: Rt) := by
  cases a <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCR_succ_0_false (a z : ℕ) (L : List (ℕ × Bool)) (Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mCR ((0, false) :: L) ((a + 1, z) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAL L ((1, 0) :: (a, z) :: Rt) := by
  cases a <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCR_succ_0_true (a z : ℕ) (L : List (ℕ × Bool)) (Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mCR ((0, true) :: L) ((a + 1, z) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mBR (bumpL L) ((1, 0) :: (a, z) :: Rt) := by
  cases a <;> (
    simp only [evalSegCfg, applyView, ← one_cons_encLeft, encLeft, encRight, lWord, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCR_succ_succ (a z d : ℕ) (b : Bool) (L : List (ℕ × Bool)) (Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mCR ((d + 1, b) :: L) ((a + 1, z) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mEL ((d, b) :: L) ((0, 0) :: (a, z) :: Rt) := by
  cases a <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem stepOut_trans {c1 c2 : Cfg (Fin 2) (Fin 6)}
    (h1 : c1 [target_tm]⊢⁺ c2)
    (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) :
    ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases h2 with ⟨cfg', h2p, hend⟩
  exact ⟨cfg', stepPlus_trans h1 h2p, hend⟩

theorem step_mAL_drain (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalSegCfg .mAL L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction L generalizing R with
  | nil =>
    exact ⟨evalCfg (.mBR, [(0, false)], R), step_mAL_nil R,
      Or.inl ⟨(.mBR, [(0, false)], R), trivial, rfl⟩⟩
  | cons p L ih =>
    rcases p with ⟨_ | _ | d, b⟩
    · cases b
      · rcases R with _ | ⟨⟨aR, zR⟩, R⟩
        · exact ⟨evalCfg (.mCR, L, []), step_mAL_0_false_nil L,
            Or.inl ⟨(.mCR, L, []), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL, L, (0, 0) :: (aR, zR) :: R), step_mAL_0_false_cons L aR zR R,
            Or.inl ⟨(.mEL, L, (0, 0) :: (aR, zR) :: R), trivial, rfl⟩⟩
      · rcases R with _ | ⟨⟨aR, zR⟩, R⟩
        · exact ⟨evalCfg (.mEL, (0, false) :: L, []), step_mAL_0_true_nil L,
            Or.inl ⟨(.mEL, (0, false) :: L, []), trivial, rfl⟩⟩
        · exact stepOut_trans (step_mAL_0_true_cons L aR zR R) (ih ((1, 0) :: (aR, zR) :: R))
    · rcases R with _ | ⟨⟨_ | aR, zR⟩, R⟩
      · exact ⟨evalCfg (.mBR, (0, b) :: L, [(3, 0)]), step_mAL_1_nilR b L,
          Or.inl ⟨(.mBR, (0, b) :: L, [(3, 0)]), trivial, rfl⟩⟩
      · cases b
        · exact ⟨evalCfg (.mBR, bumpL L, (1, zR + 1) :: R), step_mAL_1_false_0 L zR R,
            Or.inl ⟨(.mBR, bumpL L, (1, zR + 1) :: R), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mBR, (0, false) :: L, (1, zR + 1) :: R), step_mAL_1_true_0 L zR R,
            Or.inl ⟨(.mBR, (0, false) :: L, (1, zR + 1) :: R), trivial, rfl⟩⟩
      · cases b
        · exact ⟨evalCfg (.mBR, bumpL L, (1, 0) :: (aR, zR) :: R),
            step_mAL_1_false_succ L aR zR R,
            Or.inl ⟨(.mBR, bumpL L, (1, 0) :: (aR, zR) :: R), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mBR, (0, false) :: L, (1, 0) :: (aR, zR) :: R),
            step_mAL_1_true_succ L aR zR R,
            Or.inl ⟨(.mBR, (0, false) :: L, (1, 0) :: (aR, zR) :: R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mCR, (d, b) :: L, (0, 0) :: R), step_mAL_succ2 d b L R,
        Or.inl ⟨(.mCR, (d, b) :: L, (0, 0) :: R), trivial, rfl⟩⟩

theorem segmented_step_sound (m : SegMode) (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mEL =>
    rcases L with _ | ⟨⟨d, b⟩, L⟩
    · exact ⟨evalCfg (.mAL, [], bumpR R), step_mEL_nil R,
        Or.inl ⟨(.mAL, [], bumpR R), trivial, rfl⟩⟩
    · cases b
      · exact ⟨evalCfg (.mAL, L, bumpRN d (bumpR (bumpR R))), step_mEL_false d L R,
          Or.inl ⟨(.mAL, L, bumpRN d (bumpR (bumpR R))), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mBR, bumpL L, bumpRN d (bumpR (bumpR R))), step_mEL_true d L R,
          Or.inl ⟨(.mBR, bumpL L, bumpRN d (bumpR (bumpR R))), trivial, rfl⟩⟩
  | mAL => exact step_mAL_drain L R
  | mBR =>
    rcases R with _ | ⟨⟨_ | _ | a, z⟩, R⟩
    · exact ⟨evalCfg (.mCR, bumpL L, []), step_mBR_nil L,
        Or.inl ⟨(.mCR, bumpL L, []), trivial, rfl⟩⟩
    · rcases R with _ | ⟨⟨a2, z2⟩, R⟩
      · exact ⟨evalCfg (.mBR, bumpL (bumpL L), []), step_mBR_0_nil z L,
          Or.inl ⟨(.mBR, bumpL (bumpL L), []), trivial, rfl⟩⟩
      · rcases z with _ | _ | _ | z
        · exact ⟨evalCfg (.mBR, bumpL (bumpL L), (a2, z2) :: R), step_mBR_0_0_cons L a2 z2 R,
            Or.inl ⟨(.mBR, bumpL (bumpL L), (a2, z2) :: R), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mCR, bumpL (bumpL (bumpL L)), (a2, z2) :: R),
            step_mBR_0_1_cons L a2 z2 R,
            Or.inl ⟨(.mCR, bumpL (bumpL (bumpL L)), (a2, z2) :: R), trivial, rfl⟩⟩
        · exact ⟨cfgHalt (bumpL (bumpL (bumpL (bumpL L)))) a2 z2 R,
            step_mBR_0_2_cons_halt L a2 z2 R,
            Or.inr (step_cfgHalt_isNone (bumpL (bumpL (bumpL (bumpL L)))) a2 z2 R)⟩
        · exact ⟨evalCfg (.mEL, bumpL (bumpL (bumpL L)), (0, z) :: (a2, z2) :: R),
            step_mBR_0_succ3_cons z L a2 z2 R,
            Or.inl ⟨(.mEL, bumpL (bumpL (bumpL L)), (0, z) :: (a2, z2) :: R), trivial, rfl⟩⟩
    · rcases R with _ | ⟨⟨a2, z2⟩, R⟩
      · exact ⟨evalCfg (.mAL, bumpL (bumpL L), []), step_mBR_1_nil z L,
          Or.inl ⟨(.mAL, bumpL (bumpL L), []), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCR, L, (0, z + 1) :: (a2, z2) :: R), step_mBR_1_cons z L a2 z2 R,
          Or.inl ⟨(.mCR, L, (0, z + 1) :: (a2, z2) :: R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mAL, bumpL (bumpL L), (a, z) :: R), step_mBR_succ2 a z L R,
        Or.inl ⟨(.mAL, bumpL (bumpL L), (a, z) :: R), trivial, rfl⟩⟩
  | mCR =>
    rcases R with _ | ⟨⟨_ | a, z⟩, Rt⟩
    · exact ⟨evalCfg (.mEL, bumpL L, []), step_mCR_nil L,
        Or.inl ⟨(.mEL, bumpL L, []), trivial, rfl⟩⟩
    · rcases Rt with _ | ⟨⟨a2, z2⟩, Rt2⟩
      · exact ⟨evalCfg (.mBR, (0, true) :: L, []), step_mCR_0_nil z L,
          Or.inl ⟨(.mBR, (0, true) :: L, []), trivial, rfl⟩⟩
      · rcases z with _ | _ | _ | _ | z
        · rcases a2 with _ | a2
          · rcases Rt2 with _ | ⟨p3, Rt3⟩
            · exact ⟨evalCfg (.mAL, (0, true) :: L, []), step_mCR_0_z0_0_nil z2 L,
                Or.inl ⟨(.mAL, (0, true) :: L, []), trivial, rfl⟩⟩
            · exact ⟨evalCfg (.mAL, L, (1, z2 + 1) :: p3 :: Rt3),
                step_mCR_0_z0_0_cons z2 L p3 Rt3,
                Or.inl ⟨(.mAL, L, (1, z2 + 1) :: p3 :: Rt3), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mAL, (0, true) :: L, (a2, z2) :: Rt2),
              step_mCR_0_z0_succ a2 z2 L Rt2,
              Or.inl ⟨(.mAL, (0, true) :: L, (a2, z2) :: Rt2), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mBR, (0, true) :: L, (a2, z2) :: Rt2),
            step_mCR_0_z1_cons L (a2, z2) Rt2,
            Or.inl ⟨(.mBR, (0, true) :: L, (a2, z2) :: Rt2), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mCR, (1, true) :: L, (a2, z2) :: Rt2),
            step_mCR_0_z2_cons L (a2, z2) Rt2,
            Or.inl ⟨(.mCR, (1, true) :: L, (a2, z2) :: Rt2), trivial, rfl⟩⟩
        · exact ⟨cfgHalt ((2, true) :: L) a2 z2 Rt2,
            step_mCR_0_z3_cons_halt L a2 z2 Rt2,
            Or.inr (step_cfgHalt_isNone ((2, true) :: L) a2 z2 Rt2)⟩
        · exact ⟨evalCfg (.mEL, (1, true) :: L, (0, z) :: (a2, z2) :: Rt2),
            step_mCR_0_z4_cons z L (a2, z2) Rt2,
            Or.inl ⟨(.mEL, (1, true) :: L, (0, z) :: (a2, z2) :: Rt2), trivial, rfl⟩⟩
    · rcases L with _ | ⟨⟨_ | d, b⟩, L⟩
      · exact ⟨evalCfg (.mAL, [], (0, 0) :: (a, z) :: Rt),
          step_mCR_succ_nil a z Rt,
          Or.inl ⟨(.mAL, [], (0, 0) :: (a, z) :: Rt), trivial, rfl⟩⟩
      · cases b
        · exact ⟨evalCfg (.mAL, L, (1, 0) :: (a, z) :: Rt),
            step_mCR_succ_0_false a z L Rt,
            Or.inl ⟨(.mAL, L, (1, 0) :: (a, z) :: Rt), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mBR, bumpL L, (1, 0) :: (a, z) :: Rt),
            step_mCR_succ_0_true a z L Rt,
            Or.inl ⟨(.mBR, bumpL L, (1, 0) :: (a, z) :: Rt), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (d, b) :: L, (0, 0) :: (a, z) :: Rt),
          step_mCR_succ_succ a z d b L Rt,
          Or.inl ⟨(.mEL, (d, b) :: L, (0, 0) :: (a, z) :: Rt), trivial, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2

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
    ⟨[.mEL, .mAL, .mBR, .mCR], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inr segsR_nowhere_dense)
    (Or.inr segsL_boundary_aligned)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB1RE
