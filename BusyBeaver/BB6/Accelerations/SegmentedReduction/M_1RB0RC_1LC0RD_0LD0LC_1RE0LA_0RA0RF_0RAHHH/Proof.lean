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
# Busy Beaver Machine `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RAHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---`. -/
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
  | 4, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.right)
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

/-- Six head modes of Holdout `#230` (`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---`). -/
inductive SegMode where
  | mD
  | mAR
  | mCR
  | mBR
  | mAL
  | mCL
deriving DecidableEq, Repr

/-- Left half-tape word-stack alphabet: `L2 = [0, 1]`, `L3 = [0, 1, 1]`, `L3b = [0, 0, 1]`. -/
inductive TokL where
  | L2
  | L3
  | L3b
deriving DecidableEq, Repr

@[simp]
def wordL : TokL → List (Fin 2)
  | .L2 => [0, 1]
  | .L3 => [0, 1, 1]
  | .L3b => [0, 0, 1]

/-- Right half-tape parameterized zero-run word `0^k ++ [1]`. -/
@[simp]
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k

@[simp]
def encLeft : List TokL → zB
  | [] => default
  | t :: L => wordL t +> encLeft L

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
  | .mCL => [0, 0]

abbrev SegState := SegMode × List TokL × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map wordL)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.gadget (pfxR s.1), .finWord (s.2.2.map zWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_wordL (L : List TokL) :
    evalSegRegion (.finWord (L.map wordL)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons t rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (wordL t) (evalSegRegion (.finWord (rest.map wordL))) default

theorem evalSegRegion_zWord (R : List ℕ) :
    evalSegRegion (.finWord (R.map zWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons k rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (zWord k) (evalSegRegion (.finWord (rest.map zWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List TokL) (R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L :=
  evalSegRegion_wordL L

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List TokL) (R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, R)) = applyView (.id (pfxR m)) (encRight R) := by
  simp only [segsR, evalSegmentedHalf, evalSegRegion, applyView, evalSegRegion_zWord]

/-- The factor `0001` never occurs in `encLeft L`: every `wordL` word starts with `0`
    followed within `3` cells by a `1`, so `000` only occurs in the blank tail
    (`encLeft` is strictly sub-universal at every depth, not just at the head cell). -/
theorem noFactor_0001_encLeft : ∀ L : List TokL, WordRunStack.NoFactor [0, 0, 0, 1] (encLeft L)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  | t :: L => by
    have ih := noFactor_0001_encLeft L
    cases t with
    | L2 =>
      simp only [encLeft, wordL, ListBlank.append]
      have h1 := WordRunStack.noFactor_cons_of_nth_ne _ (1 : Fin 2) _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne _ (0 : Fin 2) _ h1 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    | L3 =>
      simp only [encLeft, wordL, ListBlank.append]
      have h1 := WordRunStack.noFactor_cons_of_nth_ne _ (1 : Fin 2) _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
      have h2 := WordRunStack.noFactor_cons_of_nth_ne _ (1 : Fin 2) _ h1 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne _ (0 : Fin 2) _ h2 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    | L3b =>
      simp only [encLeft, wordL, ListBlank.append]
      have h1 := WordRunStack.noFactor_cons_of_nth_ne _ (1 : Fin 2) _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
      have h2 := WordRunStack.noFactor_cons_of_nth_ne _ (0 : Fin 2) _ h1 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne _ (0 : Fin 2) _ h2 2 (by decide)
        (by rw [WordRunStack.nth_cons_two, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 1]
    (fun ⟨_, L, R⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_0001_encLeft L)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List TokL → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mD, L, R => (applyView (.id [0, 1]) (encLeft L)) {{3}}> (applyView (.id []) (encRight R))
  | .mAR, L, R => (applyView (.id [0, 1]) (encLeft L)) {{0}}> (applyView (.id []) (encRight R))
  | .mCR, L, R => (applyView (.id [0, 0, 1]) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))
  | .mBR, L, R => (applyView (.id [1, 0, 1, 1]) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))
  | .mAL, L, R => (applyView (.id []) (encLeft L)) <{{0}} (applyView (.id [0]) (encRight R))
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [0, 0]) (encRight R))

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
    refine ⟨2, .id [0, 0, 1], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mBR =>
    refine ⟨1, .id [1, 0, 1, 1], .id [], by decide, by decide, ?_⟩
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
  | mCR => exact ⟨2, applyView (.id [0, 0, 1]) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mBR => exact ⟨1, applyView (.id [1, 0, 1, 1]) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mAL => exact ⟨0, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩
  | mCL => exact ⟨2, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩

@[simp]
def stepAL : List TokL → List ℕ → SegState
  | [], R => (.mAR, [], 1 :: R)
  | .L2 :: L, R => (.mCL, L, 0 :: R)
  | .L3 :: L, R => (.mCL, L, 1 :: R)
  | .L3b :: L, R => stepAL L (2 :: R)

@[simp]
def stepMacro : SegMode → List TokL → List ℕ → Option SegState
  | .mD, L, [] => some (.mAR, .L2 :: L, [])
  | .mD, L, 0 :: R => some (.mAL, .L2 :: L, R)
  | .mD, L, [1] => some (.mCR, .L2 :: L, [0, 0])
  | .mD, _, 1 :: 0 :: _ => none
  | .mD, L, [1, 1] => some (.mAR, .L3b :: .L2 :: L, [])
  | .mD, L, [1, 1, 0] => some (.mCR, .L2 :: L, [])
  | .mD, L, 1 :: 1 :: 0 :: k :: R => some (.mCR, .L2 :: L, (k + 2) :: R)
  | .mD, L, 1 :: 1 :: (k + 1) :: R => some (.mAR, .L3b :: .L2 :: L, k :: R)
  | .mD, L, 1 :: 2 :: R => some (.mD, .L3b :: .L2 :: L, R)
  | .mD, L, 1 :: (k + 3) :: R => some (.mCR, .L2 :: L, 0 :: 0 :: k :: R)
  | .mD, L, (k + 2) :: R => some (.mAR, .L2 :: L, k :: R)
  | .mAR, L, [] => some (.mAL, L, [2])
  | .mAR, L, 0 :: R => some (.mCR, L, R)
  | .mAR, L, 1 :: R => some (.mD, .L2 :: L, R)
  | .mAR, L, (k + 2) :: R => some (.mAL, L, 2 :: k :: R)
  | .mCR, L, [] => some (.mAR, .L2 :: L, [])
  | .mCR, L, 0 :: R => some (.mBR, L, R)
  | .mCR, L, (k + 1) :: R => some (.mAR, .L2 :: L, k :: R)
  | .mBR, L, [] => some (.mAR, L, [2])
  | .mBR, L, 0 :: R => some (.mD, .L3 :: L, R)
  | .mBR, L, (k + 1) :: R => some (.mAR, L, 2 :: k :: R)
  | .mAL, L, R => some (stepAL L R)
  | .mCL, [], [] => some (.mAR, [], [])
  | .mCL, [], k :: R => some (.mAR, [], (k + 2) :: R)
  | .mCL, .L2 :: L, [] => some (.mAL, L, [])
  | .mCL, .L2 :: L, k :: R => some (.mAL, L, (k + 3) :: R)
  | .mCL, .L3 :: L, [] => some (.mAR, L, [])
  | .mCL, .L3 :: L, k :: R => some (.mAR, L, (k + 3) :: R)
  | .mCL, .L3b :: L, [] => some (.mBR, L, [])
  | .mCL, .L3b :: L, k :: R => some (.mBR, L, (k + 1) :: R)

@[simp]
def s₀ : SegState := (.mD, [.L2], [])

theorem stepMacro_none_iff (m : SegMode) (L : List TokL) (R : List ℕ) :
    stepMacro m L R = none ↔ (m = .mD ∧ ∃ R', R = 1 :: 0 :: R') := by
  constructor
  · intro h
    cases m with
    | mD =>
      refine ⟨rfl, ?_⟩
      cases R with
      | nil => simp [stepMacro] at h
      | cons r1 rs1 =>
        cases r1 with
        | zero => simp [stepMacro] at h
        | succ r1' =>
          cases r1' with
          | zero =>
            cases rs1 with
            | nil => simp [stepMacro] at h
            | cons r2 rs2 =>
              cases r2 with
              | zero => exact ⟨rs2, rfl⟩
              | succ r2' =>
                cases r2' with
                | zero =>
                  cases rs2 with
                  | nil => simp [stepMacro] at h
                  | cons r3 rs3 =>
                    cases r3 with
                    | zero => cases rs3 <;> simp [stepMacro] at h
                    | succ k => simp [stepMacro] at h
                | succ r2'' =>
                  cases r2'' <;> simp [stepMacro] at h
          | succ k => simp [stepMacro] at h
    | mAR =>
      cases R with
      | nil => simp [stepMacro] at h
      | cons r1 rs1 =>
        cases r1 with
        | zero => simp [stepMacro] at h
        | succ r1' => cases r1' <;> simp [stepMacro] at h
    | mCR =>
      cases R with
      | nil => simp [stepMacro] at h
      | cons r1 rs1 => cases r1 <;> simp [stepMacro] at h
    | mBR =>
      cases R with
      | nil => simp [stepMacro] at h
      | cons r1 rs1 => cases r1 <;> simp [stepMacro] at h
    | mAL => simp [stepMacro] at h
    | mCL =>
      cases L with
      | nil => cases R <;> simp [stepMacro] at h
      | cons lt ls => cases lt <;> cases R <;> simp [stepMacro] at h
  · rintro ⟨rfl, R', rfl⟩
    rfl

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mD [.L2] [] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mD_nil (L : List TokL) :
    (evalSegCfg .mD L []) [target_tm]⊢⁺ evalSegCfg .mAR (.L2 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_0 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mD L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL (.L2 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_nil (L : List TokL) :
    (evalSegCfg .mD L [1]) [target_tm]⊢⁺ evalSegCfg .mCR (.L2 :: L) [0, 0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_1_nil (L : List TokL) :
    (evalSegCfg .mD L [1, 1]) [target_tm]⊢⁺ evalSegCfg .mAR (.L3b :: .L2 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_1_0_nil (L : List TokL) :
    (evalSegCfg .mD L [1, 1, 0]) [target_tm]⊢⁺ evalSegCfg .mCR (.L2 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_1_0_cons (k : ℕ) (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mD L (1 :: 1 :: 0 :: k :: R)) [target_tm]⊢⁺
      evalSegCfg .mCR (.L2 :: L) ((k + 2) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_1_succ (k : ℕ) (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mD L (1 :: 1 :: (k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mAR (.L3b :: .L2 :: L) (k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_2 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mD L (1 :: 2 :: R)) [target_tm]⊢⁺
      evalSegCfg .mD (.L3b :: .L2 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_succ3 (k : ℕ) (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mD L (1 :: (k + 3) :: R)) [target_tm]⊢⁺
      evalSegCfg .mCR (.L2 :: L) (0 :: 0 :: k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_succ2 (k : ℕ) (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mD L ((k + 2) :: R)) [target_tm]⊢⁺ evalSegCfg .mAR (.L2 :: L) (k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_nil (L : List TokL) :
    (evalSegCfg .mAR L []) [target_tm]⊢⁺ evalSegCfg .mAL L [2] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_0 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mAR L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mCR L R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_1 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mAR L (1 :: R)) [target_tm]⊢⁺ evalSegCfg .mD (.L2 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_succ2 (k : ℕ) (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mAR L ((k + 2) :: R)) [target_tm]⊢⁺
      evalSegCfg .mAL L (2 :: k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_nil (L : List TokL) :
    (evalSegCfg .mCR L []) [target_tm]⊢⁺ evalSegCfg .mAR (.L2 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_0 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mCR L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mBR L R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_succ (k : ℕ) (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mCR L ((k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mAR (.L2 :: L) (k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_nil (L : List TokL) :
    (evalSegCfg .mBR L []) [target_tm]⊢⁺ evalSegCfg .mAR L [2] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_0 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mBR L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mD (.L3 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_succ (k : ℕ) (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mBR L ((k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mAR L (2 :: k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_nil (R : List ℕ) :
    (evalSegCfg .mAL [] R) [target_tm]⊢⁺ evalSegCfg .mAR [] (1 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_L2 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mAL (.L2 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL L (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_L3 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mAL (.L3 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL L (1 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_L3b (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mAL (.L3b :: L) R) [target_tm]⊢⁺ evalSegCfg .mAL L (2 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem stepAL_sound (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mAL L R) [target_tm]⊢⁺ evalCfg (stepAL L R) := by
  induction L generalizing R with
  | nil => exact step_mAL_nil R
  | cons lt ls ih =>
    cases lt with
    | L2 => exact step_mAL_L2 ls R
    | L3 => exact step_mAL_L3 ls R
    | L3b => exact stepPlus_trans (step_mAL_L3b ls R) (ih (2 :: R))

theorem step_mCL_nil_nil :
    (evalSegCfg .mCL [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_nil_cons (k : ℕ) (R : List ℕ) :
    (evalSegCfg .mCL [] (k :: R)) [target_tm]⊢⁺ evalSegCfg .mAR [] ((k + 2) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_L2_nil (L : List TokL) :
    (evalSegCfg .mCL (.L2 :: L) []) [target_tm]⊢⁺ evalSegCfg .mAL L [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_L2_cons (k : ℕ) (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mCL (.L2 :: L) (k :: R)) [target_tm]⊢⁺ evalSegCfg .mAL L ((k + 3) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_L3_nil (L : List TokL) :
    (evalSegCfg .mCL (.L3 :: L) []) [target_tm]⊢⁺ evalSegCfg .mAR L [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_L3_cons (k : ℕ) (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mCL (.L3 :: L) (k :: R)) [target_tm]⊢⁺ evalSegCfg .mAR L ((k + 3) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_L3b_nil (L : List TokL) :
    (evalSegCfg .mCL (.L3b :: L) []) [target_tm]⊢⁺ evalSegCfg .mBR L [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_L3b_cons (k : ℕ) (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mCL (.L3b :: L) (k :: R)) [target_tm]⊢⁺ evalSegCfg .mBR L ((k + 1) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_0_halts (L : List TokL) (R' : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mD L (1 :: 0 :: R')) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mD L (1 :: 0 :: R')) [target_tm]⊢⁺
      ((ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (encLeft L))))) {{5}}>
        (ListBlank.cons (1 : Fin 2) (encRight R'))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem segmented_step_sound (m : SegMode) (L : List TokL) (R : List ℕ)
    (m' : SegMode) (L' : List TokL) (R' : List ℕ)
    (h : stepMacro m L R = some (m', L', R')) :
    (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R' := by
  cases m with
  | mD =>
    cases R with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_nil L
    | cons r1 rs1 =>
      cases r1 with
      | zero =>
        simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_0 L rs1
      | succ r1' =>
        cases r1' with
        | zero =>
          cases rs1 with
          | nil =>
            simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_nil L
          | cons r2 rs2 =>
            cases r2 with
            | zero => simp [stepMacro] at h
            | succ r2' =>
              cases r2' with
              | zero =>
                cases rs2 with
                | nil =>
                  simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_1_nil L
                | cons r3 rs3 =>
                  cases r3 with
                  | zero =>
                    cases rs3 with
                    | nil =>
                      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
                      exact step_mD_1_1_0_nil L
                    | cons k rs4 =>
                      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
                      exact step_mD_1_1_0_cons k L rs4
                  | succ k =>
                    simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
                    exact step_mD_1_1_succ k L rs3
              | succ r2'' =>
                cases r2'' with
                | zero =>
                  simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
                  exact step_mD_1_2 L rs2
                | succ k =>
                  simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
                  exact step_mD_1_succ3 k L rs2
        | succ k =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
          exact step_mD_succ2 k L rs1
  | mAR =>
    cases R with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_nil L
    | cons r1 rs1 =>
      cases r1 with
      | zero =>
        simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_0 L rs1
      | succ r1' =>
        cases r1' with
        | zero =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_1 L rs1
        | succ k =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
          exact step_mAR_succ2 k L rs1
  | mCR =>
    cases R with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_nil L
    | cons r1 rs1 =>
      cases r1 with
      | zero =>
        simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_0 L rs1
      | succ k =>
        simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact step_mCR_succ k L rs1
  | mBR =>
    cases R with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_nil L
    | cons r1 rs1 =>
      cases r1 with
      | zero =>
        simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_0 L rs1
      | succ k =>
        simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact step_mBR_succ k L rs1
  | mAL =>
    simp only [stepMacro, Option.some.injEq] at h
    have h_al := stepAL_sound L R
    rw [h] at h_al
    exact h_al
  | mCL =>
    cases L with
    | nil =>
      cases R with
      | nil =>
        simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_nil
      | cons k rs =>
        simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil_cons k rs
    | cons lt ls =>
      cases lt with
      | L2 =>
        cases R with
        | nil =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_L2_nil ls
        | cons k rs =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_L2_cons k ls rs
      | L3 =>
        cases R with
        | nil =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_L3_nil ls
        | cons k rs =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_L3_cons k ls rs
      | L3b =>
        cases R with
        | nil =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_L3b_nil ls
        | cons k rs =>
          simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_L3b_cons k ls rs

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

end BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RAHHH
