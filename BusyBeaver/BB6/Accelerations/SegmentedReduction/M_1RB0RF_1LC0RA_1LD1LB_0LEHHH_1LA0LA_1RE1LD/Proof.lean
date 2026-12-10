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

/-!
# Busy Beaver Machine `1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.ProofKit`
and defines `target_tm` for `1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RF_1LC0RA_1LD1LB_0LEHHH_1LA0LA_1RE1LD

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => none
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 3, Stmt.write 1 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

open Counter

inductive SegMode where
  | mCL
  | mEL
  | mEL0
  | mAR
  | mAR0
  | mAR00
deriving DecidableEq, Repr

@[simp]
def lWord : ℕ → List (Fin 2)
  | 0 => [1]
  | z + 1 => 0 :: lWord z

@[simp]
def encLeft : List ℕ → zB
  | [] => default
  | z :: L => lWord z +> encLeft L

inductive Sep3 where
  | s0
  | s1
  | s2
deriving DecidableEq, Repr

@[simp]
def onesSep3 : ℕ → Sep3 → List (Fin 2)
  | 0, .s0 => [0]
  | 0, .s1 => [0, 0]
  | 0, .s2 => [0, 0, 0]
  | d + 1, s => 1 :: onesSep3 d s

@[simp]
def rWord (p : ℕ × Sep3) : List (Fin 2) := 1 :: onesSep3 p.1 p.2

@[simp]
def encRight : List (ℕ × Sep3) → zB
  | [] => default
  | p :: R => rWord p +> encRight R

abbrev SegState := SegMode × List ℕ × List (ℕ × Sep3)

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
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (lWord p) (evalSegRegion (.finWord (rest.map lWord))) default

theorem evalSegRegion_rWord (R : List (ℕ × Sep3)) :
    evalSegRegion (.finWord (R.map rWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (rWord p) (evalSegRegion (.finWord (rest.map rWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List ℕ) (R : List (ℕ × Sep3)) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L :=
  evalSegRegion_lWord L

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List ℕ) (R : List (ℕ × Sep3)) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_rWord R

theorem enc_nth_zero (p : ℕ × Sep3) (R : List (ℕ × Sep3)) :
    (encRight (p :: R)).nth 0 = 1 := by
  simp only [encRight, rWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_00001_nil (d : ℕ) (s : Sep3) :
    WordRunStack.NoFactor [0, 0, 0, 0, 1] (rWord (d, s) +> (default : zB)) := by
  have hd : WordRunStack.NoFactor [0, 0, 0, 0, 1] (default : zB) :=
    WordRunStack.noFactor_default [0, 0, 0, 0, 1] 4 (by decide) (by decide)
  induction d with
  | zero =>
    cases s <;> (
      simp only [rWord, onesSep3, ListBlank.append, zero_cons_default]
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (1 : Fin 2) default hd 0
        (by decide) (by rw [WordRunStack.nth_cons_zero]; decide))
  | succ d ih =>
    change WordRunStack.NoFactor [0, 0, 0, 0, 1] ((1 : Fin 2) >> (rWord (d, s) +> default))
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_00001_cons (d : ℕ) (s : Sep3) (t : zB) (ht0 : t.nth 0 = 1)
    (ht : WordRunStack.NoFactor [0, 0, 0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 0, 0, 1] (rWord (d, s) +> t) := by
  induction d with
  | zero =>
    cases s with
    | s0 =>
      simp only [rWord, onesSep3, ListBlank.append]
      have h0 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (1 : Fin 2) _ h0 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    | s1 =>
      simp only [rWord, onesSep3, ListBlank.append]
      have h0 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
      have h00 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (0 : Fin 2) _ h0 2 (by decide)
          (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, ht0]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (1 : Fin 2) _ h00 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    | s2 =>
      simp only [rWord, onesSep3, ListBlank.append]
      have h0 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
      have h00 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (0 : Fin 2) _ h0 2 (by decide)
          (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, ht0]; decide)
      have h000 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (0 : Fin 2) _ h00 3 (by decide)
          (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, ht0]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (1 : Fin 2) _ h000 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ d ih =>
    change WordRunStack.NoFactor [0, 0, 0, 0, 1] ((1 : Fin 2) >> (rWord (d, s) +> t))
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_enc : ∀ R : List (ℕ × Sep3), WordRunStack.NoFactor [0, 0, 0, 0, 1] (encRight R)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 0, 1] 4 (by decide) (by decide)
  | [(d, s)] => noFactor_00001_nil d s
  | (d, s) :: p :: R =>
    noFactor_00001_cons d s (encRight (p :: R)) (enc_nth_zero p R)
      (noFactor_enc (p :: R))

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 0, 0, 1]
    (fun ⟨_, _, R⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_enc R)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List ℕ → List (ℕ × Sep3) → Cfg (Fin 2) (Fin 6)
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id []) (encRight R))
  | .mEL, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id []) (encRight R))
  | .mEL0, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id [0]) (encRight R))
  | .mAR, L, R => (applyView (.id []) (encLeft L)) {{0}}> (applyView (.id []) (encRight R))
  | .mAR0, L, R => (applyView (.id []) (encLeft L)) {{0}}> (applyView (.id [0]) (encRight R))
  | .mAR00, L, R => (applyView (.id []) (encLeft L)) {{0}}> (applyView (.id [0, 0]) (encRight R))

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
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mEL =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mEL0 =>
    refine ⟨4, .id [], .id [0], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mAR =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mAR0 =>
    refine ⟨0, .id [], .id [0], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mAR00 =>
    refine ⟨0, .id [], .id [0, 0], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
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
  | mCL => exact ⟨2, applyView (.id []) (encRight R), Or.inr (Or.inl rfl)⟩
  | mEL => exact ⟨4, applyView (.id []) (encRight R), Or.inr (Or.inl rfl)⟩
  | mEL0 => exact ⟨4, applyView (.id [0]) (encRight R), Or.inr (Or.inl rfl)⟩
  | mAR => exact ⟨0, applyView (.id []) (encRight R), Or.inr (Or.inr rfl)⟩
  | mAR0 => exact ⟨0, applyView (.id [0]) (encRight R), Or.inr (Or.inr rfl)⟩
  | mAR00 => exact ⟨0, applyView (.id [0, 0]) (encRight R), Or.inr (Or.inr rfl)⟩

@[simp]
def bump1R : List (ℕ × Sep3) → List (ℕ × Sep3)
  | [] => [(0, .s0)]
  | (d, s) :: xs => (d + 1, s) :: xs

theorem one_cons_encRight (xs : List (ℕ × Sep3)) :
    (1 : Fin 2) >> encRight xs = encRight (bump1R xs) := by
  rcases xs with _ | ⟨⟨d, s⟩, xs⟩ <;>
    simp [bump1R, encRight, rWord, onesSep3, ListBlank.append, zero_cons_default]
@[simp]
def push0L : List ℕ → List ℕ
  | [] => []
  | z :: xs => (z + 1) :: xs

theorem zero_cons_encLeft (xs : List ℕ) :
    (0 : Fin 2) >> encLeft xs = encLeft (push0L xs) := by
  cases xs <;> simp [push0L, encLeft, lWord, ListBlank.append, zero_cons_default]

@[simp]
def s₀ : SegState := (.mCL, (0 :: []), ((0, .s0) :: []))

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: []) ((0, .s0) :: []) := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem stepOut_trans {c1 c2 : Cfg (Fin 2) (Fin 6)}
    (h1 : c1 [target_tm]⊢⁺ c2)
    (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) :
    ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases h2 with ⟨cfg', h2p, hend⟩
  exact ⟨cfg', stepPlus_trans h1 h2p, hend⟩

theorem step_mCL_1 (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL [] R) [target_tm]⊢⁺
      evalSegCfg .mEL0 [] (bump1R R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_2 (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: []) R) [target_tm]⊢⁺
      evalSegCfg .mCL [] (bump1R (bump1R R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_3 (lt2 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: (0 :: lt2)) R) [target_tm]⊢⁺
      evalSegCfg .mAR (push0L lt2) (bump1R R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_4 (lt2 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: (1 :: lt2)) R) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: lt2) (bump1R (bump1R R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_5 (l3 : ℕ) (lt2 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: ((l3 + 2) :: lt2)) R) [target_tm]⊢⁺
      evalSegCfg .mCL ((l3 + 1) :: lt2) (bump1R (bump1R R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_6_halt (lt1 : List ℕ) (R : List (ℕ × Sep3)) :
    ∃ cfg_h, ((evalSegCfg .mCL (1 :: lt1) R) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mCL (1 :: lt1) R) [target_tm]⊢⁺ (((1 : Fin 2) >> (encLeft lt1)) <{{3}} ((1 : Fin 2) >> (encRight R))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, onesSep3,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm, Turing.ListBlank.head_cons]
theorem step_mCL_7 (lt1 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (2 :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mEL0 (0 :: lt1) (bump1R R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_8 (l3 : ℕ) (lt1 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL ((l3 + 3) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mEL0 ((l3 + 1) :: lt1) (bump1R R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_9 (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL [] R) [target_tm]⊢⁺
      evalSegCfg .mAR0 [] (bump1R R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_10 (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (0 :: []) R) [target_tm]⊢⁺
      evalSegCfg .mAR00 [] R := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_11 (lt2 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (0 :: (0 :: lt2)) R) [target_tm]⊢⁺
      evalSegCfg .mAR lt2 ((0, .s0) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_12 (l2 : ℕ) (lt2 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (0 :: ((l2 + 1) :: lt2)) R) [target_tm]⊢⁺
      evalSegCfg .mAR00 (l2 :: lt2) R := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_13 (lt1 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (1 :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mAR lt1 (bump1R (bump1R R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_14 (l2 : ℕ) (lt1 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL ((l2 + 2) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mAR0 (l2 :: lt1) (bump1R R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL0_15 (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL0 [] R) [target_tm]⊢⁺
      evalSegCfg .mAR0 [] ((0, .s0) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL0_16 (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL0 (0 :: []) R) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: []) ((0, .s0) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL0_17 (lt2 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL0 (0 :: (0 :: lt2)) R) [target_tm]⊢⁺
      evalSegCfg .mAR lt2 ((0, .s1) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL0_18 (l2 : ℕ) (lt2 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL0 (0 :: ((l2 + 1) :: lt2)) R) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: (l2 :: lt2)) ((0, .s0) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL0_19 (lt1 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL0 (1 :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mAR lt1 ((1, .s0) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL0_20 (l2 : ℕ) (lt1 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL0 ((l2 + 2) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mAR0 (l2 :: lt1) ((0, .s0) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_21 (L : List ℕ) :
    (evalSegCfg .mAR L []) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: L) ((0, .s0) :: []) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_22 (L : List ℕ) :
    (evalSegCfg .mAR L ((0, .s0) :: [])) [target_tm]⊢⁺
      evalSegCfg .mEL (1 :: (push0L L)) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_23 (L : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR L ((0, .s0) :: ((0, .s0) :: rt2))) [target_tm]⊢⁺
      evalSegCfg .mEL0 (0 :: (0 :: (push0L L))) rt2 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_24 (L : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR L ((0, .s0) :: ((0, .s1) :: rt2))) [target_tm]⊢⁺
      evalSegCfg .mAR (push0L L) ((0, .s2) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_25 (L : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR L ((0, .s0) :: ((0, .s2) :: rt2))) [target_tm]⊢⁺
      evalSegCfg .mAR (push0L (push0L L)) ((1, .s1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_26 (L : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR L ((0, .s0) :: (((r2 + 1), .s0) :: rt2))) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (0 :: (push0L L))) ((r2, .s0) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_27 (L : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR L ((0, .s0) :: (((r2 + 1), .s1) :: rt2))) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (0 :: (push0L L))) ((r2, .s1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_28 (L : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR L ((0, .s0) :: (((r2 + 1), .s2) :: rt2))) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (0 :: (push0L L))) ((r2, .s2) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_29 (L : List ℕ) (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR L ((0, .s1) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL (1 :: (push0L L)) rt1 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_30 (L : List ℕ) (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR L ((0, .s2) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 (1 :: (push0L L)) rt1 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_31 (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR [] ((1, .s0) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 [] ((0, .s0) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_32 (lt3 : List ℕ) (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR (0 :: lt3) ((1, .s0) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 (0 :: lt3) ((0, .s0) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_33 (l3 : ℕ) (lt3 : List ℕ) (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR ((l3 + 1) :: lt3) ((1, .s0) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 ((l3 + 1) :: lt3) ((0, .s0) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_34 (r2 : ℕ) (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR [] (((r2 + 2), .s0) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 [] (((r2 + 1), .s0) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_35 (lt3 : List ℕ) (r2 : ℕ) (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR (0 :: lt3) (((r2 + 2), .s0) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 (0 :: lt3) (((r2 + 1), .s0) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_36 (l3 : ℕ) (lt3 : List ℕ) (r2 : ℕ) (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR ((l3 + 1) :: lt3) (((r2 + 2), .s0) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 ((l3 + 1) :: lt3) (((r2 + 1), .s0) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_37 (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR [] ((1, .s1) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 [] ((0, .s1) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_38 (lt3 : List ℕ) (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR (0 :: lt3) ((1, .s1) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 (0 :: lt3) ((0, .s1) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_39 (l3 : ℕ) (lt3 : List ℕ) (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR ((l3 + 1) :: lt3) ((1, .s1) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 ((l3 + 1) :: lt3) ((0, .s1) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_40 (r2 : ℕ) (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR [] (((r2 + 2), .s1) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 [] (((r2 + 1), .s1) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_41 (lt3 : List ℕ) (r2 : ℕ) (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR (0 :: lt3) (((r2 + 2), .s1) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 (0 :: lt3) (((r2 + 1), .s1) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_42 (l3 : ℕ) (lt3 : List ℕ) (r2 : ℕ) (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR ((l3 + 1) :: lt3) (((r2 + 2), .s1) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 ((l3 + 1) :: lt3) (((r2 + 1), .s1) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_43 (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR [] ((1, .s2) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 [] ((0, .s2) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_44 (lt3 : List ℕ) (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR (0 :: lt3) ((1, .s2) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 (0 :: lt3) ((0, .s2) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_45 (l3 : ℕ) (lt3 : List ℕ) (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR ((l3 + 1) :: lt3) ((1, .s2) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 ((l3 + 1) :: lt3) ((0, .s2) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_46 (r2 : ℕ) (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR [] (((r2 + 2), .s2) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 [] (((r2 + 1), .s2) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_47 (lt3 : List ℕ) (r2 : ℕ) (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR (0 :: lt3) (((r2 + 2), .s2) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 (0 :: lt3) (((r2 + 1), .s2) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_48 (l3 : ℕ) (lt3 : List ℕ) (r2 : ℕ) (rt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mAR ((l3 + 1) :: lt3) (((r2 + 2), .s2) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mEL0 ((l3 + 1) :: lt3) (((r2 + 1), .s2) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR0_loop (L : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mAR0 L ((0, .s0) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAR0 (1 :: L) Rt := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR0_49 (L : List ℕ) :
    (evalSegCfg .mAR0 L []) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: L) ((0, .s0) :: []) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR0_50 (L : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mAR0 L ((0, .s1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAR00 (1 :: L) Rt := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR0_51 (L : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mAR0 L ((0, .s2) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: (1 :: L)) ((0, .s0) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR0_52 (L : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mAR0 L ((1, .s0) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAR (1 :: L) ((0, .s0) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR0_53 (L : List ℕ) (r2 : ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mAR0 L (((r2 + 2), .s0) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAR (1 :: L) (((r2 + 1), .s0) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR0_54 (L : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mAR0 L ((1, .s1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAR (1 :: L) ((0, .s1) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR0_55 (L : List ℕ) (r2 : ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mAR0 L (((r2 + 2), .s1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAR (1 :: L) (((r2 + 1), .s1) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR0_56 (L : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mAR0 L ((1, .s2) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAR (1 :: L) ((0, .s2) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR0_57 (L : List ℕ) (r2 : ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mAR0 L (((r2 + 2), .s2) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAR (1 :: L) (((r2 + 1), .s2) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR00_58 (L : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mAR00 L R) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: L) (bump1R R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mAR0_drain (L : List ℕ) (R : List (ℕ × Sep3)) :
    ∃ cfg', ((evalSegCfg .mAR0 L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction R generalizing L with
  | nil =>
    exact ⟨evalCfg (.mCL, (0 :: L), ((0, .s0) :: [])), step_mAR0_49 L, Or.inl ⟨(.mCL, (0 :: L), ((0, .s0) :: [])), trivial, rfl⟩⟩
  | cons hd Rt ih =>
    rcases hd with ⟨_ | d, _ | _ | _⟩
    · exact stepOut_trans (step_mAR0_loop L Rt) (ih (1 :: L))
    · exact ⟨evalCfg (.mAR00, (1 :: L), Rt), step_mAR0_50 L Rt, Or.inl ⟨(.mAR00, (1 :: L), Rt), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mCL, (0 :: (1 :: L)), ((0, .s0) :: Rt)), step_mAR0_51 L Rt, Or.inl ⟨(.mCL, (0 :: (1 :: L)), ((0, .s0) :: Rt)), trivial, rfl⟩⟩
    · rcases d with _ | r2
      · exact ⟨evalCfg (.mAR, (1 :: L), ((0, .s0) :: Rt)), step_mAR0_52 L Rt, Or.inl ⟨(.mAR, (1 :: L), ((0, .s0) :: Rt)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR, (1 :: L), (((r2 + 1), .s0) :: Rt)), step_mAR0_53 L r2 Rt, Or.inl ⟨(.mAR, (1 :: L), (((r2 + 1), .s0) :: Rt)), trivial, rfl⟩⟩
    · rcases d with _ | r2
      · exact ⟨evalCfg (.mAR, (1 :: L), ((0, .s1) :: Rt)), step_mAR0_54 L Rt, Or.inl ⟨(.mAR, (1 :: L), ((0, .s1) :: Rt)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR, (1 :: L), (((r2 + 1), .s1) :: Rt)), step_mAR0_55 L r2 Rt, Or.inl ⟨(.mAR, (1 :: L), (((r2 + 1), .s1) :: Rt)), trivial, rfl⟩⟩
    · rcases d with _ | r2
      · exact ⟨evalCfg (.mAR, (1 :: L), ((0, .s2) :: Rt)), step_mAR0_56 L Rt, Or.inl ⟨(.mAR, (1 :: L), ((0, .s2) :: Rt)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR, (1 :: L), (((r2 + 1), .s2) :: Rt)), step_mAR0_57 L r2 Rt, Or.inl ⟨(.mAR, (1 :: L), (((r2 + 1), .s2) :: Rt)), trivial, rfl⟩⟩

theorem segmented_step_sound (m : SegMode) (L : List ℕ) (R : List (ℕ × Sep3)) :
    ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mCL =>
    rcases L with _ | ⟨_ | l1, lt1⟩
    · exact ⟨evalCfg (.mEL0, [], (bump1R R)), step_mCL_1 R, Or.inl ⟨(.mEL0, [], (bump1R R)), trivial, rfl⟩⟩
    · rcases lt1 with _ | ⟨_ | l2, lt2⟩
      · exact ⟨evalCfg (.mCL, [], (bump1R (bump1R R))), step_mCL_2 R, Or.inl ⟨(.mCL, [], (bump1R (bump1R R))), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR, (push0L lt2), (bump1R R)), step_mCL_3 lt2 R, Or.inl ⟨(.mAR, (push0L lt2), (bump1R R)), trivial, rfl⟩⟩
      · rcases l2 with _ | l3
        · exact ⟨evalCfg (.mCL, (0 :: lt2), (bump1R (bump1R R))), step_mCL_4 lt2 R, Or.inl ⟨(.mCL, (0 :: lt2), (bump1R (bump1R R))), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mCL, ((l3 + 1) :: lt2), (bump1R (bump1R R))), step_mCL_5 l3 lt2 R, Or.inl ⟨(.mCL, ((l3 + 1) :: lt2), (bump1R (bump1R R))), trivial, rfl⟩⟩
    · rcases l1 with _ | l2
      · rcases step_mCL_6_halt lt1 R with ⟨cfg_h, hp, hh⟩; exact ⟨cfg_h, hp, Or.inr hh⟩
      · rcases l2 with _ | l3
        · exact ⟨evalCfg (.mEL0, (0 :: lt1), (bump1R R)), step_mCL_7 lt1 R, Or.inl ⟨(.mEL0, (0 :: lt1), (bump1R R)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL0, ((l3 + 1) :: lt1), (bump1R R)), step_mCL_8 l3 lt1 R, Or.inl ⟨(.mEL0, ((l3 + 1) :: lt1), (bump1R R)), trivial, rfl⟩⟩
  | mEL =>
    rcases L with _ | ⟨_ | l1, lt1⟩
    · exact ⟨evalCfg (.mAR0, [], (bump1R R)), step_mEL_9 R, Or.inl ⟨(.mAR0, [], (bump1R R)), trivial, rfl⟩⟩
    · rcases lt1 with _ | ⟨_ | l2, lt2⟩
      · exact ⟨evalCfg (.mAR00, [], R), step_mEL_10 R, Or.inl ⟨(.mAR00, [], R), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR, lt2, ((0, .s0) :: R)), step_mEL_11 lt2 R, Or.inl ⟨(.mAR, lt2, ((0, .s0) :: R)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR00, (l2 :: lt2), R), step_mEL_12 l2 lt2 R, Or.inl ⟨(.mAR00, (l2 :: lt2), R), trivial, rfl⟩⟩
    · rcases l1 with _ | l2
      · exact ⟨evalCfg (.mAR, lt1, (bump1R (bump1R R))), step_mEL_13 lt1 R, Or.inl ⟨(.mAR, lt1, (bump1R (bump1R R))), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR0, (l2 :: lt1), (bump1R R)), step_mEL_14 l2 lt1 R, Or.inl ⟨(.mAR0, (l2 :: lt1), (bump1R R)), trivial, rfl⟩⟩
  | mEL0 =>
    rcases L with _ | ⟨_ | l1, lt1⟩
    · exact ⟨evalCfg (.mAR0, [], ((0, .s0) :: R)), step_mEL0_15 R, Or.inl ⟨(.mAR0, [], ((0, .s0) :: R)), trivial, rfl⟩⟩
    · rcases lt1 with _ | ⟨_ | l2, lt2⟩
      · exact ⟨evalCfg (.mCL, (0 :: []), ((0, .s0) :: R)), step_mEL0_16 R, Or.inl ⟨(.mCL, (0 :: []), ((0, .s0) :: R)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR, lt2, ((0, .s1) :: R)), step_mEL0_17 lt2 R, Or.inl ⟨(.mAR, lt2, ((0, .s1) :: R)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCL, (0 :: (l2 :: lt2)), ((0, .s0) :: R)), step_mEL0_18 l2 lt2 R, Or.inl ⟨(.mCL, (0 :: (l2 :: lt2)), ((0, .s0) :: R)), trivial, rfl⟩⟩
    · rcases l1 with _ | l2
      · exact ⟨evalCfg (.mAR, lt1, ((1, .s0) :: R)), step_mEL0_19 lt1 R, Or.inl ⟨(.mAR, lt1, ((1, .s0) :: R)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR0, (l2 :: lt1), ((0, .s0) :: R)), step_mEL0_20 l2 lt1 R, Or.inl ⟨(.mAR0, (l2 :: lt1), ((0, .s0) :: R)), trivial, rfl⟩⟩
  | mAR =>
    rcases R with _ | ⟨⟨_ | r1, _ | _ | _⟩, rt1⟩
    · exact ⟨evalCfg (.mCL, (0 :: L), ((0, .s0) :: [])), step_mAR_21 L, Or.inl ⟨(.mCL, (0 :: L), ((0, .s0) :: [])), trivial, rfl⟩⟩
    · rcases rt1 with _ | ⟨⟨_ | r2, _ | _ | _⟩, rt2⟩
      · exact ⟨evalCfg (.mEL, (1 :: (push0L L)), []), step_mAR_22 L, Or.inl ⟨(.mEL, (1 :: (push0L L)), []), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL0, (0 :: (0 :: (push0L L))), rt2), step_mAR_23 L rt2, Or.inl ⟨(.mEL0, (0 :: (0 :: (push0L L))), rt2), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR, (push0L L), ((0, .s2) :: rt2)), step_mAR_24 L rt2, Or.inl ⟨(.mAR, (push0L L), ((0, .s2) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR, (push0L (push0L L)), ((1, .s1) :: rt2)), step_mAR_25 L rt2, Or.inl ⟨(.mAR, (push0L (push0L L)), ((1, .s1) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (0 :: (push0L L))), ((r2, .s0) :: rt2)), step_mAR_26 L r2 rt2, Or.inl ⟨(.mEL, (0 :: (0 :: (push0L L))), ((r2, .s0) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (0 :: (push0L L))), ((r2, .s1) :: rt2)), step_mAR_27 L r2 rt2, Or.inl ⟨(.mEL, (0 :: (0 :: (push0L L))), ((r2, .s1) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (0 :: (push0L L))), ((r2, .s2) :: rt2)), step_mAR_28 L r2 rt2, Or.inl ⟨(.mEL, (0 :: (0 :: (push0L L))), ((r2, .s2) :: rt2)), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mEL, (1 :: (push0L L)), rt1), step_mAR_29 L rt1, Or.inl ⟨(.mEL, (1 :: (push0L L)), rt1), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mEL0, (1 :: (push0L L)), rt1), step_mAR_30 L rt1, Or.inl ⟨(.mEL0, (1 :: (push0L L)), rt1), trivial, rfl⟩⟩
    · rcases r1 with _ | r2
      · rcases L with _ | ⟨_ | l3, lt3⟩
        · exact ⟨evalCfg (.mEL0, [], ((0, .s0) :: rt1)), step_mAR_31 rt1, Or.inl ⟨(.mEL0, [], ((0, .s0) :: rt1)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL0, (0 :: lt3), ((0, .s0) :: rt1)), step_mAR_32 lt3 rt1, Or.inl ⟨(.mEL0, (0 :: lt3), ((0, .s0) :: rt1)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL0, ((l3 + 1) :: lt3), ((0, .s0) :: rt1)), step_mAR_33 l3 lt3 rt1, Or.inl ⟨(.mEL0, ((l3 + 1) :: lt3), ((0, .s0) :: rt1)), trivial, rfl⟩⟩
      · rcases L with _ | ⟨_ | l3, lt3⟩
        · exact ⟨evalCfg (.mEL0, [], (((r2 + 1), .s0) :: rt1)), step_mAR_34 r2 rt1, Or.inl ⟨(.mEL0, [], (((r2 + 1), .s0) :: rt1)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL0, (0 :: lt3), (((r2 + 1), .s0) :: rt1)), step_mAR_35 lt3 r2 rt1, Or.inl ⟨(.mEL0, (0 :: lt3), (((r2 + 1), .s0) :: rt1)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL0, ((l3 + 1) :: lt3), (((r2 + 1), .s0) :: rt1)), step_mAR_36 l3 lt3 r2 rt1, Or.inl ⟨(.mEL0, ((l3 + 1) :: lt3), (((r2 + 1), .s0) :: rt1)), trivial, rfl⟩⟩
    · rcases r1 with _ | r2
      · rcases L with _ | ⟨_ | l3, lt3⟩
        · exact ⟨evalCfg (.mEL0, [], ((0, .s1) :: rt1)), step_mAR_37 rt1, Or.inl ⟨(.mEL0, [], ((0, .s1) :: rt1)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL0, (0 :: lt3), ((0, .s1) :: rt1)), step_mAR_38 lt3 rt1, Or.inl ⟨(.mEL0, (0 :: lt3), ((0, .s1) :: rt1)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL0, ((l3 + 1) :: lt3), ((0, .s1) :: rt1)), step_mAR_39 l3 lt3 rt1, Or.inl ⟨(.mEL0, ((l3 + 1) :: lt3), ((0, .s1) :: rt1)), trivial, rfl⟩⟩
      · rcases L with _ | ⟨_ | l3, lt3⟩
        · exact ⟨evalCfg (.mEL0, [], (((r2 + 1), .s1) :: rt1)), step_mAR_40 r2 rt1, Or.inl ⟨(.mEL0, [], (((r2 + 1), .s1) :: rt1)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL0, (0 :: lt3), (((r2 + 1), .s1) :: rt1)), step_mAR_41 lt3 r2 rt1, Or.inl ⟨(.mEL0, (0 :: lt3), (((r2 + 1), .s1) :: rt1)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL0, ((l3 + 1) :: lt3), (((r2 + 1), .s1) :: rt1)), step_mAR_42 l3 lt3 r2 rt1, Or.inl ⟨(.mEL0, ((l3 + 1) :: lt3), (((r2 + 1), .s1) :: rt1)), trivial, rfl⟩⟩
    · rcases r1 with _ | r2
      · rcases L with _ | ⟨_ | l3, lt3⟩
        · exact ⟨evalCfg (.mEL0, [], ((0, .s2) :: rt1)), step_mAR_43 rt1, Or.inl ⟨(.mEL0, [], ((0, .s2) :: rt1)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL0, (0 :: lt3), ((0, .s2) :: rt1)), step_mAR_44 lt3 rt1, Or.inl ⟨(.mEL0, (0 :: lt3), ((0, .s2) :: rt1)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL0, ((l3 + 1) :: lt3), ((0, .s2) :: rt1)), step_mAR_45 l3 lt3 rt1, Or.inl ⟨(.mEL0, ((l3 + 1) :: lt3), ((0, .s2) :: rt1)), trivial, rfl⟩⟩
      · rcases L with _ | ⟨_ | l3, lt3⟩
        · exact ⟨evalCfg (.mEL0, [], (((r2 + 1), .s2) :: rt1)), step_mAR_46 r2 rt1, Or.inl ⟨(.mEL0, [], (((r2 + 1), .s2) :: rt1)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL0, (0 :: lt3), (((r2 + 1), .s2) :: rt1)), step_mAR_47 lt3 r2 rt1, Or.inl ⟨(.mEL0, (0 :: lt3), (((r2 + 1), .s2) :: rt1)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL0, ((l3 + 1) :: lt3), (((r2 + 1), .s2) :: rt1)), step_mAR_48 l3 lt3 r2 rt1, Or.inl ⟨(.mEL0, ((l3 + 1) :: lt3), (((r2 + 1), .s2) :: rt1)), trivial, rfl⟩⟩
  | mAR0 => exact step_mAR0_drain L R
  | mAR00 =>
    exact ⟨evalCfg (.mCL, (0 :: L), (bump1R R)), step_mAR00_58 L R, Or.inl ⟨(.mCL, (0 :: L), (bump1R R)), trivial, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2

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
    ⟨[.mCL, .mEL, .mEL0, .mAR, .mAR0, .mAR00], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inr segsR_nowhere_dense)
    (Or.inr segsL_boundary_aligned)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RF_1LC0RA_1LD1LB_0LEHHH_1LA0LA_1RE1LD
