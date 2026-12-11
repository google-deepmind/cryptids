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
# Busy Beaver Machine `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RCHHH_1RF0LC

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 4, 1 => none
  | 5, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)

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

inductive SegMode where
  | mCL
  | mC0L
  | mAR
  | mA0R
  | mA00R
  | mFR
  | mF0R
deriving DecidableEq, Repr

@[simp]
def onesSepB : ℕ → Bool → List (Fin 2)
  | 0, false => [0]
  | 0, true => [0, 0]
  | d + 1, b => 1 :: onesSepB d b

@[simp]
def lWord (p : ℕ × Bool) : List (Fin 2) := 1 :: onesSepB p.1 p.2

@[simp]
def encLeft : List (ℕ × Bool) → zB
  | [] => default
  | p :: L => lWord p +> encLeft L

@[simp]
def rWord : ℕ → List (Fin 2)
  | 0 => [1]
  | z + 1 => 0 :: rWord z

@[simp]
def encRight : List ℕ → zB
  | [] => default
  | z :: R => rWord z +> encRight R

abbrev SegState := SegMode × List (ℕ × Bool) × List ℕ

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

theorem evalSegRegion_lWord (L : List (ℕ × Bool)) :
    evalSegRegion (.finWord (L.map lWord)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (lWord p) (evalSegRegion (.finWord (rest.map lWord))) default

theorem evalSegRegion_rWord (R : List ℕ) :
    evalSegRegion (.finWord (R.map rWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (rWord p) (evalSegRegion (.finWord (rest.map rWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List (ℕ × Bool)) (R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L :=
  evalSegRegion_lWord L

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List (ℕ × Bool)) (R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_rWord R

theorem enc_nth_zero (p : ℕ × Bool) (L : List (ℕ × Bool)) :
    (encLeft (p :: L)).nth 0 = 1 := by
  simp only [encLeft, lWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_0001_nil (d : ℕ) (b : Bool) :
    WordRunStack.NoFactor [0, 0, 0, 1] (lWord (d, b) +> (default : zB)) := by
  have hd : WordRunStack.NoFactor [0, 0, 0, 1] (default : zB) :=
    WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  induction d with
  | zero =>
    cases b <;> (
      simp only [lWord, onesSepB, ListBlank.append, zero_cons_default]
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) default hd 0
        (by decide) (by rw [WordRunStack.nth_cons_zero]; decide))
  | succ d ih =>
    change WordRunStack.NoFactor [0, 0, 0, 1] ((1 : Fin 2) >> (lWord (d, b) +> default))
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_0001_cons (d : ℕ) (b : Bool) (t : zB) (ht0 : t.nth 0 = 1)
    (ht : WordRunStack.NoFactor [0, 0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 0, 1] (lWord (d, b) +> t) := by
  induction d with
  | zero =>
    cases b with
    | false =>
      simp only [lWord, onesSepB, ListBlank.append]
      have h0 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ h0 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    | true =>
      simp only [lWord, onesSepB, ListBlank.append]
      have h0 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
      have h00 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (0 : Fin 2) _ h0 2 (by decide)
          (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, ht0]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ h00 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ d ih =>
    change WordRunStack.NoFactor [0, 0, 0, 1] ((1 : Fin 2) >> (lWord (d, b) +> t))
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_enc : ∀ L : List (ℕ × Bool), WordRunStack.NoFactor [0, 0, 0, 1] (encLeft L)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  | [(d, b)] => noFactor_0001_nil d b
  | (d, b) :: p :: L =>
    noFactor_0001_cons d b (encLeft (p :: L)) (enc_nth_zero p L)
      (noFactor_enc (p :: L))

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 1]
    (fun ⟨_, L, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_enc L)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List (ℕ × Bool) → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id []) (encRight R))
  | .mC0L, L, R => (applyView (.id [0]) (encLeft L)) <{{2}} (applyView (.id []) (encRight R))
  | .mAR, L, R => (applyView (.id []) (encLeft L)) {{0}}> (applyView (.id []) (encRight R))
  | .mA0R, L, R => (applyView (.id [0]) (encLeft L)) {{0}}> (applyView (.id []) (encRight R))
  | .mA00R, L, R => (applyView (.id [0, 0]) (encLeft L)) {{0}}> (applyView (.id []) (encRight R))
  | .mFR, L, R => (applyView (.id []) (encLeft L)) {{5}}> (applyView (.id []) (encRight R))
  | .mF0R, L, R => (applyView (.id [0]) (encLeft L)) {{5}}> (applyView (.id []) (encRight R))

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
  | mC0L =>
    refine ⟨2, .id [0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mAR =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mA0R =>
    refine ⟨0, .id [0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mA00R =>
    refine ⟨0, .id [0, 0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mFR =>
    refine ⟨5, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mF0R =>
    refine ⟨5, .id [0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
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
  | mCL => exact ⟨2, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩
  | mC0L => exact ⟨2, applyView (.id [0]) (encLeft L), Or.inr (Or.inl rfl)⟩
  | mAR => exact ⟨0, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mA0R => exact ⟨0, applyView (.id [0]) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mA00R => exact ⟨0, applyView (.id [0, 0]) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mFR => exact ⟨5, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mF0R => exact ⟨5, applyView (.id [0]) (encLeft L), Or.inr (Or.inr rfl)⟩

@[simp]
def bump1L : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => [(0, false)]
  | (d, b) :: xs => (d + 1, b) :: xs

theorem one_cons_encLeft (xs : List (ℕ × Bool)) :
    (1 : Fin 2) >> encLeft xs = encLeft (bump1L xs) := by
  rcases xs with _ | ⟨⟨d, b⟩, xs⟩ <;>
    simp [bump1L, encLeft, lWord, onesSepB, ListBlank.append, zero_cons_default]
@[simp]
def push0R : List ℕ → List ℕ
  | [] => []
  | z :: xs => (z + 1) :: xs

theorem zero_cons_encRight (xs : List ℕ) :
    (0 : Fin 2) >> encRight xs = encRight (push0R xs) := by
  cases xs <;> simp [push0R, encRight, rWord, ListBlank.append, zero_cons_default]

@[simp]
def s₀ : SegState := (.mCL, ((0, false) :: []), (0 :: []))

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mCL ((0, false) :: []) (0 :: []) := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, onesSepB,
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

theorem step_mCL_1 :
    (evalSegCfg .mCL [] []) [target_tm]⊢⁺
      evalSegCfg .mAR ((0, false) :: []) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_2 (rt2 : List ℕ) :
    (evalSegCfg .mCL [] (0 :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mAR ((0, false) :: []) (0 :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_3 (r2 : ℕ) (rt2 : List ℕ) :
    (evalSegCfg .mCL [] ((r2 + 1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mAR ((0, false) :: []) ((r2 + 1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_4 (lt1 : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mCL ((0, false) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mAR lt1 (1 :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_5 (lt1 : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mCL ((0, true) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mA0R lt1 (1 :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_6 (lt1 : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mCL ((1, false) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mA0R lt1 (0 :: (0 :: R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_7 (l2 : ℕ) (lt1 : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mCL (((l2 + 2), false) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mAR ((l2, false) :: lt1) (0 :: (0 :: R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_8 (lt1 : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mCL ((1, true) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mA00R lt1 (0 :: (0 :: R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_9 (l2 : ℕ) (lt1 : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mCL (((l2 + 2), true) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mAR ((l2, true) :: lt1) (0 :: (0 :: R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mC0L_10 (L : List (ℕ × Bool)) :
    (evalSegCfg .mC0L L []) [target_tm]⊢⁺
      evalSegCfg .mAR (bump1L L) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mC0L_11 (L : List (ℕ × Bool)) (rt1 : List ℕ) :
    (evalSegCfg .mC0L L (0 :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mAR (bump1L L) (0 :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mC0L_12 (L : List (ℕ × Bool)) (r1 : ℕ) (rt1 : List ℕ) :
    (evalSegCfg .mC0L L ((r1 + 1) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mAR (bump1L L) ((r1 + 1) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_13 (L : List (ℕ × Bool)) :
    (evalSegCfg .mAR L []) [target_tm]⊢⁺
      evalSegCfg .mCL (bump1L L) (0 :: []) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_14 (rt1 : List ℕ) :
    (evalSegCfg .mAR [] (0 :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mFR [] (1 :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_15 (lt2 : List (ℕ × Bool)) (rt1 : List ℕ) :
    (evalSegCfg .mAR ((0, false) :: lt2) (0 :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mF0R lt2 (0 :: (0 :: rt1)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_16 (lt2 : List (ℕ × Bool)) (rt1 : List ℕ) :
    (evalSegCfg .mAR ((0, true) :: lt2) (0 :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mAR ((0, false) :: lt2) (1 :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_17 (l2 : ℕ) (lt2 : List (ℕ × Bool)) (rt1 : List ℕ) :
    (evalSegCfg .mAR (((l2 + 1), false) :: lt2) (0 :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mFR ((l2, false) :: lt2) (0 :: (0 :: rt1)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_18 (l2 : ℕ) (lt2 : List (ℕ × Bool)) (rt1 : List ℕ) :
    (evalSegCfg .mAR (((l2 + 1), true) :: lt2) (0 :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mFR ((l2, true) :: lt2) (0 :: (0 :: rt1)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_19 (L : List (ℕ × Bool)) :
    (evalSegCfg .mAR L (1 :: [])) [target_tm]⊢⁺
      evalSegCfg .mA0R (bump1L (bump1L L)) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_20 (L : List (ℕ × Bool)) :
    (evalSegCfg .mAR L (1 :: (0 :: []))) [target_tm]⊢⁺
      evalSegCfg .mAR ((0, true) :: (bump1L (bump1L L))) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_21_halt (L : List (ℕ × Bool)) (rt4 : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mAR L (1 :: (0 :: (0 :: rt4)))) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mAR L (1 :: (0 :: (0 :: rt4)))) [target_tm]⊢⁺ (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> (encLeft L)))) {{4}}> ((1 : Fin 2) >> (encRight rt4))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, onesSepB,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm, Turing.ListBlank.head_cons]
theorem step_mAR_22 (L : List (ℕ × Bool)) (rt4 : List ℕ) :
    (evalSegCfg .mAR L (1 :: (0 :: (1 :: rt4)))) [target_tm]⊢⁺
      evalSegCfg .mCL ((0, true) :: (bump1L (bump1L L))) rt4 := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_23 (L : List (ℕ × Bool)) (rt4 : List ℕ) :
    (evalSegCfg .mAR L (1 :: (0 :: (2 :: rt4)))) [target_tm]⊢⁺
      evalSegCfg .mAR ((0, true) :: (bump1L (bump1L L))) (0 :: rt4) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_24 (L : List (ℕ × Bool)) (r6 : ℕ) (rt4 : List ℕ) :
    (evalSegCfg .mAR L (1 :: (0 :: ((r6 + 3) :: rt4)))) [target_tm]⊢⁺
      evalSegCfg .mAR ((0, true) :: (bump1L (bump1L L))) ((r6 + 1) :: rt4) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_25 (L : List (ℕ × Bool)) (rt3 : List ℕ) :
    (evalSegCfg .mAR L (1 :: (1 :: rt3))) [target_tm]⊢⁺
      evalSegCfg .mA0R (bump1L (bump1L L)) (0 :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_26 (L : List (ℕ × Bool)) (r4 : ℕ) (rt3 : List ℕ) :
    (evalSegCfg .mAR L (1 :: ((r4 + 2) :: rt3))) [target_tm]⊢⁺
      evalSegCfg .mA0R (bump1L (bump1L L)) ((r4 + 1) :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_27 (L : List (ℕ × Bool)) (r2 : ℕ) (rt1 : List ℕ) :
    (evalSegCfg .mAR L ((r2 + 2) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mCL (bump1L L) (0 :: (r2 :: rt1)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA0R_28 (L : List (ℕ × Bool)) :
    (evalSegCfg .mA0R L []) [target_tm]⊢⁺
      evalSegCfg .mCL ((0, false) :: L) (0 :: []) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA0R_29 (L : List (ℕ × Bool)) (rt1 : List ℕ) :
    (evalSegCfg .mA0R L (0 :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mFR L (1 :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA0R_30 (L : List (ℕ × Bool)) :
    (evalSegCfg .mA0R L (1 :: [])) [target_tm]⊢⁺
      evalSegCfg .mA0R ((1, false) :: L) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA0R_31 (L : List (ℕ × Bool)) :
    (evalSegCfg .mA0R L (1 :: (0 :: []))) [target_tm]⊢⁺
      evalSegCfg .mAR ((0, true) :: ((1, false) :: L)) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA0R_32_halt (L : List (ℕ × Bool)) (rt4 : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mA0R L (1 :: (0 :: (0 :: rt4)))) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mA0R L (1 :: (0 :: (0 :: rt4)))) [target_tm]⊢⁺ (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> (encLeft L))))) {{4}}> ((1 : Fin 2) >> (encRight rt4))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, onesSepB,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm, Turing.ListBlank.head_cons]
theorem step_mA0R_33 (L : List (ℕ × Bool)) (rt4 : List ℕ) :
    (evalSegCfg .mA0R L (1 :: (0 :: (1 :: rt4)))) [target_tm]⊢⁺
      evalSegCfg .mCL ((0, true) :: ((1, false) :: L)) rt4 := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA0R_34 (L : List (ℕ × Bool)) (rt4 : List ℕ) :
    (evalSegCfg .mA0R L (1 :: (0 :: (2 :: rt4)))) [target_tm]⊢⁺
      evalSegCfg .mAR ((0, true) :: ((1, false) :: L)) (0 :: rt4) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA0R_35 (L : List (ℕ × Bool)) (r6 : ℕ) (rt4 : List ℕ) :
    (evalSegCfg .mA0R L (1 :: (0 :: ((r6 + 3) :: rt4)))) [target_tm]⊢⁺
      evalSegCfg .mAR ((0, true) :: ((1, false) :: L)) ((r6 + 1) :: rt4) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA0R_36 (L : List (ℕ × Bool)) (rt3 : List ℕ) :
    (evalSegCfg .mA0R L (1 :: (1 :: rt3))) [target_tm]⊢⁺
      evalSegCfg .mA0R ((1, false) :: L) (0 :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA0R_37 (L : List (ℕ × Bool)) (r4 : ℕ) (rt3 : List ℕ) :
    (evalSegCfg .mA0R L (1 :: ((r4 + 2) :: rt3))) [target_tm]⊢⁺
      evalSegCfg .mA0R ((1, false) :: L) ((r4 + 1) :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA0R_38 (L : List (ℕ × Bool)) (r2 : ℕ) (rt1 : List ℕ) :
    (evalSegCfg .mA0R L ((r2 + 2) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mCL ((0, false) :: L) (0 :: (r2 :: rt1)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA00R_39 (L : List (ℕ × Bool)) :
    (evalSegCfg .mA00R L []) [target_tm]⊢⁺
      evalSegCfg .mCL ((0, true) :: L) (0 :: []) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA00R_40 (L : List (ℕ × Bool)) (rt1 : List ℕ) :
    (evalSegCfg .mA00R L (0 :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mF0R L (1 :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA00R_41 (L : List (ℕ × Bool)) :
    (evalSegCfg .mA00R L (1 :: [])) [target_tm]⊢⁺
      evalSegCfg .mA0R ((1, true) :: L) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA00R_42 (L : List (ℕ × Bool)) :
    (evalSegCfg .mA00R L (1 :: (0 :: []))) [target_tm]⊢⁺
      evalSegCfg .mAR ((0, true) :: ((1, true) :: L)) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA00R_43_halt (L : List (ℕ × Bool)) (rt4 : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mA00R L (1 :: (0 :: (0 :: rt4)))) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mA00R L (1 :: (0 :: (0 :: rt4)))) [target_tm]⊢⁺ (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> (encLeft L)))))) {{4}}> ((1 : Fin 2) >> (encRight rt4))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, onesSepB,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm, Turing.ListBlank.head_cons]
theorem step_mA00R_44 (L : List (ℕ × Bool)) (rt4 : List ℕ) :
    (evalSegCfg .mA00R L (1 :: (0 :: (1 :: rt4)))) [target_tm]⊢⁺
      evalSegCfg .mCL ((0, true) :: ((1, true) :: L)) rt4 := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA00R_45 (L : List (ℕ × Bool)) (rt4 : List ℕ) :
    (evalSegCfg .mA00R L (1 :: (0 :: (2 :: rt4)))) [target_tm]⊢⁺
      evalSegCfg .mAR ((0, true) :: ((1, true) :: L)) (0 :: rt4) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA00R_46 (L : List (ℕ × Bool)) (r6 : ℕ) (rt4 : List ℕ) :
    (evalSegCfg .mA00R L (1 :: (0 :: ((r6 + 3) :: rt4)))) [target_tm]⊢⁺
      evalSegCfg .mAR ((0, true) :: ((1, true) :: L)) ((r6 + 1) :: rt4) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA00R_47 (L : List (ℕ × Bool)) (rt3 : List ℕ) :
    (evalSegCfg .mA00R L (1 :: (1 :: rt3))) [target_tm]⊢⁺
      evalSegCfg .mA0R ((1, true) :: L) (0 :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA00R_48 (L : List (ℕ × Bool)) (r4 : ℕ) (rt3 : List ℕ) :
    (evalSegCfg .mA00R L (1 :: ((r4 + 2) :: rt3))) [target_tm]⊢⁺
      evalSegCfg .mA0R ((1, true) :: L) ((r4 + 1) :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA00R_49 (L : List (ℕ × Bool)) (r2 : ℕ) (rt1 : List ℕ) :
    (evalSegCfg .mA00R L ((r2 + 2) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mCL ((0, true) :: L) (0 :: (r2 :: rt1)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mFR_succ_loop (z : ℕ) (L : List (ℕ × Bool)) (Rt : List ℕ) :
    (evalSegCfg .mFR L ((z + 1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mFR (bump1L L) (z :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mFR_50 (L : List (ℕ × Bool)) :
    (evalSegCfg .mFR L []) [target_tm]⊢⁺
      evalSegCfg .mFR (bump1L L) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mFR_51 (Rt : List ℕ) :
    (evalSegCfg .mFR [] (0 :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL [] (push0R Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mFR_52 (lt2 : List (ℕ × Bool)) (Rt : List ℕ) :
    (evalSegCfg .mFR ((0, false) :: lt2) (0 :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL ((0, false) :: lt2) (push0R Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mFR_53 (lt2 : List (ℕ × Bool)) (Rt : List ℕ) :
    (evalSegCfg .mFR ((0, true) :: lt2) (0 :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL ((0, true) :: lt2) (push0R Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mFR_54 (l2 : ℕ) (lt2 : List (ℕ × Bool)) (Rt : List ℕ) :
    (evalSegCfg .mFR (((l2 + 1), false) :: lt2) (0 :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL (((l2 + 1), false) :: lt2) (push0R Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mFR_55 (l2 : ℕ) (lt2 : List (ℕ × Bool)) (Rt : List ℕ) :
    (evalSegCfg .mFR (((l2 + 1), true) :: lt2) (0 :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL (((l2 + 1), true) :: lt2) (push0R Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mF0R_56 (L : List (ℕ × Bool)) :
    (evalSegCfg .mF0R L []) [target_tm]⊢⁺
      evalSegCfg .mFR ((0, false) :: L) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mF0R_57 (L : List (ℕ × Bool)) (rt1 : List ℕ) :
    (evalSegCfg .mF0R L (0 :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mC0L L (push0R rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mF0R_58 (L : List (ℕ × Bool)) (rt1 : List ℕ) :
    (evalSegCfg .mF0R L (1 :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mFR ((0, false) :: L) (0 :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mF0R_59 (L : List (ℕ × Bool)) (r2 : ℕ) (rt1 : List ℕ) :
    (evalSegCfg .mF0R L ((r2 + 2) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mFR ((0, false) :: L) ((r2 + 1) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSepB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mFR_cons_drain (z : ℕ) (L : List (ℕ × Bool)) (Rt : List ℕ) :
    ∃ cfg', ((evalSegCfg .mFR L (z :: Rt)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction z generalizing L with
  | zero =>
    rcases L with _ | ⟨⟨_ | l2, _ | _⟩, lt2⟩
    · exact ⟨evalCfg (.mCL, [], (push0R Rt)), step_mFR_51 Rt, Or.inl ⟨(.mCL, [], (push0R Rt)), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mCL, ((0, false) :: lt2), (push0R Rt)), step_mFR_52 lt2 Rt, Or.inl ⟨(.mCL, ((0, false) :: lt2), (push0R Rt)), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mCL, ((0, true) :: lt2), (push0R Rt)), step_mFR_53 lt2 Rt, Or.inl ⟨(.mCL, ((0, true) :: lt2), (push0R Rt)), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mCL, (((l2 + 1), false) :: lt2), (push0R Rt)), step_mFR_54 l2 lt2 Rt, Or.inl ⟨(.mCL, (((l2 + 1), false) :: lt2), (push0R Rt)), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mCL, (((l2 + 1), true) :: lt2), (push0R Rt)), step_mFR_55 l2 lt2 Rt, Or.inl ⟨(.mCL, (((l2 + 1), true) :: lt2), (push0R Rt)), trivial, rfl⟩⟩
  | succ z ih =>
    exact stepOut_trans (step_mFR_succ_loop z L Rt) (ih (bump1L L))

theorem step_mA0R_one_drain (L : List (ℕ × Bool)) (rt1 : List ℕ) :
    ∃ cfg', ((evalSegCfg .mA0R L (1 :: rt1)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction rt1 generalizing L with
  | nil =>
    exact ⟨evalCfg (.mA0R, ((1, false) :: L), []), step_mA0R_30 L, Or.inl ⟨(.mA0R, ((1, false) :: L), []), trivial, rfl⟩⟩
  | cons d rt3 ih =>
    rcases d with _ | _ | r4
    · rcases rt3 with _ | ⟨_ | r4, rt4⟩
      · exact ⟨evalCfg (.mAR, ((0, true) :: ((1, false) :: L)), []), step_mA0R_31 L, Or.inl ⟨(.mAR, ((0, true) :: ((1, false) :: L)), []), trivial, rfl⟩⟩
      · rcases step_mA0R_32_halt L rt4 with ⟨cfg_h, hp, hh⟩; exact ⟨cfg_h, hp, Or.inr hh⟩
      · rcases r4 with _ | r5
        · exact ⟨evalCfg (.mCL, ((0, true) :: ((1, false) :: L)), rt4), step_mA0R_33 L rt4, Or.inl ⟨(.mCL, ((0, true) :: ((1, false) :: L)), rt4), trivial, rfl⟩⟩
        · rcases r5 with _ | r6
          · exact ⟨evalCfg (.mAR, ((0, true) :: ((1, false) :: L)), (0 :: rt4)), step_mA0R_34 L rt4, Or.inl ⟨(.mAR, ((0, true) :: ((1, false) :: L)), (0 :: rt4)), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mAR, ((0, true) :: ((1, false) :: L)), ((r6 + 1) :: rt4)), step_mA0R_35 L r6 rt4, Or.inl ⟨(.mAR, ((0, true) :: ((1, false) :: L)), ((r6 + 1) :: rt4)), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mA0R, ((1, false) :: L), (0 :: rt3)), step_mA0R_36 L rt3, Or.inl ⟨(.mA0R, ((1, false) :: L), (0 :: rt3)), trivial, rfl⟩⟩
    · rcases r4 with _ | r5
      · exact stepOut_trans (step_mA0R_37 L 0 rt3) (ih ((1, false) :: L))
      · exact ⟨evalCfg (.mA0R, ((1, false) :: L), ((r5 + 2) :: rt3)), step_mA0R_37 L (r5 + 1) rt3, Or.inl ⟨(.mA0R, ((1, false) :: L), ((r5 + 2) :: rt3)), trivial, rfl⟩⟩

theorem segmented_step_sound (m : SegMode) (L : List (ℕ × Bool)) (R : List ℕ) :
    ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mCL =>
    rcases L with _ | ⟨⟨_ | l1, _ | _⟩, lt1⟩
    · rcases R with _ | ⟨_ | r2, rt2⟩
      · exact ⟨evalCfg (.mAR, ((0, false) :: []), []), step_mCL_1, Or.inl ⟨(.mAR, ((0, false) :: []), []), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR, ((0, false) :: []), (0 :: rt2)), step_mCL_2 rt2, Or.inl ⟨(.mAR, ((0, false) :: []), (0 :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR, ((0, false) :: []), ((r2 + 1) :: rt2)), step_mCL_3 r2 rt2, Or.inl ⟨(.mAR, ((0, false) :: []), ((r2 + 1) :: rt2)), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mAR, lt1, (1 :: R)), step_mCL_4 lt1 R, Or.inl ⟨(.mAR, lt1, (1 :: R)), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mA0R, lt1, (1 :: R)), step_mCL_5 lt1 R, Or.inl ⟨(.mA0R, lt1, (1 :: R)), trivial, rfl⟩⟩
    · rcases l1 with _ | l2
      · exact ⟨evalCfg (.mA0R, lt1, (0 :: (0 :: R))), step_mCL_6 lt1 R, Or.inl ⟨(.mA0R, lt1, (0 :: (0 :: R))), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR, ((l2, false) :: lt1), (0 :: (0 :: R))), step_mCL_7 l2 lt1 R, Or.inl ⟨(.mAR, ((l2, false) :: lt1), (0 :: (0 :: R))), trivial, rfl⟩⟩
    · rcases l1 with _ | l2
      · exact ⟨evalCfg (.mA00R, lt1, (0 :: (0 :: R))), step_mCL_8 lt1 R, Or.inl ⟨(.mA00R, lt1, (0 :: (0 :: R))), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR, ((l2, true) :: lt1), (0 :: (0 :: R))), step_mCL_9 l2 lt1 R, Or.inl ⟨(.mAR, ((l2, true) :: lt1), (0 :: (0 :: R))), trivial, rfl⟩⟩
  | mC0L =>
    rcases R with _ | ⟨_ | r1, rt1⟩
    · exact ⟨evalCfg (.mAR, (bump1L L), []), step_mC0L_10 L, Or.inl ⟨(.mAR, (bump1L L), []), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mAR, (bump1L L), (0 :: rt1)), step_mC0L_11 L rt1, Or.inl ⟨(.mAR, (bump1L L), (0 :: rt1)), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mAR, (bump1L L), ((r1 + 1) :: rt1)), step_mC0L_12 L r1 rt1, Or.inl ⟨(.mAR, (bump1L L), ((r1 + 1) :: rt1)), trivial, rfl⟩⟩
  | mAR =>
    rcases R with _ | ⟨_ | r1, rt1⟩
    · exact ⟨evalCfg (.mCL, (bump1L L), (0 :: [])), step_mAR_13 L, Or.inl ⟨(.mCL, (bump1L L), (0 :: [])), trivial, rfl⟩⟩
    · rcases L with _ | ⟨⟨_ | l2, _ | _⟩, lt2⟩
      · exact ⟨evalCfg (.mFR, [], (1 :: rt1)), step_mAR_14 rt1, Or.inl ⟨(.mFR, [], (1 :: rt1)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mF0R, lt2, (0 :: (0 :: rt1))), step_mAR_15 lt2 rt1, Or.inl ⟨(.mF0R, lt2, (0 :: (0 :: rt1))), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR, ((0, false) :: lt2), (1 :: rt1)), step_mAR_16 lt2 rt1, Or.inl ⟨(.mAR, ((0, false) :: lt2), (1 :: rt1)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mFR, ((l2, false) :: lt2), (0 :: (0 :: rt1))), step_mAR_17 l2 lt2 rt1, Or.inl ⟨(.mFR, ((l2, false) :: lt2), (0 :: (0 :: rt1))), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mFR, ((l2, true) :: lt2), (0 :: (0 :: rt1))), step_mAR_18 l2 lt2 rt1, Or.inl ⟨(.mFR, ((l2, true) :: lt2), (0 :: (0 :: rt1))), trivial, rfl⟩⟩
    · rcases r1 with _ | r2
      · rcases rt1 with _ | ⟨_ | r3, rt3⟩
        · exact ⟨evalCfg (.mA0R, (bump1L (bump1L L)), []), step_mAR_19 L, Or.inl ⟨(.mA0R, (bump1L (bump1L L)), []), trivial, rfl⟩⟩
        · rcases rt3 with _ | ⟨_ | r4, rt4⟩
          · exact ⟨evalCfg (.mAR, ((0, true) :: (bump1L (bump1L L))), []), step_mAR_20 L, Or.inl ⟨(.mAR, ((0, true) :: (bump1L (bump1L L))), []), trivial, rfl⟩⟩
          · rcases step_mAR_21_halt L rt4 with ⟨cfg_h, hp, hh⟩; exact ⟨cfg_h, hp, Or.inr hh⟩
          · rcases r4 with _ | r5
            · exact ⟨evalCfg (.mCL, ((0, true) :: (bump1L (bump1L L))), rt4), step_mAR_22 L rt4, Or.inl ⟨(.mCL, ((0, true) :: (bump1L (bump1L L))), rt4), trivial, rfl⟩⟩
            · rcases r5 with _ | r6
              · exact ⟨evalCfg (.mAR, ((0, true) :: (bump1L (bump1L L))), (0 :: rt4)), step_mAR_23 L rt4, Or.inl ⟨(.mAR, ((0, true) :: (bump1L (bump1L L))), (0 :: rt4)), trivial, rfl⟩⟩
              · exact ⟨evalCfg (.mAR, ((0, true) :: (bump1L (bump1L L))), ((r6 + 1) :: rt4)), step_mAR_24 L r6 rt4, Or.inl ⟨(.mAR, ((0, true) :: (bump1L (bump1L L))), ((r6 + 1) :: rt4)), trivial, rfl⟩⟩
        · rcases r3 with _ | r4
          · exact ⟨evalCfg (.mA0R, (bump1L (bump1L L)), (0 :: rt3)), step_mAR_25 L rt3, Or.inl ⟨(.mA0R, (bump1L (bump1L L)), (0 :: rt3)), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mA0R, (bump1L (bump1L L)), ((r4 + 1) :: rt3)), step_mAR_26 L r4 rt3, Or.inl ⟨(.mA0R, (bump1L (bump1L L)), ((r4 + 1) :: rt3)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCL, (bump1L L), (0 :: (r2 :: rt1))), step_mAR_27 L r2 rt1, Or.inl ⟨(.mCL, (bump1L L), (0 :: (r2 :: rt1))), trivial, rfl⟩⟩
  | mA0R =>
    rcases R with _ | ⟨_ | r1, rt1⟩
    · exact ⟨evalCfg (.mCL, ((0, false) :: L), (0 :: [])), step_mA0R_28 L, Or.inl ⟨(.mCL, ((0, false) :: L), (0 :: [])), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mFR, L, (1 :: rt1)), step_mA0R_29 L rt1, Or.inl ⟨(.mFR, L, (1 :: rt1)), trivial, rfl⟩⟩
    · rcases r1 with _ | r2
      · exact step_mA0R_one_drain L rt1
      · exact ⟨evalCfg (.mCL, ((0, false) :: L), (0 :: (r2 :: rt1))), step_mA0R_38 L r2 rt1, Or.inl ⟨(.mCL, ((0, false) :: L), (0 :: (r2 :: rt1))), trivial, rfl⟩⟩
  | mA00R =>
    rcases R with _ | ⟨_ | r1, rt1⟩
    · exact ⟨evalCfg (.mCL, ((0, true) :: L), (0 :: [])), step_mA00R_39 L, Or.inl ⟨(.mCL, ((0, true) :: L), (0 :: [])), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mF0R, L, (1 :: rt1)), step_mA00R_40 L rt1, Or.inl ⟨(.mF0R, L, (1 :: rt1)), trivial, rfl⟩⟩
    · rcases r1 with _ | r2
      · rcases rt1 with _ | ⟨_ | r3, rt3⟩
        · exact ⟨evalCfg (.mA0R, ((1, true) :: L), []), step_mA00R_41 L, Or.inl ⟨(.mA0R, ((1, true) :: L), []), trivial, rfl⟩⟩
        · rcases rt3 with _ | ⟨_ | r4, rt4⟩
          · exact ⟨evalCfg (.mAR, ((0, true) :: ((1, true) :: L)), []), step_mA00R_42 L, Or.inl ⟨(.mAR, ((0, true) :: ((1, true) :: L)), []), trivial, rfl⟩⟩
          · rcases step_mA00R_43_halt L rt4 with ⟨cfg_h, hp, hh⟩; exact ⟨cfg_h, hp, Or.inr hh⟩
          · rcases r4 with _ | r5
            · exact ⟨evalCfg (.mCL, ((0, true) :: ((1, true) :: L)), rt4), step_mA00R_44 L rt4, Or.inl ⟨(.mCL, ((0, true) :: ((1, true) :: L)), rt4), trivial, rfl⟩⟩
            · rcases r5 with _ | r6
              · exact ⟨evalCfg (.mAR, ((0, true) :: ((1, true) :: L)), (0 :: rt4)), step_mA00R_45 L rt4, Or.inl ⟨(.mAR, ((0, true) :: ((1, true) :: L)), (0 :: rt4)), trivial, rfl⟩⟩
              · exact ⟨evalCfg (.mAR, ((0, true) :: ((1, true) :: L)), ((r6 + 1) :: rt4)), step_mA00R_46 L r6 rt4, Or.inl ⟨(.mAR, ((0, true) :: ((1, true) :: L)), ((r6 + 1) :: rt4)), trivial, rfl⟩⟩
        · rcases r3 with _ | r4
          · exact ⟨evalCfg (.mA0R, ((1, true) :: L), (0 :: rt3)), step_mA00R_47 L rt3, Or.inl ⟨(.mA0R, ((1, true) :: L), (0 :: rt3)), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mA0R, ((1, true) :: L), ((r4 + 1) :: rt3)), step_mA00R_48 L r4 rt3, Or.inl ⟨(.mA0R, ((1, true) :: L), ((r4 + 1) :: rt3)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCL, ((0, true) :: L), (0 :: (r2 :: rt1))), step_mA00R_49 L r2 rt1, Or.inl ⟨(.mCL, ((0, true) :: L), (0 :: (r2 :: rt1))), trivial, rfl⟩⟩
  | mFR =>
    rcases R with _ | ⟨z, Rt⟩
    · exact ⟨evalCfg (.mFR, (bump1L L), []), step_mFR_50 L, Or.inl ⟨(.mFR, (bump1L L), []), trivial, rfl⟩⟩
    · exact step_mFR_cons_drain z L Rt
  | mF0R =>
    rcases R with _ | ⟨_ | r1, rt1⟩
    · exact ⟨evalCfg (.mFR, ((0, false) :: L), []), step_mF0R_56 L, Or.inl ⟨(.mFR, ((0, false) :: L), []), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mC0L, L, (push0R rt1)), step_mF0R_57 L rt1, Or.inl ⟨(.mC0L, L, (push0R rt1)), trivial, rfl⟩⟩
    · rcases r1 with _ | r2
      · exact ⟨evalCfg (.mFR, ((0, false) :: L), (0 :: rt1)), step_mF0R_58 L rt1, Or.inl ⟨(.mFR, ((0, false) :: L), (0 :: rt1)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mFR, ((0, false) :: L), ((r2 + 1) :: rt1)), step_mF0R_59 L r2 rt1, Or.inl ⟨(.mFR, ((0, false) :: L), ((r2 + 1) :: rt1)), trivial, rfl⟩⟩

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
    ⟨[.mCL, .mC0L, .mAR, .mA0R, .mA00R, .mFR, .mF0R], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inr segsR_boundary_aligned)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RCHHH_1RF0LC
