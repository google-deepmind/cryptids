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
# Busy Beaver Machine `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 2, Stmt.write 1 Dir.right)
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
local macro "execute" : tactic =>
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1))

inductive SegMode where
  | mCR
  | mDL
  | mEL
deriving DecidableEq, Repr

@[simp]
def w111Aux : ℕ → Bool → List (Fin 2)
  | 0, false => [1, 0]
  | 0, true => [1, 1, 0]
  | z + 1, b => 0 :: w111Aux z b

@[simp]
def lWord (p : ℕ × Bool) : List (Fin 2) := w111Aux p.1 p.2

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

theorem noFactor_111_word (z : ℕ) (b : Bool) (t : zB)
    (ht : WordRunStack.NoFactor [1, 1, 1] t) :
    WordRunStack.NoFactor [1, 1, 1] (w111Aux z b +> t) := by
  induction z with
  | zero =>
    cases b with
    | false =>
      simp only [w111Aux, ListBlank.append]
      have h0 : WordRunStack.NoFactor [1, 1, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] (0 : Fin 2) t ht 0 (by decide)
          (by rw [WordRunStack.nth_cons_zero]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] (1 : Fin 2) _ h0 1 (by decide)
        (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
    | true =>
      simp only [w111Aux, ListBlank.append]
      have h0 : WordRunStack.NoFactor [1, 1, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] (0 : Fin 2) t ht 0 (by decide)
          (by rw [WordRunStack.nth_cons_zero]; decide)
      have h10 : WordRunStack.NoFactor [1, 1, 1] ((1 : Fin 2) >> (0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] (1 : Fin 2) _ h0 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] (1 : Fin 2) _ h10 2 (by decide)
        (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  | succ z ih =>
    simp only [w111Aux, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] (0 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_enc : ∀ L : List (ℕ × Bool), WordRunStack.NoFactor [1, 1, 1] (encLeft L)
  | [] => WordRunStack.noFactor_default [1, 1, 1] 0 (by decide) (by decide)
  | (z, b) :: L => noFactor_111_word z b (encLeft L) (noFactor_enc L)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [1, 1, 1]
    (fun ⟨_, L, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_enc L)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List (ℕ × Bool) → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mCR, L, R => (applyView (.id []) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))
  | .mDL, L, R => (applyView (.id []) (encLeft L)) <{{3}} (applyView (.id []) (encRight R))
  | .mEL, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id []) (encRight R))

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
  | mCR =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mDL =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mEL =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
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
  | mCR => exact ⟨2, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mDL => exact ⟨3, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩
  | mEL => exact ⟨4, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩

@[simp]
def push0L : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => []
  | (z, b) :: xs => (z + 1, b) :: xs

theorem zero_cons_encLeft (xs : List (ℕ × Bool)) :
    (0 : Fin 2) >> encLeft xs = encLeft (push0L xs) := by
  rcases xs with _ | ⟨⟨z, b⟩, xs⟩ <;>
    simp [push0L, encLeft, lWord, w111Aux, ListBlank.append, zero_cons_default]
@[simp]
def push0R : List ℕ → List ℕ
  | [] => []
  | z :: xs => (z + 1) :: xs

theorem zero_cons_encRight (xs : List ℕ) :
    (0 : Fin 2) >> encRight xs = encRight (push0R xs) := by
  cases xs <;> simp [push0R, encRight, rWord, ListBlank.append, zero_cons_default]

@[simp]
def s₀ : SegState := (.mCR, [], (0 :: (0 :: [])))

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mCR [] (0 :: (0 :: [])) := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, w111Aux,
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

theorem step_mCR_succ2_loop (z : ℕ) (L : List (ℕ × Bool)) (Rt : List ℕ) :
    (evalSegCfg .mCR L ((z + 2) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCR ((0, false) :: L) (z :: Rt) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCR_1 (L : List (ℕ × Bool)) :
    (evalSegCfg .mCR L []) [target_tm]⊢⁺
      evalSegCfg .mCR ((0, false) :: L) [] := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCR_2 (Rt : List ℕ) :
    (evalSegCfg .mCR [] (0 :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mDL [] (push0R Rt) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCR_3 (lt2 : List (ℕ × Bool)) (Rt : List ℕ) :
    (evalSegCfg .mCR ((0, false) :: lt2) (0 :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mDL ((0, false) :: lt2) (push0R Rt) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCR_4 (lt2 : List (ℕ × Bool)) (Rt : List ℕ) :
    (evalSegCfg .mCR ((0, true) :: lt2) (0 :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mDL ((0, true) :: lt2) (push0R Rt) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCR_5 (l2 : ℕ) (lt2 : List (ℕ × Bool)) (Rt : List ℕ) :
    (evalSegCfg .mCR (((l2 + 1), false) :: lt2) (0 :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mDL (((l2 + 1), false) :: lt2) (push0R Rt) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCR_6 (l2 : ℕ) (lt2 : List (ℕ × Bool)) (Rt : List ℕ) :
    (evalSegCfg .mCR (((l2 + 1), true) :: lt2) (0 :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mDL (((l2 + 1), true) :: lt2) (push0R Rt) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCR_7 (L : List (ℕ × Bool)) :
    (evalSegCfg .mCR L (1 :: [])) [target_tm]⊢⁺
      evalSegCfg .mDL ((1, false) :: L) [] := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCR_8 (L : List (ℕ × Bool)) (rt3 : List ℕ) :
    (evalSegCfg .mCR L (1 :: (0 :: rt3))) [target_tm]⊢⁺
      evalSegCfg .mDL ((0, true) :: L) rt3 := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCR_9 (L : List (ℕ × Bool)) (r3 : ℕ) (rt3 : List ℕ) :
    (evalSegCfg .mCR L (1 :: ((r3 + 1) :: rt3))) [target_tm]⊢⁺
      evalSegCfg .mDL ((1, false) :: L) (r3 :: rt3) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDL_10 (R : List ℕ) :
    (evalSegCfg .mDL [] R) [target_tm]⊢⁺
      evalSegCfg .mEL [] (push0R R) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDL_11 (lt1 : List (ℕ × Bool)) :
    (evalSegCfg .mDL ((0, false) :: lt1) []) [target_tm]⊢⁺
      evalSegCfg .mCR (push0L (push0L lt1)) (0 :: (0 :: [])) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDL_12_halt (lt1 : List (ℕ × Bool)) (rt2 : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mDL ((0, false) :: lt1) (0 :: rt2)) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mDL ((0, false) :: lt1) (0 :: rt2)) [target_tm]⊢⁺ (((0 : Fin 2) >> ((0 : Fin 2) >> (encLeft lt1))) {{0}}> ((1 : Fin 2) >> (encRight rt2))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, w111Aux,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm, Turing.ListBlank.head_cons]
theorem step_mDL_13 (lt1 : List (ℕ × Bool)) (rt2 : List ℕ) :
    (evalSegCfg .mDL ((0, false) :: lt1) (1 :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mDL ((0, false) :: (push0L lt1)) (push0R rt2) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDL_14 (lt1 : List (ℕ × Bool)) (r3 : ℕ) (rt2 : List ℕ) :
    (evalSegCfg .mDL ((0, false) :: lt1) ((r3 + 2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCR (push0L (push0L lt1)) (0 :: (0 :: (r3 :: rt2))) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDL_15 (lt1 : List (ℕ × Bool)) :
    (evalSegCfg .mDL ((0, true) :: lt1) []) [target_tm]⊢⁺
      evalSegCfg .mCR ((1, false) :: lt1) (0 :: (0 :: [])) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDL_16_halt (lt1 : List (ℕ × Bool)) (rt2 : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mDL ((0, true) :: lt1) (0 :: rt2)) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mDL ((0, true) :: lt1) (0 :: rt2)) [target_tm]⊢⁺ (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> (encLeft lt1)))) {{0}}> ((1 : Fin 2) >> (encRight rt2))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, w111Aux,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm, Turing.ListBlank.head_cons]
theorem step_mDL_17 (lt1 : List (ℕ × Bool)) (rt2 : List ℕ) :
    (evalSegCfg .mDL ((0, true) :: lt1) (1 :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mDL ((0, false) :: ((0, false) :: lt1)) (push0R rt2) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDL_18 (lt1 : List (ℕ × Bool)) (r3 : ℕ) (rt2 : List ℕ) :
    (evalSegCfg .mDL ((0, true) :: lt1) ((r3 + 2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCR ((1, false) :: lt1) (0 :: (0 :: (r3 :: rt2))) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDL_19 (lt1 : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mDL ((1, false) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mEL ((0, false) :: lt1) (push0R R) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDL_20 (l2 : ℕ) (lt1 : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mDL (((l2 + 2), false) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mEL (((l2 + 1), false) :: lt1) (push0R R) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDL_21 (lt1 : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mDL ((1, true) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mEL ((0, true) :: lt1) (push0R R) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDL_22 (l2 : ℕ) (lt1 : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mDL (((l2 + 2), true) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mEL (((l2 + 1), true) :: lt1) (push0R R) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_23 (R : List ℕ) :
    (evalSegCfg .mEL [] R) [target_tm]⊢⁺
      evalSegCfg .mCR [] (push0R (push0R R)) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_24 (lt1 : List (ℕ × Bool)) :
    (evalSegCfg .mEL ((0, false) :: lt1) []) [target_tm]⊢⁺
      evalSegCfg .mCR ((0, false) :: lt1) (0 :: (0 :: [])) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_25_halt (lt1 : List (ℕ × Bool)) (rt2 : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mEL ((0, false) :: lt1) (0 :: rt2)) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mEL ((0, false) :: lt1) (0 :: rt2)) [target_tm]⊢⁺ (((1 : Fin 2) >> ((0 : Fin 2) >> (encLeft lt1))) {{0}}> ((1 : Fin 2) >> (encRight rt2))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, w111Aux,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm, Turing.ListBlank.head_cons]
theorem step_mEL_26 (lt1 : List (ℕ × Bool)) (rt2 : List ℕ) :
    (evalSegCfg .mEL ((0, false) :: lt1) (1 :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mDL ((0, true) :: lt1) (push0R rt2) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_27 (lt1 : List (ℕ × Bool)) (r3 : ℕ) (rt2 : List ℕ) :
    (evalSegCfg .mEL ((0, false) :: lt1) ((r3 + 2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCR ((0, false) :: lt1) (0 :: (0 :: (r3 :: rt2))) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_28 (lt1 : List (ℕ × Bool)) :
    (evalSegCfg .mEL ((0, true) :: lt1) []) [target_tm]⊢⁺
      evalSegCfg .mCR ((0, true) :: lt1) (0 :: (0 :: [])) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_29_halt (lt1 : List (ℕ × Bool)) (rt2 : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mEL ((0, true) :: lt1) (0 :: rt2)) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mEL ((0, true) :: lt1) (0 :: rt2)) [target_tm]⊢⁺ (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> (encLeft lt1)))) {{0}}> ((1 : Fin 2) >> (encRight rt2))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, w111Aux,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm, Turing.ListBlank.head_cons]
theorem step_mEL_30 (lt1 : List (ℕ × Bool)) :
    (evalSegCfg .mEL ((0, true) :: lt1) (1 :: [])) [target_tm]⊢⁺
      evalSegCfg .mCR ((1, true) :: lt1) (0 :: (0 :: [])) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_31 (lt1 : List (ℕ × Bool)) (rt4 : List ℕ) :
    (evalSegCfg .mEL ((0, true) :: lt1) (1 :: (0 :: rt4))) [target_tm]⊢⁺
      evalSegCfg .mDL ((0, false) :: ((0, true) :: lt1)) (push0R rt4) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_32 (lt1 : List (ℕ × Bool)) (r4 : ℕ) (rt4 : List ℕ) :
    (evalSegCfg .mEL ((0, true) :: lt1) (1 :: ((r4 + 1) :: rt4))) [target_tm]⊢⁺
      evalSegCfg .mCR ((1, true) :: lt1) (0 :: (0 :: (r4 :: rt4))) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_33 (lt1 : List (ℕ × Bool)) (r3 : ℕ) (rt2 : List ℕ) :
    (evalSegCfg .mEL ((0, true) :: lt1) ((r3 + 2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCR ((0, true) :: lt1) (0 :: (0 :: (r3 :: rt2))) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_34 (lt1 : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mEL ((1, false) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mCR (push0L lt1) (0 :: (push0R R)) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_35 (l2 : ℕ) (lt1 : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mEL (((l2 + 2), false) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mCR ((l2, false) :: lt1) (push0R (push0R R)) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_36 (lt1 : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mEL ((1, true) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mCR ((0, false) :: lt1) (0 :: (push0R R)) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_37 (l2 : ℕ) (lt1 : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mEL (((l2 + 2), true) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mCR ((l2, true) :: lt1) (push0R (push0R R)) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, w111Aux,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mCR_cons_pair (z : ℕ) (Rt : List ℕ) :
    (∀ L : List (ℕ × Bool), ∃ cfg', ((evalSegCfg .mCR L (z :: Rt)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) ∧
    (∀ L : List (ℕ × Bool), ∃ cfg', ((evalSegCfg .mCR L ((z + 1) :: Rt)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) := by
  induction z with
  | zero =>
    constructor
    · intro L
      rcases L with _ | ⟨⟨_ | l2, _ | _⟩, lt2⟩
      · exact ⟨evalCfg (.mDL, [], (push0R Rt)), step_mCR_2 Rt, Or.inl ⟨(.mDL, [], (push0R Rt)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mDL, ((0, false) :: lt2), (push0R Rt)), step_mCR_3 lt2 Rt, Or.inl ⟨(.mDL, ((0, false) :: lt2), (push0R Rt)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mDL, ((0, true) :: lt2), (push0R Rt)), step_mCR_4 lt2 Rt, Or.inl ⟨(.mDL, ((0, true) :: lt2), (push0R Rt)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mDL, (((l2 + 1), false) :: lt2), (push0R Rt)), step_mCR_5 l2 lt2 Rt, Or.inl ⟨(.mDL, (((l2 + 1), false) :: lt2), (push0R Rt)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mDL, (((l2 + 1), true) :: lt2), (push0R Rt)), step_mCR_6 l2 lt2 Rt, Or.inl ⟨(.mDL, (((l2 + 1), true) :: lt2), (push0R Rt)), trivial, rfl⟩⟩
    · intro L
      rcases Rt with _ | ⟨_ | r3, rt3⟩
      · exact ⟨evalCfg (.mDL, ((1, false) :: L), []), step_mCR_7 L, Or.inl ⟨(.mDL, ((1, false) :: L), []), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mDL, ((0, true) :: L), rt3), step_mCR_8 L rt3, Or.inl ⟨(.mDL, ((0, true) :: L), rt3), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mDL, ((1, false) :: L), (r3 :: rt3)), step_mCR_9 L r3 rt3, Or.inl ⟨(.mDL, ((1, false) :: L), (r3 :: rt3)), trivial, rfl⟩⟩
  | succ z ih =>
    exact ⟨ih.2, fun L => stepOut_trans (step_mCR_succ2_loop z L Rt) (ih.1 ((0, false) :: L))⟩

theorem step_mDL_0_false_one_drain (lt1 : List (ℕ × Bool)) (rt2 : List ℕ) :
    ∃ cfg', ((evalSegCfg .mDL ((0, false) :: lt1) (1 :: rt2)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction rt2 generalizing lt1 with
  | nil =>
    exact ⟨evalCfg (.mDL, ((0, false) :: (push0L lt1)), (push0R [])), step_mDL_13 lt1 [], Or.inl ⟨(.mDL, ((0, false) :: (push0L lt1)), (push0R [])), trivial, rfl⟩⟩
  | cons d rt3 ih =>
    rcases d with _ | z
    · exact stepOut_trans (step_mDL_13 lt1 (0 :: rt3)) (ih (push0L lt1))
    · exact ⟨evalCfg (.mDL, ((0, false) :: (push0L lt1)), (push0R ((z + 1) :: rt3))), step_mDL_13 lt1 ((z + 1) :: rt3), Or.inl ⟨(.mDL, ((0, false) :: (push0L lt1)), (push0R ((z + 1) :: rt3))), trivial, rfl⟩⟩

theorem segmented_step_sound (m : SegMode) (L : List (ℕ × Bool)) (R : List ℕ) :
    ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mCR =>
    rcases R with _ | ⟨z, Rt⟩
    · exact ⟨evalCfg (.mCR, ((0, false) :: L), []), step_mCR_1 L, Or.inl ⟨(.mCR, ((0, false) :: L), []), trivial, rfl⟩⟩
    · exact (step_mCR_cons_pair z Rt).1 L
  | mDL =>
    rcases L with _ | ⟨⟨_ | l1, _ | _⟩, lt1⟩
    · exact ⟨evalCfg (.mEL, [], (push0R R)), step_mDL_10 R, Or.inl ⟨(.mEL, [], (push0R R)), trivial, rfl⟩⟩
    · rcases R with _ | ⟨_ | r2, rt2⟩
      · exact ⟨evalCfg (.mCR, (push0L (push0L lt1)), (0 :: (0 :: []))), step_mDL_11 lt1, Or.inl ⟨(.mCR, (push0L (push0L lt1)), (0 :: (0 :: []))), trivial, rfl⟩⟩
      · rcases step_mDL_12_halt lt1 rt2 with ⟨cfg_h, hp, hh⟩; exact ⟨cfg_h, hp, Or.inr hh⟩
      · rcases r2 with _ | r3
        · exact step_mDL_0_false_one_drain lt1 rt2
        · exact ⟨evalCfg (.mCR, (push0L (push0L lt1)), (0 :: (0 :: (r3 :: rt2)))), step_mDL_14 lt1 r3 rt2, Or.inl ⟨(.mCR, (push0L (push0L lt1)), (0 :: (0 :: (r3 :: rt2)))), trivial, rfl⟩⟩
    · rcases R with _ | ⟨_ | r2, rt2⟩
      · exact ⟨evalCfg (.mCR, ((1, false) :: lt1), (0 :: (0 :: []))), step_mDL_15 lt1, Or.inl ⟨(.mCR, ((1, false) :: lt1), (0 :: (0 :: []))), trivial, rfl⟩⟩
      · rcases step_mDL_16_halt lt1 rt2 with ⟨cfg_h, hp, hh⟩; exact ⟨cfg_h, hp, Or.inr hh⟩
      · rcases r2 with _ | r3
        · exact ⟨evalCfg (.mDL, ((0, false) :: ((0, false) :: lt1)), (push0R rt2)), step_mDL_17 lt1 rt2, Or.inl ⟨(.mDL, ((0, false) :: ((0, false) :: lt1)), (push0R rt2)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mCR, ((1, false) :: lt1), (0 :: (0 :: (r3 :: rt2)))), step_mDL_18 lt1 r3 rt2, Or.inl ⟨(.mCR, ((1, false) :: lt1), (0 :: (0 :: (r3 :: rt2)))), trivial, rfl⟩⟩
    · rcases l1 with _ | l2
      · exact ⟨evalCfg (.mEL, ((0, false) :: lt1), (push0R R)), step_mDL_19 lt1 R, Or.inl ⟨(.mEL, ((0, false) :: lt1), (push0R R)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (((l2 + 1), false) :: lt1), (push0R R)), step_mDL_20 l2 lt1 R, Or.inl ⟨(.mEL, (((l2 + 1), false) :: lt1), (push0R R)), trivial, rfl⟩⟩
    · rcases l1 with _ | l2
      · exact ⟨evalCfg (.mEL, ((0, true) :: lt1), (push0R R)), step_mDL_21 lt1 R, Or.inl ⟨(.mEL, ((0, true) :: lt1), (push0R R)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (((l2 + 1), true) :: lt1), (push0R R)), step_mDL_22 l2 lt1 R, Or.inl ⟨(.mEL, (((l2 + 1), true) :: lt1), (push0R R)), trivial, rfl⟩⟩
  | mEL =>
    rcases L with _ | ⟨⟨_ | l1, _ | _⟩, lt1⟩
    · exact ⟨evalCfg (.mCR, [], (push0R (push0R R))), step_mEL_23 R, Or.inl ⟨(.mCR, [], (push0R (push0R R))), trivial, rfl⟩⟩
    · rcases R with _ | ⟨_ | r2, rt2⟩
      · exact ⟨evalCfg (.mCR, ((0, false) :: lt1), (0 :: (0 :: []))), step_mEL_24 lt1, Or.inl ⟨(.mCR, ((0, false) :: lt1), (0 :: (0 :: []))), trivial, rfl⟩⟩
      · rcases step_mEL_25_halt lt1 rt2 with ⟨cfg_h, hp, hh⟩; exact ⟨cfg_h, hp, Or.inr hh⟩
      · rcases r2 with _ | r3
        · exact ⟨evalCfg (.mDL, ((0, true) :: lt1), (push0R rt2)), step_mEL_26 lt1 rt2, Or.inl ⟨(.mDL, ((0, true) :: lt1), (push0R rt2)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mCR, ((0, false) :: lt1), (0 :: (0 :: (r3 :: rt2)))), step_mEL_27 lt1 r3 rt2, Or.inl ⟨(.mCR, ((0, false) :: lt1), (0 :: (0 :: (r3 :: rt2)))), trivial, rfl⟩⟩
    · rcases R with _ | ⟨_ | r2, rt2⟩
      · exact ⟨evalCfg (.mCR, ((0, true) :: lt1), (0 :: (0 :: []))), step_mEL_28 lt1, Or.inl ⟨(.mCR, ((0, true) :: lt1), (0 :: (0 :: []))), trivial, rfl⟩⟩
      · rcases step_mEL_29_halt lt1 rt2 with ⟨cfg_h, hp, hh⟩; exact ⟨cfg_h, hp, Or.inr hh⟩
      · rcases r2 with _ | r3
        · rcases rt2 with _ | ⟨_ | r4, rt4⟩
          · exact ⟨evalCfg (.mCR, ((1, true) :: lt1), (0 :: (0 :: []))), step_mEL_30 lt1, Or.inl ⟨(.mCR, ((1, true) :: lt1), (0 :: (0 :: []))), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mDL, ((0, false) :: ((0, true) :: lt1)), (push0R rt4)), step_mEL_31 lt1 rt4, Or.inl ⟨(.mDL, ((0, false) :: ((0, true) :: lt1)), (push0R rt4)), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mCR, ((1, true) :: lt1), (0 :: (0 :: (r4 :: rt4)))), step_mEL_32 lt1 r4 rt4, Or.inl ⟨(.mCR, ((1, true) :: lt1), (0 :: (0 :: (r4 :: rt4)))), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mCR, ((0, true) :: lt1), (0 :: (0 :: (r3 :: rt2)))), step_mEL_33 lt1 r3 rt2, Or.inl ⟨(.mCR, ((0, true) :: lt1), (0 :: (0 :: (r3 :: rt2)))), trivial, rfl⟩⟩
    · rcases l1 with _ | l2
      · exact ⟨evalCfg (.mCR, (push0L lt1), (0 :: (push0R R))), step_mEL_34 lt1 R, Or.inl ⟨(.mCR, (push0L lt1), (0 :: (push0R R))), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCR, ((l2, false) :: lt1), (push0R (push0R R))), step_mEL_35 l2 lt1 R, Or.inl ⟨(.mCR, ((l2, false) :: lt1), (push0R (push0R R))), trivial, rfl⟩⟩
    · rcases l1 with _ | l2
      · exact ⟨evalCfg (.mCR, ((0, false) :: lt1), (0 :: (push0R R))), step_mEL_36 lt1 R, Or.inl ⟨(.mCR, ((0, false) :: lt1), (0 :: (push0R R))), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCR, ((l2, true) :: lt1), (push0R (push0R R))), step_mEL_37 l2 lt1 R, Or.inl ⟨(.mCR, ((l2, true) :: lt1), (push0R (push0R R))), trivial, rfl⟩⟩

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
    ⟨[.mCR, .mDL, .mEL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inr segsR_boundary_aligned)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD
