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
# Busy Beaver Machine `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RE_0RCHHH_1RD0RD_1LE0LF_1RA0LD_1LC1RB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => none
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 1, Stmt.write 1 Dir.right)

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
  | mB0L
  | mB00L
  | mBL
  | mDR
  | mAR
  | mA0R
deriving DecidableEq, Repr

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
def lWord (p : ℕ × Sep3) : List (Fin 2) := 1 :: onesSep3 p.1 p.2

@[simp]
def encLeft : List (ℕ × Sep3) → zB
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

abbrev SegState := SegMode × List (ℕ × Sep3) × List ℕ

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

theorem evalSegRegion_lWord (L : List (ℕ × Sep3)) :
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
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List (ℕ × Sep3)) (R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L :=
  evalSegRegion_lWord L

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List (ℕ × Sep3)) (R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_rWord R

theorem enc_nth_zero (p : ℕ × Sep3) (L : List (ℕ × Sep3)) :
    (encLeft (p :: L)).nth 0 = 1 := by
  simp only [encLeft, lWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_00001_nil (d : ℕ) (s : Sep3) :
    WordRunStack.NoFactor [0, 0, 0, 0, 1] (lWord (d, s) +> (default : zB)) := by
  have hd : WordRunStack.NoFactor [0, 0, 0, 0, 1] (default : zB) :=
    WordRunStack.noFactor_default [0, 0, 0, 0, 1] 4 (by decide) (by decide)
  induction d with
  | zero =>
    cases s <;> (
      simp only [lWord, onesSep3, ListBlank.append, zero_cons_default]
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (1 : Fin 2) default hd 0
        (by decide) (by rw [WordRunStack.nth_cons_zero]; decide))
  | succ d ih =>
    change WordRunStack.NoFactor [0, 0, 0, 0, 1] ((1 : Fin 2) >> (lWord (d, s) +> default))
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_00001_cons (d : ℕ) (s : Sep3) (t : zB) (ht0 : t.nth 0 = 1)
    (ht : WordRunStack.NoFactor [0, 0, 0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 0, 0, 1] (lWord (d, s) +> t) := by
  induction d with
  | zero =>
    cases s with
    | s0 =>
      simp only [lWord, onesSep3, ListBlank.append]
      have h0 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (1 : Fin 2) _ h0 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    | s1 =>
      simp only [lWord, onesSep3, ListBlank.append]
      have h0 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
      have h00 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (0 : Fin 2) _ h0 2 (by decide)
          (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, ht0]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (1 : Fin 2) _ h00 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    | s2 =>
      simp only [lWord, onesSep3, ListBlank.append]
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
    change WordRunStack.NoFactor [0, 0, 0, 0, 1] ((1 : Fin 2) >> (lWord (d, s) +> t))
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_enc : ∀ L : List (ℕ × Sep3), WordRunStack.NoFactor [0, 0, 0, 0, 1] (encLeft L)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 0, 1] 4 (by decide) (by decide)
  | [(d, s)] => noFactor_00001_nil d s
  | (d, s) :: p :: L =>
    noFactor_00001_cons d s (encLeft (p :: L)) (enc_nth_zero p L)
      (noFactor_enc (p :: L))

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 0, 1]
    (fun ⟨_, L, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_enc L)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List (ℕ × Sep3) → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mB0L, L, R => (applyView (.id [0]) (encLeft L)) <{{3}} (applyView (.id []) (encRight R))
  | .mB00L, L, R => (applyView (.id [0, 0]) (encLeft L)) <{{3}} (applyView (.id []) (encRight R))
  | .mBL, L, R => (applyView (.id []) (encLeft L)) <{{3}} (applyView (.id []) (encRight R))
  | .mDR, L, R => (applyView (.id []) (encLeft L)) {{0}}> (applyView (.id []) (encRight R))
  | .mAR, L, R => (applyView (.id []) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))
  | .mA0R, L, R => (applyView (.id [0]) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))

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
  | mB0L =>
    refine ⟨3, .id [0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mB00L =>
    refine ⟨3, .id [0, 0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mBL =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mDR =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mAR =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mA0R =>
    refine ⟨2, .id [0], .id [], by decide, by decide, ?_⟩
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
  | mB0L => exact ⟨3, applyView (.id [0]) (encLeft L), Or.inr (Or.inl rfl)⟩
  | mB00L => exact ⟨3, applyView (.id [0, 0]) (encLeft L), Or.inr (Or.inl rfl)⟩
  | mBL => exact ⟨3, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩
  | mDR => exact ⟨0, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mAR => exact ⟨2, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mA0R => exact ⟨2, applyView (.id [0]) (encLeft L), Or.inr (Or.inr rfl)⟩

@[simp]
def bump1L : List (ℕ × Sep3) → List (ℕ × Sep3)
  | [] => [(0, .s0)]
  | (d, s) :: xs => (d + 1, s) :: xs

theorem one_cons_encLeft (xs : List (ℕ × Sep3)) :
    (1 : Fin 2) >> encLeft xs = encLeft (bump1L xs) := by
  rcases xs with _ | ⟨⟨d, s⟩, xs⟩ <;>
    simp [bump1L, encLeft, lWord, onesSep3, ListBlank.append, zero_cons_default]
@[simp]
def push0R : List ℕ → List ℕ
  | [] => []
  | z :: xs => (z + 1) :: xs

theorem zero_cons_encRight (xs : List ℕ) :
    (0 : Fin 2) >> encRight xs = encRight (push0R xs) := by
  cases xs <;> simp [push0R, encRight, rWord, ListBlank.append, zero_cons_default]

@[simp]
def s₀ : SegState := (.mB0L, ((0, .s0) :: []), (1 :: []))

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mB0L ((0, .s0) :: []) (1 :: []) := by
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

theorem step_mB0L_loop (Lt : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mB0L ((0, .s0) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mB0L Lt (1 :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mB0L_1 (R : List ℕ) :
    (evalSegCfg .mB0L [] R) [target_tm]⊢⁺
      evalSegCfg .mDR ((0, .s0) :: []) (0 :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mB0L_2 (Lt : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mB0L ((0, .s1) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mB00L Lt (1 :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mB0L_3 (Lt : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mB0L ((0, .s2) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mDR ((0, .s0) :: Lt) (0 :: (1 :: R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mB0L_4 (Lt : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mB0L ((1, .s0) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mBL ((0, .s0) :: Lt) (1 :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mB0L_5 (l2 : ℕ) (Lt : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mB0L (((l2 + 2), .s0) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mBL (((l2 + 1), .s0) :: Lt) (1 :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mB0L_6 (Lt : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mB0L ((1, .s1) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mBL ((0, .s1) :: Lt) (1 :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mB0L_7 (l2 : ℕ) (Lt : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mB0L (((l2 + 2), .s1) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mBL (((l2 + 1), .s1) :: Lt) (1 :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mB0L_8 (Lt : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mB0L ((1, .s2) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mBL ((0, .s2) :: Lt) (1 :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mB0L_9 (l2 : ℕ) (Lt : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mB0L (((l2 + 2), .s2) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mBL (((l2 + 1), .s2) :: Lt) (1 :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mB00L_10 (L : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mB00L L R) [target_tm]⊢⁺
      evalSegCfg .mDR (bump1L L) (0 :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_11 (R : List ℕ) :
    (evalSegCfg .mBL [] R) [target_tm]⊢⁺
      evalSegCfg .mDR ((0, .s0) :: []) (0 :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_12 (R : List ℕ) :
    (evalSegCfg .mBL ((0, .s0) :: []) R) [target_tm]⊢⁺
      evalSegCfg .mAR [] (1 :: (push0R R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_13 (lt2 : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mBL ((0, .s0) :: ((0, .s0) :: lt2)) R) [target_tm]⊢⁺
      evalSegCfg .mA0R lt2 (0 :: (0 :: (push0R R))) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_14 (lt2 : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mBL ((0, .s0) :: ((0, .s1) :: lt2)) R) [target_tm]⊢⁺
      evalSegCfg .mBL ((0, .s2) :: lt2) (push0R R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_15 (lt2 : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mBL ((0, .s0) :: ((0, .s2) :: lt2)) R) [target_tm]⊢⁺
      evalSegCfg .mBL ((1, .s1) :: lt2) (push0R (push0R R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_16 (l2 : ℕ) (lt2 : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mBL ((0, .s0) :: (((l2 + 1), .s0) :: lt2)) R) [target_tm]⊢⁺
      evalSegCfg .mAR ((l2, .s0) :: lt2) (0 :: (0 :: (push0R R))) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_17 (l2 : ℕ) (lt2 : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mBL ((0, .s0) :: (((l2 + 1), .s1) :: lt2)) R) [target_tm]⊢⁺
      evalSegCfg .mAR ((l2, .s1) :: lt2) (0 :: (0 :: (push0R R))) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_18 (l2 : ℕ) (lt2 : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mBL ((0, .s0) :: (((l2 + 1), .s2) :: lt2)) R) [target_tm]⊢⁺
      evalSegCfg .mAR ((l2, .s2) :: lt2) (0 :: (0 :: (push0R R))) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_19 (lt1 : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mBL ((0, .s1) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mAR lt1 (1 :: (push0R R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_20 (lt1 : List (ℕ × Sep3)) (R : List ℕ) :
    (evalSegCfg .mBL ((0, .s2) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mA0R lt1 (1 :: (push0R R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_21 (lt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mBL ((1, .s0) :: lt1) []) [target_tm]⊢⁺
      evalSegCfg .mA0R ((0, .s0) :: lt1) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_22 (lt1 : List (ℕ × Sep3)) (rt3 : List ℕ) :
    (evalSegCfg .mBL ((1, .s0) :: lt1) (0 :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mA0R ((0, .s0) :: lt1) (0 :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_23 (lt1 : List (ℕ × Sep3)) (r3 : ℕ) (rt3 : List ℕ) :
    (evalSegCfg .mBL ((1, .s0) :: lt1) ((r3 + 1) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mA0R ((0, .s0) :: lt1) ((r3 + 1) :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_24 (l2 : ℕ) (lt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mBL (((l2 + 2), .s0) :: lt1) []) [target_tm]⊢⁺
      evalSegCfg .mA0R (((l2 + 1), .s0) :: lt1) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_25 (l2 : ℕ) (lt1 : List (ℕ × Sep3)) (rt3 : List ℕ) :
    (evalSegCfg .mBL (((l2 + 2), .s0) :: lt1) (0 :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mA0R (((l2 + 1), .s0) :: lt1) (0 :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_26 (l2 : ℕ) (lt1 : List (ℕ × Sep3)) (r3 : ℕ) (rt3 : List ℕ) :
    (evalSegCfg .mBL (((l2 + 2), .s0) :: lt1) ((r3 + 1) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mA0R (((l2 + 1), .s0) :: lt1) ((r3 + 1) :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_27 (lt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mBL ((1, .s1) :: lt1) []) [target_tm]⊢⁺
      evalSegCfg .mA0R ((0, .s1) :: lt1) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_28 (lt1 : List (ℕ × Sep3)) (rt3 : List ℕ) :
    (evalSegCfg .mBL ((1, .s1) :: lt1) (0 :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mA0R ((0, .s1) :: lt1) (0 :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_29 (lt1 : List (ℕ × Sep3)) (r3 : ℕ) (rt3 : List ℕ) :
    (evalSegCfg .mBL ((1, .s1) :: lt1) ((r3 + 1) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mA0R ((0, .s1) :: lt1) ((r3 + 1) :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_30 (l2 : ℕ) (lt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mBL (((l2 + 2), .s1) :: lt1) []) [target_tm]⊢⁺
      evalSegCfg .mA0R (((l2 + 1), .s1) :: lt1) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_31 (l2 : ℕ) (lt1 : List (ℕ × Sep3)) (rt3 : List ℕ) :
    (evalSegCfg .mBL (((l2 + 2), .s1) :: lt1) (0 :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mA0R (((l2 + 1), .s1) :: lt1) (0 :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_32 (l2 : ℕ) (lt1 : List (ℕ × Sep3)) (r3 : ℕ) (rt3 : List ℕ) :
    (evalSegCfg .mBL (((l2 + 2), .s1) :: lt1) ((r3 + 1) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mA0R (((l2 + 1), .s1) :: lt1) ((r3 + 1) :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_33 (lt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mBL ((1, .s2) :: lt1) []) [target_tm]⊢⁺
      evalSegCfg .mA0R ((0, .s2) :: lt1) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_34 (lt1 : List (ℕ × Sep3)) (rt3 : List ℕ) :
    (evalSegCfg .mBL ((1, .s2) :: lt1) (0 :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mA0R ((0, .s2) :: lt1) (0 :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_35 (lt1 : List (ℕ × Sep3)) (r3 : ℕ) (rt3 : List ℕ) :
    (evalSegCfg .mBL ((1, .s2) :: lt1) ((r3 + 1) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mA0R ((0, .s2) :: lt1) ((r3 + 1) :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_36 (l2 : ℕ) (lt1 : List (ℕ × Sep3)) :
    (evalSegCfg .mBL (((l2 + 2), .s2) :: lt1) []) [target_tm]⊢⁺
      evalSegCfg .mA0R (((l2 + 1), .s2) :: lt1) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_37 (l2 : ℕ) (lt1 : List (ℕ × Sep3)) (rt3 : List ℕ) :
    (evalSegCfg .mBL (((l2 + 2), .s2) :: lt1) (0 :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mA0R (((l2 + 1), .s2) :: lt1) (0 :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mBL_38 (l2 : ℕ) (lt1 : List (ℕ × Sep3)) (r3 : ℕ) (rt3 : List ℕ) :
    (evalSegCfg .mBL (((l2 + 2), .s2) :: lt1) ((r3 + 1) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mA0R (((l2 + 1), .s2) :: lt1) ((r3 + 1) :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDR_39 (L : List (ℕ × Sep3)) :
    (evalSegCfg .mDR L []) [target_tm]⊢⁺
      evalSegCfg .mA0R (bump1L L) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDR_40 (L : List (ℕ × Sep3)) :
    (evalSegCfg .mDR L (0 :: [])) [target_tm]⊢⁺
      evalSegCfg .mDR (bump1L (bump1L L)) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDR_41 (L : List (ℕ × Sep3)) (rt2 : List ℕ) :
    (evalSegCfg .mDR L (0 :: (0 :: rt2))) [target_tm]⊢⁺
      evalSegCfg .mBL (bump1L L) (push0R rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDR_42 (L : List (ℕ × Sep3)) (rt2 : List ℕ) :
    (evalSegCfg .mDR L (0 :: (1 :: rt2))) [target_tm]⊢⁺
      evalSegCfg .mDR (bump1L (bump1L L)) (0 :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDR_43 (L : List (ℕ × Sep3)) (r3 : ℕ) (rt2 : List ℕ) :
    (evalSegCfg .mDR L (0 :: ((r3 + 2) :: rt2))) [target_tm]⊢⁺
      evalSegCfg .mDR (bump1L (bump1L L)) ((r3 + 1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDR_44_halt (L : List (ℕ × Sep3)) (rt1 : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mDR L (1 :: rt1)) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mDR L (1 :: rt1)) [target_tm]⊢⁺ (((1 : Fin 2) >> (encLeft L)) {{1}}> ((1 : Fin 2) >> (encRight rt1))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, onesSep3,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm, Turing.ListBlank.head_cons]
theorem step_mDR_45 (L : List (ℕ × Sep3)) (rt1 : List ℕ) :
    (evalSegCfg .mDR L (2 :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mA0R (bump1L L) (0 :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mDR_46 (L : List (ℕ × Sep3)) (r3 : ℕ) (rt1 : List ℕ) :
    (evalSegCfg .mDR L ((r3 + 3) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mA0R (bump1L L) ((r3 + 1) :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_47 (L : List (ℕ × Sep3)) :
    (evalSegCfg .mAR L []) [target_tm]⊢⁺
      evalSegCfg .mB0L (bump1L L) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_48 (L : List (ℕ × Sep3)) :
    (evalSegCfg .mAR L (0 :: [])) [target_tm]⊢⁺
      evalSegCfg .mB00L L [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_49 (L : List (ℕ × Sep3)) (rt2 : List ℕ) :
    (evalSegCfg .mAR L (0 :: (0 :: rt2))) [target_tm]⊢⁺
      evalSegCfg .mBL ((0, .s0) :: L) rt2 := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_50 (L : List (ℕ × Sep3)) (r2 : ℕ) (rt2 : List ℕ) :
    (evalSegCfg .mAR L (0 :: ((r2 + 1) :: rt2))) [target_tm]⊢⁺
      evalSegCfg .mB00L L (r2 :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_51 (L : List (ℕ × Sep3)) (rt1 : List ℕ) :
    (evalSegCfg .mAR L (1 :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mBL (bump1L (bump1L L)) rt1 := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mAR_52 (L : List (ℕ × Sep3)) (r2 : ℕ) (rt1 : List ℕ) :
    (evalSegCfg .mAR L ((r2 + 2) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mB0L (bump1L L) (r2 :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA0R_53 (L : List (ℕ × Sep3)) :
    (evalSegCfg .mA0R L []) [target_tm]⊢⁺
      evalSegCfg .mB0L ((0, .s0) :: L) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA0R_54 (L : List (ℕ × Sep3)) :
    (evalSegCfg .mA0R L (0 :: [])) [target_tm]⊢⁺
      evalSegCfg .mDR ((0, .s0) :: L) (0 :: []) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA0R_55 (L : List (ℕ × Sep3)) (rt2 : List ℕ) :
    (evalSegCfg .mA0R L (0 :: (0 :: rt2))) [target_tm]⊢⁺
      evalSegCfg .mBL ((0, .s1) :: L) rt2 := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA0R_56 (L : List (ℕ × Sep3)) (r2 : ℕ) (rt2 : List ℕ) :
    (evalSegCfg .mA0R L (0 :: ((r2 + 1) :: rt2))) [target_tm]⊢⁺
      evalSegCfg .mDR ((0, .s0) :: L) (0 :: (r2 :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA0R_57 (L : List (ℕ × Sep3)) (rt1 : List ℕ) :
    (evalSegCfg .mA0R L (1 :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mBL ((1, .s0) :: L) rt1 := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mA0R_58 (L : List (ℕ × Sep3)) (r2 : ℕ) (rt1 : List ℕ) :
    (evalSegCfg .mA0R L ((r2 + 2) :: rt1)) [target_tm]⊢⁺
      evalSegCfg .mB0L ((0, .s0) :: L) (r2 :: rt1) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mB0L_drain (L : List (ℕ × Sep3)) (R : List ℕ) :
    ∃ cfg', ((evalSegCfg .mB0L L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction L generalizing R with
  | nil =>
    exact ⟨evalCfg (.mDR, ((0, .s0) :: []), (0 :: R)), step_mB0L_1 R, Or.inl ⟨(.mDR, ((0, .s0) :: []), (0 :: R)), trivial, rfl⟩⟩
  | cons hd Lt ih =>
    rcases hd with ⟨_ | d, _ | _ | _⟩
    · exact stepOut_trans (step_mB0L_loop Lt R) (ih (1 :: R))
    · exact ⟨evalCfg (.mB00L, Lt, (1 :: R)), step_mB0L_2 Lt R, Or.inl ⟨(.mB00L, Lt, (1 :: R)), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mDR, ((0, .s0) :: Lt), (0 :: (1 :: R))), step_mB0L_3 Lt R, Or.inl ⟨(.mDR, ((0, .s0) :: Lt), (0 :: (1 :: R))), trivial, rfl⟩⟩
    · rcases d with _ | l2
      · exact ⟨evalCfg (.mBL, ((0, .s0) :: Lt), (1 :: R)), step_mB0L_4 Lt R, Or.inl ⟨(.mBL, ((0, .s0) :: Lt), (1 :: R)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mBL, (((l2 + 1), .s0) :: Lt), (1 :: R)), step_mB0L_5 l2 Lt R, Or.inl ⟨(.mBL, (((l2 + 1), .s0) :: Lt), (1 :: R)), trivial, rfl⟩⟩
    · rcases d with _ | l2
      · exact ⟨evalCfg (.mBL, ((0, .s1) :: Lt), (1 :: R)), step_mB0L_6 Lt R, Or.inl ⟨(.mBL, ((0, .s1) :: Lt), (1 :: R)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mBL, (((l2 + 1), .s1) :: Lt), (1 :: R)), step_mB0L_7 l2 Lt R, Or.inl ⟨(.mBL, (((l2 + 1), .s1) :: Lt), (1 :: R)), trivial, rfl⟩⟩
    · rcases d with _ | l2
      · exact ⟨evalCfg (.mBL, ((0, .s2) :: Lt), (1 :: R)), step_mB0L_8 Lt R, Or.inl ⟨(.mBL, ((0, .s2) :: Lt), (1 :: R)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mBL, (((l2 + 1), .s2) :: Lt), (1 :: R)), step_mB0L_9 l2 Lt R, Or.inl ⟨(.mBL, (((l2 + 1), .s2) :: Lt), (1 :: R)), trivial, rfl⟩⟩

theorem segmented_step_sound (m : SegMode) (L : List (ℕ × Sep3)) (R : List ℕ) :
    ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mB0L => exact step_mB0L_drain L R
  | mB00L =>
    exact ⟨evalCfg (.mDR, (bump1L L), (0 :: R)), step_mB00L_10 L R, Or.inl ⟨(.mDR, (bump1L L), (0 :: R)), trivial, rfl⟩⟩
  | mBL =>
    rcases L with _ | ⟨⟨_ | l1, _ | _ | _⟩, lt1⟩
    · exact ⟨evalCfg (.mDR, ((0, .s0) :: []), (0 :: R)), step_mBL_11 R, Or.inl ⟨(.mDR, ((0, .s0) :: []), (0 :: R)), trivial, rfl⟩⟩
    · rcases lt1 with _ | ⟨⟨_ | l2, _ | _ | _⟩, lt2⟩
      · exact ⟨evalCfg (.mAR, [], (1 :: (push0R R))), step_mBL_12 R, Or.inl ⟨(.mAR, [], (1 :: (push0R R))), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mA0R, lt2, (0 :: (0 :: (push0R R)))), step_mBL_13 lt2 R, Or.inl ⟨(.mA0R, lt2, (0 :: (0 :: (push0R R)))), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mBL, ((0, .s2) :: lt2), (push0R R)), step_mBL_14 lt2 R, Or.inl ⟨(.mBL, ((0, .s2) :: lt2), (push0R R)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mBL, ((1, .s1) :: lt2), (push0R (push0R R))), step_mBL_15 lt2 R, Or.inl ⟨(.mBL, ((1, .s1) :: lt2), (push0R (push0R R))), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR, ((l2, .s0) :: lt2), (0 :: (0 :: (push0R R)))), step_mBL_16 l2 lt2 R, Or.inl ⟨(.mAR, ((l2, .s0) :: lt2), (0 :: (0 :: (push0R R)))), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR, ((l2, .s1) :: lt2), (0 :: (0 :: (push0R R)))), step_mBL_17 l2 lt2 R, Or.inl ⟨(.mAR, ((l2, .s1) :: lt2), (0 :: (0 :: (push0R R)))), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR, ((l2, .s2) :: lt2), (0 :: (0 :: (push0R R)))), step_mBL_18 l2 lt2 R, Or.inl ⟨(.mAR, ((l2, .s2) :: lt2), (0 :: (0 :: (push0R R)))), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mAR, lt1, (1 :: (push0R R))), step_mBL_19 lt1 R, Or.inl ⟨(.mAR, lt1, (1 :: (push0R R))), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mA0R, lt1, (1 :: (push0R R))), step_mBL_20 lt1 R, Or.inl ⟨(.mA0R, lt1, (1 :: (push0R R))), trivial, rfl⟩⟩
    · rcases l1 with _ | l2
      · rcases R with _ | ⟨_ | r3, rt3⟩
        · exact ⟨evalCfg (.mA0R, ((0, .s0) :: lt1), []), step_mBL_21 lt1, Or.inl ⟨(.mA0R, ((0, .s0) :: lt1), []), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mA0R, ((0, .s0) :: lt1), (0 :: rt3)), step_mBL_22 lt1 rt3, Or.inl ⟨(.mA0R, ((0, .s0) :: lt1), (0 :: rt3)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mA0R, ((0, .s0) :: lt1), ((r3 + 1) :: rt3)), step_mBL_23 lt1 r3 rt3, Or.inl ⟨(.mA0R, ((0, .s0) :: lt1), ((r3 + 1) :: rt3)), trivial, rfl⟩⟩
      · rcases R with _ | ⟨_ | r3, rt3⟩
        · exact ⟨evalCfg (.mA0R, (((l2 + 1), .s0) :: lt1), []), step_mBL_24 l2 lt1, Or.inl ⟨(.mA0R, (((l2 + 1), .s0) :: lt1), []), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mA0R, (((l2 + 1), .s0) :: lt1), (0 :: rt3)), step_mBL_25 l2 lt1 rt3, Or.inl ⟨(.mA0R, (((l2 + 1), .s0) :: lt1), (0 :: rt3)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mA0R, (((l2 + 1), .s0) :: lt1), ((r3 + 1) :: rt3)), step_mBL_26 l2 lt1 r3 rt3, Or.inl ⟨(.mA0R, (((l2 + 1), .s0) :: lt1), ((r3 + 1) :: rt3)), trivial, rfl⟩⟩
    · rcases l1 with _ | l2
      · rcases R with _ | ⟨_ | r3, rt3⟩
        · exact ⟨evalCfg (.mA0R, ((0, .s1) :: lt1), []), step_mBL_27 lt1, Or.inl ⟨(.mA0R, ((0, .s1) :: lt1), []), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mA0R, ((0, .s1) :: lt1), (0 :: rt3)), step_mBL_28 lt1 rt3, Or.inl ⟨(.mA0R, ((0, .s1) :: lt1), (0 :: rt3)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mA0R, ((0, .s1) :: lt1), ((r3 + 1) :: rt3)), step_mBL_29 lt1 r3 rt3, Or.inl ⟨(.mA0R, ((0, .s1) :: lt1), ((r3 + 1) :: rt3)), trivial, rfl⟩⟩
      · rcases R with _ | ⟨_ | r3, rt3⟩
        · exact ⟨evalCfg (.mA0R, (((l2 + 1), .s1) :: lt1), []), step_mBL_30 l2 lt1, Or.inl ⟨(.mA0R, (((l2 + 1), .s1) :: lt1), []), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mA0R, (((l2 + 1), .s1) :: lt1), (0 :: rt3)), step_mBL_31 l2 lt1 rt3, Or.inl ⟨(.mA0R, (((l2 + 1), .s1) :: lt1), (0 :: rt3)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mA0R, (((l2 + 1), .s1) :: lt1), ((r3 + 1) :: rt3)), step_mBL_32 l2 lt1 r3 rt3, Or.inl ⟨(.mA0R, (((l2 + 1), .s1) :: lt1), ((r3 + 1) :: rt3)), trivial, rfl⟩⟩
    · rcases l1 with _ | l2
      · rcases R with _ | ⟨_ | r3, rt3⟩
        · exact ⟨evalCfg (.mA0R, ((0, .s2) :: lt1), []), step_mBL_33 lt1, Or.inl ⟨(.mA0R, ((0, .s2) :: lt1), []), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mA0R, ((0, .s2) :: lt1), (0 :: rt3)), step_mBL_34 lt1 rt3, Or.inl ⟨(.mA0R, ((0, .s2) :: lt1), (0 :: rt3)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mA0R, ((0, .s2) :: lt1), ((r3 + 1) :: rt3)), step_mBL_35 lt1 r3 rt3, Or.inl ⟨(.mA0R, ((0, .s2) :: lt1), ((r3 + 1) :: rt3)), trivial, rfl⟩⟩
      · rcases R with _ | ⟨_ | r3, rt3⟩
        · exact ⟨evalCfg (.mA0R, (((l2 + 1), .s2) :: lt1), []), step_mBL_36 l2 lt1, Or.inl ⟨(.mA0R, (((l2 + 1), .s2) :: lt1), []), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mA0R, (((l2 + 1), .s2) :: lt1), (0 :: rt3)), step_mBL_37 l2 lt1 rt3, Or.inl ⟨(.mA0R, (((l2 + 1), .s2) :: lt1), (0 :: rt3)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mA0R, (((l2 + 1), .s2) :: lt1), ((r3 + 1) :: rt3)), step_mBL_38 l2 lt1 r3 rt3, Or.inl ⟨(.mA0R, (((l2 + 1), .s2) :: lt1), ((r3 + 1) :: rt3)), trivial, rfl⟩⟩
  | mDR =>
    rcases R with _ | ⟨_ | r1, rt1⟩
    · exact ⟨evalCfg (.mA0R, (bump1L L), []), step_mDR_39 L, Or.inl ⟨(.mA0R, (bump1L L), []), trivial, rfl⟩⟩
    · rcases rt1 with _ | ⟨_ | r2, rt2⟩
      · exact ⟨evalCfg (.mDR, (bump1L (bump1L L)), []), step_mDR_40 L, Or.inl ⟨(.mDR, (bump1L (bump1L L)), []), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mBL, (bump1L L), (push0R rt2)), step_mDR_41 L rt2, Or.inl ⟨(.mBL, (bump1L L), (push0R rt2)), trivial, rfl⟩⟩
      · rcases r2 with _ | r3
        · exact ⟨evalCfg (.mDR, (bump1L (bump1L L)), (0 :: rt2)), step_mDR_42 L rt2, Or.inl ⟨(.mDR, (bump1L (bump1L L)), (0 :: rt2)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mDR, (bump1L (bump1L L)), ((r3 + 1) :: rt2)), step_mDR_43 L r3 rt2, Or.inl ⟨(.mDR, (bump1L (bump1L L)), ((r3 + 1) :: rt2)), trivial, rfl⟩⟩
    · rcases r1 with _ | r2
      · rcases step_mDR_44_halt L rt1 with ⟨cfg_h, hp, hh⟩; exact ⟨cfg_h, hp, Or.inr hh⟩
      · rcases r2 with _ | r3
        · exact ⟨evalCfg (.mA0R, (bump1L L), (0 :: rt1)), step_mDR_45 L rt1, Or.inl ⟨(.mA0R, (bump1L L), (0 :: rt1)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mA0R, (bump1L L), ((r3 + 1) :: rt1)), step_mDR_46 L r3 rt1, Or.inl ⟨(.mA0R, (bump1L L), ((r3 + 1) :: rt1)), trivial, rfl⟩⟩
  | mAR =>
    rcases R with _ | ⟨_ | r1, rt1⟩
    · exact ⟨evalCfg (.mB0L, (bump1L L), []), step_mAR_47 L, Or.inl ⟨(.mB0L, (bump1L L), []), trivial, rfl⟩⟩
    · rcases rt1 with _ | ⟨_ | r2, rt2⟩
      · exact ⟨evalCfg (.mB00L, L, []), step_mAR_48 L, Or.inl ⟨(.mB00L, L, []), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mBL, ((0, .s0) :: L), rt2), step_mAR_49 L rt2, Or.inl ⟨(.mBL, ((0, .s0) :: L), rt2), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mB00L, L, (r2 :: rt2)), step_mAR_50 L r2 rt2, Or.inl ⟨(.mB00L, L, (r2 :: rt2)), trivial, rfl⟩⟩
    · rcases r1 with _ | r2
      · exact ⟨evalCfg (.mBL, (bump1L (bump1L L)), rt1), step_mAR_51 L rt1, Or.inl ⟨(.mBL, (bump1L (bump1L L)), rt1), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mB0L, (bump1L L), (r2 :: rt1)), step_mAR_52 L r2 rt1, Or.inl ⟨(.mB0L, (bump1L L), (r2 :: rt1)), trivial, rfl⟩⟩
  | mA0R =>
    rcases R with _ | ⟨_ | r1, rt1⟩
    · exact ⟨evalCfg (.mB0L, ((0, .s0) :: L), []), step_mA0R_53 L, Or.inl ⟨(.mB0L, ((0, .s0) :: L), []), trivial, rfl⟩⟩
    · rcases rt1 with _ | ⟨_ | r2, rt2⟩
      · exact ⟨evalCfg (.mDR, ((0, .s0) :: L), (0 :: [])), step_mA0R_54 L, Or.inl ⟨(.mDR, ((0, .s0) :: L), (0 :: [])), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mBL, ((0, .s1) :: L), rt2), step_mA0R_55 L rt2, Or.inl ⟨(.mBL, ((0, .s1) :: L), rt2), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mDR, ((0, .s0) :: L), (0 :: (r2 :: rt2))), step_mA0R_56 L r2 rt2, Or.inl ⟨(.mDR, ((0, .s0) :: L), (0 :: (r2 :: rt2))), trivial, rfl⟩⟩
    · rcases r1 with _ | r2
      · exact ⟨evalCfg (.mBL, ((1, .s0) :: L), rt1), step_mA0R_57 L rt1, Or.inl ⟨(.mBL, ((1, .s0) :: L), rt1), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mB0L, ((0, .s0) :: L), (r2 :: rt1)), step_mA0R_58 L r2 rt1, Or.inl ⟨(.mB0L, ((0, .s0) :: L), (r2 :: rt1)), trivial, rfl⟩⟩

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
    ⟨[.mB0L, .mB00L, .mBL, .mDR, .mAR, .mA0R], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inr segsR_boundary_aligned)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1RE_0RCHHH_1RD0RD_1LE0LF_1RA0LD_1LC1RB
