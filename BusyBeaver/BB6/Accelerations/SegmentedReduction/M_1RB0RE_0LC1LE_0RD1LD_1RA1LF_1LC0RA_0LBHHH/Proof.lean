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
# Busy Beaver Machine `1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LBHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.left)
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

inductive SegMode where
  | mCL
  | mCL0
  | mCL00
  | mEL
  | mEL0
  | mEL00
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
  | .mCL0, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [0]) (encRight R))
  | .mCL00, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [0, 0]) (encRight R))
  | .mEL, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id []) (encRight R))
  | .mEL0, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id [0]) (encRight R))
  | .mEL00, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id [0, 0]) (encRight R))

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
  | mCL0 =>
    refine ⟨2, .id [], .id [0], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mCL00 =>
    refine ⟨2, .id [], .id [0, 0], by decide, by decide, ?_⟩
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
  | mEL00 =>
    refine ⟨4, .id [], .id [0, 0], by decide, by decide, ?_⟩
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
  | mCL => exact ⟨2, applyView (.id []) (encRight R), Or.inr (Or.inl rfl)⟩
  | mCL0 => exact ⟨2, applyView (.id [0]) (encRight R), Or.inr (Or.inl rfl)⟩
  | mCL00 => exact ⟨2, applyView (.id [0, 0]) (encRight R), Or.inr (Or.inl rfl)⟩
  | mEL => exact ⟨4, applyView (.id []) (encRight R), Or.inr (Or.inl rfl)⟩
  | mEL0 => exact ⟨4, applyView (.id [0]) (encRight R), Or.inr (Or.inl rfl)⟩
  | mEL00 => exact ⟨4, applyView (.id [0, 0]) (encRight R), Or.inr (Or.inl rfl)⟩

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
def s₀ : SegState := (.mCL, (0 :: []), [])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: []) [] := by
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

theorem step_mCL_1 :
    (evalSegCfg .mCL [] []) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: (0 :: [])) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_2 (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL [] ((0, .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 [] ((0, .s0) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_3 (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL [] ((0, .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 [] ((0, .s1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_4 (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL [] ((0, .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 [] ((0, .s2) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_5 (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL [] (((r2 + 1), .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 [] (((r2 + 1), .s0) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_6 (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL [] (((r2 + 1), .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 [] (((r2 + 1), .s1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_7 (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL [] (((r2 + 1), .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 [] (((r2 + 1), .s2) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_8 :
    (evalSegCfg .mCL (0 :: []) []) [target_tm]⊢⁺
      evalSegCfg .mEL (2 :: []) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_9 (rt3 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: []) ((0, .s0) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mEL0 (0 :: (1 :: [])) rt3 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_10 (rt3 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: []) ((0, .s1) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mEL00 (0 :: (1 :: [])) rt3 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_11 (rt3 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: []) ((0, .s2) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mCL00 (0 :: (2 :: [])) rt3 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_12 (r3 : ℕ) (rt3 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: []) (((r3 + 1), .s0) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (1 :: [])) ((r3, .s0) :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_13 (r3 : ℕ) (rt3 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: []) (((r3 + 1), .s1) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (1 :: [])) ((r3, .s1) :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_14 (r3 : ℕ) (rt3 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: []) (((r3 + 1), .s2) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (1 :: [])) ((r3, .s2) :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_15 (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: (0 :: [])) R) [target_tm]⊢⁺
      evalSegCfg .mCL00 [] (bump1R (bump1R R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_16_halt (lt3 : List ℕ) (R : List (ℕ × Sep3)) :
    ∃ cfg_h, ((evalSegCfg .mCL (0 :: (0 :: (0 :: lt3))) R) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mCL (0 :: (0 :: (0 :: lt3))) R) [target_tm]⊢⁺ (((1 : Fin 2) >> (encLeft lt3)) <{{5}} ((1 : Fin 2) >> ((1 : Fin 2) >> (encRight R)))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, onesSep3,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm, Turing.ListBlank.head_cons]
theorem step_mCL_17 (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: (0 :: (1 :: []))) R) [target_tm]⊢⁺
      evalSegCfg .mEL [] ((0, .s0) :: (bump1R (bump1R R))) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_18 (lt5 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: (0 :: (1 :: (0 :: lt5)))) R) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: lt5) ((0, .s0) :: (bump1R (bump1R R))) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_19 (l5 : ℕ) (lt5 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: (0 :: (1 :: ((l5 + 1) :: lt5)))) R) [target_tm]⊢⁺
      evalSegCfg .mEL ((l5 + 1) :: lt5) ((0, .s0) :: (bump1R (bump1R R))) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_20 (lt3 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: (0 :: (2 :: lt3))) R) [target_tm]⊢⁺
      evalSegCfg .mCL00 (0 :: lt3) (bump1R (bump1R R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_21 (l5 : ℕ) (lt3 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: (0 :: ((l5 + 3) :: lt3))) R) [target_tm]⊢⁺
      evalSegCfg .mCL00 ((l5 + 1) :: lt3) (bump1R (bump1R R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_22 (l2 : ℕ) (lt2 : List ℕ) :
    (evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) []) [target_tm]⊢⁺
      evalSegCfg .mEL (2 :: (l2 :: lt2)) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_23 (l2 : ℕ) (lt2 : List ℕ) (rt3 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) ((0, .s0) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mEL0 (0 :: (1 :: (l2 :: lt2))) rt3 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_24 (l2 : ℕ) (lt2 : List ℕ) (rt3 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) ((0, .s1) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mEL00 (0 :: (1 :: (l2 :: lt2))) rt3 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_25 (l2 : ℕ) (lt2 : List ℕ) (rt3 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) ((0, .s2) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mCL00 (0 :: (2 :: (l2 :: lt2))) rt3 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_26 (l2 : ℕ) (lt2 : List ℕ) (r3 : ℕ) (rt3 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) (((r3 + 1), .s0) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (1 :: (l2 :: lt2))) ((r3, .s0) :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_27 (l2 : ℕ) (lt2 : List ℕ) (r3 : ℕ) (rt3 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) (((r3 + 1), .s1) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (1 :: (l2 :: lt2))) ((r3, .s1) :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_28 (l2 : ℕ) (lt2 : List ℕ) (r3 : ℕ) (rt3 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) (((r3 + 1), .s2) :: rt3)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (1 :: (l2 :: lt2))) ((r3, .s2) :: rt3) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_29 (l1 : ℕ) (lt1 : List ℕ) :
    (evalSegCfg .mCL ((l1 + 1) :: lt1) []) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: (0 :: ((l1 + 1) :: lt1))) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_30 (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: []) ((0, .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL [] ((0, .s0) :: ((0, .s0) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_31 (lt4 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: (0 :: lt4)) ((0, .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: ((0, .s0) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_32 (l4 : ℕ) (lt4 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) ((0, .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: ((0, .s0) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_33 (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (2 :: lt1) ((0, .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 (0 :: lt1) ((0, .s0) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_34 (l4 : ℕ) (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL ((l4 + 3) :: lt1) ((0, .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 ((l4 + 1) :: lt1) ((0, .s0) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_35 (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: []) ((0, .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL [] ((0, .s0) :: ((0, .s1) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_36 (lt4 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: (0 :: lt4)) ((0, .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: ((0, .s1) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_37 (l4 : ℕ) (lt4 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) ((0, .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: ((0, .s1) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_38 (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (2 :: lt1) ((0, .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 (0 :: lt1) ((0, .s1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_39 (l4 : ℕ) (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL ((l4 + 3) :: lt1) ((0, .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 ((l4 + 1) :: lt1) ((0, .s1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_40 (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: []) ((0, .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL [] ((0, .s0) :: ((0, .s2) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_41 (lt4 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: (0 :: lt4)) ((0, .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: ((0, .s2) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_42 (l4 : ℕ) (lt4 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) ((0, .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: ((0, .s2) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_43 (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (2 :: lt1) ((0, .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 (0 :: lt1) ((0, .s2) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_44 (l4 : ℕ) (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL ((l4 + 3) :: lt1) ((0, .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 ((l4 + 1) :: lt1) ((0, .s2) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_45 (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: []) (((r2 + 1), .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL [] ((0, .s0) :: (((r2 + 1), .s0) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_46 (lt4 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: (0 :: lt4)) (((r2 + 1), .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: (((r2 + 1), .s0) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_47 (l4 : ℕ) (lt4 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) (((r2 + 1), .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: (((r2 + 1), .s0) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_48 (lt1 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (2 :: lt1) (((r2 + 1), .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 (0 :: lt1) (((r2 + 1), .s0) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_49 (l4 : ℕ) (lt1 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL ((l4 + 3) :: lt1) (((r2 + 1), .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 ((l4 + 1) :: lt1) (((r2 + 1), .s0) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_50 (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: []) (((r2 + 1), .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL [] ((0, .s0) :: (((r2 + 1), .s1) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_51 (lt4 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: (0 :: lt4)) (((r2 + 1), .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: (((r2 + 1), .s1) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_52 (l4 : ℕ) (lt4 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) (((r2 + 1), .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: (((r2 + 1), .s1) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_53 (lt1 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (2 :: lt1) (((r2 + 1), .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 (0 :: lt1) (((r2 + 1), .s1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_54 (l4 : ℕ) (lt1 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL ((l4 + 3) :: lt1) (((r2 + 1), .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 ((l4 + 1) :: lt1) (((r2 + 1), .s1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_55 (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: []) (((r2 + 1), .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL [] ((0, .s0) :: (((r2 + 1), .s2) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_56 (lt4 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: (0 :: lt4)) (((r2 + 1), .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: (((r2 + 1), .s2) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_57 (l4 : ℕ) (lt4 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) (((r2 + 1), .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: (((r2 + 1), .s2) :: rt2)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_58 (lt1 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL (2 :: lt1) (((r2 + 1), .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 (0 :: lt1) (((r2 + 1), .s2) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL_59 (l4 : ℕ) (lt1 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL ((l4 + 3) :: lt1) (((r2 + 1), .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 ((l4 + 1) :: lt1) (((r2 + 1), .s2) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_60 :
    (evalSegCfg .mCL0 [] []) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: (0 :: [])) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_61 (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 [] ((0, .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (2 :: []) rt2 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_62 (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 [] ((0, .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL0 (2 :: []) rt2 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_63 (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 [] ((0, .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL00 (2 :: []) rt2 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_64 (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 [] ((1, .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL0 (0 :: (1 :: [])) rt2 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_65 (r3 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 [] (((r3 + 2), .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (1 :: [])) ((r3, .s0) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_66 (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 [] ((1, .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL00 (0 :: (1 :: [])) rt2 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_67 (r3 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 [] (((r3 + 2), .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (1 :: [])) ((r3, .s1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_68 (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 [] ((1, .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 (0 :: (2 :: [])) rt2 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_69 (r3 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 [] (((r3 + 2), .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (1 :: [])) ((r3, .s2) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_70 (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 (0 :: []) R) [target_tm]⊢⁺
      evalSegCfg .mEL (2 :: []) R := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_71 (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 (0 :: (0 :: [])) R) [target_tm]⊢⁺
      evalSegCfg .mCL00 [] ((1, .s0) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_72_halt (lt3 : List ℕ) (R : List (ℕ × Sep3)) :
    ∃ cfg_h, ((evalSegCfg .mCL0 (0 :: (0 :: (0 :: lt3))) R) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mCL0 (0 :: (0 :: (0 :: lt3))) R) [target_tm]⊢⁺ (((1 : Fin 2) >> (encLeft lt3)) <{{5}} ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> (encRight R))))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, onesSep3,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm, Turing.ListBlank.head_cons]
theorem step_mCL0_73 (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 (0 :: (0 :: (1 :: []))) R) [target_tm]⊢⁺
      evalSegCfg .mEL [] ((0, .s0) :: ((1, .s0) :: R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_74 (lt5 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 (0 :: (0 :: (1 :: (0 :: lt5)))) R) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: lt5) ((0, .s0) :: ((1, .s0) :: R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_75 (l5 : ℕ) (lt5 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 (0 :: (0 :: (1 :: ((l5 + 1) :: lt5)))) R) [target_tm]⊢⁺
      evalSegCfg .mEL ((l5 + 1) :: lt5) ((0, .s0) :: ((1, .s0) :: R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_76 (lt3 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 (0 :: (0 :: (2 :: lt3))) R) [target_tm]⊢⁺
      evalSegCfg .mCL00 (0 :: lt3) ((1, .s0) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_77 (l5 : ℕ) (lt3 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 (0 :: (0 :: ((l5 + 3) :: lt3))) R) [target_tm]⊢⁺
      evalSegCfg .mCL00 ((l5 + 1) :: lt3) ((1, .s0) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_78 (l2 : ℕ) (lt2 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 (0 :: ((l2 + 1) :: lt2)) R) [target_tm]⊢⁺
      evalSegCfg .mEL (2 :: (l2 :: lt2)) R := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_79 (l1 : ℕ) (lt1 : List ℕ) :
    (evalSegCfg .mCL0 ((l1 + 1) :: lt1) []) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: (0 :: ((l1 + 1) :: lt1))) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_80 (l1 : ℕ) (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 ((l1 + 1) :: lt1) ((0, .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (2 :: ((l1 + 1) :: lt1)) rt2 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_81 (l1 : ℕ) (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 ((l1 + 1) :: lt1) ((0, .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL0 (2 :: ((l1 + 1) :: lt1)) rt2 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_82 (l1 : ℕ) (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 ((l1 + 1) :: lt1) ((0, .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL00 (2 :: ((l1 + 1) :: lt1)) rt2 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_83 (l1 : ℕ) (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 ((l1 + 1) :: lt1) ((1, .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL0 (0 :: (1 :: ((l1 + 1) :: lt1))) rt2 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_84 (l1 : ℕ) (lt1 : List ℕ) (r3 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 ((l1 + 1) :: lt1) (((r3 + 2), .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (1 :: ((l1 + 1) :: lt1))) ((r3, .s0) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_85 (l1 : ℕ) (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 ((l1 + 1) :: lt1) ((1, .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL00 (0 :: (1 :: ((l1 + 1) :: lt1))) rt2 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_86 (l1 : ℕ) (lt1 : List ℕ) (r3 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 ((l1 + 1) :: lt1) (((r3 + 2), .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (1 :: ((l1 + 1) :: lt1))) ((r3, .s1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_87 (l1 : ℕ) (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 ((l1 + 1) :: lt1) ((1, .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mCL00 (0 :: (2 :: ((l1 + 1) :: lt1))) rt2 := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL0_88 (l1 : ℕ) (lt1 : List ℕ) (r3 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL0 ((l1 + 1) :: lt1) (((r3 + 2), .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (1 :: ((l1 + 1) :: lt1))) ((r3, .s2) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_89 :
    (evalSegCfg .mCL00 [] []) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: (0 :: [])) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_90 (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 [] ((0, .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (0 :: [])) ((0, .s0) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_91 (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 [] ((0, .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (0 :: [])) ((0, .s1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_92 (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 [] ((0, .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (0 :: [])) ((0, .s2) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_93 (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 [] (((r2 + 1), .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (0 :: [])) (((r2 + 1), .s0) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_94 (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 [] (((r2 + 1), .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (0 :: [])) (((r2 + 1), .s1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_95 (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 [] (((r2 + 1), .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (0 :: [])) (((r2 + 1), .s2) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_96 (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 (0 :: []) R) [target_tm]⊢⁺
      evalSegCfg .mEL0 (2 :: []) R := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_97 (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 (0 :: (0 :: [])) R) [target_tm]⊢⁺
      evalSegCfg .mCL00 [] ((1, .s1) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_98_halt (lt3 : List ℕ) (R : List (ℕ × Sep3)) :
    ∃ cfg_h, ((evalSegCfg .mCL00 (0 :: (0 :: (0 :: lt3))) R) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mCL00 (0 :: (0 :: (0 :: lt3))) R) [target_tm]⊢⁺ (((1 : Fin 2) >> (encLeft lt3)) <{{5}} ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> (encRight R)))))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord, onesSep3,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm, Turing.ListBlank.head_cons]
theorem step_mCL00_99 (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 (0 :: (0 :: (1 :: []))) R) [target_tm]⊢⁺
      evalSegCfg .mEL [] ((0, .s0) :: ((1, .s1) :: R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_100 (lt5 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 (0 :: (0 :: (1 :: (0 :: lt5)))) R) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: lt5) ((0, .s0) :: ((1, .s1) :: R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_101 (l5 : ℕ) (lt5 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 (0 :: (0 :: (1 :: ((l5 + 1) :: lt5)))) R) [target_tm]⊢⁺
      evalSegCfg .mEL ((l5 + 1) :: lt5) ((0, .s0) :: ((1, .s1) :: R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_102 (lt3 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 (0 :: (0 :: (2 :: lt3))) R) [target_tm]⊢⁺
      evalSegCfg .mCL00 (0 :: lt3) ((1, .s1) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_103 (l5 : ℕ) (lt3 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 (0 :: (0 :: ((l5 + 3) :: lt3))) R) [target_tm]⊢⁺
      evalSegCfg .mCL00 ((l5 + 1) :: lt3) ((1, .s1) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_104 (l2 : ℕ) (lt2 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 (0 :: ((l2 + 1) :: lt2)) R) [target_tm]⊢⁺
      evalSegCfg .mEL0 (2 :: (l2 :: lt2)) R := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_105 (l1 : ℕ) (lt1 : List ℕ) :
    (evalSegCfg .mCL00 ((l1 + 1) :: lt1) []) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: (0 :: ((l1 + 1) :: lt1))) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_106 (l1 : ℕ) (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 ((l1 + 1) :: lt1) ((0, .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (0 :: ((l1 + 1) :: lt1))) ((0, .s0) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_107 (l1 : ℕ) (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 ((l1 + 1) :: lt1) ((0, .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (0 :: ((l1 + 1) :: lt1))) ((0, .s1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_108 (l1 : ℕ) (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 ((l1 + 1) :: lt1) ((0, .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (0 :: ((l1 + 1) :: lt1))) ((0, .s2) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_109 (l1 : ℕ) (lt1 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 ((l1 + 1) :: lt1) (((r2 + 1), .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (0 :: ((l1 + 1) :: lt1))) (((r2 + 1), .s0) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_110 (l1 : ℕ) (lt1 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 ((l1 + 1) :: lt1) (((r2 + 1), .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (0 :: ((l1 + 1) :: lt1))) (((r2 + 1), .s1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mCL00_111 (l1 : ℕ) (lt1 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mCL00 ((l1 + 1) :: lt1) (((r2 + 1), .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (0 :: ((l1 + 1) :: lt1))) (((r2 + 1), .s2) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_loop (Lt : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (0 :: Lt) ((0, .s0) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mEL (push0L (push0L (push0L Lt))) Rt := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_112 :
    (evalSegCfg .mEL [] []) [target_tm]⊢⁺
      evalSegCfg .mCL [] ((0, .s0) :: []) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_113 (lt1 : List ℕ) :
    (evalSegCfg .mEL (0 :: lt1) []) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: (push0L lt1)) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_114 (lt1 : List ℕ) :
    (evalSegCfg .mEL (1 :: lt1) []) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: lt1) ((0, .s0) :: []) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_115 (l2 : ℕ) (lt1 : List ℕ) :
    (evalSegCfg .mEL ((l2 + 2) :: lt1) []) [target_tm]⊢⁺
      evalSegCfg .mCL ((l2 + 1) :: lt1) ((0, .s0) :: []) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_116 (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL [] ((0, .s0) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL [] ((1, .s0) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_117 (lt1 : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (1 :: lt1) ((0, .s0) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: lt1) ((1, .s0) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_118 (l2 : ℕ) (lt1 : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL ((l2 + 2) :: lt1) ((0, .s0) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL ((l2 + 1) :: lt1) ((1, .s0) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_119 (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL [] ((0, .s1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL [] ((1, .s1) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_120 (lt1 : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (0 :: lt1) ((0, .s1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mEL0 (push0L (push0L (push0L lt1))) Rt := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_121 (lt1 : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (1 :: lt1) ((0, .s1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: lt1) ((1, .s1) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_122 (l2 : ℕ) (lt1 : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL ((l2 + 2) :: lt1) ((0, .s1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL ((l2 + 1) :: lt1) ((1, .s1) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_123 (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL [] ((0, .s2) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL [] ((1, .s2) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_124 (lt1 : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (0 :: lt1) ((0, .s2) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mEL00 (push0L (push0L (push0L lt1))) Rt := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_125 (lt1 : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (1 :: lt1) ((0, .s2) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: lt1) ((1, .s2) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_126 (l2 : ℕ) (lt1 : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL ((l2 + 2) :: lt1) ((0, .s2) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL ((l2 + 1) :: lt1) ((1, .s2) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_127 (d : ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL [] (((d + 1), .s0) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL [] (((d + 2), .s0) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_128 (lt1 : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (0 :: lt1) ((1, .s0) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mEL0 (0 :: (push0L (push0L lt1))) Rt := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_129 (lt1 : List ℕ) (r3 : ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (0 :: lt1) (((r3 + 2), .s0) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (push0L (push0L lt1))) ((r3, .s0) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_130 (lt1 : List ℕ) (d : ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (1 :: lt1) (((d + 1), .s0) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: lt1) (((d + 2), .s0) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_131 (l2 : ℕ) (lt1 : List ℕ) (d : ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL ((l2 + 2) :: lt1) (((d + 1), .s0) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL ((l2 + 1) :: lt1) (((d + 2), .s0) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_132 (d : ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL [] (((d + 1), .s1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL [] (((d + 2), .s1) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_133 (lt1 : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (0 :: lt1) ((1, .s1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mEL00 (0 :: (push0L (push0L lt1))) Rt := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_134 (lt1 : List ℕ) (r3 : ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (0 :: lt1) (((r3 + 2), .s1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (push0L (push0L lt1))) ((r3, .s1) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_135 (lt1 : List ℕ) (d : ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (1 :: lt1) (((d + 1), .s1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: lt1) (((d + 2), .s1) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_136 (l2 : ℕ) (lt1 : List ℕ) (d : ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL ((l2 + 2) :: lt1) (((d + 1), .s1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL ((l2 + 1) :: lt1) (((d + 2), .s1) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_137 (d : ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL [] (((d + 1), .s2) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL [] (((d + 2), .s2) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_138 (lt1 : List ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (0 :: lt1) ((1, .s2) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL00 (0 :: (push0L (push0L (push0L lt1)))) Rt := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_139 (lt1 : List ℕ) (r3 : ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (0 :: lt1) (((r3 + 2), .s2) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (push0L (push0L lt1))) ((r3, .s2) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_140 (lt1 : List ℕ) (d : ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL (1 :: lt1) (((d + 1), .s2) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: lt1) (((d + 2), .s2) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL_141 (l2 : ℕ) (lt1 : List ℕ) (d : ℕ) (Rt : List (ℕ × Sep3)) :
    (evalSegCfg .mEL ((l2 + 2) :: lt1) (((d + 1), .s2) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL ((l2 + 1) :: lt1) (((d + 2), .s2) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL0_142 (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL0 [] R) [target_tm]⊢⁺
      evalSegCfg .mCL [] ((0, .s0) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL0_143 (lt1 : List ℕ) :
    (evalSegCfg .mEL0 (0 :: lt1) []) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: (push0L lt1)) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL0_144 (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mEL0 (0 :: lt1) ((0, .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (push0L lt1)) ((0, .s0) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL0_145 (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mEL0 (0 :: lt1) ((0, .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (push0L lt1)) ((0, .s1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL0_146 (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mEL0 (0 :: lt1) ((0, .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (push0L lt1)) ((0, .s2) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL0_147 (lt1 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mEL0 (0 :: lt1) (((r2 + 1), .s0) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (push0L lt1)) (((r2 + 1), .s0) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL0_148 (lt1 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mEL0 (0 :: lt1) (((r2 + 1), .s1) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (push0L lt1)) (((r2 + 1), .s1) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL0_149 (lt1 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) :
    (evalSegCfg .mEL0 (0 :: lt1) (((r2 + 1), .s2) :: rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL (0 :: (push0L lt1)) (((r2 + 1), .s2) :: rt2) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL0_150 (lt1 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL0 (1 :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: lt1) ((0, .s0) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL0_151 (l2 : ℕ) (lt1 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL0 ((l2 + 2) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mCL ((l2 + 1) :: lt1) ((0, .s0) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL00_152 (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL00 [] R) [target_tm]⊢⁺
      evalSegCfg .mCL [] ((0, .s1) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL00_153 (lt1 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL00 (0 :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mCL0 (0 :: (push0L lt1)) R := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL00_154 (lt1 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL00 (1 :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mCL (0 :: lt1) ((0, .s1) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
theorem step_mEL00_155 (l2 : ℕ) (lt1 : List ℕ) (R : List (ℕ × Sep3)) :
    (evalSegCfg .mEL00 ((l2 + 2) :: lt1) R) [target_tm]⊢⁺
      evalSegCfg .mCL ((l2 + 1) :: lt1) ((0, .s1) :: R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, ← zero_cons_encLeft, encLeft, encRight, lWord, rWord, onesSep3,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mEL_drain (L : List ℕ) (R : List (ℕ × Sep3)) :
    ∃ cfg', ((evalSegCfg .mEL L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction R generalizing L with
  | nil =>
    rcases L with _ | ⟨_ | l1, lt1⟩
    · exact ⟨evalCfg (.mCL, [], ((0, .s0) :: [])), step_mEL_112, Or.inl ⟨(.mCL, [], ((0, .s0) :: [])), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mCL, (0 :: (push0L lt1)), []), step_mEL_113 lt1, Or.inl ⟨(.mCL, (0 :: (push0L lt1)), []), trivial, rfl⟩⟩
    · rcases l1 with _ | l2
      · exact ⟨evalCfg (.mCL, (0 :: lt1), ((0, .s0) :: [])), step_mEL_114 lt1, Or.inl ⟨(.mCL, (0 :: lt1), ((0, .s0) :: [])), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCL, ((l2 + 1) :: lt1), ((0, .s0) :: [])), step_mEL_115 l2 lt1, Or.inl ⟨(.mCL, ((l2 + 1) :: lt1), ((0, .s0) :: [])), trivial, rfl⟩⟩
  | cons hd Rt ih =>
    rcases hd with ⟨_ | d, _ | _ | _⟩
    · rcases L with _ | ⟨_ | l1, lt1⟩
      · exact ⟨evalCfg (.mCL, [], ((1, .s0) :: Rt)), step_mEL_116 Rt, Or.inl ⟨(.mCL, [], ((1, .s0) :: Rt)), trivial, rfl⟩⟩
      · exact stepOut_trans (step_mEL_loop lt1 Rt) (ih (push0L (push0L (push0L lt1))))
      · rcases l1 with _ | l2
        · exact ⟨evalCfg (.mCL, (0 :: lt1), ((1, .s0) :: Rt)), step_mEL_117 lt1 Rt, Or.inl ⟨(.mCL, (0 :: lt1), ((1, .s0) :: Rt)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mCL, ((l2 + 1) :: lt1), ((1, .s0) :: Rt)), step_mEL_118 l2 lt1 Rt, Or.inl ⟨(.mCL, ((l2 + 1) :: lt1), ((1, .s0) :: Rt)), trivial, rfl⟩⟩
    · rcases L with _ | ⟨_ | l1, lt1⟩
      · exact ⟨evalCfg (.mCL, [], ((1, .s1) :: Rt)), step_mEL_119 Rt, Or.inl ⟨(.mCL, [], ((1, .s1) :: Rt)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL0, (push0L (push0L (push0L lt1))), Rt), step_mEL_120 lt1 Rt, Or.inl ⟨(.mEL0, (push0L (push0L (push0L lt1))), Rt), trivial, rfl⟩⟩
      · rcases l1 with _ | l2
        · exact ⟨evalCfg (.mCL, (0 :: lt1), ((1, .s1) :: Rt)), step_mEL_121 lt1 Rt, Or.inl ⟨(.mCL, (0 :: lt1), ((1, .s1) :: Rt)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mCL, ((l2 + 1) :: lt1), ((1, .s1) :: Rt)), step_mEL_122 l2 lt1 Rt, Or.inl ⟨(.mCL, ((l2 + 1) :: lt1), ((1, .s1) :: Rt)), trivial, rfl⟩⟩
    · rcases L with _ | ⟨_ | l1, lt1⟩
      · exact ⟨evalCfg (.mCL, [], ((1, .s2) :: Rt)), step_mEL_123 Rt, Or.inl ⟨(.mCL, [], ((1, .s2) :: Rt)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL00, (push0L (push0L (push0L lt1))), Rt), step_mEL_124 lt1 Rt, Or.inl ⟨(.mEL00, (push0L (push0L (push0L lt1))), Rt), trivial, rfl⟩⟩
      · rcases l1 with _ | l2
        · exact ⟨evalCfg (.mCL, (0 :: lt1), ((1, .s2) :: Rt)), step_mEL_125 lt1 Rt, Or.inl ⟨(.mCL, (0 :: lt1), ((1, .s2) :: Rt)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mCL, ((l2 + 1) :: lt1), ((1, .s2) :: Rt)), step_mEL_126 l2 lt1 Rt, Or.inl ⟨(.mCL, ((l2 + 1) :: lt1), ((1, .s2) :: Rt)), trivial, rfl⟩⟩
    · rcases L with _ | ⟨_ | l1, lt1⟩
      · exact ⟨evalCfg (.mCL, [], (((d + 2), .s0) :: Rt)), step_mEL_127 d Rt, Or.inl ⟨(.mCL, [], (((d + 2), .s0) :: Rt)), trivial, rfl⟩⟩
      · rcases d with _ | r3
        · exact ⟨evalCfg (.mEL0, (0 :: (push0L (push0L lt1))), Rt), step_mEL_128 lt1 Rt, Or.inl ⟨(.mEL0, (0 :: (push0L (push0L lt1))), Rt), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL, (0 :: (push0L (push0L lt1))), ((r3, .s0) :: Rt)), step_mEL_129 lt1 r3 Rt, Or.inl ⟨(.mEL, (0 :: (push0L (push0L lt1))), ((r3, .s0) :: Rt)), trivial, rfl⟩⟩
      · rcases l1 with _ | l2
        · exact ⟨evalCfg (.mCL, (0 :: lt1), (((d + 2), .s0) :: Rt)), step_mEL_130 lt1 d Rt, Or.inl ⟨(.mCL, (0 :: lt1), (((d + 2), .s0) :: Rt)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mCL, ((l2 + 1) :: lt1), (((d + 2), .s0) :: Rt)), step_mEL_131 l2 lt1 d Rt, Or.inl ⟨(.mCL, ((l2 + 1) :: lt1), (((d + 2), .s0) :: Rt)), trivial, rfl⟩⟩
    · rcases L with _ | ⟨_ | l1, lt1⟩
      · exact ⟨evalCfg (.mCL, [], (((d + 2), .s1) :: Rt)), step_mEL_132 d Rt, Or.inl ⟨(.mCL, [], (((d + 2), .s1) :: Rt)), trivial, rfl⟩⟩
      · rcases d with _ | r3
        · exact ⟨evalCfg (.mEL00, (0 :: (push0L (push0L lt1))), Rt), step_mEL_133 lt1 Rt, Or.inl ⟨(.mEL00, (0 :: (push0L (push0L lt1))), Rt), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL, (0 :: (push0L (push0L lt1))), ((r3, .s1) :: Rt)), step_mEL_134 lt1 r3 Rt, Or.inl ⟨(.mEL, (0 :: (push0L (push0L lt1))), ((r3, .s1) :: Rt)), trivial, rfl⟩⟩
      · rcases l1 with _ | l2
        · exact ⟨evalCfg (.mCL, (0 :: lt1), (((d + 2), .s1) :: Rt)), step_mEL_135 lt1 d Rt, Or.inl ⟨(.mCL, (0 :: lt1), (((d + 2), .s1) :: Rt)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mCL, ((l2 + 1) :: lt1), (((d + 2), .s1) :: Rt)), step_mEL_136 l2 lt1 d Rt, Or.inl ⟨(.mCL, ((l2 + 1) :: lt1), (((d + 2), .s1) :: Rt)), trivial, rfl⟩⟩
    · rcases L with _ | ⟨_ | l1, lt1⟩
      · exact ⟨evalCfg (.mCL, [], (((d + 2), .s2) :: Rt)), step_mEL_137 d Rt, Or.inl ⟨(.mCL, [], (((d + 2), .s2) :: Rt)), trivial, rfl⟩⟩
      · rcases d with _ | r3
        · exact ⟨evalCfg (.mCL00, (0 :: (push0L (push0L (push0L lt1)))), Rt), step_mEL_138 lt1 Rt, Or.inl ⟨(.mCL00, (0 :: (push0L (push0L (push0L lt1)))), Rt), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL, (0 :: (push0L (push0L lt1))), ((r3, .s2) :: Rt)), step_mEL_139 lt1 r3 Rt, Or.inl ⟨(.mEL, (0 :: (push0L (push0L lt1))), ((r3, .s2) :: Rt)), trivial, rfl⟩⟩
      · rcases l1 with _ | l2
        · exact ⟨evalCfg (.mCL, (0 :: lt1), (((d + 2), .s2) :: Rt)), step_mEL_140 lt1 d Rt, Or.inl ⟨(.mCL, (0 :: lt1), (((d + 2), .s2) :: Rt)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mCL, ((l2 + 1) :: lt1), (((d + 2), .s2) :: Rt)), step_mEL_141 l2 lt1 d Rt, Or.inl ⟨(.mCL, ((l2 + 1) :: lt1), (((d + 2), .s2) :: Rt)), trivial, rfl⟩⟩

theorem segmented_step_sound (m : SegMode) (L : List ℕ) (R : List (ℕ × Sep3)) :
    ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mCL =>
    rcases L with _ | ⟨_ | l1, lt1⟩
    · rcases R with _ | ⟨⟨_ | r2, _ | _ | _⟩, rt2⟩
      · exact ⟨evalCfg (.mCL, (0 :: (0 :: [])), []), step_mCL_1, Or.inl ⟨(.mCL, (0 :: (0 :: [])), []), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCL00, [], ((0, .s0) :: rt2)), step_mCL_2 rt2, Or.inl ⟨(.mCL00, [], ((0, .s0) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCL00, [], ((0, .s1) :: rt2)), step_mCL_3 rt2, Or.inl ⟨(.mCL00, [], ((0, .s1) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCL00, [], ((0, .s2) :: rt2)), step_mCL_4 rt2, Or.inl ⟨(.mCL00, [], ((0, .s2) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCL00, [], (((r2 + 1), .s0) :: rt2)), step_mCL_5 r2 rt2, Or.inl ⟨(.mCL00, [], (((r2 + 1), .s0) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCL00, [], (((r2 + 1), .s1) :: rt2)), step_mCL_6 r2 rt2, Or.inl ⟨(.mCL00, [], (((r2 + 1), .s1) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCL00, [], (((r2 + 1), .s2) :: rt2)), step_mCL_7 r2 rt2, Or.inl ⟨(.mCL00, [], (((r2 + 1), .s2) :: rt2)), trivial, rfl⟩⟩
    · rcases lt1 with _ | ⟨_ | l2, lt2⟩
      · rcases R with _ | ⟨⟨_ | r3, _ | _ | _⟩, rt3⟩
        · exact ⟨evalCfg (.mEL, (2 :: []), []), step_mCL_8, Or.inl ⟨(.mEL, (2 :: []), []), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL0, (0 :: (1 :: [])), rt3), step_mCL_9 rt3, Or.inl ⟨(.mEL0, (0 :: (1 :: [])), rt3), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL00, (0 :: (1 :: [])), rt3), step_mCL_10 rt3, Or.inl ⟨(.mEL00, (0 :: (1 :: [])), rt3), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mCL00, (0 :: (2 :: [])), rt3), step_mCL_11 rt3, Or.inl ⟨(.mCL00, (0 :: (2 :: [])), rt3), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL, (0 :: (1 :: [])), ((r3, .s0) :: rt3)), step_mCL_12 r3 rt3, Or.inl ⟨(.mEL, (0 :: (1 :: [])), ((r3, .s0) :: rt3)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL, (0 :: (1 :: [])), ((r3, .s1) :: rt3)), step_mCL_13 r3 rt3, Or.inl ⟨(.mEL, (0 :: (1 :: [])), ((r3, .s1) :: rt3)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL, (0 :: (1 :: [])), ((r3, .s2) :: rt3)), step_mCL_14 r3 rt3, Or.inl ⟨(.mEL, (0 :: (1 :: [])), ((r3, .s2) :: rt3)), trivial, rfl⟩⟩
      · rcases lt2 with _ | ⟨_ | l3, lt3⟩
        · exact ⟨evalCfg (.mCL00, [], (bump1R (bump1R R))), step_mCL_15 R, Or.inl ⟨(.mCL00, [], (bump1R (bump1R R))), trivial, rfl⟩⟩
        · rcases step_mCL_16_halt lt3 R with ⟨cfg_h, hp, hh⟩; exact ⟨cfg_h, hp, Or.inr hh⟩
        · rcases l3 with _ | l4
          · rcases lt3 with _ | ⟨_ | l5, lt5⟩
            · exact ⟨evalCfg (.mEL, [], ((0, .s0) :: (bump1R (bump1R R)))), step_mCL_17 R, Or.inl ⟨(.mEL, [], ((0, .s0) :: (bump1R (bump1R R)))), trivial, rfl⟩⟩
            · exact ⟨evalCfg (.mEL, (0 :: lt5), ((0, .s0) :: (bump1R (bump1R R)))), step_mCL_18 lt5 R, Or.inl ⟨(.mEL, (0 :: lt5), ((0, .s0) :: (bump1R (bump1R R)))), trivial, rfl⟩⟩
            · exact ⟨evalCfg (.mEL, ((l5 + 1) :: lt5), ((0, .s0) :: (bump1R (bump1R R)))), step_mCL_19 l5 lt5 R, Or.inl ⟨(.mEL, ((l5 + 1) :: lt5), ((0, .s0) :: (bump1R (bump1R R)))), trivial, rfl⟩⟩
          · rcases l4 with _ | l5
            · exact ⟨evalCfg (.mCL00, (0 :: lt3), (bump1R (bump1R R))), step_mCL_20 lt3 R, Or.inl ⟨(.mCL00, (0 :: lt3), (bump1R (bump1R R))), trivial, rfl⟩⟩
            · exact ⟨evalCfg (.mCL00, ((l5 + 1) :: lt3), (bump1R (bump1R R))), step_mCL_21 l5 lt3 R, Or.inl ⟨(.mCL00, ((l5 + 1) :: lt3), (bump1R (bump1R R))), trivial, rfl⟩⟩
      · rcases R with _ | ⟨⟨_ | r3, _ | _ | _⟩, rt3⟩
        · exact ⟨evalCfg (.mEL, (2 :: (l2 :: lt2)), []), step_mCL_22 l2 lt2, Or.inl ⟨(.mEL, (2 :: (l2 :: lt2)), []), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL0, (0 :: (1 :: (l2 :: lt2))), rt3), step_mCL_23 l2 lt2 rt3, Or.inl ⟨(.mEL0, (0 :: (1 :: (l2 :: lt2))), rt3), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL00, (0 :: (1 :: (l2 :: lt2))), rt3), step_mCL_24 l2 lt2 rt3, Or.inl ⟨(.mEL00, (0 :: (1 :: (l2 :: lt2))), rt3), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mCL00, (0 :: (2 :: (l2 :: lt2))), rt3), step_mCL_25 l2 lt2 rt3, Or.inl ⟨(.mCL00, (0 :: (2 :: (l2 :: lt2))), rt3), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL, (0 :: (1 :: (l2 :: lt2))), ((r3, .s0) :: rt3)), step_mCL_26 l2 lt2 r3 rt3, Or.inl ⟨(.mEL, (0 :: (1 :: (l2 :: lt2))), ((r3, .s0) :: rt3)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL, (0 :: (1 :: (l2 :: lt2))), ((r3, .s1) :: rt3)), step_mCL_27 l2 lt2 r3 rt3, Or.inl ⟨(.mEL, (0 :: (1 :: (l2 :: lt2))), ((r3, .s1) :: rt3)), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL, (0 :: (1 :: (l2 :: lt2))), ((r3, .s2) :: rt3)), step_mCL_28 l2 lt2 r3 rt3, Or.inl ⟨(.mEL, (0 :: (1 :: (l2 :: lt2))), ((r3, .s2) :: rt3)), trivial, rfl⟩⟩
    · rcases R with _ | ⟨⟨_ | r2, _ | _ | _⟩, rt2⟩
      · exact ⟨evalCfg (.mCL, (0 :: (0 :: ((l1 + 1) :: lt1))), []), step_mCL_29 l1 lt1, Or.inl ⟨(.mCL, (0 :: (0 :: ((l1 + 1) :: lt1))), []), trivial, rfl⟩⟩
      · rcases l1 with _ | l3
        · rcases lt1 with _ | ⟨_ | l4, lt4⟩
          · exact ⟨evalCfg (.mEL, [], ((0, .s0) :: ((0, .s0) :: rt2))), step_mCL_30 rt2, Or.inl ⟨(.mEL, [], ((0, .s0) :: ((0, .s0) :: rt2))), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mEL, (0 :: lt4), ((0, .s0) :: ((0, .s0) :: rt2))), step_mCL_31 lt4 rt2, Or.inl ⟨(.mEL, (0 :: lt4), ((0, .s0) :: ((0, .s0) :: rt2))), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mEL, ((l4 + 1) :: lt4), ((0, .s0) :: ((0, .s0) :: rt2))), step_mCL_32 l4 lt4 rt2, Or.inl ⟨(.mEL, ((l4 + 1) :: lt4), ((0, .s0) :: ((0, .s0) :: rt2))), trivial, rfl⟩⟩
        · rcases l3 with _ | l4
          · exact ⟨evalCfg (.mCL00, (0 :: lt1), ((0, .s0) :: rt2)), step_mCL_33 lt1 rt2, Or.inl ⟨(.mCL00, (0 :: lt1), ((0, .s0) :: rt2)), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mCL00, ((l4 + 1) :: lt1), ((0, .s0) :: rt2)), step_mCL_34 l4 lt1 rt2, Or.inl ⟨(.mCL00, ((l4 + 1) :: lt1), ((0, .s0) :: rt2)), trivial, rfl⟩⟩
      · rcases l1 with _ | l3
        · rcases lt1 with _ | ⟨_ | l4, lt4⟩
          · exact ⟨evalCfg (.mEL, [], ((0, .s0) :: ((0, .s1) :: rt2))), step_mCL_35 rt2, Or.inl ⟨(.mEL, [], ((0, .s0) :: ((0, .s1) :: rt2))), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mEL, (0 :: lt4), ((0, .s0) :: ((0, .s1) :: rt2))), step_mCL_36 lt4 rt2, Or.inl ⟨(.mEL, (0 :: lt4), ((0, .s0) :: ((0, .s1) :: rt2))), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mEL, ((l4 + 1) :: lt4), ((0, .s0) :: ((0, .s1) :: rt2))), step_mCL_37 l4 lt4 rt2, Or.inl ⟨(.mEL, ((l4 + 1) :: lt4), ((0, .s0) :: ((0, .s1) :: rt2))), trivial, rfl⟩⟩
        · rcases l3 with _ | l4
          · exact ⟨evalCfg (.mCL00, (0 :: lt1), ((0, .s1) :: rt2)), step_mCL_38 lt1 rt2, Or.inl ⟨(.mCL00, (0 :: lt1), ((0, .s1) :: rt2)), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mCL00, ((l4 + 1) :: lt1), ((0, .s1) :: rt2)), step_mCL_39 l4 lt1 rt2, Or.inl ⟨(.mCL00, ((l4 + 1) :: lt1), ((0, .s1) :: rt2)), trivial, rfl⟩⟩
      · rcases l1 with _ | l3
        · rcases lt1 with _ | ⟨_ | l4, lt4⟩
          · exact ⟨evalCfg (.mEL, [], ((0, .s0) :: ((0, .s2) :: rt2))), step_mCL_40 rt2, Or.inl ⟨(.mEL, [], ((0, .s0) :: ((0, .s2) :: rt2))), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mEL, (0 :: lt4), ((0, .s0) :: ((0, .s2) :: rt2))), step_mCL_41 lt4 rt2, Or.inl ⟨(.mEL, (0 :: lt4), ((0, .s0) :: ((0, .s2) :: rt2))), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mEL, ((l4 + 1) :: lt4), ((0, .s0) :: ((0, .s2) :: rt2))), step_mCL_42 l4 lt4 rt2, Or.inl ⟨(.mEL, ((l4 + 1) :: lt4), ((0, .s0) :: ((0, .s2) :: rt2))), trivial, rfl⟩⟩
        · rcases l3 with _ | l4
          · exact ⟨evalCfg (.mCL00, (0 :: lt1), ((0, .s2) :: rt2)), step_mCL_43 lt1 rt2, Or.inl ⟨(.mCL00, (0 :: lt1), ((0, .s2) :: rt2)), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mCL00, ((l4 + 1) :: lt1), ((0, .s2) :: rt2)), step_mCL_44 l4 lt1 rt2, Or.inl ⟨(.mCL00, ((l4 + 1) :: lt1), ((0, .s2) :: rt2)), trivial, rfl⟩⟩
      · rcases l1 with _ | l3
        · rcases lt1 with _ | ⟨_ | l4, lt4⟩
          · exact ⟨evalCfg (.mEL, [], ((0, .s0) :: (((r2 + 1), .s0) :: rt2))), step_mCL_45 r2 rt2, Or.inl ⟨(.mEL, [], ((0, .s0) :: (((r2 + 1), .s0) :: rt2))), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mEL, (0 :: lt4), ((0, .s0) :: (((r2 + 1), .s0) :: rt2))), step_mCL_46 lt4 r2 rt2, Or.inl ⟨(.mEL, (0 :: lt4), ((0, .s0) :: (((r2 + 1), .s0) :: rt2))), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mEL, ((l4 + 1) :: lt4), ((0, .s0) :: (((r2 + 1), .s0) :: rt2))), step_mCL_47 l4 lt4 r2 rt2, Or.inl ⟨(.mEL, ((l4 + 1) :: lt4), ((0, .s0) :: (((r2 + 1), .s0) :: rt2))), trivial, rfl⟩⟩
        · rcases l3 with _ | l4
          · exact ⟨evalCfg (.mCL00, (0 :: lt1), (((r2 + 1), .s0) :: rt2)), step_mCL_48 lt1 r2 rt2, Or.inl ⟨(.mCL00, (0 :: lt1), (((r2 + 1), .s0) :: rt2)), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mCL00, ((l4 + 1) :: lt1), (((r2 + 1), .s0) :: rt2)), step_mCL_49 l4 lt1 r2 rt2, Or.inl ⟨(.mCL00, ((l4 + 1) :: lt1), (((r2 + 1), .s0) :: rt2)), trivial, rfl⟩⟩
      · rcases l1 with _ | l3
        · rcases lt1 with _ | ⟨_ | l4, lt4⟩
          · exact ⟨evalCfg (.mEL, [], ((0, .s0) :: (((r2 + 1), .s1) :: rt2))), step_mCL_50 r2 rt2, Or.inl ⟨(.mEL, [], ((0, .s0) :: (((r2 + 1), .s1) :: rt2))), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mEL, (0 :: lt4), ((0, .s0) :: (((r2 + 1), .s1) :: rt2))), step_mCL_51 lt4 r2 rt2, Or.inl ⟨(.mEL, (0 :: lt4), ((0, .s0) :: (((r2 + 1), .s1) :: rt2))), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mEL, ((l4 + 1) :: lt4), ((0, .s0) :: (((r2 + 1), .s1) :: rt2))), step_mCL_52 l4 lt4 r2 rt2, Or.inl ⟨(.mEL, ((l4 + 1) :: lt4), ((0, .s0) :: (((r2 + 1), .s1) :: rt2))), trivial, rfl⟩⟩
        · rcases l3 with _ | l4
          · exact ⟨evalCfg (.mCL00, (0 :: lt1), (((r2 + 1), .s1) :: rt2)), step_mCL_53 lt1 r2 rt2, Or.inl ⟨(.mCL00, (0 :: lt1), (((r2 + 1), .s1) :: rt2)), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mCL00, ((l4 + 1) :: lt1), (((r2 + 1), .s1) :: rt2)), step_mCL_54 l4 lt1 r2 rt2, Or.inl ⟨(.mCL00, ((l4 + 1) :: lt1), (((r2 + 1), .s1) :: rt2)), trivial, rfl⟩⟩
      · rcases l1 with _ | l3
        · rcases lt1 with _ | ⟨_ | l4, lt4⟩
          · exact ⟨evalCfg (.mEL, [], ((0, .s0) :: (((r2 + 1), .s2) :: rt2))), step_mCL_55 r2 rt2, Or.inl ⟨(.mEL, [], ((0, .s0) :: (((r2 + 1), .s2) :: rt2))), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mEL, (0 :: lt4), ((0, .s0) :: (((r2 + 1), .s2) :: rt2))), step_mCL_56 lt4 r2 rt2, Or.inl ⟨(.mEL, (0 :: lt4), ((0, .s0) :: (((r2 + 1), .s2) :: rt2))), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mEL, ((l4 + 1) :: lt4), ((0, .s0) :: (((r2 + 1), .s2) :: rt2))), step_mCL_57 l4 lt4 r2 rt2, Or.inl ⟨(.mEL, ((l4 + 1) :: lt4), ((0, .s0) :: (((r2 + 1), .s2) :: rt2))), trivial, rfl⟩⟩
        · rcases l3 with _ | l4
          · exact ⟨evalCfg (.mCL00, (0 :: lt1), (((r2 + 1), .s2) :: rt2)), step_mCL_58 lt1 r2 rt2, Or.inl ⟨(.mCL00, (0 :: lt1), (((r2 + 1), .s2) :: rt2)), trivial, rfl⟩⟩
          · exact ⟨evalCfg (.mCL00, ((l4 + 1) :: lt1), (((r2 + 1), .s2) :: rt2)), step_mCL_59 l4 lt1 r2 rt2, Or.inl ⟨(.mCL00, ((l4 + 1) :: lt1), (((r2 + 1), .s2) :: rt2)), trivial, rfl⟩⟩
  | mCL0 =>
    rcases L with _ | ⟨_ | l1, lt1⟩
    · rcases R with _ | ⟨⟨_ | r2, _ | _ | _⟩, rt2⟩
      · exact ⟨evalCfg (.mCL, (0 :: (0 :: [])), []), step_mCL0_60, Or.inl ⟨(.mCL, (0 :: (0 :: [])), []), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (2 :: []), rt2), step_mCL0_61 rt2, Or.inl ⟨(.mEL, (2 :: []), rt2), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL0, (2 :: []), rt2), step_mCL0_62 rt2, Or.inl ⟨(.mEL0, (2 :: []), rt2), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL00, (2 :: []), rt2), step_mCL0_63 rt2, Or.inl ⟨(.mEL00, (2 :: []), rt2), trivial, rfl⟩⟩
      · rcases r2 with _ | r3
        · exact ⟨evalCfg (.mEL0, (0 :: (1 :: [])), rt2), step_mCL0_64 rt2, Or.inl ⟨(.mEL0, (0 :: (1 :: [])), rt2), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL, (0 :: (1 :: [])), ((r3, .s0) :: rt2)), step_mCL0_65 r3 rt2, Or.inl ⟨(.mEL, (0 :: (1 :: [])), ((r3, .s0) :: rt2)), trivial, rfl⟩⟩
      · rcases r2 with _ | r3
        · exact ⟨evalCfg (.mEL00, (0 :: (1 :: [])), rt2), step_mCL0_66 rt2, Or.inl ⟨(.mEL00, (0 :: (1 :: [])), rt2), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL, (0 :: (1 :: [])), ((r3, .s1) :: rt2)), step_mCL0_67 r3 rt2, Or.inl ⟨(.mEL, (0 :: (1 :: [])), ((r3, .s1) :: rt2)), trivial, rfl⟩⟩
      · rcases r2 with _ | r3
        · exact ⟨evalCfg (.mCL00, (0 :: (2 :: [])), rt2), step_mCL0_68 rt2, Or.inl ⟨(.mCL00, (0 :: (2 :: [])), rt2), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL, (0 :: (1 :: [])), ((r3, .s2) :: rt2)), step_mCL0_69 r3 rt2, Or.inl ⟨(.mEL, (0 :: (1 :: [])), ((r3, .s2) :: rt2)), trivial, rfl⟩⟩
    · rcases lt1 with _ | ⟨_ | l2, lt2⟩
      · exact ⟨evalCfg (.mEL, (2 :: []), R), step_mCL0_70 R, Or.inl ⟨(.mEL, (2 :: []), R), trivial, rfl⟩⟩
      · rcases lt2 with _ | ⟨_ | l3, lt3⟩
        · exact ⟨evalCfg (.mCL00, [], ((1, .s0) :: R)), step_mCL0_71 R, Or.inl ⟨(.mCL00, [], ((1, .s0) :: R)), trivial, rfl⟩⟩
        · rcases step_mCL0_72_halt lt3 R with ⟨cfg_h, hp, hh⟩; exact ⟨cfg_h, hp, Or.inr hh⟩
        · rcases l3 with _ | l4
          · rcases lt3 with _ | ⟨_ | l5, lt5⟩
            · exact ⟨evalCfg (.mEL, [], ((0, .s0) :: ((1, .s0) :: R))), step_mCL0_73 R, Or.inl ⟨(.mEL, [], ((0, .s0) :: ((1, .s0) :: R))), trivial, rfl⟩⟩
            · exact ⟨evalCfg (.mEL, (0 :: lt5), ((0, .s0) :: ((1, .s0) :: R))), step_mCL0_74 lt5 R, Or.inl ⟨(.mEL, (0 :: lt5), ((0, .s0) :: ((1, .s0) :: R))), trivial, rfl⟩⟩
            · exact ⟨evalCfg (.mEL, ((l5 + 1) :: lt5), ((0, .s0) :: ((1, .s0) :: R))), step_mCL0_75 l5 lt5 R, Or.inl ⟨(.mEL, ((l5 + 1) :: lt5), ((0, .s0) :: ((1, .s0) :: R))), trivial, rfl⟩⟩
          · rcases l4 with _ | l5
            · exact ⟨evalCfg (.mCL00, (0 :: lt3), ((1, .s0) :: R)), step_mCL0_76 lt3 R, Or.inl ⟨(.mCL00, (0 :: lt3), ((1, .s0) :: R)), trivial, rfl⟩⟩
            · exact ⟨evalCfg (.mCL00, ((l5 + 1) :: lt3), ((1, .s0) :: R)), step_mCL0_77 l5 lt3 R, Or.inl ⟨(.mCL00, ((l5 + 1) :: lt3), ((1, .s0) :: R)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (2 :: (l2 :: lt2)), R), step_mCL0_78 l2 lt2 R, Or.inl ⟨(.mEL, (2 :: (l2 :: lt2)), R), trivial, rfl⟩⟩
    · rcases R with _ | ⟨⟨_ | r2, _ | _ | _⟩, rt2⟩
      · exact ⟨evalCfg (.mCL, (0 :: (0 :: ((l1 + 1) :: lt1))), []), step_mCL0_79 l1 lt1, Or.inl ⟨(.mCL, (0 :: (0 :: ((l1 + 1) :: lt1))), []), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (2 :: ((l1 + 1) :: lt1)), rt2), step_mCL0_80 l1 lt1 rt2, Or.inl ⟨(.mEL, (2 :: ((l1 + 1) :: lt1)), rt2), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL0, (2 :: ((l1 + 1) :: lt1)), rt2), step_mCL0_81 l1 lt1 rt2, Or.inl ⟨(.mEL0, (2 :: ((l1 + 1) :: lt1)), rt2), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL00, (2 :: ((l1 + 1) :: lt1)), rt2), step_mCL0_82 l1 lt1 rt2, Or.inl ⟨(.mEL00, (2 :: ((l1 + 1) :: lt1)), rt2), trivial, rfl⟩⟩
      · rcases r2 with _ | r3
        · exact ⟨evalCfg (.mEL0, (0 :: (1 :: ((l1 + 1) :: lt1))), rt2), step_mCL0_83 l1 lt1 rt2, Or.inl ⟨(.mEL0, (0 :: (1 :: ((l1 + 1) :: lt1))), rt2), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL, (0 :: (1 :: ((l1 + 1) :: lt1))), ((r3, .s0) :: rt2)), step_mCL0_84 l1 lt1 r3 rt2, Or.inl ⟨(.mEL, (0 :: (1 :: ((l1 + 1) :: lt1))), ((r3, .s0) :: rt2)), trivial, rfl⟩⟩
      · rcases r2 with _ | r3
        · exact ⟨evalCfg (.mEL00, (0 :: (1 :: ((l1 + 1) :: lt1))), rt2), step_mCL0_85 l1 lt1 rt2, Or.inl ⟨(.mEL00, (0 :: (1 :: ((l1 + 1) :: lt1))), rt2), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL, (0 :: (1 :: ((l1 + 1) :: lt1))), ((r3, .s1) :: rt2)), step_mCL0_86 l1 lt1 r3 rt2, Or.inl ⟨(.mEL, (0 :: (1 :: ((l1 + 1) :: lt1))), ((r3, .s1) :: rt2)), trivial, rfl⟩⟩
      · rcases r2 with _ | r3
        · exact ⟨evalCfg (.mCL00, (0 :: (2 :: ((l1 + 1) :: lt1))), rt2), step_mCL0_87 l1 lt1 rt2, Or.inl ⟨(.mCL00, (0 :: (2 :: ((l1 + 1) :: lt1))), rt2), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mEL, (0 :: (1 :: ((l1 + 1) :: lt1))), ((r3, .s2) :: rt2)), step_mCL0_88 l1 lt1 r3 rt2, Or.inl ⟨(.mEL, (0 :: (1 :: ((l1 + 1) :: lt1))), ((r3, .s2) :: rt2)), trivial, rfl⟩⟩
  | mCL00 =>
    rcases L with _ | ⟨_ | l1, lt1⟩
    · rcases R with _ | ⟨⟨_ | r2, _ | _ | _⟩, rt2⟩
      · exact ⟨evalCfg (.mCL, (0 :: (0 :: [])), []), step_mCL00_89, Or.inl ⟨(.mCL, (0 :: (0 :: [])), []), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (0 :: [])), ((0, .s0) :: rt2)), step_mCL00_90 rt2, Or.inl ⟨(.mEL, (0 :: (0 :: [])), ((0, .s0) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (0 :: [])), ((0, .s1) :: rt2)), step_mCL00_91 rt2, Or.inl ⟨(.mEL, (0 :: (0 :: [])), ((0, .s1) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (0 :: [])), ((0, .s2) :: rt2)), step_mCL00_92 rt2, Or.inl ⟨(.mEL, (0 :: (0 :: [])), ((0, .s2) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (0 :: [])), (((r2 + 1), .s0) :: rt2)), step_mCL00_93 r2 rt2, Or.inl ⟨(.mEL, (0 :: (0 :: [])), (((r2 + 1), .s0) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (0 :: [])), (((r2 + 1), .s1) :: rt2)), step_mCL00_94 r2 rt2, Or.inl ⟨(.mEL, (0 :: (0 :: [])), (((r2 + 1), .s1) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (0 :: [])), (((r2 + 1), .s2) :: rt2)), step_mCL00_95 r2 rt2, Or.inl ⟨(.mEL, (0 :: (0 :: [])), (((r2 + 1), .s2) :: rt2)), trivial, rfl⟩⟩
    · rcases lt1 with _ | ⟨_ | l2, lt2⟩
      · exact ⟨evalCfg (.mEL0, (2 :: []), R), step_mCL00_96 R, Or.inl ⟨(.mEL0, (2 :: []), R), trivial, rfl⟩⟩
      · rcases lt2 with _ | ⟨_ | l3, lt3⟩
        · exact ⟨evalCfg (.mCL00, [], ((1, .s1) :: R)), step_mCL00_97 R, Or.inl ⟨(.mCL00, [], ((1, .s1) :: R)), trivial, rfl⟩⟩
        · rcases step_mCL00_98_halt lt3 R with ⟨cfg_h, hp, hh⟩; exact ⟨cfg_h, hp, Or.inr hh⟩
        · rcases l3 with _ | l4
          · rcases lt3 with _ | ⟨_ | l5, lt5⟩
            · exact ⟨evalCfg (.mEL, [], ((0, .s0) :: ((1, .s1) :: R))), step_mCL00_99 R, Or.inl ⟨(.mEL, [], ((0, .s0) :: ((1, .s1) :: R))), trivial, rfl⟩⟩
            · exact ⟨evalCfg (.mEL, (0 :: lt5), ((0, .s0) :: ((1, .s1) :: R))), step_mCL00_100 lt5 R, Or.inl ⟨(.mEL, (0 :: lt5), ((0, .s0) :: ((1, .s1) :: R))), trivial, rfl⟩⟩
            · exact ⟨evalCfg (.mEL, ((l5 + 1) :: lt5), ((0, .s0) :: ((1, .s1) :: R))), step_mCL00_101 l5 lt5 R, Or.inl ⟨(.mEL, ((l5 + 1) :: lt5), ((0, .s0) :: ((1, .s1) :: R))), trivial, rfl⟩⟩
          · rcases l4 with _ | l5
            · exact ⟨evalCfg (.mCL00, (0 :: lt3), ((1, .s1) :: R)), step_mCL00_102 lt3 R, Or.inl ⟨(.mCL00, (0 :: lt3), ((1, .s1) :: R)), trivial, rfl⟩⟩
            · exact ⟨evalCfg (.mCL00, ((l5 + 1) :: lt3), ((1, .s1) :: R)), step_mCL00_103 l5 lt3 R, Or.inl ⟨(.mCL00, ((l5 + 1) :: lt3), ((1, .s1) :: R)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL0, (2 :: (l2 :: lt2)), R), step_mCL00_104 l2 lt2 R, Or.inl ⟨(.mEL0, (2 :: (l2 :: lt2)), R), trivial, rfl⟩⟩
    · rcases R with _ | ⟨⟨_ | r2, _ | _ | _⟩, rt2⟩
      · exact ⟨evalCfg (.mCL, (0 :: (0 :: ((l1 + 1) :: lt1))), []), step_mCL00_105 l1 lt1, Or.inl ⟨(.mCL, (0 :: (0 :: ((l1 + 1) :: lt1))), []), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (0 :: ((l1 + 1) :: lt1))), ((0, .s0) :: rt2)), step_mCL00_106 l1 lt1 rt2, Or.inl ⟨(.mEL, (0 :: (0 :: ((l1 + 1) :: lt1))), ((0, .s0) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (0 :: ((l1 + 1) :: lt1))), ((0, .s1) :: rt2)), step_mCL00_107 l1 lt1 rt2, Or.inl ⟨(.mEL, (0 :: (0 :: ((l1 + 1) :: lt1))), ((0, .s1) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (0 :: ((l1 + 1) :: lt1))), ((0, .s2) :: rt2)), step_mCL00_108 l1 lt1 rt2, Or.inl ⟨(.mEL, (0 :: (0 :: ((l1 + 1) :: lt1))), ((0, .s2) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (0 :: ((l1 + 1) :: lt1))), (((r2 + 1), .s0) :: rt2)), step_mCL00_109 l1 lt1 r2 rt2, Or.inl ⟨(.mEL, (0 :: (0 :: ((l1 + 1) :: lt1))), (((r2 + 1), .s0) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (0 :: ((l1 + 1) :: lt1))), (((r2 + 1), .s1) :: rt2)), step_mCL00_110 l1 lt1 r2 rt2, Or.inl ⟨(.mEL, (0 :: (0 :: ((l1 + 1) :: lt1))), (((r2 + 1), .s1) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (0 :: ((l1 + 1) :: lt1))), (((r2 + 1), .s2) :: rt2)), step_mCL00_111 l1 lt1 r2 rt2, Or.inl ⟨(.mEL, (0 :: (0 :: ((l1 + 1) :: lt1))), (((r2 + 1), .s2) :: rt2)), trivial, rfl⟩⟩
  | mEL => exact step_mEL_drain L R
  | mEL0 =>
    rcases L with _ | ⟨_ | l1, lt1⟩
    · exact ⟨evalCfg (.mCL, [], ((0, .s0) :: R)), step_mEL0_142 R, Or.inl ⟨(.mCL, [], ((0, .s0) :: R)), trivial, rfl⟩⟩
    · rcases R with _ | ⟨⟨_ | r2, _ | _ | _⟩, rt2⟩
      · exact ⟨evalCfg (.mCL, (0 :: (push0L lt1)), []), step_mEL0_143 lt1, Or.inl ⟨(.mCL, (0 :: (push0L lt1)), []), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (push0L lt1)), ((0, .s0) :: rt2)), step_mEL0_144 lt1 rt2, Or.inl ⟨(.mEL, (0 :: (push0L lt1)), ((0, .s0) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (push0L lt1)), ((0, .s1) :: rt2)), step_mEL0_145 lt1 rt2, Or.inl ⟨(.mEL, (0 :: (push0L lt1)), ((0, .s1) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (push0L lt1)), ((0, .s2) :: rt2)), step_mEL0_146 lt1 rt2, Or.inl ⟨(.mEL, (0 :: (push0L lt1)), ((0, .s2) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (push0L lt1)), (((r2 + 1), .s0) :: rt2)), step_mEL0_147 lt1 r2 rt2, Or.inl ⟨(.mEL, (0 :: (push0L lt1)), (((r2 + 1), .s0) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (push0L lt1)), (((r2 + 1), .s1) :: rt2)), step_mEL0_148 lt1 r2 rt2, Or.inl ⟨(.mEL, (0 :: (push0L lt1)), (((r2 + 1), .s1) :: rt2)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, (0 :: (push0L lt1)), (((r2 + 1), .s2) :: rt2)), step_mEL0_149 lt1 r2 rt2, Or.inl ⟨(.mEL, (0 :: (push0L lt1)), (((r2 + 1), .s2) :: rt2)), trivial, rfl⟩⟩
    · rcases l1 with _ | l2
      · exact ⟨evalCfg (.mCL, (0 :: lt1), ((0, .s0) :: R)), step_mEL0_150 lt1 R, Or.inl ⟨(.mCL, (0 :: lt1), ((0, .s0) :: R)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCL, ((l2 + 1) :: lt1), ((0, .s0) :: R)), step_mEL0_151 l2 lt1 R, Or.inl ⟨(.mCL, ((l2 + 1) :: lt1), ((0, .s0) :: R)), trivial, rfl⟩⟩
  | mEL00 =>
    rcases L with _ | ⟨_ | l1, lt1⟩
    · exact ⟨evalCfg (.mCL, [], ((0, .s1) :: R)), step_mEL00_152 R, Or.inl ⟨(.mCL, [], ((0, .s1) :: R)), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mCL0, (0 :: (push0L lt1)), R), step_mEL00_153 lt1 R, Or.inl ⟨(.mCL0, (0 :: (push0L lt1)), R), trivial, rfl⟩⟩
    · rcases l1 with _ | l2
      · exact ⟨evalCfg (.mCL, (0 :: lt1), ((0, .s1) :: R)), step_mEL00_154 lt1 R, Or.inl ⟨(.mCL, (0 :: lt1), ((0, .s1) :: R)), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCL, ((l2 + 1) :: lt1), ((0, .s1) :: R)), step_mEL00_155 l2 lt1 R, Or.inl ⟨(.mCL, ((l2 + 1) :: lt1), ((0, .s1) :: R)), trivial, rfl⟩⟩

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
    ⟨[.mCL, .mCL0, .mCL00, .mEL, .mEL0, .mEL00], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inr segsR_nowhere_dense)
    (Or.inr segsL_boundary_aligned)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LBHHH
