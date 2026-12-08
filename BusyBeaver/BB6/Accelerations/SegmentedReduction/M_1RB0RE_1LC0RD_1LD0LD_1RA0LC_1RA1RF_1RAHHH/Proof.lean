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
# Busy Beaver Machine `1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RAHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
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

/-- Two boundary-aligned head modes of Holdout `#610` (`1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---`). -/
inductive SegMode where
  | mDL
  | mAR
deriving DecidableEq, Repr

/-- Left half-tape word `([1, 0]^c) ++ [1]`, forbidding `[0, 0, 1]`. -/
@[simp]
def lWord : ℕ → List (Fin 2)
  | 0 => [1]
  | c + 1 => 1 :: 0 :: lWord c

/-- Right half-tape parameterized zero-run word `0^z ++ [1]`. -/
@[simp]
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | z + 1 => 0 :: zWord z

@[simp]
def encLeft : List ℕ → zB
  | [] => default
  | c :: L => lWord c +> encLeft L

@[simp]
def encRight : List ℕ → zB
  | [] => default
  | z :: R => zWord z +> encRight R

abbrev SegState := SegMode × List ℕ × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map lWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map zWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_lWord (L : List ℕ) :
    evalSegRegion (.finWord (L.map lWord)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons c rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (lWord c) (evalSegRegion (.finWord (rest.map lWord))) default

theorem evalSegRegion_zWord (R : List ℕ) :
    evalSegRegion (.finWord (R.map zWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons z rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (zWord z) (evalSegRegion (.finWord (rest.map zWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L :=
  evalSegRegion_lWord L

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_zWord R

theorem lWord_nth_zero (c : ℕ) (t : zB) : (lWord c +> t).nth 0 = 1 := by
  cases c <;> simp only [lWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_001_lWord (c : ℕ) (t : zB) (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] (lWord c +> t) := by
  induction c with
  | zero =>
    simp only [lWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) t ht 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ c ih =>
    simp only [lWord, ListBlank.append]
    have h0 : WordRunStack.NoFactor [0, 0, 1] ((0 : Fin 2) >> (lWord c +> t)) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (0 : Fin 2) (lWord c +> t) ih 1 (by decide)
        (by rw [WordRunStack.nth_cons_succ, lWord_nth_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ h0 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_encLeft :
    ∀ L : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encLeft L)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | c :: L => noFactor_001_lWord c (encLeft L) (noFactor_001_encLeft L)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 1]
    (fun ⟨_, L, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_001_encLeft L)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mDL, L, R => (applyView (.id []) (encLeft L)) <{{3}} (applyView (.id []) (encRight R))
  | .mAR, L, R => (applyView (.id []) (encLeft L)) {{0}}> (applyView (.id []) (encRight R))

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
  | mDL =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mAR =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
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
  | mDL => exact ⟨3, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩
  | mAR => exact ⟨0, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩

@[simp]
def incL : List ℕ → List ℕ
  | [] => [0]
  | c :: L => (c + 1) :: L

@[simp]
def push0R : List ℕ → List ℕ
  | [] => []
  | z :: R => (z + 1) :: R

@[simp]
def push01IterR : ℕ → List ℕ → List ℕ
  | 0, R => R
  | n + 1, R => push01IterR n (1 :: R)

@[simp]
def cfgHalt (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft (incL L)) {{5}}> (encRight (0 :: R))

@[simp]
def s₀ : SegState := (.mDL, [], [1])

theorem zero_cons_encRight (R : List ℕ) :
    (0 : Fin 2) >> encRight R = encRight (push0R R) := by
  cases R <;> simp [push0R, encRight, zWord, ListBlank.append, zero_cons_default]

theorem pat10_cons_encLeft (L : List ℕ) :
    (1 : Fin 2) >> (0 : Fin 2) >> encLeft L = encLeft (incL L) := by
  cases L <;> simp [incL, encLeft, lWord, ListBlank.append, zero_cons_default]

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mDL [] [1] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

-- Helper C-mode sweep lemmas
theorem step_C_zero_base (Ls R : List ℕ) :
    (encLeft (0 :: Ls) <{{2}} ((0 : Fin 2) >> encRight R)) [target_tm]⊢⁺
      evalSegCfg .mDL Ls (push0R (push0R R)) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encRight, encLeft, lWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_C_zero_step (c : ℕ) (Ls R : List ℕ) :
    (encLeft ((c + 1) :: Ls) <{{2}} ((0 : Fin 2) >> encRight R)) [target_tm]⊢⁺
      (encLeft (c :: Ls) <{{2}} ((0 : Fin 2) >> encRight (1 :: R))) := by
  simp only [encLeft, lWord, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_C_zero_sweep (c : ℕ) (Ls R : List ℕ) :
    (encLeft (c :: Ls) <{{2}} ((0 : Fin 2) >> encRight R)) [target_tm]⊢⁺
      evalSegCfg .mDL Ls (push0R (push0R (push01IterR c R))) := by
  induction c generalizing R with
  | zero =>
    simp only [push01IterR]
    exact step_C_zero_base Ls R
  | succ c ih =>
    simp only [push01IterR]
    exact stepPlus_trans (step_C_zero_step c Ls R) (ih (1 :: R))

-- Mode mDL (<3) transitions
theorem step_mDL_nil (R : List ℕ) :
    (evalSegCfg .mDL [] R) [target_tm]⊢⁺ evalSegCfg .mAR [0] R := by
  simp only [evalSegCfg, applyView, encLeft, lWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mDL_zero_nil (R : List ℕ) :
    (evalSegCfg .mDL [0] R) [target_tm]⊢⁺ evalSegCfg .mAR [1] R := by
  simp only [evalSegCfg, applyView, encLeft, lWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mDL_zero_cons (c : ℕ) (Ls R : List ℕ) :
    (evalSegCfg .mDL (0 :: c :: Ls) R) [target_tm]⊢⁺
      evalSegCfg .mDL Ls (push0R (push0R (push01IterR c R))) := by
  have h1 : (evalSegCfg .mDL (0 :: c :: Ls) R) [target_tm]⊢⁺
      (encLeft (c :: Ls) <{{2}} ((0 : Fin 2) >> encRight R)) := by
    simp only [evalSegCfg, applyView, encLeft, lWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  exact stepPlus_trans h1 (step_C_zero_sweep c Ls R)

theorem step_mDL_succ (d : ℕ) (Ls R : List ℕ) :
    (evalSegCfg .mDL ((d + 1) :: Ls) R) [target_tm]⊢⁺
      evalSegCfg .mDL (d :: Ls) (0 :: push0R R) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encRight, encLeft, lWord, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

-- Mode mAR (0>) transitions
theorem step_mAR_nil (L : List ℕ) :
    (evalSegCfg .mAR L []) [target_tm]⊢⁺ evalSegCfg .mDL L [1] := by
  simp only [evalSegCfg, applyView, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mAR_0_nil (L : List ℕ) :
    (evalSegCfg .mAR L [0]) [target_tm]⊢⁺ evalSegCfg .mAR (incL L) [] := by
  simp only [evalSegCfg, applyView, ← pat10_cons_encLeft, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mAR_0_0_nil (L : List ℕ) :
    (evalSegCfg .mAR L [0, 0]) [target_tm]⊢⁺ evalSegCfg .mAR (0 :: incL L) [] := by
  simp only [evalSegCfg, applyView, ← pat10_cons_encLeft, encLeft, lWord, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mAR_0_0_0_halt (L Rt : List ℕ) :
    (evalSegCfg .mAR L (0 :: 0 :: 0 :: Rt)) [target_tm]⊢⁺ cfgHalt L Rt := by
  simp only [evalSegCfg, cfgHalt, applyView, ← pat10_cons_encLeft, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_cfgHalt_isNone (L Rt : List ℕ) :
    (step target_tm (cfgHalt L Rt)).isNone := by
  simp [cfgHalt, encRight, zWord, ListBlank.append, Turing.ListBlank.head_cons, step, target_tm]

theorem step_mAR_0_0_succ (z : ℕ) (L Rt : List ℕ) :
    (evalSegCfg .mAR L (0 :: 0 :: (z + 1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAR (0 :: incL L) (z :: Rt) := by
  simp only [evalSegCfg, applyView, ← pat10_cons_encLeft, encLeft, lWord, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mAR_0_succ (z : ℕ) (L Rt : List ℕ) :
    (evalSegCfg .mAR L (0 :: (z + 1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAR (incL L) (z :: Rt) := by
  simp only [evalSegCfg, applyView, ← pat10_cons_encLeft, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mAR_1_nil (L : List ℕ) :
    (evalSegCfg .mAR L [1]) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, lWord, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mAR_1_0_nilL (Rt : List ℕ) :
    (evalSegCfg .mAR [] (1 :: 0 :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAR [1] (0 :: push0R Rt) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encRight, encLeft, lWord, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mAR_1_0_consL (c : ℕ) (Ls Rt : List ℕ) :
    (evalSegCfg .mAR (c :: Ls) (1 :: 0 :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mDL Ls (push0R (push0R (push01IterR c (0 :: push0R Rt)))) := by
  have h1 : (evalSegCfg .mAR (c :: Ls) (1 :: 0 :: Rt)) [target_tm]⊢⁺
      (encLeft (c :: Ls) <{{2}} ((0 : Fin 2) >> encRight (0 :: push0R Rt))) := by
    simp only [evalSegCfg, applyView, ← zero_cons_encRight, encRight, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  exact stepPlus_trans h1 (step_C_zero_sweep c Ls (0 :: push0R Rt))

theorem step_mAR_1_succ (z : ℕ) (L Rt : List ℕ) :
    (evalSegCfg .mAR L (1 :: (z + 1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAR (1 :: L) (z :: Rt) := by
  simp only [evalSegCfg, applyView, encLeft, lWord, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mAR_succ2 (z : ℕ) (L Rt : List ℕ) :
    (evalSegCfg .mAR L ((z + 2) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mDL L (1 :: z :: Rt) := by
  simp only [evalSegCfg, applyView, encRight, zWord,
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

theorem step_mAR_zero_drain (L Rt : List ℕ) :
    ∃ cfg', ((evalSegCfg .mAR L (0 :: Rt)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction Rt generalizing L with
  | nil =>
    exact ⟨evalCfg (.mAR, incL L, []), step_mAR_0_nil L,
        Or.inl ⟨(.mAR, incL L, []), trivial, rfl⟩⟩
  | cons d Rt2 ih =>
    rcases d with _ | _ | z2
    · rcases Rt2 with _ | ⟨_ | z3, Rt3⟩
      · exact ⟨evalCfg (.mAR, 0 :: incL L, []), step_mAR_0_0_nil L,
          Or.inl ⟨(.mAR, 0 :: incL L, []), trivial, rfl⟩⟩
      · exact ⟨cfgHalt L Rt3, step_mAR_0_0_0_halt L Rt3,
          Or.inr (step_cfgHalt_isNone L Rt3)⟩
      · exact ⟨evalCfg (.mAR, 0 :: incL L, z3 :: Rt3), step_mAR_0_0_succ z3 L Rt3,
          Or.inl ⟨(.mAR, 0 :: incL L, z3 :: Rt3), trivial, rfl⟩⟩
    · exact stepOut_trans (step_mAR_0_succ 0 L Rt2) (ih (incL L))
    · exact ⟨evalCfg (.mAR, incL L, (z2 + 1) :: Rt2), step_mAR_0_succ (z2 + 1) L Rt2,
        Or.inl ⟨(.mAR, incL L, (z2 + 1) :: Rt2), trivial, rfl⟩⟩

theorem segmented_step_sound (m : SegMode) (L R : List ℕ) :
    ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mDL =>
    rcases L with _ | ⟨_ | d, Ls⟩
    · exact ⟨evalCfg (.mAR, [0], R), step_mDL_nil R, Or.inl ⟨(.mAR, [0], R), trivial, rfl⟩⟩
    · rcases Ls with _ | ⟨c, Ls⟩
      · exact ⟨evalCfg (.mAR, [1], R), step_mDL_zero_nil R,
          Or.inl ⟨(.mAR, [1], R), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mDL, Ls, push0R (push0R (push01IterR c R))),
          step_mDL_zero_cons c Ls R,
          Or.inl ⟨(.mDL, Ls, push0R (push0R (push01IterR c R))), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mDL, d :: Ls, 0 :: push0R R), step_mDL_succ d Ls R,
        Or.inl ⟨(.mDL, d :: Ls, 0 :: push0R R), trivial, rfl⟩⟩
  | mAR =>
    rcases R with _ | ⟨_ | _ | z, Rt⟩
    · exact ⟨evalCfg (.mDL, L, [1]), step_mAR_nil L, Or.inl ⟨(.mDL, L, [1]), trivial, rfl⟩⟩
    · exact step_mAR_zero_drain L Rt
    · rcases Rt with _ | ⟨_ | z2, Rt2⟩
      · exact ⟨evalCfg (.mAR, 1 :: L, []), step_mAR_1_nil L,
          Or.inl ⟨(.mAR, 1 :: L, []), trivial, rfl⟩⟩
      · rcases L with _ | ⟨c, Ls⟩
        · exact ⟨evalCfg (.mAR, [1], 0 :: push0R Rt2), step_mAR_1_0_nilL Rt2,
            Or.inl ⟨(.mAR, [1], 0 :: push0R Rt2), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mDL, Ls, push0R (push0R (push01IterR c (0 :: push0R Rt2)))),
            step_mAR_1_0_consL c Ls Rt2,
            Or.inl ⟨(.mDL, Ls, push0R (push0R (push01IterR c (0 :: push0R Rt2)))), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mAR, 1 :: L, z2 :: Rt2), step_mAR_1_succ z2 L Rt2,
          Or.inl ⟨(.mAR, 1 :: L, z2 :: Rt2), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mDL, L, 1 :: z :: Rt), step_mAR_succ2 z L Rt,
        Or.inl ⟨(.mDL, L, 1 :: z :: Rt), trivial, rfl⟩⟩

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
    ⟨[.mDL, .mAR], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inr segsR_boundary_aligned)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RAHHH
