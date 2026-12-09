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
# Busy Beaver Machine `1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LDHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 3, Stmt.write 1 Dir.left)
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

/-- Two boundary-aligned head modes of Holdout `#405` (`1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---`). -/
inductive SegMode where
  | mCR
  | mDL
deriving DecidableEq, Repr

/-- Left half-tape parameterized zero-run word `0^z ++ [1]`. -/
@[simp]
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | z + 1 => 0 :: zWord z

/-- Right half-tape word `([1, 0]^c) ++ [1]`, forbidding `[0, 0, 1]`. -/
@[simp]
def rWord : ℕ → List (Fin 2)
  | 0 => [1]
  | c + 1 => 1 :: 0 :: rWord c

@[simp]
def encLeft : List ℕ → zB
  | [] => default
  | z :: L => zWord z +> encLeft L

@[simp]
def encRight : List ℕ → zB
  | [] => default
  | c :: R => rWord c +> encRight R

abbrev SegState := SegMode × List ℕ × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map zWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_zWord (L : List ℕ) :
    evalSegRegion (.finWord (L.map zWord)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons z rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (zWord z) (evalSegRegion (.finWord (rest.map zWord))) default

theorem evalSegRegion_rWord (R : List ℕ) :
    evalSegRegion (.finWord (R.map rWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons c rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (rWord c) (evalSegRegion (.finWord (rest.map rWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L :=
  evalSegRegion_zWord L

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_rWord R

theorem rWord_nth_zero (c : ℕ) (t : zB) : (rWord c +> t).nth 0 = 1 := by
  cases c <;> simp only [rWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_001_rWord (c : ℕ) (t : zB) (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] (rWord c +> t) := by
  induction c with
  | zero =>
    simp only [rWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) t ht 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ c ih =>
    simp only [rWord, ListBlank.append]
    have h0 : WordRunStack.NoFactor [0, 0, 1] ((0 : Fin 2) >> (rWord c +> t)) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (0 : Fin 2) (rWord c +> t) ih 1 (by decide)
        (by rw [WordRunStack.nth_cons_succ, rWord_nth_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ h0 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_encRight :
    ∀ R : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encRight R)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | c :: R => noFactor_001_rWord c (encRight R) (noFactor_001_encRight R)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 1]
    (fun ⟨_, _, R⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_001_encRight R)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mCR, L, R => (applyView (.id []) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))
  | .mDL, L, R => (applyView (.id []) (encLeft L)) <{{3}} (applyView (.id []) (encRight R))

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

theorem segsL_boundary_aligned :
    ∀ s : SegState, ValidSeg s → ∃ q vR,
      (evalCfg s = ⟨some q, ⟨0, evalSegmentedHalf (segsL s), vR⟩⟩) ∨
      (evalCfg s = (evalSegmentedHalf (segsL s)) <{{q}} vR) ∨
      (evalCfg s = (evalSegmentedHalf (segsL s)) {{q}}> vR) := by
  rintro ⟨m, L, R⟩ _
  rw [evalSegmentedHalf_segsL]
  cases m with
  | mCR => exact ⟨2, applyView (.id []) (encRight R), Or.inr (Or.inr rfl)⟩
  | mDL => exact ⟨3, applyView (.id []) (encRight R), Or.inr (Or.inl rfl)⟩

@[simp]
def incR : List ℕ → List ℕ
  | [] => [0]
  | c :: R => (c + 1) :: R

@[simp]
def push0L : List ℕ → List ℕ
  | [] => []
  | z :: L => (z + 1) :: L

@[simp]
def push01IterL : ℕ → List ℕ → List ℕ
  | 0, L => L
  | n + 1, L => push01IterL n (1 :: L)

@[simp]
def cfgHalt (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft (0 :: L)) <{{5}} (encRight (incR R))

@[simp]
def s₀ : SegState := (.mCR, [0, 0], [])

theorem zero_cons_encLeft (L : List ℕ) :
    (0 : Fin 2) >> encLeft L = encLeft (push0L L) := by
  cases L <;> simp [push0L, encLeft, zWord, ListBlank.append, zero_cons_default]

theorem pat10_cons_encRight (R : List ℕ) :
    (1 : Fin 2) >> (0 : Fin 2) >> encRight R = encRight (incR R) := by
  cases R <;> simp [incR, encRight, rWord, ListBlank.append, zero_cons_default]

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mCR [0, 0] [] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

-- Helper B-mode (1>) sweep lemmas
theorem step_B_zero_base (L Rs : List ℕ) :
    (((0 : Fin 2) >> encLeft L) {{1}}> encRight (0 :: Rs)) [target_tm]⊢⁺
      evalSegCfg .mCR (push0L (push0L L)) Rs := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_B_zero_step (c : ℕ) (L Rs : List ℕ) :
    (((0 : Fin 2) >> encLeft L) {{1}}> encRight ((c + 1) :: Rs)) [target_tm]⊢⁺
      (((0 : Fin 2) >> encLeft (1 :: L)) {{1}}> encRight (c :: Rs)) := by
  simp only [encLeft, zWord, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_B_zero_sweep (c : ℕ) (L Rs : List ℕ) :
    (((0 : Fin 2) >> encLeft L) {{1}}> encRight (c :: Rs)) [target_tm]⊢⁺
      evalSegCfg .mCR (push0L (push0L (push01IterL c L))) Rs := by
  induction c generalizing L with
  | zero =>
    simp only [push01IterL]
    exact step_B_zero_base L Rs
  | succ c ih =>
    simp only [push01IterL]
    exact stepPlus_trans (step_B_zero_step c L Rs) (ih (1 :: L))

-- Mode mCR (2>) transitions
theorem step_mCR_nil (L : List ℕ) :
    (evalSegCfg .mCR L []) [target_tm]⊢⁺ evalSegCfg .mDL L [0] := by
  simp only [evalSegCfg, applyView, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mCR_zero_nil (L : List ℕ) :
    (evalSegCfg .mCR L [0]) [target_tm]⊢⁺ evalSegCfg .mDL L [1] := by
  simp only [evalSegCfg, applyView, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mCR_zero_cons (c : ℕ) (L Rs : List ℕ) :
    (evalSegCfg .mCR L (0 :: c :: Rs)) [target_tm]⊢⁺
      evalSegCfg .mCR (push0L (push0L (push01IterL c L))) Rs := by
  have h1 : (evalSegCfg .mCR L (0 :: c :: Rs)) [target_tm]⊢⁺
      (((0 : Fin 2) >> encLeft L) {{1}}> encRight (c :: Rs)) := by
    simp only [evalSegCfg, applyView, encRight, rWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  exact stepPlus_trans h1 (step_B_zero_sweep c L Rs)

theorem step_mCR_succ (d : ℕ) (L Rs : List ℕ) :
    (evalSegCfg .mCR L ((d + 1) :: Rs)) [target_tm]⊢⁺
      evalSegCfg .mCR (0 :: push0L L) (d :: Rs) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, encLeft, zWord, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

-- Mode mDL (<3) transitions
theorem step_mDL_nil (R : List ℕ) :
    (evalSegCfg .mDL [] R) [target_tm]⊢⁺ evalSegCfg .mCR [1] R := by
  simp only [evalSegCfg, applyView, encLeft, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mDL_0_nil (R : List ℕ) :
    (evalSegCfg .mDL [0] R) [target_tm]⊢⁺ evalSegCfg .mDL [] (incR R) := by
  simp only [evalSegCfg, applyView, ← pat10_cons_encRight, encLeft, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mDL_0_0_nil (R : List ℕ) :
    (evalSegCfg .mDL [0, 0] R) [target_tm]⊢⁺ evalSegCfg .mDL [] (0 :: incR R) := by
  simp only [evalSegCfg, applyView, ← pat10_cons_encRight, encLeft, zWord, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mDL_0_0_0_halt (Lt R : List ℕ) :
    (evalSegCfg .mDL (0 :: 0 :: 0 :: Lt) R) [target_tm]⊢⁺ cfgHalt Lt R := by
  simp only [evalSegCfg, cfgHalt, applyView, ← pat10_cons_encRight, encLeft, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_cfgHalt_isNone (Lt R : List ℕ) :
    (step target_tm (cfgHalt Lt R)).isNone := by
  simp [cfgHalt, encLeft, zWord, ListBlank.append, Turing.ListBlank.head_cons, step, target_tm]

theorem step_mDL_0_0_succ (z : ℕ) (Lt R : List ℕ) :
    (evalSegCfg .mDL (0 :: 0 :: (z + 1) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mDL (z :: Lt) (0 :: incR R) := by
  simp only [evalSegCfg, applyView, ← pat10_cons_encRight, encLeft, zWord, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mDL_0_succ (z : ℕ) (Lt R : List ℕ) :
    (evalSegCfg .mDL (0 :: (z + 1) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mDL (z :: Lt) (incR R) := by
  simp only [evalSegCfg, applyView, ← pat10_cons_encRight, encLeft, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mDL_1_nil (R : List ℕ) :
    (evalSegCfg .mDL [1] R) [target_tm]⊢⁺ evalSegCfg .mDL [] (1 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, zWord, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mDL_1_0_nilR (Lt : List ℕ) :
    (evalSegCfg .mDL (1 :: 0 :: Lt) []) [target_tm]⊢⁺
      evalSegCfg .mDL (0 :: push0L Lt) [1] := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, encLeft, zWord, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mDL_1_0_consR (c : ℕ) (Lt Rs : List ℕ) :
    (evalSegCfg .mDL (1 :: 0 :: Lt) (c :: Rs)) [target_tm]⊢⁺
      evalSegCfg .mCR (push0L (push0L (push01IterL c (0 :: push0L Lt)))) Rs := by
  have h1 : (evalSegCfg .mDL (1 :: 0 :: Lt) (c :: Rs)) [target_tm]⊢⁺
      (((0 : Fin 2) >> encLeft (0 :: push0L Lt)) {{1}}> encRight (c :: Rs)) := by
    simp only [evalSegCfg, applyView, ← zero_cons_encLeft, encLeft, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  exact stepPlus_trans h1 (step_B_zero_sweep c (0 :: push0L Lt) Rs)

theorem step_mDL_1_succ (z : ℕ) (Lt R : List ℕ) :
    (evalSegCfg .mDL (1 :: (z + 1) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mDL (z :: Lt) (1 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, zWord, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mDL_succ2 (z : ℕ) (Lt R : List ℕ) :
    (evalSegCfg .mDL ((z + 2) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mCR (1 :: z :: Lt) R := by
  simp only [evalSegCfg, applyView, encLeft, zWord,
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

theorem step_mDL_zero_drain (Lt R : List ℕ) :
    ∃ cfg', ((evalSegCfg .mDL (0 :: Lt) R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction Lt generalizing R with
  | nil =>
    exact ⟨evalCfg (.mDL, [], incR R), step_mDL_0_nil R,
        Or.inl ⟨(.mDL, [], incR R), trivial, rfl⟩⟩
  | cons d Lt2 ih =>
    rcases d with _ | _ | z2
    · rcases Lt2 with _ | ⟨_ | z3, Lt3⟩
      · exact ⟨evalCfg (.mDL, [], 0 :: incR R), step_mDL_0_0_nil R,
          Or.inl ⟨(.mDL, [], 0 :: incR R), trivial, rfl⟩⟩
      · exact ⟨cfgHalt Lt3 R, step_mDL_0_0_0_halt Lt3 R,
          Or.inr (step_cfgHalt_isNone Lt3 R)⟩
      · exact ⟨evalCfg (.mDL, z3 :: Lt3, 0 :: incR R), step_mDL_0_0_succ z3 Lt3 R,
          Or.inl ⟨(.mDL, z3 :: Lt3, 0 :: incR R), trivial, rfl⟩⟩
    · exact stepOut_trans (step_mDL_0_succ 0 Lt2 R) (ih (incR R))
    · exact ⟨evalCfg (.mDL, (z2 + 1) :: Lt2, incR R), step_mDL_0_succ (z2 + 1) Lt2 R,
        Or.inl ⟨(.mDL, (z2 + 1) :: Lt2, incR R), trivial, rfl⟩⟩

theorem segmented_step_sound (m : SegMode) (L R : List ℕ) :
    ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mCR =>
    rcases R with _ | ⟨_ | d, Rs⟩
    · exact ⟨evalCfg (.mDL, L, [0]), step_mCR_nil L, Or.inl ⟨(.mDL, L, [0]), trivial, rfl⟩⟩
    · rcases Rs with _ | ⟨c, Rs⟩
      · exact ⟨evalCfg (.mDL, L, [1]), step_mCR_zero_nil L,
          Or.inl ⟨(.mDL, L, [1]), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCR, push0L (push0L (push01IterL c L)), Rs),
          step_mCR_zero_cons c L Rs,
          Or.inl ⟨(.mCR, push0L (push0L (push01IterL c L)), Rs), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mCR, 0 :: push0L L, d :: Rs), step_mCR_succ d L Rs,
        Or.inl ⟨(.mCR, 0 :: push0L L, d :: Rs), trivial, rfl⟩⟩
  | mDL =>
    rcases L with _ | ⟨_ | _ | z, Lt⟩
    · exact ⟨evalCfg (.mCR, [1], R), step_mDL_nil R, Or.inl ⟨(.mCR, [1], R), trivial, rfl⟩⟩
    · exact step_mDL_zero_drain Lt R
    · rcases Lt with _ | ⟨_ | z2, Lt2⟩
      · exact ⟨evalCfg (.mDL, [], 1 :: R), step_mDL_1_nil R,
          Or.inl ⟨(.mDL, [], 1 :: R), trivial, rfl⟩⟩
      · rcases R with _ | ⟨c, Rs⟩
        · exact ⟨evalCfg (.mDL, 0 :: push0L Lt2, [1]), step_mDL_1_0_nilR Lt2,
            Or.inl ⟨(.mDL, 0 :: push0L Lt2, [1]), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mCR, push0L (push0L (push01IterL c (0 :: push0L Lt2))), Rs),
            step_mDL_1_0_consR c Lt2 Rs,
            Or.inl ⟨(.mCR, push0L (push0L (push01IterL c (0 :: push0L Lt2))), Rs), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mDL, z2 :: Lt2, 1 :: R), step_mDL_1_succ z2 Lt2 R,
          Or.inl ⟨(.mDL, z2 :: Lt2, 1 :: R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mCR, 1 :: z :: Lt, R), step_mDL_succ2 z Lt R,
        Or.inl ⟨(.mCR, 1 :: z :: Lt, R), trivial, rfl⟩⟩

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
    ⟨[.mCR, .mDL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inr segsR_nowhere_dense)
    (Or.inr segsL_boundary_aligned)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LDHHH
