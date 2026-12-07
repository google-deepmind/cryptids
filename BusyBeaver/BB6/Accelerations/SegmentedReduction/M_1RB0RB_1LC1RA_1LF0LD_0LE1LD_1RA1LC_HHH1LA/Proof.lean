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
# Busy Beaver Machine `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_HHH1LA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 0, Stmt.write 1 Dir.left)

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

/-- Five segmented head modes of Holdout `#370` (`1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA`). -/
inductive SegMode where
  | mBB
  | mBR
  | mDB
  | mEB
  | mEL
deriving DecidableEq, Repr

/-- Left half-tape odd unary word `1^{2a+1} ++ [0]`. -/
@[simp]
def oddWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | a + 1 => 1 :: 1 :: oddWord a

/-- Left half-tape bottom even unary run `([1, 1])^c`. -/
@[simp]
def evenRun : ℕ → zB
  | 0 => default
  | c + 1 => (1 : Fin 2) >> (1 : Fin 2) >> evenRun c

/-- Right half-tape unary word `1^{d+1} ++ [0]`. -/
@[simp]
def rWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | d + 1 => 1 :: rWord d

@[simp]
def encLeft : List ℕ → ℕ → zB
  | [], c => evenRun c
  | a :: L, c => oddWord a +> encLeft L c

@[simp]
def encRight : List ℕ → zB
  | [] => default
  | d :: R => rWord d +> encRight R

abbrev SegState := SegMode × List ℕ × ℕ × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map oddWord), .reg [1, 1] s.2.2.1]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.2.map rWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_evenRun (c : ℕ) :
    evalSegRegion (.reg [1, 1] c) +> (default : zB) = evenRun c := by
  simp only [evalSegRegion]
  induction c with
  | zero => simp [pow_zero_list, listblank_append_nil, evenRun]
  | succ c ih =>
    rw [pow_succ_list, List.cons_append, List.cons_append, List.nil_append,
      listblank_append_cons, listblank_append_cons, ih]
    rfl

theorem evalSegRegion_oddWord (L : List ℕ) (c : ℕ) :
    evalSegRegion (.finWord (L.map oddWord)) +> evenRun c = encLeft L c := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons a rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (oddWord a) (evalSegRegion (.finWord (rest.map oddWord))) (evenRun c)

theorem evalSegRegion_rWord (R : List ℕ) :
    evalSegRegion (.finWord (R.map rWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons d rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (rWord d) (evalSegRegion (.finWord (rest.map rWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List ℕ) (c : ℕ) (R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, c, R)) = encLeft L c := by
  simp only [segsL, evalSegmentedHalf, evalSegRegion_evenRun, evalSegRegion_oddWord]

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List ℕ) (c : ℕ) (R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, c, R)) = encRight R :=
  evalSegRegion_rWord R

theorem oddWord_nth_zero (a : ℕ) (t : zB) : (oddWord a +> t).nth 0 = 1 := by
  cases a <;> simp only [oddWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_001_evenRun :
    ∀ c : ℕ, WordRunStack.NoFactor [0, 0, 1] (evenRun c)
  | 0 => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | c + 1 => by
    simp only [evenRun]
    have ih := noFactor_001_evenRun c
    have h1 : WordRunStack.NoFactor [0, 0, 1] ((1 : Fin 2) >> evenRun c) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) (evenRun c) ih 0
        (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) ((1 : Fin 2) >> evenRun c) h1 0
      (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_zero_cons_encLeft (L : List ℕ) (c : ℕ)
    (ht : WordRunStack.NoFactor [0, 0, 1] (encLeft L c)) :
    WordRunStack.NoFactor [0, 0, 1] ((0 : Fin 2) >> encLeft L c) := by
  cases L with
  | nil =>
    cases c with
    | zero =>
      simp only [encLeft, evenRun, zero_cons_default] at ht ⊢
      exact ht
    | succ c' =>
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (0 : Fin 2) (encLeft [] (c' + 1)) ht 1
        (by decide) (by rw [WordRunStack.nth_cons_succ, encLeft, evenRun, WordRunStack.nth_cons_zero]; decide)
  | cons b Lp =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (0 : Fin 2) (encLeft (b :: Lp) c) ht 1
      (by decide) (by rw [WordRunStack.nth_cons_succ, encLeft, oddWord_nth_zero]; decide)

theorem noFactor_001_oddWord (a : ℕ) (L : List ℕ) (c : ℕ)
    (ht : WordRunStack.NoFactor [0, 0, 1] (encLeft L c)) :
    WordRunStack.NoFactor [0, 0, 1] (oddWord a +> encLeft L c) := by
  induction a with
  | zero =>
    simp only [oddWord, ListBlank.append]
    have h0 := noFactor_001_zero_cons_encLeft L c ht
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ h0 0
      (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ a ih =>
    simp only [oddWord, ListBlank.append]
    have h1 : WordRunStack.NoFactor [0, 0, 1] ((1 : Fin 2) >> (oddWord a +> encLeft L c)) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ ih 0
        (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ h1 0
      (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_encLeft :
    ∀ (L : List ℕ) (c : ℕ), WordRunStack.NoFactor [0, 0, 1] (encLeft L c)
  | [], c => noFactor_001_evenRun c
  | a :: L, c => noFactor_001_oddWord a L c (noFactor_001_encLeft L c)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 1]
    (fun ⟨_, L, c, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_001_encLeft L c)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List ℕ → ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mBB, L, c, R =>
    ⟨some 0, ⟨0, applyView (.id []) (encLeft L c), applyView (.id []) (encRight R)⟩⟩
  | .mBR, L, c, R =>
    (applyView (.id []) (encLeft L c)) {{0}}> (applyView (.id []) (encRight R))
  | .mDB, L, c, R =>
    ⟨some 2, ⟨0, applyView (.id []) (encLeft L c), applyView (.id []) (encRight R)⟩⟩
  | .mEB, L, c, R =>
    ⟨some 3, ⟨0, applyView (.id []) (encLeft L c), applyView (.id []) (encRight R)⟩⟩
  | .mEL, L, c, R =>
    (applyView (.tail []) (encLeft L c)) <{{3}} (applyView (.id []) (encRight R))

@[simp]
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2.1 s.2.2.2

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
  | mBB =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, c, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inl rfl
  | mBR =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, c, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mDB =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, c, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inl rfl
  | mEB =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, c, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inl rfl
  | mEL =>
    refine ⟨3, .tail [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, c, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

theorem encRight_nth_zero (d : ℕ) (R : List ℕ) :
    (encRight (d :: R)).nth 0 = 1 := by
  cases d <;> simp only [encRight, rWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_001_rWord_nil (d : ℕ) :
    WordRunStack.NoFactor [0, 0, 1] (rWord d +> (default : zB)) := by
  have hd : WordRunStack.NoFactor [0, 0, 1] (default : zB) :=
    WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  induction d with
  | zero =>
    simp only [rWord, ListBlank.append, zero_cons_default]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) default hd 0
      (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ d ih =>
    simp only [rWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ ih 0
      (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_rWord_cons (d : ℕ) (t : zB) (ht0 : t.nth 0 = 1)
    (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] (rWord d +> t) := by
  induction d with
  | zero =>
    simp only [rWord, ListBlank.append]
    have h0 : WordRunStack.NoFactor [0, 0, 1] ((0 : Fin 2) >> t) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
        (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ h0 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ d ih =>
    simp only [rWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_encRight :
    ∀ R : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encRight R)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | [d] => noFactor_001_rWord_nil d
  | d :: d' :: R =>
    noFactor_001_rWord_cons d (encRight (d' :: R)) (encRight_nth_zero d' R)
      (noFactor_001_encRight (d' :: R))

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 1]
    (fun ⟨_, _, _, R⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_001_encRight R)

@[simp]
def incR : List ℕ → List ℕ
  | [] => [0]
  | d :: R => (d + 1) :: R

@[simp]
def incR2Iter : ℕ → List ℕ → List ℕ
  | 0, R => R
  | a + 1, R => incR2Iter a (incR (incR R))

theorem one_cons_encRight (R : List ℕ) :
    (1 : Fin 2) >> encRight R = encRight (incR R) := by
  cases R <;> simp [incR, encRight, rWord, ListBlank.append, zero_cons_default]

theorem evalSegCfg_mBR_nil (L : List ℕ) (c : ℕ) :
    evalSegCfg .mBR L c [] = evalSegCfg .mBB L c [] := by
  simp [evalSegCfg, applyView, encRight, default_head, default_tail]

theorem evalSegCfg_mEL_nil_zero (R : List ℕ) :
    evalSegCfg .mEL [] 0 R = evalSegCfg .mEB [] 0 R := by
  simp [evalSegCfg, applyView, encLeft, evenRun, default_head, default_tail]

theorem evalSegCfg_mEL_zero_cons (Lp : List ℕ) (c : ℕ) (R : List ℕ) :
    evalSegCfg .mEL (0 :: Lp) c R = evalSegCfg .mEB Lp c R := by
  simp [evalSegCfg, applyView, encLeft, oddWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]

@[simp]
def cfgHalt (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some 5, ⟨0, default, encRight (incR R)⟩⟩

@[simp]
def s₀ : SegState := (.mEB, [], 0, [0, 1])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mEB [] 0 [0, 1] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, evenRun, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_cfgHalt_isNone (R : List ℕ) :
    (step target_tm (cfgHalt R)).isNone := by
  simp [cfgHalt, step, target_tm]

-- Mode mBB transitions
theorem step_mBB_cons_nil (a : ℕ) (Lp : List ℕ) (c : ℕ) :
    (evalSegCfg .mBB (a :: Lp) c []) [target_tm]⊢⁺ evalSegCfg .mEL (a :: Lp) c [0, 0] := by
  cases a <;>
    (simp only [evalSegCfg, applyView, encLeft, encRight, oddWord, rWord,
       ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
       zero_cons_default, default_head, default_tail]
     execute)

theorem step_mBB_cons_zero (a : ℕ) (Lp : List ℕ) (c : ℕ) (Rp : List ℕ) :
    (evalSegCfg .mBB (a :: Lp) c (0 :: Rp)) [target_tm]⊢⁺ evalSegCfg .mBB ((a + 1) :: Lp) c Rp := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oddWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBB_cons_succ (a d : ℕ) (Lp : List ℕ) (c : ℕ) (Rp : List ℕ) :
    (evalSegCfg .mBB (a :: Lp) c ((d + 1) :: Rp)) [target_tm]⊢⁺
      evalSegCfg .mBR ((a + 1) :: Lp) c (d :: Rp) := by
  cases d <;>
    (simp only [evalSegCfg, applyView, encLeft, encRight, oddWord, rWord,
       ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
     execute)

theorem step_mBB_nil_zero (c : ℕ) (Rp : List ℕ) :
    (evalSegCfg .mBB [] c (0 :: Rp)) [target_tm]⊢⁺ evalSegCfg .mBB [] (c + 1) Rp := by
  simp only [evalSegCfg, applyView, encLeft, encRight, evenRun, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBB_nil_succ (c d : ℕ) (Rp : List ℕ) :
    (evalSegCfg .mBB [] c ((d + 1) :: Rp)) [target_tm]⊢⁺
      evalSegCfg .mBR [] (c + 1) (d :: Rp) := by
  cases d <;>
    (simp only [evalSegCfg, applyView, encLeft, encRight, evenRun, rWord,
       ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
     execute)

theorem step_mBB_nil_0_nil :
    (evalSegCfg .mBB [] 0 []) [target_tm]⊢⁺ evalSegCfg .mEB [] 0 [0, 1] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, evenRun, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mBB_nil_succ_nil (c : ℕ) :
    (evalSegCfg .mBB [] (c + 1) []) [target_tm]⊢⁺ evalSegCfg .mEL [] (c + 1) [0, 0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, evenRun, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

-- Mode mBR transitions
theorem step_mBR_zero (L : List ℕ) (c : ℕ) (Rp : List ℕ) :
    (evalSegCfg .mBR L c (0 :: Rp)) [target_tm]⊢⁺ evalSegCfg .mDB L c (incR Rp) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_one (L : List ℕ) (c : ℕ) (Rp : List ℕ) :
    (evalSegCfg .mBR L c (1 :: Rp)) [target_tm]⊢⁺ evalSegCfg .mBB (0 :: L) c Rp := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oddWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_succ2 (L : List ℕ) (c d : ℕ) (Rp : List ℕ) :
    (evalSegCfg .mBR L c ((d + 2) :: Rp)) [target_tm]⊢⁺ evalSegCfg .mBR (0 :: L) c (d :: Rp) := by
  cases d <;>
    (simp only [evalSegCfg, applyView, encLeft, encRight, oddWord, rWord,
       ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
     execute)

-- Mode mDB transitions
theorem step_mDB_nil_0_halt (R : List ℕ) :
    (evalSegCfg .mDB [] 0 R) [target_tm]⊢⁺ cfgHalt R := by
  simp only [evalSegCfg, cfgHalt, applyView, ← one_cons_encRight, encLeft, evenRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]
  execute

theorem step_mDB_nil_succ (c : ℕ) (R : List ℕ) :
    (evalSegCfg .mDB [] (c + 1) R) [target_tm]⊢⁺ evalSegCfg .mBR [0] c (incR R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, encLeft, oddWord, evenRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mDB_zero (Lp : List ℕ) (c : ℕ) (R : List ℕ) :
    (evalSegCfg .mDB (0 :: Lp) c R) [target_tm]⊢⁺ evalSegCfg .mBB Lp c (incR (incR R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, encLeft, oddWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mDB_succ (a : ℕ) (Lp : List ℕ) (c : ℕ) (R : List ℕ) :
    (evalSegCfg .mDB ((a + 1) :: Lp) c R) [target_tm]⊢⁺
      evalSegCfg .mBR (0 :: a :: Lp) c (incR R) := by
  cases a <;>
    (simp only [evalSegCfg, applyView, ← one_cons_encRight, encLeft, oddWord,
       ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
     execute)

-- Mode mEB transitions
theorem step_mEB_nil_0 (R : List ℕ) :
    (evalSegCfg .mEB [] 0 R) [target_tm]⊢⁺ evalSegCfg .mBB [0] 0 R := by
  simp only [evalSegCfg, applyView, encLeft, oddWord, evenRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]
  execute

theorem step_mEB_nil_1 (R : List ℕ) :
    (evalSegCfg .mEB [] 1 R) [target_tm]⊢⁺ evalSegCfg .mEB [] 0 (0 :: 1 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, evenRun, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]
  execute

theorem step_mEB_nil_succ2 (c : ℕ) (R : List ℕ) :
    (evalSegCfg .mEB [] (c + 2) R) [target_tm]⊢⁺ evalSegCfg .mEL [] (c + 1) (0 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, evenRun, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mEB_zero (Lp : List ℕ) (c : ℕ) (R : List ℕ) :
    (evalSegCfg .mEB (0 :: Lp) c R) [target_tm]⊢⁺ evalSegCfg .mDB Lp c (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oddWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mEB_succ (a : ℕ) (Lp : List ℕ) (c : ℕ) (R : List ℕ) :
    (evalSegCfg .mEB ((a + 1) :: Lp) c R) [target_tm]⊢⁺
      evalSegCfg .mEL (a :: Lp) c (0 :: 0 :: R) := by
  cases a <;>
    (simp only [evalSegCfg, applyView, encLeft, encRight, oddWord, rWord,
       ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
     execute)

-- Mode mEL transitions
theorem step_mEL_nil_1 (R : List ℕ) :
    (evalSegCfg .mEL [] 1 R) [target_tm]⊢⁺ evalSegCfg .mEB [] 0 (incR R) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, encLeft, evenRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]
  execute

theorem step_mEL_nil_succ2 (c : ℕ) (R : List ℕ) :
    (evalSegCfg .mEL [] (c + 2) R) [target_tm]⊢⁺ evalSegCfg .mEL [] (c + 1) (incR (incR R)) := by
  simp only [evalSegCfg, applyView, ← one_cons_encRight, encLeft, evenRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mEL_succ (a : ℕ) (Lp : List ℕ) (c : ℕ) (R : List ℕ) :
    (evalSegCfg .mEL ((a + 1) :: Lp) c R) [target_tm]⊢⁺
      evalSegCfg .mEL (a :: Lp) c (incR (incR R)) := by
  cases a <;>
    (simp only [evalSegCfg, applyView, ← one_cons_encRight, encLeft, oddWord,
       ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
     execute)

theorem step_mEL_drain (a : ℕ) (Lp : List ℕ) (c : ℕ) (R : List ℕ) :
    (evalSegCfg .mEL ((a + 1) :: Lp) c R) [target_tm]⊢⁺
      evalSegCfg .mEB Lp c (incR2Iter (a + 1) R) := by
  induction a generalizing R with
  | zero =>
    simp only [incR2Iter, ← evalSegCfg_mEL_zero_cons]
    exact step_mEL_succ 0 Lp c R
  | succ a ih =>
    simp only [incR2Iter]
    exact stepPlus_trans (step_mEL_succ (a + 1) Lp c R) (ih (incR (incR R)))

theorem step_mEL_even_drain (c : ℕ) (R : List ℕ) :
    (evalSegCfg .mEL [] (c + 1) R) [target_tm]⊢⁺
      evalSegCfg .mEB [] 0 (incR (incR2Iter c R)) := by
  induction c generalizing R with
  | zero =>
    simp only [incR2Iter]
    exact step_mEL_nil_1 R
  | succ c ih =>
    simp only [incR2Iter]
    exact stepPlus_trans (step_mEL_nil_succ2 c R) (ih (incR (incR R)))

@[simp]
def nextMBBCons : List ℕ → ℕ → List ℕ → ℕ → SegState
  | [], a, Lp, c => (.mEL, a :: Lp, c, [0, 0])
  | 0 :: Rp, a, Lp, c => nextMBBCons Rp (a + 1) Lp c
  | (d + 1) :: Rp, a, Lp, c => (.mBR, (a + 1) :: Lp, c, d :: Rp)

theorem step_mBB_cons_sweep (R : List ℕ) (a : ℕ) (Lp : List ℕ) (c : ℕ) :
    (evalSegCfg .mBB (a :: Lp) c R) [target_tm]⊢⁺ evalCfg (nextMBBCons R a Lp c) := by
  induction R generalizing a with
  | nil => exact step_mBB_cons_nil a Lp c
  | cons d Rp ih =>
    cases d with
    | zero => exact stepPlus_trans (step_mBB_cons_zero a Lp c Rp) (ih (a + 1))
    | succ d => exact step_mBB_cons_succ a d Lp c Rp

theorem step_mBB_all (L : List ℕ) (c : ℕ) (R : List ℕ) :
    ∃ cfg', ((evalSegCfg .mBB L c R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨a, Lp⟩
  · rcases R with _ | ⟨_ | d, Rp⟩
    · rcases c with _ | c'
      · exact ⟨evalCfg (.mEB, [], 0, [0, 1]), step_mBB_nil_0_nil,
          Or.inl ⟨(.mEB, [], 0, [0, 1]), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mEL, [], c' + 1, [0, 0]), step_mBB_nil_succ_nil c',
          Or.inl ⟨(.mEL, [], c' + 1, [0, 0]), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mBB, [], c + 1, Rp), step_mBB_nil_zero c Rp,
        Or.inl ⟨(.mBB, [], c + 1, Rp), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mBR, [], c + 1, d :: Rp), step_mBB_nil_succ c d Rp,
        Or.inl ⟨(.mBR, [], c + 1, d :: Rp), trivial, rfl⟩⟩
  · exact ⟨evalCfg (nextMBBCons R a Lp c), step_mBB_cons_sweep R a Lp c,
      Or.inl ⟨nextMBBCons R a Lp c, trivial, rfl⟩⟩

theorem step_mEB_all (L : List ℕ) (c : ℕ) (R : List ℕ) :
    ∃ cfg', ((evalSegCfg .mEB L c R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨_ | a, Lp⟩
  · rcases c with _ | _ | c'
    · exact ⟨evalCfg (.mBB, [0], 0, R), step_mEB_nil_0 R,
        Or.inl ⟨(.mBB, [0], 0, R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mEB, [], 0, 0 :: 1 :: R), step_mEB_nil_1 R,
        Or.inl ⟨(.mEB, [], 0, 0 :: 1 :: R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mEL, [], c' + 1, 0 :: 0 :: R), step_mEB_nil_succ2 c' R,
        Or.inl ⟨(.mEL, [], c' + 1, 0 :: 0 :: R), trivial, rfl⟩⟩
  · exact ⟨evalCfg (.mDB, Lp, c, 0 :: R), step_mEB_zero Lp c R,
      Or.inl ⟨(.mDB, Lp, c, 0 :: R), trivial, rfl⟩⟩
  · exact ⟨evalCfg (.mEL, a :: Lp, c, 0 :: 0 :: R), step_mEB_succ a Lp c R,
      Or.inl ⟨(.mEL, a :: Lp, c, 0 :: 0 :: R), trivial, rfl⟩⟩

theorem segmented_step_sound (m : SegMode) (L : List ℕ) (c : ℕ) (R : List ℕ)
    (_ : ValidSeg (m, L, c, R)) :
    ∃ cfg', ((evalSegCfg m L c R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mBB => exact step_mBB_all L c R
  | mBR =>
    rcases R with _ | ⟨_ | _ | d, Rp⟩
    · rw [evalSegCfg_mBR_nil]
      exact step_mBB_all L c []
    · exact ⟨evalCfg (.mDB, L, c, incR Rp), step_mBR_zero L c Rp,
        Or.inl ⟨(.mDB, L, c, incR Rp), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mBB, 0 :: L, c, Rp), step_mBR_one L c Rp,
        Or.inl ⟨(.mBB, 0 :: L, c, Rp), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mBR, 0 :: L, c, d :: Rp), step_mBR_succ2 L c d Rp,
        Or.inl ⟨(.mBR, 0 :: L, c, d :: Rp), trivial, rfl⟩⟩
  | mDB =>
    rcases L with _ | ⟨_ | a, Lp⟩
    · rcases c with _ | c'
      · exact ⟨cfgHalt R, step_mDB_nil_0_halt R, Or.inr (step_cfgHalt_isNone R)⟩
      · exact ⟨evalCfg (.mBR, [0], c', incR R), step_mDB_nil_succ c' R,
          Or.inl ⟨(.mBR, [0], c', incR R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mBB, Lp, c, incR (incR R)), step_mDB_zero Lp c R,
        Or.inl ⟨(.mBB, Lp, c, incR (incR R)), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mBR, 0 :: a :: Lp, c, incR R), step_mDB_succ a Lp c R,
        Or.inl ⟨(.mBR, 0 :: a :: Lp, c, incR R), trivial, rfl⟩⟩
  | mEB => exact step_mEB_all L c R
  | mEL =>
    rcases L with _ | ⟨_ | a, Lp⟩
    · rcases c with _ | c'
      · rw [evalSegCfg_mEL_nil_zero]
        exact step_mEB_all [] 0 R
      · exact ⟨evalCfg (.mEB, [], 0, incR (incR2Iter c' R)), step_mEL_even_drain c' R,
          Or.inl ⟨(.mEB, [], 0, incR (incR2Iter c' R)), trivial, rfl⟩⟩
    · rw [evalSegCfg_mEL_zero_cons]
      exact step_mEB_all Lp c R
    · exact ⟨evalCfg (.mEB, Lp, c, incR2Iter (a + 1) R), step_mEL_drain a Lp c R,
        Or.inl ⟨(.mEB, Lp, c, incR2Iter (a + 1) R), trivial, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2.1 s.2.2.2 hv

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
    ⟨[.mBB, .mBR, .mDB, .mEB, .mEL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_HHH1LA
