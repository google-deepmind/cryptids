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
# Busy Beaver Machine `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_HHH1LA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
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

/-- Two segmented head modes for `797:#231 / 778:#222` (`1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA`). -/
inductive SegMode where
  | mA
  | mF
deriving DecidableEq, Repr

/-- Unary run `1^(d + 1)` inside each left half-tape word `[0] ++ 1^(d + 1)`. -/
def lOnes : ℕ → List (Fin 2)
  | 0 => [1]
  | d + 1 => 1 :: lOnes d

/-- Left half-tape delimited word `[0] ++ 1^(d + 1)`. -/
def lWord (d : ℕ) : List (Fin 2) := 0 :: lOnes d

/-- Unary run `1^(o + 2)` inside each right half-tape frame `0^(z + 1) ++ 1^(o + 2)`. -/
def rOnes : ℕ → List (Fin 2)
  | 0 => [1, 1]
  | o + 1 => 1 :: rOnes o

/-- Right half-tape frame `0^(z + 1) ++ 1^(o + 2)`. -/
def rZeros : ℕ → ℕ → List (Fin 2)
  | 0, o => 0 :: rOnes o
  | z + 1, o => 0 :: rZeros z o

/-- Paired right half-tape word wrapper for `SegRegionKind.finWord`. -/
def rFrame (p : ℕ × ℕ) : List (Fin 2) := rZeros p.1 p.2

def encLBase : List ℕ → zB
  | [] => default
  | d :: L => lWord d +> encLBase L

def encLeft : ℕ → List ℕ → zB
  | 0, L => encLBase L
  | a + 1, L => (1 : Fin 2) >> encLeft a L

def encRBase : List (ℕ × ℕ) → zB
  | [] => default
  | p :: R => rFrame p +> encRBase R

def encRight : ℕ → List (ℕ × ℕ) → zB
  | 0, R => encRBase R
  | b + 1, R => (1 : Fin 2) >> encRight b R

abbrev SegState := SegMode × ℕ × List ℕ × ℕ × List (ℕ × ℕ)

def modeOf (s : SegState) : SegMode := s.1

def ValidSeg (_ : SegState) : Prop := True

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.1.map lWord)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.2.2.1, .finWord (s.2.2.2.2.map rFrame)]

theorem append_assoc_blank (u v : List (Fin 2)) (s : zB) :
    (u ++ v) +> s = u +> (v +> s) := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_lWord (L : List ℕ) :
    evalSegRegion (.finWord (L.map lWord)) +> (default : zB) = encLBase L := by
  induction L with
  | nil => simp only [List.map_nil, evalSegRegion, encLBase, listblank_append_nil]
  | cons d rest ih =>
    simp only [List.map_cons, evalSegRegion, encLBase, ← ih]
    exact append_assoc_blank (lWord d) (evalSegRegion (.finWord (rest.map lWord))) default

theorem evalSegRegion_reg_left (a : ℕ) (L : List ℕ) :
    evalSegRegion (.reg [1] a) +> encLBase L = encLeft a L := by
  simp only [evalSegRegion]
  induction a with
  | zero => simp only [pow_zero_list, listblank_append_nil, encLeft]
  | succ a ih =>
    rw [pow_succ_list, List.cons_append, List.nil_append, listblank_append_cons, ih]
    rfl

theorem evalSegmentedHalf_segsL (m : SegMode) (a : ℕ) (L : List ℕ) (b : ℕ) (R : List (ℕ × ℕ)) :
    evalSegmentedHalf (segsL (m, a, L, b, R)) = encLeft a L := by
  simp only [segsL, evalSegmentedHalf, evalSegRegion_lWord, evalSegRegion_reg_left]

theorem evalSegRegion_rFrame (R : List (ℕ × ℕ)) :
    evalSegRegion (.finWord (R.map rFrame)) +> (default : zB) = encRBase R := by
  induction R with
  | nil => simp only [List.map_nil, evalSegRegion, encRBase, listblank_append_nil]
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, encRBase, ← ih]
    exact append_assoc_blank (rFrame p) (evalSegRegion (.finWord (rest.map rFrame))) default

theorem evalSegRegion_reg_right (b : ℕ) (R : List (ℕ × ℕ)) :
    evalSegRegion (.reg [1] b) +> encRBase R = encRight b R := by
  simp only [evalSegRegion]
  induction b with
  | zero => simp only [pow_zero_list, listblank_append_nil, encRight]
  | succ b ih =>
    rw [pow_succ_list, List.cons_append, List.nil_append, listblank_append_cons, ih]
    rfl

theorem evalSegmentedHalf_segsR (m : SegMode) (a : ℕ) (L : List ℕ) (b : ℕ) (R : List (ℕ × ℕ)) :
    evalSegmentedHalf (segsR (m, a, L, b, R)) = encRight b R := by
  simp only [segsR, evalSegmentedHalf, evalSegRegion_rFrame, evalSegRegion_reg_right]

theorem lOnes_nth_zero (d : ℕ) (t : zB) : (lOnes d +> t).nth 0 = 1 := by
  cases d <;> simp only [lOnes, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_001_cons_one (s : zB) (hs : WordRunStack.NoFactor [0, 0, 1] s) :
    WordRunStack.NoFactor [0, 0, 1] ((1 : Fin 2) >> s) :=
  WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) s hs 0
    (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_lOnes (d : ℕ) (t : zB) (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] (lOnes d +> t) := by
  induction d with
  | zero => exact noFactor_001_cons_one t ht
  | succ d ih => exact noFactor_001_cons_one (lOnes d +> t) ih

theorem noFactor_001_encLBase :
    ∀ L : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encLBase L)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | d :: Lp => by
    simp only [encLBase, lWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (0 : Fin 2) (lOnes d +> encLBase Lp)
      (noFactor_001_lOnes d (encLBase Lp) (noFactor_001_encLBase Lp)) 1
      (by decide) (by rw [WordRunStack.nth_cons_succ, lOnes_nth_zero]; decide)

theorem noFactor_001_encLeft :
    ∀ (a : ℕ) (L : List ℕ), WordRunStack.NoFactor [0, 0, 1] (encLeft a L)
  | 0, L => noFactor_001_encLBase L
  | a + 1, L => noFactor_001_cons_one (encLeft a L) (noFactor_001_encLeft a L)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 1]
    (fun ⟨_, a, L, _, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_001_encLeft a L)

theorem rOnes_nth_zero (o : ℕ) (t : zB) : (rOnes o +> t).nth 0 = 1 := by
  cases o <;> simp only [rOnes, ListBlank.append, WordRunStack.nth_cons_zero]

theorem rOnes_nth_one (o : ℕ) (t : zB) : (rOnes o +> t).nth 1 = 1 := by
  cases o with
  | zero => simp only [rOnes, ListBlank.append, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]
  | succ o => simp only [rOnes, ListBlank.append, WordRunStack.nth_cons_succ, rOnes_nth_zero]

theorem rZeros_nth_zero (z o : ℕ) (t : zB) : (rZeros z o +> t).nth 0 = 0 := by
  cases z <;> simp only [rZeros, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_010_cons_one (s : zB) (hs : WordRunStack.NoFactor [0, 1, 0] s) :
    WordRunStack.NoFactor [0, 1, 0] ((1 : Fin 2) >> s) :=
  WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (1 : Fin 2) s hs 0
    (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_010_rOnes (o : ℕ) (t : zB) (ht : WordRunStack.NoFactor [0, 1, 0] t) :
    WordRunStack.NoFactor [0, 1, 0] (rOnes o +> t) := by
  induction o with
  | zero => exact noFactor_010_cons_one _ (noFactor_010_cons_one t ht)
  | succ o ih => exact noFactor_010_cons_one (rOnes o +> t) ih

theorem noFactor_010_rZeros (z o : ℕ) (t : zB) (ht : WordRunStack.NoFactor [0, 1, 0] t) :
    WordRunStack.NoFactor [0, 1, 0] (rZeros z o +> t) := by
  induction z with
  | zero =>
    simp only [rZeros, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (0 : Fin 2) (rOnes o +> t)
      (noFactor_010_rOnes o t ht) 2
      (by decide) (by rw [WordRunStack.nth_cons_succ, rOnes_nth_one]; decide)
  | succ z ih =>
    simp only [rZeros, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (0 : Fin 2) (rZeros z o +> t) ih 1
      (by decide) (by rw [WordRunStack.nth_cons_succ, rZeros_nth_zero]; decide)

theorem noFactor_010_encRBase :
    ∀ R : List (ℕ × ℕ), WordRunStack.NoFactor [0, 1, 0] (encRBase R)
  | [] => WordRunStack.noFactor_default [0, 1, 0] 1 (by decide) (by decide)
  | p :: Rp => noFactor_010_rZeros p.1 p.2 (encRBase Rp) (noFactor_010_encRBase Rp)

theorem noFactor_010_encRight :
    ∀ (b : ℕ) (R : List (ℕ × ℕ)), WordRunStack.NoFactor [0, 1, 0] (encRight b R)
  | 0, R => noFactor_010_encRBase R
  | b + 1, R => noFactor_010_cons_one (encRight b R) (noFactor_010_encRight b R)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 1, 0]
    (fun ⟨_, _, _, b, R⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_010_encRight b R)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp only [segsL, segsR, List.length_cons, List.length_nil]
  decide

def evalSegCfg : SegMode → ℕ → List ℕ → ℕ → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .mA, a, L, b, R =>
    ⟨some 0, ⟨0, applyView (.id []) (encLeft a L), applyView (.id []) (encRight b R)⟩⟩
  | .mF, a, L, b, R =>
    (applyView (.id [1]) (encLeft a L)) <{{5}} (applyView (.id [1]) (encRight b R))

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2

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
  | mA =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, a, L, b, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inl rfl
  | mF =>
    refine ⟨5, .id [1], .id [1], by decide, by decide, ?_⟩
    rintro ⟨_, a, L, b, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

def popL : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | d :: L => (d + 1, L)

def push0R : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (z, o) :: R => (z + 1, o) :: R

theorem lOnes_append_encLBase (d : ℕ) (L : List ℕ) :
    lOnes d +> encLBase L = encLeft (d + 1) L := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [lOnes, ListBlank.append, ih, encLeft]

theorem encLeft_zero_eq (L : List ℕ) :
    encLeft 0 L = (0 : Fin 2) >> encLeft (popL L).1 (popL L).2 := by
  cases L with
  | nil => simp only [popL, encLeft, encLBase, zero_cons_default]
  | cons d Lp => simp only [popL, encLeft, encLBase, lWord, ListBlank.append, lOnes_append_encLBase]

theorem zero_cons_encRBase (R : List (ℕ × ℕ)) :
    (0 : Fin 2) >> encRBase R = encRBase (push0R R) := by
  cases R with
  | nil => simp only [push0R, encRBase, zero_cons_default]
  | cons p Rp => rfl

theorem two_ones_encRight (b : ℕ) (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> (1 : Fin 2) >> encRight b R = rOnes b +> encRBase R := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [encRight, rOnes, ListBlank.append, ← ih]

def cfgHalt (l r : zB) : Cfg (Fin 2) (Fin 6) :=
  ⟨some 5, ⟨0, l, r⟩⟩

theorem step_cfgHalt_isNone (l r : zB) :
    (step target_tm (cfgHalt l r)).isNone := by
  rfl

theorem step_mF_zero (L : List ℕ) (b : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mF 0 L b R) [target_tm]⊢⁺ evalSegCfg .mF (popL L).1 (popL L).2 (b + 1) R := by
  conv_lhs => rw [evalSegCfg, encLeft_zero_eq L]
  simp only [evalSegCfg, applyView, encRight, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mF_one (L : List ℕ) (b : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mF 1 L b R) [target_tm]⊢⁺ evalSegCfg .mA (popL L).1 (popL L).2 0 ((0, b) :: R) := by
  conv_lhs => rw [evalSegCfg, encLeft, encLeft_zero_eq L]
  simp only [evalSegCfg, applyView, encRight, encRBase, rFrame, rZeros, ← two_ones_encRight,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

def cfgWalkA (a : ℕ) (L : List ℕ) (z b : ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some 0, ⟨1, encLeft a L, encRight 0 ((z, b) :: R)⟩⟩

theorem step_walkA_zero (L : List ℕ) (z b : ℕ) (R : List (ℕ × ℕ)) :
    (cfgWalkA 0 L z b R) [target_tm]⊢⁺ evalSegCfg .mA (popL L).1 (popL L).2 0 ((z + 1, b) :: R) := by
  conv_lhs => rw [cfgWalkA, encLeft_zero_eq L]
  simp only [evalSegCfg, applyView, encRight, encRBase, rFrame, rZeros, ListBlank.append]
  execute

theorem step_walkA_succ (a : ℕ) (L : List ℕ) (z b : ℕ) (R : List (ℕ × ℕ)) :
    (cfgWalkA (a + 1) L z b R) [target_tm]⊢⁺ cfgWalkA a L (z + 1) b R := by
  simp only [cfgWalkA, encLeft, encRight, encRBase, rFrame, rZeros, ListBlank.append]
  execute

theorem walkA_drain (a : ℕ) (L : List ℕ) (z b : ℕ) (R : List (ℕ × ℕ)) :
    (cfgWalkA a L z b R) [target_tm]⊢⁺
      evalSegCfg .mA (popL L).1 (popL L).2 0 ((z + 1 + a, b) :: R) := by
  induction a generalizing z with
  | zero => exact step_walkA_zero L z b R
  | succ a ih =>
    have h := stepPlus_trans (step_walkA_succ a L z b R) (ih (z + 1))
    rwa [Nat.succ_add (z + 1) a] at h

theorem step_mF_succ2_enter (a : ℕ) (L : List ℕ) (b : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mF (a + 2) L b R) [target_tm]⊢⁺ cfgWalkA a L 0 b R := by
  simp only [evalSegCfg, cfgWalkA, applyView, encLeft, encRight, encRBase, rFrame, rZeros,
    ← two_ones_encRight, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mF_succ2 (a : ℕ) (L : List ℕ) (b : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mF (a + 2) L b R) [target_tm]⊢⁺
      evalSegCfg .mA (popL L).1 (popL L).2 0 ((0 + 1 + a, b) :: R) :=
  stepPlus_trans (step_mF_succ2_enter a L b R) (walkA_drain a L 0 b R)

theorem step_mA_b_succ (a : ℕ) (L : List ℕ) (b : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mA a L (b + 1) R) [target_tm]⊢⁺ evalSegCfg .mF a L b R := by
  simp only [evalSegCfg, applyView, encRight, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mA_0_0_nil (L : List ℕ) :
    (evalSegCfg .mA 0 L 0 []) [target_tm]⊢⁺ evalSegCfg .mA ((popL L).1 + 1) (popL L).2 0 [(0, 0)] := by
  conv_lhs => rw [evalSegCfg, encLeft_zero_eq L]
  simp only [evalSegCfg, applyView, encLeft, encRight, encRBase, rFrame, rZeros, rOnes,
    ListBlank.append]
  execute

theorem step_mA_1_0_nil (L : List ℕ) :
    (evalSegCfg .mA 1 L 0 []) [target_tm]⊢⁺
      cfgHalt (encLeft (popL L).1 (popL L).2)
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default) := by
  conv_lhs => rw [evalSegCfg, encLeft, encLeft_zero_eq L]
  simp only [cfgHalt, applyView, encRight, encRBase, ListBlank.append]
  execute

theorem step_mA_succ2_0_nil (k : ℕ) (L : List ℕ) :
    (evalSegCfg .mA (k + 2) L 0 []) [target_tm]⊢⁺ evalSegCfg .mF k L 0 [(0, 1)] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, encRBase, rFrame, rZeros, rOnes,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mA_z0_osucc (a : ℕ) (L : List ℕ) (o : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mA a L 0 ((0, o + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mA (a + 1) L 0 ((0, o) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, encRBase, rFrame, rZeros, rOnes,
    ListBlank.append]
  execute

theorem step_mA_z0_o0 (a : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mA a L 0 ((0, 0) :: R)) [target_tm]⊢⁺
      evalSegCfg .mA (a + 2) L 0 (push0R R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, ← zero_cons_encRBase, encRBase, rFrame,
    rZeros, rOnes, ListBlank.append]
  execute

theorem step_mA_z1_o0 (a : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mA a L 0 ((1, 0) :: R)) [target_tm]⊢⁺
      evalSegCfg .mA 1 (a :: L) 0 (push0R R) := by
  simp only [evalSegCfg, applyView, encLBase, lWord, lOnes_append_encLBase, encLeft, encRight,
    ← zero_cons_encRBase, encRBase, rFrame, rZeros, rOnes, ListBlank.append]
  execute

theorem step_mA_z1_o1 (a : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mA a L 0 ((1, 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mA 2 (a :: L) 0 (push0R R) := by
  simp only [evalSegCfg, applyView, encLBase, lWord, lOnes_append_encLBase, encLeft, encRight,
    ← zero_cons_encRBase, encRBase, rFrame, rZeros, rOnes, ListBlank.append]
  execute

theorem step_mA_z1_osucc2 (a : ℕ) (L : List ℕ) (o : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mA a L 0 ((1, o + 2) :: R)) [target_tm]⊢⁺
      evalSegCfg .mA 1 (a :: L) 0 ((0, o) :: R) := by
  simp only [evalSegCfg, applyView, encLBase, lWord, lOnes_append_encLBase,
    encLeft, encRight, encRBase, rFrame, rZeros, rOnes, ListBlank.append]
  execute

theorem step_mA_z2_a0 (L : List ℕ) (o : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mA 0 L 0 ((2, o) :: R)) [target_tm]⊢⁺
      evalSegCfg .mA ((popL L).1 + 1) (popL L).2 0 ((0, o + 2) :: R) := by
  conv_lhs => rw [evalSegCfg, encLeft_zero_eq L]
  simp only [evalSegCfg, applyView, encLeft, encRight, encRBase, rFrame, rZeros, rOnes,
    ListBlank.append]
  execute

theorem step_mA_zsucc3_a0 (L : List ℕ) (z o : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mA 0 L 0 ((z + 3, o) :: R)) [target_tm]⊢⁺
      evalSegCfg .mA ((popL L).1 + 1) (popL L).2 0 ((0, 0) :: (z, o) :: R) := by
  conv_lhs => rw [evalSegCfg, encLeft_zero_eq L]
  simp only [evalSegCfg, applyView, encLeft, encRight, encRBase, rFrame, rZeros, rOnes,
    ListBlank.append]
  execute

theorem step_mA_z2_a1 (L : List ℕ) (o : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mA 1 L 0 ((2, o) :: R)) [target_tm]⊢⁺
      cfgHalt (encLeft (popL L).1 (popL L).2)
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
          (rOnes o +> encRBase R)) := by
  conv_lhs => rw [evalSegCfg, encLeft, encLeft_zero_eq L]
  simp only [cfgHalt, applyView, encRight, encRBase, rFrame, rZeros, ListBlank.append]
  execute

theorem step_mA_zsucc3_a1 (L : List ℕ) (z o : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mA 1 L 0 ((z + 3, o) :: R)) [target_tm]⊢⁺
      cfgHalt (encLeft (popL L).1 (popL L).2)
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
          (rZeros z o +> encRBase R)) := by
  conv_lhs => rw [evalSegCfg, encLeft, encLeft_zero_eq L]
  simp only [cfgHalt, applyView, encRight, encRBase, rFrame, rZeros, ListBlank.append]
  execute

theorem step_mA_z2_asucc2 (k : ℕ) (L : List ℕ) (o : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mA (k + 2) L 0 ((2, o) :: R)) [target_tm]⊢⁺
      evalSegCfg .mF k L 0 ((0, o + 3) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, encRBase, rFrame, rZeros, rOnes,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mA_zsucc3_asucc2 (k : ℕ) (L : List ℕ) (z o : ℕ) (R : List (ℕ × ℕ)) :
    (evalSegCfg .mA (k + 2) L 0 ((z + 3, o) :: R)) [target_tm]⊢⁺
      evalSegCfg .mF k L 0 ((0, 1) :: (z, o) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, encRBase, rFrame, rZeros, rOnes,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

def nextSweepR : List (ℕ × ℕ) → ℕ → List ℕ → SegState
  | [], a, L => (.mA, 1, a :: L, 0, [])
  | (0, 0) :: Rp, a, L => nextSweepR Rp 1 (a :: L)
  | (0, o + 1) :: Rp, a, L => (.mA, 1, a :: L, 0, (1, o + 1) :: Rp)
  | (z + 1, o) :: Rp, a, L => (.mA, 1, a :: L, 0, (z + 2, o) :: Rp)

theorem sweep_mA_z1_o0 (Rp : List (ℕ × ℕ)) (a : ℕ) (L : List ℕ) :
    (evalSegCfg .mA a L 0 ((1, 0) :: Rp)) [target_tm]⊢⁺ evalCfg (nextSweepR Rp a L) := by
  induction Rp generalizing a L with
  | nil => exact step_mA_z1_o0 a L []
  | cons p Rrest ih =>
    rcases p with ⟨_ | z, _ | o⟩
    · exact stepPlus_trans (step_mA_z1_o0 a L ((0, 0) :: Rrest)) (ih 1 (a :: L))
    · exact step_mA_z1_o0 a L ((0, o + 1) :: Rrest)
    · exact step_mA_z1_o0 a L ((z + 1, 0) :: Rrest)
    · exact step_mA_z1_o0 a L ((z + 1, o + 1) :: Rrest)

def s₀ : SegState := (.mA, 1, [], 0, [(0, 0)])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ :=
  step_mA_0_0_nil []

theorem segmented_step_sound (m : SegMode) (a : ℕ) (L : List ℕ) (b : ℕ) (R : List (ℕ × ℕ))
    (_ : ValidSeg (m, a, L, b, R)) :
    ∃ cfg', ((evalSegCfg m a L b R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mF =>
    rcases a with _ | _ | a'
    · exact ⟨evalCfg (.mF, (popL L).1, (popL L).2, b + 1, R), step_mF_zero L b R,
        Or.inl ⟨(.mF, (popL L).1, (popL L).2, b + 1, R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mA, (popL L).1, (popL L).2, 0, (0, b) :: R), step_mF_one L b R,
        Or.inl ⟨(.mA, (popL L).1, (popL L).2, 0, (0, b) :: R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mA, (popL L).1, (popL L).2, 0, (0 + 1 + a', b) :: R),
        step_mF_succ2 a' L b R,
        Or.inl ⟨(.mA, (popL L).1, (popL L).2, 0, (0 + 1 + a', b) :: R), trivial, rfl⟩⟩
  | mA =>
    rcases b with _ | b'
    · rcases R with _ | ⟨⟨_ | _ | _ | z, o⟩, Rp⟩
      · rcases a with _ | _ | k
        · exact ⟨evalCfg (.mA, (popL L).1 + 1, (popL L).2, 0, [(0, 0)]), step_mA_0_0_nil L,
            Or.inl ⟨(.mA, (popL L).1 + 1, (popL L).2, 0, [(0, 0)]), trivial, rfl⟩⟩
        · exact ⟨_, step_mA_1_0_nil L, Or.inr (step_cfgHalt_isNone _ _)⟩
        · exact ⟨evalCfg (.mF, k, L, 0, [(0, 1)]), step_mA_succ2_0_nil k L,
            Or.inl ⟨(.mF, k, L, 0, [(0, 1)]), trivial, rfl⟩⟩
      · rcases o with _ | o'
        · exact ⟨evalCfg (.mA, a + 2, L, 0, push0R Rp), step_mA_z0_o0 a L Rp,
            Or.inl ⟨(.mA, a + 2, L, 0, push0R Rp), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mA, a + 1, L, 0, (0, o') :: Rp), step_mA_z0_osucc a L o' Rp,
            Or.inl ⟨(.mA, a + 1, L, 0, (0, o') :: Rp), trivial, rfl⟩⟩
      · rcases o with _ | _ | o'
        · exact ⟨evalCfg (nextSweepR Rp a L), sweep_mA_z1_o0 Rp a L,
            Or.inl ⟨nextSweepR Rp a L, trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mA, 2, a :: L, 0, push0R Rp), step_mA_z1_o1 a L Rp,
            Or.inl ⟨(.mA, 2, a :: L, 0, push0R Rp), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mA, 1, a :: L, 0, (0, o') :: Rp), step_mA_z1_osucc2 a L o' Rp,
            Or.inl ⟨(.mA, 1, a :: L, 0, (0, o') :: Rp), trivial, rfl⟩⟩
      · rcases a with _ | _ | k
        · exact ⟨evalCfg (.mA, (popL L).1 + 1, (popL L).2, 0, (0, o + 2) :: Rp),
            step_mA_z2_a0 L o Rp,
            Or.inl ⟨(.mA, (popL L).1 + 1, (popL L).2, 0, (0, o + 2) :: Rp), trivial, rfl⟩⟩
        · exact ⟨_, step_mA_z2_a1 L o Rp, Or.inr (step_cfgHalt_isNone _ _)⟩
        · exact ⟨evalCfg (.mF, k, L, 0, (0, o + 3) :: Rp), step_mA_z2_asucc2 k L o Rp,
            Or.inl ⟨(.mF, k, L, 0, (0, o + 3) :: Rp), trivial, rfl⟩⟩
      · rcases a with _ | _ | k
        · exact ⟨evalCfg (.mA, (popL L).1 + 1, (popL L).2, 0, (0, 0) :: (z, o) :: Rp),
            step_mA_zsucc3_a0 L z o Rp,
            Or.inl ⟨(.mA, (popL L).1 + 1, (popL L).2, 0, (0, 0) :: (z, o) :: Rp), trivial, rfl⟩⟩
        · exact ⟨_, step_mA_zsucc3_a1 L z o Rp, Or.inr (step_cfgHalt_isNone _ _)⟩
        · exact ⟨evalCfg (.mF, k, L, 0, (0, 1) :: (z, o) :: Rp),
            step_mA_zsucc3_asucc2 k L z o Rp,
            Or.inl ⟨(.mF, k, L, 0, (0, 1) :: (z, o) :: Rp), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mF, a, L, b', R), step_mA_b_succ a L b' R,
        Or.inl ⟨(.mF, a, L, b', R), trivial, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 hv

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
    ⟨[.mA, .mF], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_HHH1LA
