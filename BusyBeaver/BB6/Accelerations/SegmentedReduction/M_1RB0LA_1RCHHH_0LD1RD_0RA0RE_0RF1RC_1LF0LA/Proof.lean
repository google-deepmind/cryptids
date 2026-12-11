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
# Busy Beaver Machine `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LA_1RCHHH_0LD1RD_0RA0RE_0RF1RC_1LF0LA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => none
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 0, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

open Counter
open BusyBeaver

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "execute" : tactic => `(tactic| repeat (any_goals (first | finish | gstep)))

/-- Four boundary modes of `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA`. -/
inductive SegMode where
  | mC11
  | mC10
  | mF
  | mA
deriving DecidableEq, Repr

/-- Left half-tape block `0^{1..2} 1^{c+1}`, forbidding `[0, 0, 0, 1]`. -/
inductive LBlock where
  | s1 (c : ℕ)
  | s2 (c : ℕ)
deriving DecidableEq, Repr

/-- Right half-tape block `0^{z+1} 1^{o+2}`, forbidding `[0, 1, 0]`. -/
inductive RBlock where
  | mk (z o : ℕ)
deriving DecidableEq, Repr

/-- Prepends `n` ones onto a `ListBlank (Fin 2)` half-tape. -/
def prependOnes : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (1 : Fin 2) >> prependOnes n t

/-- Prepends `n` zeros onto a `ListBlank (Fin 2)` half-tape. -/
def prependZeros : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (0 : Fin 2) >> prependZeros n t

/-- Non-empty run of `c + 1` ones as a finite list. -/
def onesWord : ℕ → List (Fin 2)
  | 0 => [1]
  | c + 1 => 1 :: onesWord c

/-- Codeword for `LBlock`: `[0] ++ 1^(c+1)` or `[0, 0] ++ 1^(c+1)`. -/
def lBlockWord : LBlock → List (Fin 2)
  | .s1 c => 0 :: onesWord c
  | .s2 c => 0 :: 0 :: onesWord c

/-- Run of `o + 2` ones as a finite list. -/
def rOnesWord : ℕ → List (Fin 2)
  | 0 => [1, 1]
  | o + 1 => 1 :: rOnesWord o

/-- Curried helper for `rBlockWord` recursing on `z : ℕ`. -/
def rBlockAux : ℕ → ℕ → List (Fin 2)
  | 0, o => 0 :: rOnesWord o
  | z + 1, o => 0 :: rBlockAux z o

/-- Codeword for `RBlock`: `0^(z+1) ++ 1^(o+2)`. -/
def rBlockWord : RBlock → List (Fin 2)
  | .mk z o => rBlockAux z o

/-- Direct right-folded left block stack encoding. -/
def encLs : List LBlock → zB
  | [] => default
  | .s1 c :: Ls => (0 : Fin 2) >> (1 : Fin 2) >> prependOnes c (encLs Ls)
  | .s2 c :: Ls => (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> prependOnes c (encLs Ls)

/-- Direct right-folded right block stack encoding. -/
def encRs : List RBlock → zB
  | [] => default
  | .mk z o :: Rs =>
    (0 : Fin 2) >> prependZeros z ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encRs Rs))

abbrev SegState := SegMode × ℕ × List LBlock × ℕ × List RBlock

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (s : SegState) : Prop := s.1 = .mA → s.2.2.2.1 ≠ 1

/-- Two-region left half-tape: leading `[1]` run `.reg` plus `LBlock` stack `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.1.map lBlockWord)]

/-- Two-region right half-tape: leading `[1]` run `.reg` plus `RBlock` stack `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.2.2.1, .finWord (s.2.2.2.2.map rBlockWord)]

theorem prependOnes_cons_right (k : ℕ) (t : zB) :
    prependOnes k ((1 : Fin 2) >> t) = (1 : Fin 2) >> prependOnes k t := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prependOnes, ih]

theorem ones_pow_append (n : ℕ) (t : zB) :
    (([1] : List (Fin 2)) ^ n) +> t = prependOnes n t := by
  induction n generalizing t with
  | zero => simp [prependOnes]
  | succ k ih =>
    rw [BusyBeaver.pow_succ_list, BusyBeaver.listblank_append_right_assoc,
      ListBlank.append_cons, ListBlank.append_nil, ih t]
    rfl

theorem onesWord_append (c : ℕ) (t : zB) :
    onesWord c +> t = (1 : Fin 2) >> prependOnes c t := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [onesWord, ListBlank.append_cons]
    change (1 : Fin 2) >> (onesWord c +> t) =
      (1 : Fin 2) >> (1 : Fin 2) >> prependOnes c t
    rw [ih]

theorem lBlockWord_append (b : LBlock) (Ls : List LBlock) :
    lBlockWord b +> encLs Ls = encLs (b :: Ls) := by
  cases b with
  | s1 c =>
    simp only [lBlockWord, encLs, ListBlank.append_cons]
    change (0 : Fin 2) >> (onesWord c +> encLs Ls) = _
    rw [onesWord_append]
  | s2 c =>
    simp only [lBlockWord, encLs, ListBlank.append_cons]
    change (0 : Fin 2) >> (0 : Fin 2) >> (onesWord c +> encLs Ls) = _
    rw [onesWord_append]

theorem rOnesWord_append (o : ℕ) (t : zB) :
    rOnesWord o +> t = (1 : Fin 2) >> (1 : Fin 2) >> prependOnes o t := by
  induction o with
  | zero => rfl
  | succ o ih =>
    simp only [rOnesWord, ListBlank.append_cons]
    change (1 : Fin 2) >> (rOnesWord o +> t) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> prependOnes o t
    rw [ih]

theorem rBlockAux_append (z o : ℕ) (t : zB) :
    rBlockAux z o +> t =
      (0 : Fin 2) >> prependZeros z ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o t) := by
  induction z with
  | zero =>
    simp only [rBlockAux, prependZeros, ListBlank.append_cons]
    change (0 : Fin 2) >> (rOnesWord o +> t) = _
    rw [rOnesWord_append]
  | succ z ih =>
    simp only [rBlockAux, prependZeros, ListBlank.append_cons]
    change (0 : Fin 2) >> (rBlockAux z o +> t) = _
    rw [ih]

theorem rBlockWord_append (b : RBlock) (Rs : List RBlock) :
    rBlockWord b +> encRs Rs = encRs (b :: Rs) := by
  cases b with
  | mk z o => exact rBlockAux_append z o (encRs Rs)

theorem evalSegmentedHalf_lWord :
    ∀ Ls : List LBlock, evalSegmentedHalf [.finWord (Ls.map lBlockWord)] = encLs Ls
  | [] => by simp [encLs, evalSegmentedHalf, evalSegRegion]
  | b :: rest => by
    have ih := evalSegmentedHalf_lWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc]
    simp only [evalSegmentedHalf] at ih
    rw [ih, lBlockWord_append]

theorem evalSegmentedHalf_rWord :
    ∀ Rs : List RBlock, evalSegmentedHalf [.finWord (Rs.map rBlockWord)] = encRs Rs
  | [] => by simp [encRs, evalSegmentedHalf, evalSegRegion]
  | b :: rest => by
    have ih := evalSegmentedHalf_rWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc]
    simp only [evalSegmentedHalf] at ih
    rw [ih, rBlockWord_append]

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = prependOnes s.2.1 (encLs s.2.2.1) := by
  rcases s with ⟨_, d, Ls, _, _⟩
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  change (([1] : List (Fin 2)) ^ d) +> evalSegmentedHalf [.finWord (Ls.map lBlockWord)] = _
  rw [evalSegmentedHalf_lWord, ones_pow_append]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = prependOnes s.2.2.2.1 (encRs s.2.2.2.2) := by
  rcases s with ⟨_, _, _, r1, Rs⟩
  simp only [segsR, evalSegmentedHalf, evalSegRegion]
  change (([1] : List (Fin 2)) ^ r1) +> evalSegmentedHalf [.finWord (Rs.map rBlockWord)] = _
  rw [evalSegmentedHalf_rWord, ones_pow_append]

theorem noFactor_0001_prependOnes (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [0, 0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 0, 1] (prependOnes k t) := by
  induction k with
  | zero => exact ht
  | succ j ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 1 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_0001_encLs :
    ∀ Ls : List LBlock, WordRunStack.NoFactor [0, 0, 0, 1] (encLs Ls)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  | .s1 c :: rest => by
    have ih := noFactor_0001_encLs rest
    have h1 : WordRunStack.NoFactor [0, 0, 0, 1] ((1 : Fin 2) >> prependOnes c (encLs rest)) :=
      noFactor_0001_prependOnes (c + 1) (encLs rest) ih
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 0 _ h1 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  | .s2 c :: rest => by
    have ih := noFactor_0001_encLs rest
    have h1 : WordRunStack.NoFactor [0, 0, 0, 1] ((1 : Fin 2) >> prependOnes c (encLs rest)) :=
      noFactor_0001_prependOnes (c + 1) (encLs rest) ih
    have h01 : WordRunStack.NoFactor [0, 0, 0, 1]
        ((0 : Fin 2) >> (1 : Fin 2) >> prependOnes c (encLs rest)) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 0 _ h1 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 0 _ h01 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one,
              WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_0001_prependOnes s.2.1 _ (noFactor_0001_encLs s.2.2.1))

theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  revert x; decide

theorem noFactor_010_prependOnes (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [0, 1, 0] t) :
    WordRunStack.NoFactor [0, 1, 0] (prependOnes k t) := by
  induction k with
  | zero => exact ht
  | succ j ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] 1 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_010_cons_zero (u : zB) (hu1 : u.nth 0 = 1 → u.nth 1 = 1)
    (hu : WordRunStack.NoFactor [0, 1, 0] u) :
    WordRunStack.NoFactor [0, 1, 0] ((0 : Fin 2) >> u) := by
  rcases fin2_cases (u.nth 0) with h0 | h1
  · exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] 0 u hu 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, h0]; decide)
  · have h11 := hu1 h1
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] 0 u hu 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, h11]; decide)

theorem noFactor_010_prependZeros (z : ℕ) (t : zB)
    (ht1 : t.nth 0 = 1 → t.nth 1 = 1)
    (ht : WordRunStack.NoFactor [0, 1, 0] t) :
    ((prependZeros z t).nth 0 = 1 → (prependZeros z t).nth 1 = 1) ∧
      WordRunStack.NoFactor [0, 1, 0] (prependZeros z t) := by
  induction z with
  | zero => exact ⟨ht1, ht⟩
  | succ z ih =>
    refine ⟨(fun h => by rw [prependZeros, WordRunStack.nth_cons_zero] at h; cases h), ?_⟩
    exact noFactor_010_cons_zero (prependZeros z t) ih.1 ih.2

theorem noFactor_010_encRs :
    ∀ Rs : List RBlock, WordRunStack.NoFactor [0, 1, 0] (encRs Rs)
  | [] => WordRunStack.noFactor_default [0, 1, 0] 1 (by decide) (by decide)
  | .mk z o :: rest => by
    have ih := noFactor_010_encRs rest
    have h11 : WordRunStack.NoFactor [0, 1, 0]
        ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encRs rest)) :=
      noFactor_010_prependOnes (o + 2) (encRs rest) ih
    have ht1 : ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encRs rest)).nth 0 = 1 →
        ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encRs rest)).nth 1 = 1 :=
      fun _ => by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]
    have hz := noFactor_010_prependZeros z _ ht1 h11
    exact noFactor_010_cons_zero _ hz.1 hz.2

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 1, 0]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_010_prependOnes s.2.2.2.1 _ (noFactor_010_encRs s.2.2.2.2))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Evaluates a segmented state into a concrete machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := prependOnes s.2.1 (encLs s.2.2.1)
  let Rb := prependOnes s.2.2.2.1 (encRs s.2.2.2.2)
  match s.1 with
  | .mC11 => ((1 : Fin 2) >> (1 : Fin 2) >> Lb) {{(2 : Fin 6)}}> Rb
  | .mC10 => ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Lb) {{(2 : Fin 6)}}> Rb
  | .mF => Lb <{{(5 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> Rb)
  | .mA => Lb <{{(0 : Fin 6)}} ((0 : Fin 2) >> Rb)

theorem valid_seg_modes (m : SegMode) :
    ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨(0 : Fin 2),
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  cases m with
  | mC11 =>
    refine ⟨2, .id [1, 1], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, d, Ls, r1, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mC10 =>
    refine ⟨2, .id [1, 0, 1, 1], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, d, Ls, r1, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mF =>
    refine ⟨5, .id [], .id [1, 1], by decide, by decide, ?_⟩
    rintro ⟨_, d, Ls, r1, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mA =>
    refine ⟨0, .id [], .id [0], by decide, by decide, ?_⟩
    rintro ⟨_, d, Ls, r1, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))

def s₀ : SegState := (.mC11, 0, [], 0, [])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalCfg, s₀, prependOnes, encLs, encRs]
  execute

theorem tr_C_00 (l r : zB) :
    (((1 : Fin 2) >> l) {{(2 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> r)) [target_tm]⊢⁺
      (l <{{(5 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) := by execute

theorem tr_C_01 (l r : zB) :
    (((1 : Fin 2) >> l) {{(2 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) {{(2 : Fin 6)}}> r) := by execute

theorem tr_C_0default (l : zB) :
    (((1 : Fin 2) >> l) {{(2 : Fin 6)}}> (default : zB)) [target_tm]⊢⁺
      (l <{{(5 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : zB))) := by
  have hd : (((1 : Fin 2) >> l) {{(2 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> (default : zB))) =
      (((1 : Fin 2) >> l) {{(2 : Fin 6)}}> (default : zB)) := by
    simp only [zero_cons_default]
  rw [← hd]
  exact tr_C_00 l default

theorem tr_C_111 (l r : zB) :
    (((1 : Fin 2) >> l) {{(2 : Fin 6)}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{(2 : Fin 6)}}> r) := by execute

theorem tr_C_1100 (l r : zB) :
    (((1 : Fin 2) >> l) {{(2 : Fin 6)}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r))
      [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> l) <{{(5 : Fin 6)}}
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) := by execute

theorem tr_C_1101 (l r : zB) :
    (((1 : Fin 2) >> l) {{(2 : Fin 6)}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r))
      [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{(2 : Fin 6)}}> r) := by
  execute

theorem tr_C_110default (l : zB) :
    (((1 : Fin 2) >> l) {{(2 : Fin 6)}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : zB))) [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> l) <{{(5 : Fin 6)}}
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : zB))) := by
  have hd : (((1 : Fin 2) >> l) {{(2 : Fin 6)}}>
        ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (default : zB))) =
      (((1 : Fin 2) >> l) {{(2 : Fin 6)}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : zB))) := by
    simp only [zero_cons_default]
  rw [← hd]
  exact tr_C_1100 l default

theorem tr_C_101 (l r : zB) :
    (((1 : Fin 2) >> l) {{(2 : Fin 6)}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{(2 : Fin 6)}}> r) := by execute

theorem tr_C_1default (l : zB) :
    (((1 : Fin 2) >> l) {{(2 : Fin 6)}}> ((1 : Fin 2) >> (default : zB))) [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l)
        {{(2 : Fin 6)}}> (default : zB)) := by execute

theorem tr_C_1000 (l r : zB) :
    (((1 : Fin 2) >> l) {{(2 : Fin 6)}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r))
      [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{(2 : Fin 6)}}> r) := by
  execute

theorem tr_C_1001_halts (l r : zB) :
    ∃ cfg', ((((1 : Fin 2) >> l) {{(2 : Fin 6)}}>
        ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone :=
  ⟨(((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{(1 : Fin 6)}}> ((1 : Fin 2) >> r)),
    by execute, by simp [step, target_tm, Turing.ListBlank.head_cons]⟩

theorem tr_F_0 (l r : zB) :
    (((0 : Fin 2) >> l) <{{(5 : Fin 6)}} r) [target_tm]⊢⁺ (l <{{(5 : Fin 6)}} ((1 : Fin 2) >> r)) := by execute

theorem tr_F_1 (l r : zB) :
    (((1 : Fin 2) >> l) <{{(5 : Fin 6)}} r) [target_tm]⊢⁺ (l <{{(0 : Fin 6)}} ((0 : Fin 2) >> r)) := by execute

theorem tr_F_01 (l r : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> l) <{{(5 : Fin 6)}} r) [target_tm]⊢⁺
      (l <{{(0 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> r)) := by execute

theorem tr_F_001 (l r : zB) :
    (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{(5 : Fin 6)}} r) [target_tm]⊢⁺
      (l <{{(0 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) := by execute

theorem tr_A_1 (l r : zB) :
    (((1 : Fin 2) >> l) <{{(0 : Fin 6)}} ((0 : Fin 2) >> r)) [target_tm]⊢⁺
      (l <{{(0 : Fin 6)}} ((0 : Fin 2) >> (0 : Fin 2) >> r)) := by execute

theorem tr_A_to_C (l r : zB) :
    (((0 : Fin 2) >> l) <{{(0 : Fin 6)}} ((0 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> l) {{(2 : Fin 6)}}> r) := by execute

theorem tr_A_to_C_00 (l r : zB) :
    (((0 : Fin 2) >> l) <{{(0 : Fin 6)}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) {{(2 : Fin 6)}}> r) := by execute

theorem tr_A_000 (l r : zB) :
    (((0 : Fin 2) >> l) <{{(0 : Fin 6)}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) [target_tm]⊢⁺
      (l <{{(0 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) := by execute

/-- Unified left body beneath the leading `1` in `.mC11` (`is10 = false`) and `.mC10` (`is10 = true`). -/
def lBody (is10 : Bool) (d : ℕ) (Ls : List LBlock) : zB :=
  match is10 with
  | false => (1 : Fin 2) >> prependOnes d (encLs Ls)
  | true => (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> prependOnes d (encLs Ls)

/-- Unified `C`-mode configuration evaluation (`is10 = false` for `.mC11`, `true` for `.mC10`). -/
def evalC (is10 : Bool) (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) :
    Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> lBody is10 d Ls) {{(2 : Fin 6)}}> (prependOnes r1 (encRs Rs))

/-- Converts `lBody is10 d Ls` into `(d_base, Ls_base)` satisfying `lBody = prependOnes d_base (encLs Ls_base)`. -/
def cToLBase (is10 : Bool) (d : ℕ) (Ls : List LBlock) : ℕ × List LBlock :=
  match is10 with
  | false => (d + 1, Ls)
  | true => (0, .s1 (d + 1) :: Ls)

theorem lBody_eq_cToLBase (is10 : Bool) (d : ℕ) (Ls : List LBlock) :
    lBody is10 d Ls = prependOnes (cToLBase is10 d Ls).1 (encLs (cToLBase is10 d Ls).2) := by
  cases is10 <;> rfl

/-- Pushes a leading `0` onto `lBody is10 d Ls`, yielding `encLs (push0L is10 d Ls)`. -/
def push0L (is10 : Bool) (d : ℕ) (Ls : List LBlock) : List LBlock :=
  match is10 with
  | false => .s1 d :: Ls
  | true => .s2 (d + 1) :: Ls

theorem zero_cons_lBody (is10 : Bool) (d : ℕ) (Ls : List LBlock) :
    (0 : Fin 2) >> lBody is10 d Ls = encLs (push0L is10 d Ls) := by
  cases is10 <;> rfl

theorem step_C_111_step (is10 : Bool) (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) :
    (evalC is10 d Ls (r1 + 3) Rs) [target_tm]⊢⁺
      evalC true (cToLBase is10 d Ls).1 (cToLBase is10 d Ls).2 r1 Rs := by
  dsimp only [evalC, prependOnes]
  rw [lBody_eq_cToLBase is10 d Ls]
  exact tr_C_111 _ _

/-- Drains `1^r1` mod `3` in `C` mode via `tr_C_111`. -/
def drainMod3 (is10 : Bool) (d : ℕ) (Ls : List LBlock) : ℕ → Bool × ℕ × List LBlock × Fin 3
  | 0 => (is10, d, Ls, 0)
  | 1 => (is10, d, Ls, 1)
  | 2 => (is10, d, Ls, 2)
  | r1 + 3 =>
    let p := cToLBase is10 d Ls
    drainMod3 true p.1 p.2 r1

theorem evalC_drainMod3_reach (is10 : Bool) (d : ℕ) (Ls : List LBlock) (r1 : ℕ)
    (Rs : List RBlock) {cfg' : Cfg (Fin 2) (Fin 6)}
    (h_end : let q := drainMod3 is10 d Ls r1
      (evalC q.1 q.2.1 q.2.2.1 q.2.2.2.val Rs) [target_tm]⊢⁺ cfg') :
    (evalC is10 d Ls r1 Rs) [target_tm]⊢⁺ cfg' := by
  induction r1 using Nat.strongRecOn generalizing is10 d Ls with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · exact h_end
    · exact h_end
    · exact h_end
    · simp only [drainMod3] at h_end
      exact stepPlus_trans (step_C_111_step is10 d Ls k Rs)
        (ih k (by omega) true (cToLBase is10 d Ls).1 (cToLBase is10 d Ls).2 h_end)

/-- Full-stack rightward sweep across `List RBlock` in `C` mode. -/
def stepCSweep : List RBlock → Bool → ℕ → List LBlock → ℕ → Option SegState
  | [], is10, d, Ls, r1 =>
    let q := drainMod3 is10 d Ls r1
    let p := cToLBase q.1 q.2.1 q.2.2.1
    match q.2.2.2 with
    | ⟨0, _⟩ => some (.mF, p.1, p.2, 1, [])
    | ⟨1, _⟩ => some (.mC11, 0, .s1 (p.1 + 1) :: p.2, 0, [])
    | ⟨2, _⟩ => some (.mF, p.1 + 2, p.2, 1, [])
  | .mk z o :: Rs', is10, d, Ls, r1 =>
    let q := drainMod3 is10 d Ls r1
    let p := cToLBase q.1 q.2.1 q.2.2.1
    match q.2.2.2, z with
    | ⟨0, _⟩, 0 => stepCSweep Rs' false 0 (push0L q.1 q.2.1 q.2.2.1) (o + 1)
    | ⟨0, _⟩, 1 => some (.mF, p.1, p.2, o + 3, Rs')
    | ⟨0, _⟩, k + 2 => some (.mF, p.1, p.2, 1, .mk k o :: Rs')
    | ⟨1, _⟩, 0 => stepCSweep Rs' false (p.1 + 2) p.2 (o + 1)
    | ⟨1, _⟩, 1 => none
    | ⟨1, _⟩, 2 => stepCSweep Rs' false 0 (.s1 (p.1 + 1) :: p.2) (o + 2)
    | ⟨1, _⟩, k + 3 => some (.mC11, 0, .s1 (p.1 + 1) :: p.2, 0, .mk k o :: Rs')
    | ⟨2, _⟩, 0 => stepCSweep Rs' false 0 (.s1 (p.1 + 1) :: p.2) (o + 1)
    | ⟨2, _⟩, 1 => some (.mF, p.1 + 2, p.2, o + 3, Rs')
    | ⟨2, _⟩, k + 2 => some (.mF, p.1 + 2, p.2, 1, .mk k o :: Rs')

theorem step_C_sweep (Rs : List RBlock) (is10 : Bool) (d : ℕ) (Ls : List LBlock) (r1 : ℕ)
    (s' : SegState) (h : stepCSweep Rs is10 d Ls r1 = some s') :
    ValidSeg s' ∧ ((evalC is10 d Ls r1 Rs) [target_tm]⊢⁺ evalCfg s') := by
  induction Rs generalizing is10 d Ls r1 with
  | nil =>
    dsimp only [stepCSweep] at h
    set q := drainMod3 is10 d Ls r1 with hq
    rcases q with ⟨i0, d0, L0, ⟨rem, hrem⟩⟩
    have hrem_cases : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
    rcases hrem_cases with rfl | rfl | rfl
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨by simp [ValidSeg], evalC_drainMod3_reach is10 d Ls r1 [] ?_⟩
      rw [← hq]; dsimp only [evalC, evalCfg, prependOnes, encRs]
      rw [lBody_eq_cToLBase i0 d0 L0]
      exact tr_C_0default _
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨by simp [ValidSeg], evalC_drainMod3_reach is10 d Ls r1 [] ?_⟩
      rw [← hq]; dsimp only [evalC, evalCfg, prependOnes, encLs, encRs]
      rw [lBody_eq_cToLBase i0 d0 L0]
      exact tr_C_1default _
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨by simp [ValidSeg], evalC_drainMod3_reach is10 d Ls r1 [] ?_⟩
      rw [← hq]; dsimp only [evalC, evalCfg, prependOnes, encRs]
      rw [lBody_eq_cToLBase i0 d0 L0]
      exact tr_C_110default _
  | cons b Rs' ih =>
    rcases b with ⟨z, o⟩
    dsimp only [stepCSweep] at h
    set q := drainMod3 is10 d Ls r1 with hq
    rcases q with ⟨i0, d0, L0, ⟨rem, hrem⟩⟩
    have hrem_cases : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
    rcases hrem_cases with rfl | rfl | rfl
    · rcases z with _ | _ | k
      · rcases ih false 0 (push0L i0 d0 L0) (o + 1) h with ⟨hv', hstep⟩
        refine ⟨hv', evalC_drainMod3_reach is10 d Ls r1 (.mk 0 o :: Rs') ?_⟩
        rw [← hq]
        have h1 : (evalC i0 d0 L0 0 (.mk 0 o :: Rs')) [target_tm]⊢⁺
            evalC false 0 (push0L i0 d0 L0) (o + 1) Rs' := by
          dsimp only [evalC, lBody, prependOnes, encRs, prependZeros]
          rw [← zero_cons_lBody i0 d0 L0]
          exact tr_C_01 _ _
        exact stepPlus_trans h1 hstep
      · simp only [Option.some.injEq] at h; subst h
        refine ⟨by simp [ValidSeg], evalC_drainMod3_reach is10 d Ls r1 (.mk 1 o :: Rs') ?_⟩
        rw [← hq]; dsimp only [evalC, evalCfg, prependOnes, encRs, prependZeros]
        rw [lBody_eq_cToLBase i0 d0 L0]
        exact tr_C_00 _ _
      · simp only [Option.some.injEq] at h; subst h
        refine ⟨by simp [ValidSeg], evalC_drainMod3_reach is10 d Ls r1 (.mk (k + 2) o :: Rs') ?_⟩
        rw [← hq]; dsimp only [evalC, evalCfg, prependOnes, encRs, prependZeros]
        rw [lBody_eq_cToLBase i0 d0 L0]
        exact tr_C_00 _ _
    · rcases z with _ | _ | _ | k
      · rcases ih false ((cToLBase i0 d0 L0).1 + 2) (cToLBase i0 d0 L0).2 (o + 1) h with ⟨hv', hstep⟩
        refine ⟨hv', evalC_drainMod3_reach is10 d Ls r1 (.mk 0 o :: Rs') ?_⟩
        rw [← hq]
        have h1 : (evalC i0 d0 L0 1 (.mk 0 o :: Rs')) [target_tm]⊢⁺
            evalC false ((cToLBase i0 d0 L0).1 + 2) (cToLBase i0 d0 L0).2 (o + 1) Rs' := by
          dsimp only [evalC, prependOnes, encRs, prependZeros]
          rw [lBody_eq_cToLBase i0 d0 L0]
          dsimp only [lBody, prependOnes]
          exact tr_C_101 _ _
        exact stepPlus_trans h1 hstep
      · cases h
      · rcases ih false 0 (.s1 ((cToLBase i0 d0 L0).1 + 1) :: (cToLBase i0 d0 L0).2) (o + 2) h with
          ⟨hv', hstep⟩
        refine ⟨hv', evalC_drainMod3_reach is10 d Ls r1 (.mk 2 o :: Rs') ?_⟩
        rw [← hq]
        have h1 : (evalC i0 d0 L0 1 (.mk 2 o :: Rs')) [target_tm]⊢⁺
            evalC false 0 (.s1 ((cToLBase i0 d0 L0).1 + 1) :: (cToLBase i0 d0 L0).2) (o + 2) Rs' := by
          dsimp only [evalC, prependOnes, encLs, encRs, prependZeros]
          rw [lBody_eq_cToLBase i0 d0 L0]
          dsimp only [lBody, prependOnes, encLs]
          exact tr_C_1000 _ _
        exact stepPlus_trans h1 hstep
      · simp only [Option.some.injEq] at h; subst h
        refine ⟨by simp [ValidSeg], evalC_drainMod3_reach is10 d Ls r1 (.mk (k + 3) o :: Rs') ?_⟩
        rw [← hq]; dsimp only [evalC, evalCfg, prependOnes, encLs, encRs, prependZeros]
        rw [lBody_eq_cToLBase i0 d0 L0]
        exact tr_C_1000 _ _
    · rcases z with _ | _ | k
      · rcases ih false 0 (.s1 ((cToLBase i0 d0 L0).1 + 1) :: (cToLBase i0 d0 L0).2) (o + 1) h with
          ⟨hv', hstep⟩
        refine ⟨hv', evalC_drainMod3_reach is10 d Ls r1 (.mk 0 o :: Rs') ?_⟩
        rw [← hq]
        have h1 : (evalC i0 d0 L0 2 (.mk 0 o :: Rs')) [target_tm]⊢⁺
            evalC false 0 (.s1 ((cToLBase i0 d0 L0).1 + 1) :: (cToLBase i0 d0 L0).2) (o + 1) Rs' := by
          dsimp only [evalC, prependOnes, encLs, encRs, prependZeros]
          rw [lBody_eq_cToLBase i0 d0 L0]
          dsimp only [lBody, prependOnes, encLs]
          exact tr_C_1101 _ _
        exact stepPlus_trans h1 hstep
      · simp only [Option.some.injEq] at h; subst h
        refine ⟨by simp [ValidSeg], evalC_drainMod3_reach is10 d Ls r1 (.mk 1 o :: Rs') ?_⟩
        rw [← hq]; dsimp only [evalC, evalCfg, prependOnes, encRs, prependZeros]
        rw [lBody_eq_cToLBase i0 d0 L0]
        exact tr_C_1100 _ _
      · simp only [Option.some.injEq] at h; subst h
        refine ⟨by simp [ValidSeg], evalC_drainMod3_reach is10 d Ls r1 (.mk (k + 2) o :: Rs') ?_⟩
        rw [← hq]; dsimp only [evalC, evalCfg, prependOnes, encRs, prependZeros]
        rw [lBody_eq_cToLBase i0 d0 L0]
        exact tr_C_1100 _ _

theorem step_C_halts (Rs : List RBlock) (is10 : Bool) (d : ℕ) (Ls : List LBlock) (r1 : ℕ)
    (h : stepCSweep Rs is10 d Ls r1 = none) :
    ∃ cfg', ((evalC is10 d Ls r1 Rs) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  induction Rs generalizing is10 d Ls r1 with
  | nil =>
    dsimp only [stepCSweep] at h
    set q := drainMod3 is10 d Ls r1
    rcases q with ⟨_, _, _, ⟨rem, hrem⟩⟩
    have hrem_cases : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
    rcases hrem_cases with rfl | rfl | rfl <;> cases h
  | cons b Rs' ih =>
    rcases b with ⟨z, o⟩
    dsimp only [stepCSweep] at h
    set q := drainMod3 is10 d Ls r1 with hq
    rcases q with ⟨i0, d0, L0, ⟨rem, hrem⟩⟩
    have hrem_cases : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
    rcases hrem_cases with rfl | rfl | rfl
    · rcases z with _ | _ | k
      · rcases ih false 0 (push0L i0 d0 L0) (o + 1) h with ⟨cfg', hstep, hnone⟩
        refine ⟨cfg', evalC_drainMod3_reach is10 d Ls r1 (.mk 0 o :: Rs') ?_, hnone⟩
        rw [← hq]
        have h1 : (evalC i0 d0 L0 0 (.mk 0 o :: Rs')) [target_tm]⊢⁺
            evalC false 0 (push0L i0 d0 L0) (o + 1) Rs' := by
          dsimp only [evalC, lBody, prependOnes, encRs, prependZeros]
          rw [← zero_cons_lBody i0 d0 L0]
          exact tr_C_01 _ _
        exact stepPlus_trans h1 hstep
      · cases h
      · cases h
    · rcases z with _ | _ | _ | k
      · rcases ih false ((cToLBase i0 d0 L0).1 + 2) (cToLBase i0 d0 L0).2 (o + 1) h with ⟨cfg', hstep, hnone⟩
        refine ⟨cfg', evalC_drainMod3_reach is10 d Ls r1 (.mk 0 o :: Rs') ?_, hnone⟩
        rw [← hq]
        have h1 : (evalC i0 d0 L0 1 (.mk 0 o :: Rs')) [target_tm]⊢⁺
            evalC false ((cToLBase i0 d0 L0).1 + 2) (cToLBase i0 d0 L0).2 (o + 1) Rs' := by
          dsimp only [evalC, prependOnes, encRs, prependZeros]
          rw [lBody_eq_cToLBase i0 d0 L0]
          dsimp only [lBody, prependOnes]
          exact tr_C_101 _ _
        exact stepPlus_trans h1 hstep
      · rcases tr_C_1001_halts (lBody i0 d0 L0) ((1 : Fin 2) >> prependOnes o (encRs Rs')) with
          ⟨cfg', hstep, hnone⟩
        refine ⟨cfg', evalC_drainMod3_reach is10 d Ls r1 (.mk 1 o :: Rs') ?_, hnone⟩
        rw [← hq]; exact hstep
      · rcases ih false 0 (.s1 ((cToLBase i0 d0 L0).1 + 1) :: (cToLBase i0 d0 L0).2) (o + 2) h with
          ⟨cfg', hstep, hnone⟩
        refine ⟨cfg', evalC_drainMod3_reach is10 d Ls r1 (.mk 2 o :: Rs') ?_, hnone⟩
        rw [← hq]
        have h1 : (evalC i0 d0 L0 1 (.mk 2 o :: Rs')) [target_tm]⊢⁺
            evalC false 0 (.s1 ((cToLBase i0 d0 L0).1 + 1) :: (cToLBase i0 d0 L0).2) (o + 2) Rs' := by
          dsimp only [evalC, prependOnes, encLs, encRs, prependZeros]
          rw [lBody_eq_cToLBase i0 d0 L0]
          dsimp only [lBody, prependOnes, encLs]
          exact tr_C_1000 _ _
        exact stepPlus_trans h1 hstep
      · cases h
    · rcases z with _ | _ | k
      · rcases ih false 0 (.s1 ((cToLBase i0 d0 L0).1 + 1) :: (cToLBase i0 d0 L0).2) (o + 1) h with
          ⟨cfg', hstep, hnone⟩
        refine ⟨cfg', evalC_drainMod3_reach is10 d Ls r1 (.mk 0 o :: Rs') ?_, hnone⟩
        rw [← hq]
        have h1 : (evalC i0 d0 L0 2 (.mk 0 o :: Rs')) [target_tm]⊢⁺
            evalC false 0 (.s1 ((cToLBase i0 d0 L0).1 + 1) :: (cToLBase i0 d0 L0).2) (o + 1) Rs' := by
          dsimp only [evalC, prependOnes, encLs, encRs, prependZeros]
          rw [lBody_eq_cToLBase i0 d0 L0]
          dsimp only [lBody, prependOnes, encLs]
          exact tr_C_1101 _ _
        exact stepPlus_trans h1 hstep
      · cases h
      · cases h

/-- Transition function for `.mF`. -/
def stepF : ℕ → List LBlock → ℕ → List RBlock → SegState
  | d + 1, Ls, r1, Rs => (.mA, d, Ls, r1 + 2, Rs)
  | 0, [], r1, Rs => (.mF, 0, [], r1 + 1, Rs)
  | 0, .s1 c :: Ls', r1, Rs => (.mA, c, Ls', r1 + 3, Rs)
  | 0, .s2 c :: Ls', r1, Rs => (.mA, c, Ls', r1 + 4, Rs)

theorem step_F_sound (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) :
    ValidSeg (stepF d Ls r1 Rs) ∧
      ((evalCfg (.mF, d, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg (stepF d Ls r1 Rs)) := by
  cases d with
  | succ d =>
    refine ⟨by simp [stepF, ValidSeg], ?_⟩
    dsimp only [evalCfg, stepF, prependOnes]
    exact tr_F_1 _ _
  | zero =>
    cases Ls with
    | nil =>
      refine ⟨by simp [stepF, ValidSeg], ?_⟩
      dsimp only [evalCfg, stepF, prependOnes, encLs]
      have hd : ((default : zB) <{{(5 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes r1 (encRs Rs))) =
          (((0 : Fin 2) >> (default : zB)) <{{(5 : Fin 6)}}
            ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes r1 (encRs Rs))) := by
        simp only [zero_cons_default]
      rw [hd]
      exact tr_F_0 _ _
    | cons b Ls' =>
      cases b with
      | s1 c =>
        refine ⟨by simp [stepF, ValidSeg], ?_⟩
        dsimp only [evalCfg, stepF, prependOnes, encLs]
        exact tr_F_01 _ _
      | s2 c =>
        refine ⟨by simp [stepF, ValidSeg], ?_⟩
        dsimp only [evalCfg, stepF, prependOnes, encLs]
        exact tr_F_001 _ _

/-- Peels one leading `0` off `encLs Ls`. -/
def popZeroL : List LBlock → ℕ × List LBlock
  | [] => (0, [])
  | .s1 c :: Ls' => (c + 1, Ls')
  | .s2 c :: Ls' => (0, .s1 c :: Ls')

theorem encLs_eq_zero_cons (Ls : List LBlock) :
    encLs Ls = (0 : Fin 2) >> prependOnes (popZeroL Ls).1 (encLs (popZeroL Ls).2) := by
  cases Ls with
  | nil => simp [encLs, popZeroL, prependOnes, zero_cons_default]
  | cons b Ls' => cases b <;> rfl

/-- Transition function for `.mA` (`r1 ≠ 1` under `ValidSeg`). -/
def stepA : ℕ → List LBlock → ℕ → List RBlock → SegState
  | d + 1, Ls, 0, [] => (.mA, d, Ls, 0, [])
  | d + 1, Ls, 0, .mk z o :: Rs' => (.mA, d, Ls, 0, .mk (z + 1) o :: Rs')
  | d + 1, Ls, 1, Rs => (.mA, d, Ls, 0, Rs)
  | d + 1, Ls, o + 2, Rs => (.mA, d, Ls, 0, .mk 0 o :: Rs)
  | 0, Ls, 0, [] =>
    let p := popZeroL Ls
    (.mC11, p.1, p.2, 0, [])
  | 0, Ls, 0, .mk 0 o :: Rs' =>
    let p := popZeroL Ls
    (.mC11, 0, .s1 p.1 :: p.2, o + 1, Rs')
  | 0, Ls, 0, .mk 1 o :: Rs' =>
    let p := popZeroL Ls
    (.mA, p.1, p.2, o + 5, Rs')
  | 0, Ls, 0, .mk (k + 2) o :: Rs' =>
    let p := popZeroL Ls
    (.mA, p.1, p.2, 3, .mk k o :: Rs')
  | 0, Ls, 1, Rs => (.mC11, 0, Ls, 0, Rs)
  | 0, Ls, o + 2, Rs =>
    let p := popZeroL Ls
    (.mC11, p.1, p.2, o + 2, Rs)

theorem step_A_sound (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) (hr1 : r1 ≠ 1) :
    ValidSeg (stepA d Ls r1 Rs) ∧
      ((evalCfg (.mA, d, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg (stepA d Ls r1 Rs)) := by
  cases d with
  | succ d =>
    rcases r1 with _ | _ | o
    · cases Rs with
      | nil =>
        refine ⟨by simp [stepA, ValidSeg], ?_⟩
        dsimp only [evalCfg, stepA, prependOnes, encRs]
        have h1 := tr_A_1 (prependOnes d (encLs Ls)) default
        simpa only [zero_cons_default] using h1
      | cons b Rs' =>
        rcases b with ⟨z, o⟩
        refine ⟨by simp [stepA, ValidSeg], ?_⟩
        dsimp only [evalCfg, stepA, prependOnes, encRs, prependZeros]
        exact tr_A_1 _ _
    · exact absurd rfl hr1
    · refine ⟨by simp [stepA, ValidSeg], ?_⟩
      dsimp only [evalCfg, stepA, prependOnes, encRs, prependZeros]
      exact tr_A_1 _ _
  | zero =>
    rcases r1 with _ | _ | o
    · cases Rs with
      | nil =>
        refine ⟨by simp [stepA, ValidSeg], ?_⟩
        dsimp only [evalCfg, stepA, prependOnes, encRs]
        rw [encLs_eq_zero_cons Ls]
        exact tr_A_to_C _ _
      | cons b Rs' =>
        rcases b with ⟨z, o⟩
        rcases z with _ | _ | k
        · refine ⟨by simp [stepA, ValidSeg], ?_⟩
          dsimp only [evalCfg, stepA, prependOnes, encLs, encRs, prependZeros]
          rw [encLs_eq_zero_cons Ls]
          exact tr_A_to_C_00 _ _
        · refine ⟨by simp [stepA, ValidSeg], ?_⟩
          dsimp only [evalCfg, stepA, prependOnes, encRs, prependZeros]
          rw [encLs_eq_zero_cons Ls]
          exact tr_A_000 _ _
        · refine ⟨by simp [stepA, ValidSeg], ?_⟩
          dsimp only [evalCfg, stepA, prependOnes, encRs, prependZeros]
          rw [encLs_eq_zero_cons Ls]
          exact tr_A_000 _ _
    · exact absurd rfl hr1
    · refine ⟨by simp [stepA, ValidSeg], ?_⟩
      dsimp only [evalCfg, stepA, prependOnes]
      rw [encLs_eq_zero_cons Ls]
      exact tr_A_to_C _ _

/-- Macro-transition function on `SegState`. -/
def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mC11 => stepCSweep s.2.2.2.2 false s.2.1 s.2.2.1 s.2.2.2.1
  | .mC10 => stepCSweep s.2.2.2.2 true s.2.1 s.2.2.1 s.2.2.2.1
  | .mF => some (stepF s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
  | .mA => some (stepA s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, d, Ls, r1, Rs⟩
  cases m with
  | mC11 => exact step_C_sweep Rs false d Ls r1 s' h
  | mC10 => exact step_C_sweep Rs true d Ls r1 s' h
  | mF =>
    simp only [stepMacro, Option.some.injEq] at h; subst h
    exact step_F_sound d Ls r1 Rs
  | mA =>
    simp only [stepMacro, Option.some.injEq] at h; subst h
    exact step_A_sound d Ls r1 Rs (hv rfl)

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases hsm : stepMacro s with
  | some s' =>
    rcases segmented_step_sound s s' hv hsm with ⟨hv', hstep⟩
    exact ⟨evalCfg s', hstep, Or.inl ⟨s', hv', rfl⟩⟩
  | none =>
    rcases s with ⟨m, d, Ls, r1, Rs⟩
    cases m with
    | mC11 =>
      rcases step_C_halts Rs false d Ls r1 hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mC10 =>
      rcases step_C_halts Rs true d Ls r1 hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mF => simp [stepMacro] at hsm
    | mA => simp [stepMacro] at hsm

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
    ⟨[.mC11, .mC10, .mF, .mA], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, by simp [s₀, ValidSeg], init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LA_1RCHHH_0LD1RD_0RA0RE_0RF1RC_1LF0LA
