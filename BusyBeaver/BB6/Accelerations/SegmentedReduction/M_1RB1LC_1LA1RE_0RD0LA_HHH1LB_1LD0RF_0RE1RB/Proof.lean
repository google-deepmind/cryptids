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
# Busy Beaver Machine `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LC_1LA1RE_0RD0LA_HHH1LB_1LD0RF_0RE1RB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 0 => none
  | 3, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 4, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 1, Stmt.write 1 Dir.right)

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

/-- Two boundary modes of `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB`. -/
inductive SegMode where
  | mB
  | mC
deriving DecidableEq, Repr

/-- Left half-tape block `[0, 1]` or `0^{z+1} 1^{o+2}`, forbidding `[0, 0, 1, 0]`. -/
inductive LBlock where
  | s01
  | mk (z o : ℕ)
deriving DecidableEq, Repr

/-- Right half-tape block `0 1^{c+1}`, forbidding `[0, 0, 1]`. -/
inductive RBlock where
  | mk (c : ℕ)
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

/-- Run of `o + 2` ones as a finite list. -/
def lOnesWord : ℕ → List (Fin 2)
  | 0 => [1, 1]
  | o + 1 => 1 :: lOnesWord o

/-- Curried helper for `lBlockWord` recursing on `z : ℕ`. -/
def lBlockAux : ℕ → ℕ → List (Fin 2)
  | 0, o => 0 :: lOnesWord o
  | z + 1, o => 0 :: lBlockAux z o

/-- Codeword for `LBlock`: `[0, 1]` or `0^(z+1) ++ 1^(o+2)`. -/
def lBlockWord : LBlock → List (Fin 2)
  | .s01 => [0, 1]
  | .mk z o => lBlockAux z o

/-- Codeword for `RBlock`: `0 :: 1^(c+1)`. -/
def rBlockWord : RBlock → List (Fin 2)
  | .mk c => 0 :: onesWord c

/-- Direct right-folded left block stack encoding. -/
def encLs : List LBlock → zB
  | [] => default
  | .s01 :: Ls => (0 : Fin 2) >> (1 : Fin 2) >> encLs Ls
  | .mk z o :: Ls =>
    (0 : Fin 2) >> prependZeros z ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encLs Ls))

/-- Direct right-folded right block stack encoding. -/
def encRs : List RBlock → zB
  | [] => default
  | .mk c :: Rs => (0 : Fin 2) >> (1 : Fin 2) >> prependOnes c (encRs Rs)

abbrev SegState := SegMode × ℕ × List LBlock × ℕ × List RBlock

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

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

theorem lOnesWord_append (o : ℕ) (t : zB) :
    lOnesWord o +> t = (1 : Fin 2) >> (1 : Fin 2) >> prependOnes o t := by
  induction o with
  | zero => rfl
  | succ o ih =>
    simp only [lOnesWord, ListBlank.append_cons]
    change (1 : Fin 2) >> (lOnesWord o +> t) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> prependOnes o t
    rw [ih]

theorem lBlockAux_append (z o : ℕ) (t : zB) :
    lBlockAux z o +> t =
      (0 : Fin 2) >> prependZeros z ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o t) := by
  induction z with
  | zero =>
    simp only [lBlockAux, prependZeros, ListBlank.append_cons]
    change (0 : Fin 2) >> (lOnesWord o +> t) = _
    rw [lOnesWord_append]
  | succ z ih =>
    simp only [lBlockAux, prependZeros, ListBlank.append_cons]
    change (0 : Fin 2) >> (lBlockAux z o +> t) = _
    rw [ih]

theorem lBlockWord_append (b : LBlock) (Ls : List LBlock) :
    lBlockWord b +> encLs Ls = encLs (b :: Ls) := by
  cases b with
  | s01 => rfl
  | mk z o => exact lBlockAux_append z o (encLs Ls)

theorem rBlockWord_append (b : RBlock) (Rs : List RBlock) :
    rBlockWord b +> encRs Rs = encRs (b :: Rs) := by
  cases b with
  | mk c =>
    simp only [rBlockWord, encRs, ListBlank.append_cons]
    change (0 : Fin 2) >> (onesWord c +> encRs Rs) = _
    rw [onesWord_append]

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

theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  revert x; decide

theorem noFactor_0010_prependOnes (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [0, 0, 1, 0] t) :
    WordRunStack.NoFactor [0, 0, 1, 0] (prependOnes k t) := by
  induction k with
  | zero => exact ht
  | succ j ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1, 0] 1 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_0010_cons_zero (u : zB)
    (hu01 : u.nth 0 = 0 → u.nth 1 = 1 → u.nth 2 = 1)
    (hu : WordRunStack.NoFactor [0, 0, 1, 0] u) :
    WordRunStack.NoFactor [0, 0, 1, 0] ((0 : Fin 2) >> u) := by
  rcases fin2_cases (u.nth 0) with h0 | h1
  · rcases fin2_cases (u.nth 1) with h10 | h11
    · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1, 0] 0 u hu 2 (by decide)
        (by rw [WordRunStack.nth_cons_succ, h10]; decide)
    · have h21 := hu01 h0 h11
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1, 0] 0 u hu 3 (by decide)
        (by rw [WordRunStack.nth_cons_succ, h21]; decide)
  · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1, 0] 0 u hu 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, h1]; decide)

theorem noFactor_0010_prependZeros (z : ℕ) (t : zB)
    (ht1 : t.nth 0 = 1 → t.nth 1 = 1)
    (ht01 : t.nth 0 = 0 → t.nth 1 = 1 → t.nth 2 = 1)
    (ht : WordRunStack.NoFactor [0, 0, 1, 0] t) :
    ((prependZeros z t).nth 0 = 1 → (prependZeros z t).nth 1 = 1) ∧
      ((prependZeros z t).nth 0 = 0 → (prependZeros z t).nth 1 = 1 → (prependZeros z t).nth 2 = 1) ∧
      WordRunStack.NoFactor [0, 0, 1, 0] (prependZeros z t) := by
  induction z with
  | zero => exact ⟨ht1, ht01, ht⟩
  | succ z ih =>
    refine ⟨(fun h => by rw [prependZeros, WordRunStack.nth_cons_zero] at h; cases h),
      (fun _ h1 => by
        rw [prependZeros, WordRunStack.nth_cons_one] at h1
        rw [prependZeros, WordRunStack.nth_cons_succ]
        exact ih.1 h1),
      noFactor_0010_cons_zero (prependZeros z t) ih.2.1 ih.2.2⟩

theorem noFactor_0010_encLs :
    ∀ Ls : List LBlock, WordRunStack.NoFactor [0, 0, 1, 0] (encLs Ls)
  | [] => WordRunStack.noFactor_default [0, 0, 1, 0] 2 (by decide) (by decide)
  | .s01 :: rest => by
    have ih := noFactor_0010_encLs rest
    have h1 : WordRunStack.NoFactor [0, 0, 1, 0] ((1 : Fin 2) >> encLs rest) :=
      noFactor_0010_prependOnes 1 (encLs rest) ih
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1, 0] 0 _ h1 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  | .mk z o :: rest => by
    have ih := noFactor_0010_encLs rest
    have h11 : WordRunStack.NoFactor [0, 0, 1, 0]
        ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encLs rest)) :=
      noFactor_0010_prependOnes (o + 2) (encLs rest) ih
    have ht1 : ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encLs rest)).nth 0 = 1 →
        ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encLs rest)).nth 1 = 1 :=
      fun _ => by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]
    have ht01 : ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encLs rest)).nth 0 = 0 →
        ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encLs rest)).nth 1 = 1 →
        ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encLs rest)).nth 2 = 1 :=
      fun h0 => by rw [WordRunStack.nth_cons_zero] at h0; cases h0
    have hz := noFactor_0010_prependZeros z _ ht1 ht01 h11
    exact noFactor_0010_cons_zero _ hz.2.1 hz.2.2

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 1, 0]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_0010_prependOnes s.2.1 _ (noFactor_0010_encLs s.2.2.1))

theorem noFactor_001_prependOnes (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] (prependOnes k t) := by
  induction k with
  | zero => exact ht
  | succ j ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] 1 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_encRs :
    ∀ Rs : List RBlock, WordRunStack.NoFactor [0, 0, 1] (encRs Rs)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | .mk c :: rest => by
    have ih := noFactor_001_encRs rest
    have h1 : WordRunStack.NoFactor [0, 0, 1] ((1 : Fin 2) >> prependOnes c (encRs rest)) :=
      noFactor_001_prependOnes (c + 1) (encRs rest) ih
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] 0 _ h1 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_001_prependOnes s.2.2.2.1 _ (noFactor_001_encRs s.2.2.2.2))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Evaluates a segmented state into a concrete machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := prependOnes s.2.1 (encLs s.2.2.1)
  let Rb := prependOnes s.2.2.2.1 (encRs s.2.2.2.2)
  match s.1 with
  | .mB => ((1 : Fin 2) >> Lb) {{(1 : Fin 6)}}> Rb
  | .mC => Lb <{{(2 : Fin 6)}} ((1 : Fin 2) >> Rb)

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
  | mB =>
    refine ⟨1, .id [1], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, d, Ls, r1, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mC =>
    refine ⟨2, .id [], .id [1], by decide, by decide, ?_⟩
    rintro ⟨_, d, Ls, r1, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))

def s₀ : SegState := (.mB, 0, [], 0, [])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalCfg, s₀, prependOnes, encLs, encRs]
  execute

/-- Encodes `(0 : Fin 2) >> (1 : Fin 2) >> prependOnes d (encLs Ls)` as `encLs (push01L d Ls)`. -/
def push01L : ℕ → List LBlock → List LBlock
  | 0, Ls => .s01 :: Ls
  | d + 1, Ls => .mk 0 d :: Ls

theorem encLs_push01L (d : ℕ) (Ls : List LBlock) :
    encLs (push01L d Ls) = (0 : Fin 2) >> (1 : Fin 2) >> prependOnes d (encLs Ls) := by
  cases d <;> rfl

/-- Peels one leading `0` off `encLs Ls`. -/
def popZeroL : List LBlock → ℕ × List LBlock
  | [] => (0, [])
  | .s01 :: Ls' => (1, Ls')
  | .mk 0 o :: Ls' => (o + 2, Ls')
  | .mk (z + 1) o :: Ls' => (0, .mk z o :: Ls')

theorem encLs_eq_zero_cons (Ls : List LBlock) :
    encLs Ls = (0 : Fin 2) >> prependOnes (popZeroL Ls).1 (encLs (popZeroL Ls).2) := by
  cases Ls with
  | nil => simp [encLs, popZeroL, prependOnes, zero_cons_default]
  | cons b Ls' =>
    cases b with
    | s01 => rfl
    | mk z o => cases z <;> rfl

theorem tr_B_111 (l r : zB) :
    (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r))
      [target_tm]⊢⁺
      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{(1 : Fin 6)}}> r) := by
  execute

theorem tr_B_0 (l r : zB) :
    (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> ((0 : Fin 2) >> r)) [target_tm]⊢⁺
      (l <{{(2 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> r)) := by
  execute

theorem tr_B_0default (l : zB) :
    (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> (default : zB)) [target_tm]⊢⁺
      (l <{{(2 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : zB))) := by
  have hd : (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> ((0 : Fin 2) >> (default : zB))) =
      (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> (default : zB)) := by
    simp only [zero_cons_default]
  rw [← hd]
  exact tr_B_0 l default

theorem tr_B_10 (l r : zB) :
    (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> ((1 : Fin 2) >> (0 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) {{(1 : Fin 6)}}> r) := by
  execute

theorem tr_B_10default (l : zB) :
    (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> ((1 : Fin 2) >> (default : zB))) [target_tm]⊢⁺
      (((0 : Fin 2) >> (1 : Fin 2) >> l) <{{(2 : Fin 6)}}
        ((1 : Fin 2) >> (1 : Fin 2) >> (default : zB))) := by
  execute

theorem tr_B_110_halts (l : zB) :
    ∃ cfg', ((((1 : Fin 2) >> l) {{(1 : Fin 6)}}>
        ((1 : Fin 2) >> (1 : Fin 2) >> (default : zB))) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone :=
  ⟨(((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l)
      <{{(3 : Fin 6)}} ((1 : Fin 2) >> (default : zB))),
    by execute, by simp [step, target_tm, Turing.ListBlank.head_cons]⟩

theorem tr_B_1101 (l r : zB) :
    (((1 : Fin 2) >> l) {{(1 : Fin 6)}}>
        ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l)
        {{(4 : Fin 6)}}> ((1 : Fin 2) >> r)) := by
  execute

theorem tr_EF_10_halts (l : zB) :
    ∃ cfg', (((((0 : Fin 2) >> l) {{(4 : Fin 6)}}> ((1 : Fin 2) >> (default : zB)))
        [target_tm]⊢⁺ cfg')) ∧
      (step target_tm cfg').isNone :=
  ⟨(((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l)
      <{{(3 : Fin 6)}} ((1 : Fin 2) >> (default : zB))),
    by execute, by simp [step, target_tm, Turing.ListBlank.head_cons]⟩

theorem tr_EF_11 (l r : zB) :
    (l {{(4 : Fin 6)}}> ((1 : Fin 2) >> (1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (0 : Fin 2) >> l) {{(1 : Fin 6)}}> r) := by
  execute

theorem tr_EF_101 (l r : zB) :
    (l {{(4 : Fin 6)}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (0 : Fin 2) >> l) {{(4 : Fin 6)}}> ((1 : Fin 2) >> r)) := by
  execute

theorem tr_C_11 (l r : zB) :
    (((1 : Fin 2) >> (1 : Fin 2) >> l) <{{(2 : Fin 6)}} ((1 : Fin 2) >> r)) [target_tm]⊢⁺
      (l <{{(2 : Fin 6)}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) := by
  execute

theorem tr_C_10 (l r : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> l) <{{(2 : Fin 6)}} ((1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> r)) := by
  execute

theorem tr_C_01 (l r : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> l) <{{(2 : Fin 6)}} ((1 : Fin 2) >> r)) [target_tm]⊢⁺
      (l <{{(2 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) := by
  execute

theorem tr_C_00 (l r : zB) :
    (((0 : Fin 2) >> (0 : Fin 2) >> l) <{{(2 : Fin 6)}} ((1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> ((1 : Fin 2) >> (1 : Fin 2) >> r)) := by
  execute

/-- Intermediate `E`-sweep configuration `(encLs (.mk z o :: Ls)) {{4}}> (1 >> 1^c >> encRs Rs)`. -/
def evalEF (z o : ℕ) (Ls : List LBlock) (c : ℕ) (Rs : List RBlock) : Cfg (Fin 2) (Fin 6) :=
  (encLs (.mk z o :: Ls)) {{(4 : Fin 6)}}> ((1 : Fin 2) >> prependOnes c (encRs Rs))

/-- Auxiliary `E-F` sweep across `(.mk 0)*` blocks of `List RBlock`. -/
def stepEF : List RBlock → ℕ → ℕ → List LBlock → ℕ → Option SegState
  | [], z, o, Ls, 0 => none
  | [], z, o, Ls, c + 1 => some (.mB, 0, .mk (z + 1) o :: Ls, c, [])
  | .mk c' :: Rs', z, o, Ls, 0 => stepEF Rs' (z + 2) o Ls c'
  | .mk c' :: Rs', z, o, Ls, c + 1 => some (.mB, 0, .mk (z + 1) o :: Ls, c, .mk c' :: Rs')

theorem step_EF_sweep (Rs : List RBlock) (z o : ℕ) (Ls : List LBlock) (c : ℕ)
    (s' : SegState) (h : stepEF Rs z o Ls c = some s') :
    (evalEF z o Ls c Rs) [target_tm]⊢⁺ evalCfg s' := by
  induction Rs generalizing z c with
  | nil =>
    cases c with
    | zero => cases h
    | succ k =>
      simp only [stepEF, Option.some.injEq] at h; subst h
      dsimp only [evalEF, evalCfg, prependOnes, encLs, prependZeros, encRs]
      exact tr_EF_11 _ _
  | cons b Rs' ih =>
    rcases b with ⟨c'⟩
    cases c with
    | zero =>
      dsimp only [stepEF] at h
      have h1 : (evalEF z o Ls 0 (.mk c' :: Rs')) [target_tm]⊢⁺ evalEF (z + 2) o Ls c' Rs' := by
        dsimp only [evalEF, prependOnes, encLs, prependZeros, encRs]
        exact tr_EF_101 _ _
      exact stepPlus_trans h1 (ih (z + 2) c' h)
    | succ k =>
      simp only [stepEF, Option.some.injEq] at h; subst h
      dsimp only [evalEF, evalCfg, prependOnes, encLs, prependZeros]
      exact tr_EF_11 _ _

theorem step_EF_halts (Rs : List RBlock) (z o : ℕ) (Ls : List LBlock) (c : ℕ)
    (h : stepEF Rs z o Ls c = none) :
    ∃ cfg', ((evalEF z o Ls c Rs) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  induction Rs generalizing z c with
  | nil =>
    cases c with
    | zero =>
      dsimp only [evalEF, prependOnes, encLs, encRs]
      exact tr_EF_10_halts _
    | succ k => cases h
  | cons b Rs' ih =>
    rcases b with ⟨c'⟩
    cases c with
    | zero =>
      dsimp only [stepEF] at h
      rcases ih (z + 2) c' h with ⟨cfg', hstep, hnone⟩
      have h1 : (evalEF z o Ls 0 (.mk c' :: Rs')) [target_tm]⊢⁺ evalEF (z + 2) o Ls c' Rs' := by
        dsimp only [evalEF, prependOnes, encLs, prependZeros, encRs]
        exact tr_EF_101 _ _
      exact ⟨cfg', stepPlus_trans h1 hstep, hnone⟩
    | succ k => cases h

theorem step_B_111_step (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) :
    (evalCfg (.mB, d, Ls, r1 + 3, Rs)) [target_tm]⊢⁺ evalCfg (.mB, 0, .mk 0 d :: Ls, r1, Rs) := by
  dsimp only [evalCfg, prependOnes, encLs, prependZeros]
  exact tr_B_111 _ _

/-- Drains `1^r1` mod `3` in `.mB` mode via `tr_B_111`. -/
def drainB (d : ℕ) (Ls : List LBlock) : ℕ → ℕ × List LBlock × Fin 3
  | 0 => (d, Ls, 0)
  | 1 => (d, Ls, 1)
  | 2 => (d, Ls, 2)
  | r1 + 3 => drainB 0 (.mk 0 d :: Ls) r1

theorem evalB_drainB_reach (d : ℕ) (Ls : List LBlock) (r1 : ℕ)
    (Rs : List RBlock) {cfg' : Cfg (Fin 2) (Fin 6)}
    (h_end : let q := drainB d Ls r1
      (evalCfg (.mB, q.1, q.2.1, q.2.2.val, Rs)) [target_tm]⊢⁺ cfg') :
    (evalCfg (.mB, d, Ls, r1, Rs)) [target_tm]⊢⁺ cfg' := by
  induction r1 using Nat.strongRecOn generalizing d Ls with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · exact h_end
    · exact h_end
    · exact h_end
    · simp only [drainB] at h_end
      exact stepPlus_trans (step_B_111_step d Ls k Rs)
        (ih k (by omega) 0 (.mk 0 d :: Ls) h_end)

/-- Full-stack rightward sweep across `List RBlock` in `.mB` mode. -/
def stepBSweep : List RBlock → ℕ → List LBlock → ℕ → Option SegState
  | [], d, Ls, r1 =>
    let q := drainB d Ls r1
    match q.2.2 with
    | ⟨0, _⟩ => some (.mC, q.1, q.2.1, 1, [])
    | ⟨1, _⟩ => some (.mC, 0, push01L q.1 q.2.1, 1, [])
    | ⟨2, _⟩ => none
  | .mk c :: Rs', d, Ls, r1 =>
    let q := drainB d Ls r1
    match q.2.2 with
    | ⟨0, _⟩ => some (.mC, q.1, q.2.1, c + 2, Rs')
    | ⟨1, _⟩ => stepBSweep Rs' 0 (push01L q.1 q.2.1) (c + 1)
    | ⟨2, _⟩ => stepEF Rs' 1 q.1 q.2.1 c

theorem step_B_sweep (Rs : List RBlock) (d : ℕ) (Ls : List LBlock) (r1 : ℕ)
    (s' : SegState) (h : stepBSweep Rs d Ls r1 = some s') :
    ValidSeg s' ∧ ((evalCfg (.mB, d, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  induction Rs generalizing d Ls r1 with
  | nil =>
    dsimp only [stepBSweep] at h
    set q := drainB d Ls r1 with hq
    rcases q with ⟨d0, L0, ⟨rem, hrem⟩⟩
    have hrem_cases : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
    rcases hrem_cases with rfl | rfl | rfl
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨trivial, evalB_drainB_reach d Ls r1 [] ?_⟩
      rw [← hq]; dsimp only [evalCfg, prependOnes, encRs]
      exact tr_B_0default _
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨trivial, evalB_drainB_reach d Ls r1 [] ?_⟩
      rw [← hq]; dsimp only [evalCfg, prependOnes, encRs]
      rw [encLs_push01L]
      exact tr_B_10default _
    · cases h
  | cons b Rs' ih =>
    rcases b with ⟨c⟩
    dsimp only [stepBSweep] at h
    set q := drainB d Ls r1 with hq
    rcases q with ⟨d0, L0, ⟨rem, hrem⟩⟩
    have hrem_cases : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
    rcases hrem_cases with rfl | rfl | rfl
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨trivial, evalB_drainB_reach d Ls r1 (.mk c :: Rs') ?_⟩
      rw [← hq]; dsimp only [evalCfg, prependOnes, encRs]
      exact tr_B_0 _ _
    · rcases ih 0 (push01L d0 L0) (c + 1) h with ⟨hv', hstep⟩
      refine ⟨hv', evalB_drainB_reach d Ls r1 (.mk c :: Rs') ?_⟩
      rw [← hq]
      have h1 : (evalCfg (.mB, d0, L0, 1, .mk c :: Rs')) [target_tm]⊢⁺
          evalCfg (.mB, 0, push01L d0 L0, c + 1, Rs') := by
        dsimp only [evalCfg, prependOnes, encRs]
        rw [encLs_push01L]
        exact tr_B_10 _ _
      exact stepPlus_trans h1 hstep
    · have hef := step_EF_sweep Rs' 1 d0 L0 c s' h
      refine ⟨trivial, evalB_drainB_reach d Ls r1 (.mk c :: Rs') ?_⟩
      rw [← hq]
      have h1 : (evalCfg (.mB, d0, L0, 2, .mk c :: Rs')) [target_tm]⊢⁺
          evalEF 1 d0 L0 c Rs' := by
        dsimp only [evalCfg, evalEF, prependOnes, encLs, prependZeros, encRs]
        exact tr_B_1101 _ _
      exact stepPlus_trans h1 hef

theorem step_B_halts (Rs : List RBlock) (d : ℕ) (Ls : List LBlock) (r1 : ℕ)
    (h : stepBSweep Rs d Ls r1 = none) :
    ∃ cfg', ((evalCfg (.mB, d, Ls, r1, Rs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  induction Rs generalizing d Ls r1 with
  | nil =>
    dsimp only [stepBSweep] at h
    set q := drainB d Ls r1 with hq
    rcases q with ⟨d0, L0, ⟨rem, hrem⟩⟩
    have hrem_cases : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
    rcases hrem_cases with rfl | rfl | rfl
    · cases h
    · cases h
    · rcases tr_B_110_halts (prependOnes d0 (encLs L0)) with ⟨cfg', hstep, hnone⟩
      refine ⟨cfg', evalB_drainB_reach d Ls r1 [] ?_, hnone⟩
      rw [← hq]; dsimp only [evalCfg, prependOnes, encRs]
      exact hstep
  | cons b Rs' ih =>
    rcases b with ⟨c⟩
    dsimp only [stepBSweep] at h
    set q := drainB d Ls r1 with hq
    rcases q with ⟨d0, L0, ⟨rem, hrem⟩⟩
    have hrem_cases : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
    rcases hrem_cases with rfl | rfl | rfl
    · cases h
    · rcases ih 0 (push01L d0 L0) (c + 1) h with ⟨cfg', hstep, hnone⟩
      refine ⟨cfg', evalB_drainB_reach d Ls r1 (.mk c :: Rs') ?_, hnone⟩
      rw [← hq]
      have h1 : (evalCfg (.mB, d0, L0, 1, .mk c :: Rs')) [target_tm]⊢⁺
          evalCfg (.mB, 0, push01L d0 L0, c + 1, Rs') := by
        dsimp only [evalCfg, prependOnes, encRs]
        rw [encLs_push01L]
        exact tr_B_10 _ _
      exact stepPlus_trans h1 hstep
    · rcases step_EF_halts Rs' 1 d0 L0 c h with ⟨cfg', hstep, hnone⟩
      refine ⟨cfg', evalB_drainB_reach d Ls r1 (.mk c :: Rs') ?_, hnone⟩
      rw [← hq]
      have h1 : (evalCfg (.mB, d0, L0, 2, .mk c :: Rs')) [target_tm]⊢⁺
          evalEF 1 d0 L0 c Rs' := by
        dsimp only [evalCfg, evalEF, prependOnes, encLs, prependZeros, encRs]
        exact tr_B_1101 _ _
      exact stepPlus_trans h1 hstep

theorem step_C_11_step (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) :
    (evalCfg (.mC, d + 2, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg (.mC, d, Ls, 0, .mk r1 :: Rs) := by
  dsimp only [evalCfg, prependOnes, encRs]
  exact tr_C_11 _ _

/-- Drains `1^d` mod `2` in `.mC` mode via `tr_C_11`. -/
def drainC : ℕ → ℕ → List RBlock → Fin 2 × ℕ × List RBlock
  | 0, r1, Rs => (0, r1, Rs)
  | 1, r1, Rs => (1, r1, Rs)
  | d + 2, r1, Rs => drainC d 0 (.mk r1 :: Rs)

theorem evalC_drainC_reach (d : ℕ) (Ls : List LBlock) (r1 : ℕ)
    (Rs : List RBlock) {cfg' : Cfg (Fin 2) (Fin 6)}
    (h_end : let q := drainC d r1 Rs
      (evalCfg (.mC, q.1.val, Ls, q.2.1, q.2.2)) [target_tm]⊢⁺ cfg') :
    (evalCfg (.mC, d, Ls, r1, Rs)) [target_tm]⊢⁺ cfg' := by
  induction d using Nat.strongRecOn generalizing r1 Rs with
  | ind n ih =>
    rcases n with _ | _ | k
    · exact h_end
    · exact h_end
    · simp only [drainC] at h_end
      exact stepPlus_trans (step_C_11_step k Ls r1 Rs)
        (ih k (by omega) 0 (.mk r1 :: Rs) h_end)

/-- Leftward sweep and turnaround in `.mC` mode. -/
def stepC (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) : SegState :=
  let q := drainC d r1 Rs
  let p := popZeroL Ls
  match q.1 with
  | ⟨1, _⟩ => (.mB, p.1, p.2, 0, .mk q.2.1 :: q.2.2)
  | ⟨0, _⟩ =>
    match p.1 with
    | k + 1 => (.mC, k, p.2, q.2.1 + 2, q.2.2)
    | 0 =>
      let p2 := popZeroL p.2
      (.mB, p2.1, p2.2, q.2.1 + 2, q.2.2)

theorem step_C_sound (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) :
    ValidSeg (stepC d Ls r1 Rs) ∧
      ((evalCfg (.mC, d, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg (stepC d Ls r1 Rs)) := by
  dsimp only [stepC]
  set q := drainC d r1 Rs with hq
  rcases q with ⟨⟨rem, hrem⟩, r0, R0⟩
  have hrem_cases : rem = 0 ∨ rem = 1 := by omega
  rcases hrem_cases with rfl | rfl
  · cases hp : (popZeroL Ls).1 with
    | zero =>
      refine ⟨trivial, evalC_drainC_reach d Ls r1 Rs ?_⟩
      rw [← hq]; dsimp only [evalCfg, prependOnes]
      rw [encLs_eq_zero_cons Ls, hp, prependOnes, encLs_eq_zero_cons (popZeroL Ls).2]
      exact tr_C_00 _ _
    | succ k =>
      refine ⟨trivial, evalC_drainC_reach d Ls r1 Rs ?_⟩
      rw [← hq]; dsimp only [evalCfg, prependOnes]
      rw [encLs_eq_zero_cons Ls, hp, prependOnes]
      exact tr_C_01 _ _
  · refine ⟨trivial, evalC_drainC_reach d Ls r1 Rs ?_⟩
    rw [← hq]; dsimp only [evalCfg, prependOnes, encRs]
    rw [encLs_eq_zero_cons Ls]
    exact tr_C_10 _ _

/-- Macro-transition function on `SegState`. -/
def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mB => stepBSweep s.2.2.2.2 s.2.1 s.2.2.1 s.2.2.2.1
  | .mC => some (stepC s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)

theorem segmented_step_sound (s s' : SegState) (_ : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, d, Ls, r1, Rs⟩
  cases m with
  | mB => exact step_B_sweep Rs d Ls r1 s' h
  | mC =>
    simp only [stepMacro, Option.some.injEq] at h; subst h
    exact step_C_sound d Ls r1 Rs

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
    | mB =>
      rcases step_B_halts Rs d Ls r1 hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mC => simp [stepMacro] at hsm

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
    ⟨[.mB, .mC], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1LC_1LA1RE_0RD0LA_HHH1LB_1LD0RF_0RE1RB
