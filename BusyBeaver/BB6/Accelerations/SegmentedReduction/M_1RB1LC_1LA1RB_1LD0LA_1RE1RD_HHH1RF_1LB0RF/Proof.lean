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
# Busy Beaver Machine `1RB1LC_1LA1RB_1LD0LA_1RE1RD_---1RF_1LB0RF` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1LC_1LA1RB_1LD0LA_1RE1RD_---1RF_1LB0RF`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LC_1LA1RB_1LD0LA_1RE1RD_HHH1RF_1LB0RF

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LC_1LA1RB_1LD0LA_1RE1RD_---1RF_1LB0RF`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 4, 0 => none
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 5, Stmt.write 0 Dir.right)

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

/-- Four boundary modes of `1RB1LC_1LA1RB_1LD0LA_1RE1RD_---1RF_1LB0RF`. -/
inductive SegMode where
  | mB
  | mA
  | mD
  | mF
deriving DecidableEq, Repr

/-- Left half-tape block `0^{z+1} 1^{o+2}`, forbidding `[0, 0, 1, 0]`. -/
inductive LBlock where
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

/-- Codeword for `LBlock`: `0^(z+1) ++ 1^(o+2)`. -/
def lBlockWord : LBlock → List (Fin 2)
  | .mk z o => lBlockAux z o

/-- Codeword for `RBlock`: `0 :: 1^(c+1)`. -/
def rBlockWord : RBlock → List (Fin 2)
  | .mk c => 0 :: onesWord c

/-- Direct right-folded left block stack encoding. -/
def encLs : List LBlock → zB
  | [] => default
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

theorem prependZeros_cons_right (k : ℕ) (t : zB) :
    prependZeros k ((0 : Fin 2) >> t) = (0 : Fin 2) >> prependZeros k t := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prependZeros, ih]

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
  rcases s with ⟨_, l1, Ls, _, _⟩
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  change (([1] : List (Fin 2)) ^ l1) +> evalSegmentedHalf [.finWord (Ls.map lBlockWord)] = _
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
  | .mB => Lb {{(1 : Fin 6)}}> Rb
  | .mA => Lb <{{(0 : Fin 6)}} Rb
  | .mD => Lb {{(3 : Fin 6)}}> Rb
  | .mF => ((1 : Fin 2) >> (1 : Fin 2) >> Lb) {{(5 : Fin 6)}}> Rb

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
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, r1, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mA =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, r1, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mD =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, r1, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mF =>
    refine ⟨5, .id [1, 1], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, r1, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))

def s₀ : SegState := (.mB, 1, [], 0, [])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalCfg, s₀, prependOnes, encLs, encRs]
  execute

/-- Peels one leading `0` off `encRs Rs`. -/
def popZeroR : List RBlock → ℕ × List RBlock
  | [] => (0, [])
  | .mk c :: Rs' => (c + 1, Rs')

theorem encRs_eq_zero_cons (Rs : List RBlock) :
    encRs Rs = (0 : Fin 2) >> prependOnes (popZeroR Rs).1 (encRs (popZeroR Rs).2) := by
  cases Rs with
  | nil => simp [encRs, popZeroR, prependOnes, zero_cons_default]
  | cons b Rs' =>
    cases b with
    | mk c => rfl

theorem tr_B_1 (l r : zB) :
    (l {{(1 : Fin 6)}}> ((1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> r) := by
  execute

theorem tr_B_0 (l r : zB) :
    (l {{(1 : Fin 6)}}> ((0 : Fin 2) >> r)) [target_tm]⊢⁺
      (l <{{(0 : Fin 6)}} ((1 : Fin 2) >> r)) := by
  execute

theorem tr_B_0default (l : zB) :
    (l {{(1 : Fin 6)}}> (default : zB)) [target_tm]⊢⁺
      (l <{{(0 : Fin 6)}} ((1 : Fin 2) >> (default : zB))) := by
  have hd : (l {{(1 : Fin 6)}}> ((0 : Fin 2) >> (default : zB))) =
      (l {{(1 : Fin 6)}}> (default : zB)) := by
    simp only [zero_cons_default]
  rw [← hd]
  exact tr_B_0 l default

theorem tr_B3_pump (l r : zB) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
      (1 : Fin 2) >> (1 : Fin 2) >> l)
      {{(1 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l)
        {{(1 : Fin 6)}}>
        ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
          (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) := by
  execute

theorem evalB_drain_reach (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock)
    {cfg' : Cfg (Fin 2) (Fin 6)}
    (h_end : (evalCfg (.mB, l1 + r1, Ls, 0, Rs)) [target_tm]⊢⁺ cfg') :
    (evalCfg (.mB, l1, Ls, r1, Rs)) [target_tm]⊢⁺ cfg' := by
  induction r1 generalizing l1 with
  | zero =>
    have h0 : l1 + 0 = l1 := Nat.add_zero l1
    rw [h0] at h_end
    exact h_end
  | succ k ih =>
    have h1 : (evalCfg (.mB, l1, Ls, k + 1, Rs)) [target_tm]⊢⁺
        evalCfg (.mB, l1 + 1, Ls, k, Rs) := by
      dsimp only [evalCfg, prependOnes]
      exact tr_B_1 _ _
    have heq : l1 + 1 + k = l1 + (k + 1) := by omega
    rw [← heq] at h_end
    exact stepPlus_trans h1 (ih (l1 + 1) h_end)

/-- Sweeps consecutive `(.mk 2 0)` blocks from `List LBlock` at `tot = 3` in `.mB` mode. -/
def stepB3Sweep : List LBlock → ℕ → List RBlock → SegState
  | [], c, Rs' => (.mA, 3, [], c + 2, Rs')
  | .mk 0 o :: Ls', c, Rs' => (.mA, 3, .mk 0 o :: Ls', c + 2, Rs')
  | .mk 1 o :: Ls', c, Rs' => (.mA, 3, .mk 1 o :: Ls', c + 2, Rs')
  | .mk 2 0 :: Ls', c, Rs' => stepB3Sweep Ls' (c + 5) Rs'
  | .mk 2 (o + 1) :: Ls', c, Rs' => (.mA, 3, .mk 2 (o + 1) :: Ls', c + 2, Rs')
  | .mk (z + 3) o :: Ls', c, Rs' => (.mA, 3, .mk (z + 3) o :: Ls', c + 2, Rs')

theorem step_B3_sweep (Ls : List LBlock) (c : ℕ) (Rs' : List RBlock) :
    ValidSeg (stepB3Sweep Ls c Rs') ∧
      ((evalCfg (.mB, 3, Ls, 0, .mk c :: Rs')) [target_tm]⊢⁺ evalCfg (stepB3Sweep Ls c Rs')) := by
  induction Ls generalizing c with
  | nil =>
    refine ⟨trivial, ?_⟩
    dsimp only [stepB3Sweep, evalCfg, prependOnes, encRs]
    exact tr_B_0 _ _
  | cons b Ls' ih =>
    rcases b with ⟨z, o⟩
    rcases z with _ | _ | _ | z3
    · refine ⟨trivial, ?_⟩
      dsimp only [stepB3Sweep, evalCfg, prependOnes, encRs]
      exact tr_B_0 _ _
    · refine ⟨trivial, ?_⟩
      dsimp only [stepB3Sweep, evalCfg, prependOnes, encRs]
      exact tr_B_0 _ _
    · rcases o with _ | o1
      · rcases ih (c + 5) with ⟨hv, hstep⟩
        refine ⟨hv, ?_⟩
        dsimp only [stepB3Sweep]
        have hpump : (evalCfg (.mB, 3, .mk 2 0 :: Ls', 0, .mk c :: Rs')) [target_tm]⊢⁺
            evalCfg (.mB, 3, Ls', 0, .mk (c + 5) :: Rs') := by
          dsimp only [evalCfg, prependOnes, encLs, prependZeros, encRs]
          exact tr_B3_pump _ _
        exact stepPlus_trans hpump hstep
      · refine ⟨trivial, ?_⟩
        dsimp only [stepB3Sweep, evalCfg, prependOnes, encRs]
        exact tr_B_0 _ _
    · refine ⟨trivial, ?_⟩
      dsimp only [stepB3Sweep, evalCfg, prependOnes, encRs]
      exact tr_B_0 _ _

/-- Rightward `.mB` transition with `List LBlock` compaction at `l1 + r1 = 3`. -/
def stepB (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) : SegState :=
  let tot := l1 + r1
  match Rs with
  | [] => (.mA, tot, Ls, 1, [])
  | .mk c :: Rs' =>
    if tot = 3 then stepB3Sweep Ls c Rs'
    else (.mA, tot, Ls, c + 2, Rs')

theorem step_B_sound (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) :
    ValidSeg (stepB l1 Ls r1 Rs) ∧
      ((evalCfg (.mB, l1, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg (stepB l1 Ls r1 Rs)) := by
  dsimp only [stepB]
  cases Rs with
  | nil =>
    refine ⟨trivial, evalB_drain_reach l1 Ls r1 [] ?_⟩
    dsimp only [evalCfg, prependOnes, encRs]
    exact tr_B_0default _
  | cons b Rs' =>
    rcases b with ⟨c⟩
    by_cases htot : l1 + r1 = 3
    · simp only [htot, ↓reduceIte]
      rcases step_B3_sweep Ls c Rs' with ⟨hv, hsweep⟩
      refine ⟨hv, evalB_drain_reach l1 Ls r1 (.mk c :: Rs') ?_⟩
      rw [htot]
      exact hsweep
    · simp only [htot, ↓reduceIte]
      refine ⟨trivial, evalB_drain_reach l1 Ls r1 (.mk c :: Rs') ?_⟩
      dsimp only [evalCfg, prependOnes, encRs]
      exact tr_B_0 _ _

theorem tr_A_11 (l r : zB) :
    (((1 : Fin 2) >> (1 : Fin 2) >> l) <{{(0 : Fin 6)}} r) [target_tm]⊢⁺
      (l <{{(0 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> r)) := by
  execute

theorem tr_A_0default (r : zB) :
    ((default : zB) <{{(0 : Fin 6)}} r) [target_tm]⊢⁺
      (((1 : Fin 2) >> (default : zB)) {{(1 : Fin 6)}}> r) := by
  execute

theorem tr_A_0cons (l r : zB) :
    (((0 : Fin 2) >> l) <{{(0 : Fin 6)}} r) [target_tm]⊢⁺
      (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> r) := by
  execute

theorem tr_A_10default (r : zB) :
    (((1 : Fin 2) >> (default : zB)) <{{(0 : Fin 6)}} r) [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> (default : zB)) {{(5 : Fin 6)}}> ((1 : Fin 2) >> r)) := by
  execute

theorem tr_A_101 (l r : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{(0 : Fin 6)}} r) [target_tm]⊢⁺
      (l {{(3 : Fin 6)}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) := by
  execute

theorem tr_A_100 (l r : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l) <{{(0 : Fin 6)}} r) [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> l) {{(5 : Fin 6)}}> ((1 : Fin 2) >> r)) := by
  execute

theorem step_A_11_step (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) :
    (evalCfg (.mA, l1 + 2, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg (.mA, l1, Ls, 0, .mk r1 :: Rs) := by
  dsimp only [evalCfg, prependOnes, encRs]
  exact tr_A_11 _ _

/-- Drains `1^l1` mod `2` in `.mA` mode via `tr_A_11`. -/
def drainA : ℕ → ℕ → List RBlock → Fin 2 × ℕ × List RBlock
  | 0, r1, Rs => (0, r1, Rs)
  | 1, r1, Rs => (1, r1, Rs)
  | l1 + 2, r1, Rs => drainA l1 0 (.mk r1 :: Rs)

theorem evalA_drain_reach (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock)
    {cfg' : Cfg (Fin 2) (Fin 6)}
    (h_end : let q := drainA l1 r1 Rs
      (evalCfg (.mA, q.1.val, Ls, q.2.1, q.2.2)) [target_tm]⊢⁺ cfg') :
    (evalCfg (.mA, l1, Ls, r1, Rs)) [target_tm]⊢⁺ cfg' := by
  induction l1 using Nat.strongRecOn generalizing r1 Rs with
  | ind n ih =>
    rcases n with _ | _ | k
    · exact h_end
    · exact h_end
    · simp only [drainA] at h_end
      exact stepPlus_trans (step_A_11_step k Ls r1 Rs)
        (ih k (by omega) 0 (.mk r1 :: Rs) h_end)

/-- Leftward sweep and turnaround in `.mA` mode. -/
def stepA (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) : SegState :=
  let q := drainA l1 r1 Rs
  match q.1 with
  | ⟨0, _⟩ =>
    match Ls with
    | [] => (.mB, 1, [], q.2.1, q.2.2)
    | .mk 0 o :: Ls' => (.mB, o + 3, Ls', q.2.1, q.2.2)
    | .mk (z + 1) o :: Ls' => (.mB, 1, .mk z o :: Ls', q.2.1, q.2.2)
  | ⟨1, _⟩ =>
    match Ls with
    | [] => (.mF, 0, [], q.2.1 + 1, q.2.2)
    | .mk 0 o :: Ls' => (.mD, o + 1, Ls', q.2.1 + 3, q.2.2)
    | .mk 1 o :: Ls' => (.mF, o + 2, Ls', q.2.1 + 1, q.2.2)
    | .mk (z + 2) o :: Ls' => (.mF, 0, .mk z o :: Ls', q.2.1 + 1, q.2.2)

theorem step_A_sound (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) :
    ValidSeg (stepA l1 Ls r1 Rs) ∧
      ((evalCfg (.mA, l1, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg (stepA l1 Ls r1 Rs)) := by
  dsimp only [stepA]
  set q := drainA l1 r1 Rs with hq
  rcases q with ⟨⟨rem, hrem⟩, r0, R0⟩
  have hrem_cases : rem = 0 ∨ rem = 1 := by omega
  rcases hrem_cases with rfl | rfl
  · cases Ls with
    | nil =>
      refine ⟨trivial, evalA_drain_reach l1 [] r1 Rs ?_⟩
      rw [← hq]; dsimp only [evalCfg, prependOnes, encLs]
      exact tr_A_0default _
    | cons b Ls' =>
      rcases b with ⟨z, o⟩
      cases z with
      | zero =>
        refine ⟨trivial, evalA_drain_reach l1 (.mk 0 o :: Ls') r1 Rs ?_⟩
        rw [← hq]; dsimp only [evalCfg, prependOnes, encLs, prependZeros]
        exact tr_A_0cons _ _
      | succ z' =>
        refine ⟨trivial, evalA_drain_reach l1 (.mk (z' + 1) o :: Ls') r1 Rs ?_⟩
        rw [← hq]; dsimp only [evalCfg, prependOnes, encLs, prependZeros]
        exact tr_A_0cons _ _
  · cases Ls with
    | nil =>
      refine ⟨trivial, evalA_drain_reach l1 [] r1 Rs ?_⟩
      rw [← hq]; dsimp only [evalCfg, prependOnes, encLs]
      exact tr_A_10default _
    | cons b Ls' =>
      rcases b with ⟨z, o⟩
      rcases z with _ | _ | z2
      · refine ⟨trivial, evalA_drain_reach l1 (.mk 0 o :: Ls') r1 Rs ?_⟩
        rw [← hq]; dsimp only [evalCfg, prependOnes, encLs, prependZeros]
        exact tr_A_101 _ _
      · refine ⟨trivial, evalA_drain_reach l1 (.mk 1 o :: Ls') r1 Rs ?_⟩
        rw [← hq]; dsimp only [evalCfg, prependOnes, encLs, prependZeros]
        exact tr_A_100 _ _
      · refine ⟨trivial, evalA_drain_reach l1 (.mk (z2 + 2) o :: Ls') r1 Rs ?_⟩
        rw [← hq]; dsimp only [evalCfg, prependOnes, encLs, prependZeros]
        exact tr_A_100 _ _

theorem tr_D_1 (l r : zB) :
    (l {{(3 : Fin 6)}}> ((1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> l) {{(3 : Fin 6)}}> r) := by
  execute

theorem tr_D_0_halts (l : zB) :
    ∃ cfg', ((l {{(3 : Fin 6)}}> (default : zB)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone :=
  ⟨(((1 : Fin 2) >> l) {{(4 : Fin 6)}}> (default : zB)),
    by execute, by simp [step, target_tm, default_head]⟩

theorem tr_D_01 (l r : zB) :
    (l {{(3 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> l) {{(5 : Fin 6)}}> r) := by
  execute

theorem evalD_drain_reach (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock)
    {cfg' : Cfg (Fin 2) (Fin 6)}
    (h_end : (evalCfg (.mD, l1 + r1, Ls, 0, Rs)) [target_tm]⊢⁺ cfg') :
    (evalCfg (.mD, l1, Ls, r1, Rs)) [target_tm]⊢⁺ cfg' := by
  induction r1 generalizing l1 with
  | zero =>
    have h0 : l1 + 0 = l1 := Nat.add_zero l1
    rw [h0] at h_end
    exact h_end
  | succ k ih =>
    have h1 : (evalCfg (.mD, l1, Ls, k + 1, Rs)) [target_tm]⊢⁺
        evalCfg (.mD, l1 + 1, Ls, k, Rs) := by
      dsimp only [evalCfg, prependOnes]
      exact tr_D_1 _ _
    have heq : l1 + 1 + k = l1 + (k + 1) := by omega
    rw [← heq] at h_end
    exact stepPlus_trans h1 (ih (l1 + 1) h_end)

/-- Rightward `.mD` transition, halting at `(4, 0)` when `Rs = []`. -/
def stepD (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) : Option SegState :=
  match Rs with
  | [] => none
  | .mk c :: Rs' => some (.mF, l1 + r1, Ls, c, Rs')

theorem step_D_sound (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock)
    (s' : SegState) (h : stepD l1 Ls r1 Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mD, l1, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  cases Rs with
  | nil => cases h
  | cons b Rs' =>
    rcases b with ⟨c⟩
    simp only [stepD, Option.some.injEq] at h; subst h
    refine ⟨trivial, evalD_drain_reach l1 Ls r1 (.mk c :: Rs') ?_⟩
    dsimp only [evalCfg, prependOnes, encRs]
    exact tr_D_01 _ _

theorem step_D_halts (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock)
    (h : stepD l1 Ls r1 Rs = none) :
    ∃ cfg', ((evalCfg (.mD, l1, Ls, r1, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  cases Rs with
  | nil =>
    rcases tr_D_0_halts (prependOnes (l1 + r1) (encLs Ls)) with ⟨cfg', hstep, hnone⟩
    refine ⟨cfg', evalD_drain_reach l1 Ls r1 [] ?_, hnone⟩
    dsimp only [evalCfg, prependOnes, encRs]
    exact hstep
  | cons b Rs' =>
    rcases b with ⟨c⟩
    cases h

theorem tr_F_1 (l r : zB) :
    (l {{(5 : Fin 6)}}> ((1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((0 : Fin 2) >> l) {{(5 : Fin 6)}}> r) := by
  execute

theorem tr_F_0_11 (l r : zB) :
    (((1 : Fin 2) >> (1 : Fin 2) >> l) {{(5 : Fin 6)}}> ((0 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> l) {{(1 : Fin 6)}}> ((1 : Fin 2) >> r)) := by
  execute

theorem tr_F_0_0 (l r : zB) :
    (((0 : Fin 2) >> l) {{(5 : Fin 6)}}> ((0 : Fin 2) >> r)) [target_tm]⊢⁺
      (l <{{(0 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> r)) := by
  execute

theorem evalF_drain_reach (r1 : ℕ) (u R : zB) {cfg' : Cfg (Fin 2) (Fin 6)}
    (h_end : ((prependZeros r1 u) {{(5 : Fin 6)}}> R) [target_tm]⊢⁺ cfg') :
    (u {{(5 : Fin 6)}}> prependOnes r1 R) [target_tm]⊢⁺ cfg' := by
  induction r1 generalizing u with
  | zero => exact h_end
  | succ k ih =>
    simp only [prependZeros, ← prependZeros_cons_right] at h_end
    exact stepPlus_trans (tr_F_1 u (prependOnes k R)) (ih ((0 : Fin 2) >> u) h_end)

/-- Zero-writing `.mF` sweep and turnaround. -/
def stepF (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) : SegState :=
  let p := popZeroR Rs
  match r1 with
  | 0 => (.mB, l1 + 2, Ls, p.1 + 1, p.2)
  | 1 => (.mA, l1 + 2, Ls, p.1 + 2, p.2)
  | z' + 2 => (.mA, 0, .mk z' l1 :: Ls, p.1 + 2, p.2)

theorem step_F_sound (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) :
    ValidSeg (stepF l1 Ls r1 Rs) ∧
      ((evalCfg (.mF, l1, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg (stepF l1 Ls r1 Rs)) := by
  dsimp only [stepF]
  rcases r1 with _ | _ | z'
  · refine ⟨trivial, ?_⟩
    dsimp only [evalCfg]
    refine evalF_drain_reach 0 _ _ ?_
    dsimp only [prependZeros, prependOnes]
    rw [encRs_eq_zero_cons Rs]
    exact tr_F_0_11 _ _
  · refine ⟨trivial, ?_⟩
    dsimp only [evalCfg]
    refine evalF_drain_reach 1 _ _ ?_
    dsimp only [prependZeros, prependOnes]
    rw [encRs_eq_zero_cons Rs]
    exact tr_F_0_0 _ _
  · refine ⟨trivial, ?_⟩
    dsimp only [evalCfg]
    refine evalF_drain_reach (z' + 2) _ _ ?_
    dsimp only [prependZeros, prependOnes, encLs]
    rw [encRs_eq_zero_cons Rs]
    exact tr_F_0_0 _ _

/-- Macro-transition function on `SegState`. -/
def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mB => some (stepB s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
  | .mA => some (stepA s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
  | .mD => stepD s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
  | .mF => some (stepF s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)

theorem segmented_step_sound (s s' : SegState) (_ : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, l1, Ls, r1, Rs⟩
  cases m with
  | mB =>
    simp only [stepMacro, Option.some.injEq] at h; subst h
    exact step_B_sound l1 Ls r1 Rs
  | mA =>
    simp only [stepMacro, Option.some.injEq] at h; subst h
    exact step_A_sound l1 Ls r1 Rs
  | mD =>
    exact step_D_sound l1 Ls r1 Rs s' h
  | mF =>
    simp only [stepMacro, Option.some.injEq] at h; subst h
    exact step_F_sound l1 Ls r1 Rs

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases hsm : stepMacro s with
  | some s' =>
    rcases segmented_step_sound s s' hv hsm with ⟨hv', hstep⟩
    exact ⟨evalCfg s', hstep, Or.inl ⟨s', hv', rfl⟩⟩
  | none =>
    rcases s with ⟨m, l1, Ls, r1, Rs⟩
    cases m with
    | mB => simp [stepMacro] at hsm
    | mA => simp [stepMacro] at hsm
    | mD =>
      rcases step_D_halts l1 Ls r1 Rs hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mF => simp [stepMacro] at hsm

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
    ⟨[.mB, .mA, .mD, .mF], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1LC_1LA1RB_1LD0LA_1RE1RD_HHH1RF_1LB0RF
