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
# Busy Beaver Machine `1RB1LA_1LA1RC_1RD0RB_1LE1LD_---1LF_1RA0LF` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1LA_1LA1RC_1RD0RB_1LE1LD_---1LF_1RA0LF`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LA_1LA1RC_1RD0RB_1LE1LD_HHH1LF_1RA0LF

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LA_1LA1RC_1RD0RB_1LE1LD_---1LF_1RA0LF`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => none
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 5, Stmt.write 0 Dir.left)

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

/-- Four boundary modes of `1RB1LA_1LA1RC_1RD0RB_1LE1LD_---1LF_1RA0LF`. -/
inductive SegMode where
  | mA
  | mB
  | mD
  | mF
deriving DecidableEq, Repr

/-- Left half-tape block `0 1^{c+1}`, forbidding `[0, 0, 1]`. -/
inductive LBlock where
  | mk (c : ℕ)
deriving DecidableEq, Repr

/-- Right half-tape block `0^{z+1} 1^{o+2}`, forbidding `[0, 0, 1, 0]`. -/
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

/-- Run of `o + 2` ones as a finite list. -/
def rOnesWord : ℕ → List (Fin 2)
  | 0 => [1, 1]
  | o + 1 => 1 :: rOnesWord o

/-- Curried helper for `rBlockWord` recursing on `z : ℕ`. -/
def rBlockAux : ℕ → ℕ → List (Fin 2)
  | 0, o => 0 :: rOnesWord o
  | z + 1, o => 0 :: rBlockAux z o

/-- Codeword for `LBlock`: `0 :: 1^(c+1)`. -/
def lBlockWord : LBlock → List (Fin 2)
  | .mk c => 0 :: onesWord c

/-- Codeword for `RBlock`: `0^(z+1) ++ 1^(o+2)`. -/
def rBlockWord : RBlock → List (Fin 2)
  | .mk z o => rBlockAux z o

/-- Direct right-folded left block stack encoding. -/
def encLs : List LBlock → zB
  | [] => default
  | .mk c :: Ls => (0 : Fin 2) >> (1 : Fin 2) >> prependOnes c (encLs Ls)

/-- Direct right-folded right block stack encoding. -/
def encRs : List RBlock → zB
  | [] => default
  | .mk z o :: Rs =>
    (0 : Fin 2) >> prependZeros z ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encRs Rs))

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

theorem lBlockWord_append (b : LBlock) (Ls : List LBlock) :
    lBlockWord b +> encLs Ls = encLs (b :: Ls) := by
  cases b with
  | mk c =>
    simp only [lBlockWord, encLs, ListBlank.append_cons]
    change (0 : Fin 2) >> (onesWord c +> encLs Ls) = _
    rw [onesWord_append]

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

theorem noFactor_001_prependOnes (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] (prependOnes k t) := by
  induction k with
  | zero => exact ht
  | succ j ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] 1 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_encLs :
    ∀ Ls : List LBlock, WordRunStack.NoFactor [0, 0, 1] (encLs Ls)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | .mk c :: rest => by
    have ih := noFactor_001_encLs rest
    have h1 : WordRunStack.NoFactor [0, 0, 1] ((1 : Fin 2) >> prependOnes c (encLs rest)) :=
      noFactor_001_prependOnes (c + 1) (encLs rest) ih
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] 0 _ h1 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_001_prependOnes s.2.1 _ (noFactor_001_encLs s.2.2.1))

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

theorem noFactor_0010_encRs :
    ∀ Rs : List RBlock, WordRunStack.NoFactor [0, 0, 1, 0] (encRs Rs)
  | [] => WordRunStack.noFactor_default [0, 0, 1, 0] 2 (by decide) (by decide)
  | .mk z o :: rest => by
    have ih := noFactor_0010_encRs rest
    have h11 : WordRunStack.NoFactor [0, 0, 1, 0]
        ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encRs rest)) :=
      noFactor_0010_prependOnes (o + 2) (encRs rest) ih
    have ht1 : ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encRs rest)).nth 0 = 1 →
        ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encRs rest)).nth 1 = 1 :=
      fun _ => by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]
    have ht01 : ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encRs rest)).nth 0 = 0 →
        ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encRs rest)).nth 1 = 1 →
        ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encRs rest)).nth 2 = 1 :=
      fun h0 => by rw [WordRunStack.nth_cons_zero] at h0; cases h0
    have hz := noFactor_0010_prependZeros z _ ht1 ht01 h11
    exact noFactor_0010_cons_zero _ hz.2.1 hz.2.2

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 1, 0]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_0010_prependOnes s.2.2.2.1 _ (noFactor_0010_encRs s.2.2.2.2))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Evaluates a segmented state into a concrete machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := prependOnes s.2.1 (encLs s.2.2.1)
  let Rb := prependOnes s.2.2.2.1 (encRs s.2.2.2.2)
  match s.1 with
  | .mA => Lb <{{(0 : Fin 6)}} Rb
  | .mB => Lb {{(1 : Fin 6)}}> Rb
  | .mD => Lb <{{(3 : Fin 6)}} Rb
  | .mF => Lb <{{(5 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> Rb)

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
  | mA =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, r1, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mB =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, r1, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mD =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, r1, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mF =>
    refine ⟨5, .id [], .id [1, 1], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, r1, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))

def s₀ : SegState := (.mB, 1, [], 0, [])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalCfg, s₀, prependOnes, encLs, encRs]
  execute

/-- Peels one leading `0` off `encLs Ls`. -/
def popZeroL : List LBlock → ℕ × List LBlock
  | [] => (0, [])
  | .mk c :: Ls' => (c + 1, Ls')

theorem encLs_eq_zero_cons (Ls : List LBlock) :
    encLs Ls = (0 : Fin 2) >> prependOnes (popZeroL Ls).1 (encLs (popZeroL Ls).2) := by
  cases Ls with
  | nil => simp [encLs, popZeroL, prependOnes, zero_cons_default]
  | cons b Ls' =>
    cases b with
    | mk c => rfl

theorem tr_A_1 (l r : zB) :
    (((1 : Fin 2) >> l) <{{(0 : Fin 6)}} r) [target_tm]⊢⁺
      (l <{{(0 : Fin 6)}} ((1 : Fin 2) >> r)) := by
  execute

theorem tr_A_0 (l r : zB) :
    (((0 : Fin 2) >> l) <{{(0 : Fin 6)}} r) [target_tm]⊢⁺
      (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> r) := by
  execute

theorem tr_A_0default (r : zB) :
    ((default : zB) <{{(0 : Fin 6)}} r) [target_tm]⊢⁺
      (((1 : Fin 2) >> (default : zB)) {{(1 : Fin 6)}}> r) := by
  execute

theorem tr_A3_pump (l r : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> l) <{{(0 : Fin 6)}}
      ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
        (1 : Fin 2) >> (1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{(0 : Fin 6)}}
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) := by
  execute

theorem evalA_drain_reach (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock)
    {cfg' : Cfg (Fin 2) (Fin 6)}
    (h_end : (evalCfg (.mA, 0, Ls, r1 + l1, Rs)) [target_tm]⊢⁺ cfg') :
    (evalCfg (.mA, l1, Ls, r1, Rs)) [target_tm]⊢⁺ cfg' := by
  induction l1 generalizing r1 with
  | zero =>
    have h0 : r1 + 0 = r1 := Nat.add_zero r1
    rw [h0] at h_end
    exact h_end
  | succ k ih =>
    have h1 : (evalCfg (.mA, k + 1, Ls, r1, Rs)) [target_tm]⊢⁺
        evalCfg (.mA, k, Ls, r1 + 1, Rs) := by
      dsimp only [evalCfg, prependOnes]
      exact tr_A_1 _ _
    have heq : r1 + 1 + k = r1 + (k + 1) := by omega
    rw [← heq] at h_end
    exact stepPlus_trans h1 (ih (r1 + 1) h_end)

/-- Sweeps consecutive `(.mk 2 0)` blocks from `List RBlock` at `tot = 3` in `.mA` mode. -/
def stepA3Sweep : List RBlock → ℕ → List LBlock → SegState
  | [], c, Ls' => (.mB, c + 2, Ls', 3, [])
  | .mk 0 o :: Rs', c, Ls' => (.mB, c + 2, Ls', 3, .mk 0 o :: Rs')
  | .mk 1 o :: Rs', c, Ls' => (.mB, c + 2, Ls', 3, .mk 1 o :: Rs')
  | .mk 2 0 :: Rs', c, Ls' => stepA3Sweep Rs' (c + 5) Ls'
  | .mk 2 (o + 1) :: Rs', c, Ls' => (.mB, c + 2, Ls', 3, .mk 2 (o + 1) :: Rs')
  | .mk (z + 3) o :: Rs', c, Ls' => (.mB, c + 2, Ls', 3, .mk (z + 3) o :: Rs')

theorem step_A3_sweep (Rs : List RBlock) (c : ℕ) (Ls' : List LBlock) :
    ValidSeg (stepA3Sweep Rs c Ls') ∧
      ((evalCfg (.mA, 0, .mk c :: Ls', 3, Rs)) [target_tm]⊢⁺ evalCfg (stepA3Sweep Rs c Ls')) := by
  induction Rs generalizing c with
  | nil =>
    refine ⟨trivial, ?_⟩
    dsimp only [stepA3Sweep, evalCfg, prependOnes, encLs]
    exact tr_A_0 _ _
  | cons b Rs' ih =>
    rcases b with ⟨z, o⟩
    rcases z with _ | _ | _ | z3
    · refine ⟨trivial, ?_⟩
      dsimp only [stepA3Sweep, evalCfg, prependOnes, encLs]
      exact tr_A_0 _ _
    · refine ⟨trivial, ?_⟩
      dsimp only [stepA3Sweep, evalCfg, prependOnes, encLs]
      exact tr_A_0 _ _
    · rcases o with _ | o1
      · rcases ih (c + 5) with ⟨hv, hstep⟩
        refine ⟨hv, ?_⟩
        dsimp only [stepA3Sweep]
        have hpump : (evalCfg (.mA, 0, .mk c :: Ls', 3, .mk 2 0 :: Rs')) [target_tm]⊢⁺
            evalCfg (.mA, 0, .mk (c + 5) :: Ls', 3, Rs') := by
          dsimp only [evalCfg, prependOnes, encLs, encRs, prependZeros]
          exact tr_A3_pump _ _
        exact stepPlus_trans hpump hstep
      · refine ⟨trivial, ?_⟩
        dsimp only [stepA3Sweep, evalCfg, prependOnes, encLs]
        exact tr_A_0 _ _
    · refine ⟨trivial, ?_⟩
      dsimp only [stepA3Sweep, evalCfg, prependOnes, encLs]
      exact tr_A_0 _ _

/-- Leftward `.mA` transition with `List RBlock` compaction at `l1 + r1 = 3`. -/
def stepA (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) : SegState :=
  let tot := r1 + l1
  match Ls with
  | [] => (.mB, 1, [], tot, Rs)
  | .mk c :: Ls' =>
    if tot = 3 then stepA3Sweep Rs c Ls'
    else (.mB, c + 2, Ls', tot, Rs)

theorem step_A_sound (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) :
    ValidSeg (stepA l1 Ls r1 Rs) ∧
      ((evalCfg (.mA, l1, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg (stepA l1 Ls r1 Rs)) := by
  dsimp only [stepA]
  cases Ls with
  | nil =>
    refine ⟨trivial, evalA_drain_reach l1 [] r1 Rs ?_⟩
    dsimp only [evalCfg, prependOnes, encLs]
    exact tr_A_0default _
  | cons b Ls' =>
    rcases b with ⟨c⟩
    by_cases htot : r1 + l1 = 3
    · simp only [htot, ↓reduceIte]
      rcases step_A3_sweep Rs c Ls' with ⟨hv, hsweep⟩
      refine ⟨hv, evalA_drain_reach l1 (.mk c :: Ls') r1 Rs ?_⟩
      rw [htot]
      exact hsweep
    · simp only [htot, ↓reduceIte]
      refine ⟨trivial, evalA_drain_reach l1 (.mk c :: Ls') r1 Rs ?_⟩
      dsimp only [evalCfg, prependOnes, encLs]
      exact tr_A_0 _ _

theorem tr_B_11 (l r : zB) :
    (l {{(1 : Fin 6)}}> ((1 : Fin 2) >> (1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (1 : Fin 2) >> l) {{(1 : Fin 6)}}> r) := by
  execute

theorem tr_B_0default (l : zB) :
    (l {{(1 : Fin 6)}}> (default : zB)) [target_tm]⊢⁺
      (l <{{(0 : Fin 6)}} ((1 : Fin 2) >> (default : zB))) := by
  execute

theorem tr_B_0cons (l r : zB) :
    (l {{(1 : Fin 6)}}> ((0 : Fin 2) >> r)) [target_tm]⊢⁺
      (l <{{(0 : Fin 6)}} ((1 : Fin 2) >> r)) := by
  execute

theorem tr_B_10default (l : zB) :
    (l {{(1 : Fin 6)}}> ((1 : Fin 2) >> (default : zB))) [target_tm]⊢⁺
      (((1 : Fin 2) >> l) <{{(5 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : zB))) := by
  execute

theorem tr_B_101 (l r : zB) :
    (l {{(1 : Fin 6)}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{(3 : Fin 6)}} r) := by
  execute

theorem tr_B_100 (l r : zB) :
    (l {{(1 : Fin 6)}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> l) <{{(5 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> r)) := by
  execute

theorem step_B_11_step (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) :
    (evalCfg (.mB, l1, Ls, r1 + 2, Rs)) [target_tm]⊢⁺ evalCfg (.mB, 0, .mk l1 :: Ls, r1, Rs) := by
  dsimp only [evalCfg, prependOnes, encLs]
  exact tr_B_11 _ _

/-- Drains `1^r1` mod `2` in `.mB` mode via `tr_B_11`. -/
def drainB : ℕ → ℕ → List LBlock → Fin 2 × ℕ × List LBlock
  | 0, l1, Ls => (0, l1, Ls)
  | 1, l1, Ls => (1, l1, Ls)
  | r1 + 2, l1, Ls => drainB r1 0 (.mk l1 :: Ls)

theorem evalB_drain_reach (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock)
    {cfg' : Cfg (Fin 2) (Fin 6)}
    (h_end : let q := drainB r1 l1 Ls
      (evalCfg (.mB, q.2.1, q.2.2, q.1.val, Rs)) [target_tm]⊢⁺ cfg') :
    (evalCfg (.mB, l1, Ls, r1, Rs)) [target_tm]⊢⁺ cfg' := by
  induction r1 using Nat.strongRecOn generalizing l1 Ls with
  | ind n ih =>
    rcases n with _ | _ | k
    · exact h_end
    · exact h_end
    · simp only [drainB] at h_end
      exact stepPlus_trans (step_B_11_step l1 Ls k Rs)
        (ih k (by omega) 0 (.mk l1 :: Ls) h_end)

/-- Rightward sweep and turnaround in `.mB` mode. -/
def stepB (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) : SegState :=
  let q := drainB r1 l1 Ls
  match q.1 with
  | ⟨0, _⟩ =>
    match Rs with
    | [] => (.mA, q.2.1, q.2.2, 1, [])
    | .mk 0 o :: Rs' => (.mA, q.2.1, q.2.2, o + 3, Rs')
    | .mk (z + 1) o :: Rs' => (.mA, q.2.1, q.2.2, 1, .mk z o :: Rs')
  | ⟨1, _⟩ =>
    match Rs with
    | [] => (.mF, q.2.1 + 1, q.2.2, 0, [])
    | .mk 0 o :: Rs' => (.mD, q.2.1 + 3, q.2.2, o + 1, Rs')
    | .mk 1 o :: Rs' => (.mF, q.2.1 + 1, q.2.2, o + 2, Rs')
    | .mk (z + 2) o :: Rs' => (.mF, q.2.1 + 1, q.2.2, 0, .mk z o :: Rs')

theorem step_B_sound (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) :
    ValidSeg (stepB l1 Ls r1 Rs) ∧
      ((evalCfg (.mB, l1, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg (stepB l1 Ls r1 Rs)) := by
  dsimp only [stepB]
  set q := drainB r1 l1 Ls with hq
  rcases q with ⟨⟨rem, hrem⟩, l0, L0⟩
  have hrem_cases : rem = 0 ∨ rem = 1 := by omega
  rcases hrem_cases with rfl | rfl
  · cases Rs with
    | nil =>
      refine ⟨trivial, evalB_drain_reach l1 Ls r1 [] ?_⟩
      rw [← hq]; dsimp only [evalCfg, prependOnes, encRs]
      exact tr_B_0default _
    | cons b Rs' =>
      rcases b with ⟨z, o⟩
      cases z with
      | zero =>
        refine ⟨trivial, evalB_drain_reach l1 Ls r1 (.mk 0 o :: Rs') ?_⟩
        rw [← hq]; dsimp only [evalCfg, prependOnes, encRs, prependZeros]
        exact tr_B_0cons _ _
      | succ z' =>
        refine ⟨trivial, evalB_drain_reach l1 Ls r1 (.mk (z' + 1) o :: Rs') ?_⟩
        rw [← hq]; dsimp only [evalCfg, prependOnes, encRs, prependZeros]
        exact tr_B_0cons _ _
  · cases Rs with
    | nil =>
      refine ⟨trivial, evalB_drain_reach l1 Ls r1 [] ?_⟩
      rw [← hq]; dsimp only [evalCfg, prependOnes, encRs]
      exact tr_B_10default _
    | cons b Rs' =>
      rcases b with ⟨z, o⟩
      rcases z with _ | _ | z2
      · refine ⟨trivial, evalB_drain_reach l1 Ls r1 (.mk 0 o :: Rs') ?_⟩
        rw [← hq]; dsimp only [evalCfg, prependOnes, encRs, prependZeros]
        exact tr_B_101 _ _
      · refine ⟨trivial, evalB_drain_reach l1 Ls r1 (.mk 1 o :: Rs') ?_⟩
        rw [← hq]; dsimp only [evalCfg, prependOnes, encRs, prependZeros]
        exact tr_B_100 _ _
      · refine ⟨trivial, evalB_drain_reach l1 Ls r1 (.mk (z2 + 2) o :: Rs') ?_⟩
        rw [← hq]; dsimp only [evalCfg, prependOnes, encRs, prependZeros]
        exact tr_B_100 _ _

theorem tr_D_1 (l r : zB) :
    (((1 : Fin 2) >> l) <{{(3 : Fin 6)}} r) [target_tm]⊢⁺
      (l <{{(3 : Fin 6)}} ((1 : Fin 2) >> r)) := by
  execute

theorem tr_D_0_halts (r : zB) :
    ∃ cfg', (((default : zB) <{{(3 : Fin 6)}} r) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone :=
  ⟨((default : zB) <{{(4 : Fin 6)}} ((1 : Fin 2) >> r)),
    by execute, by simp [step, target_tm, default_head]⟩

theorem tr_D_01 (l r : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> l) <{{(3 : Fin 6)}} r) [target_tm]⊢⁺
      (l <{{(5 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> r)) := by
  execute

theorem evalD_drain_reach (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock)
    {cfg' : Cfg (Fin 2) (Fin 6)}
    (h_end : (evalCfg (.mD, 0, Ls, r1 + l1, Rs)) [target_tm]⊢⁺ cfg') :
    (evalCfg (.mD, l1, Ls, r1, Rs)) [target_tm]⊢⁺ cfg' := by
  induction l1 generalizing r1 with
  | zero =>
    have h0 : r1 + 0 = r1 := Nat.add_zero r1
    rw [h0] at h_end
    exact h_end
  | succ k ih =>
    have h1 : (evalCfg (.mD, k + 1, Ls, r1, Rs)) [target_tm]⊢⁺
        evalCfg (.mD, k, Ls, r1 + 1, Rs) := by
      dsimp only [evalCfg, prependOnes]
      exact tr_D_1 _ _
    have heq : r1 + 1 + k = r1 + (k + 1) := by omega
    rw [← heq] at h_end
    exact stepPlus_trans h1 (ih (r1 + 1) h_end)

/-- Leftward `.mD` transition, halting at `(4, 0)` when `Ls = []`. -/
def stepD (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) : Option SegState :=
  match Ls with
  | [] => none
  | .mk c :: Ls' => some (.mF, c, Ls', r1 + l1, Rs)

theorem step_D_sound (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock)
    (s' : SegState) (h : stepD l1 Ls r1 Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mD, l1, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  cases Ls with
  | nil => cases h
  | cons b Ls' =>
    rcases b with ⟨c⟩
    simp only [stepD, Option.some.injEq] at h; subst h
    refine ⟨trivial, evalD_drain_reach l1 (.mk c :: Ls') r1 Rs ?_⟩
    dsimp only [evalCfg, prependOnes, encLs]
    exact tr_D_01 _ _

theorem step_D_halts (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock)
    (h : stepD l1 Ls r1 Rs = none) :
    ∃ cfg', ((evalCfg (.mD, l1, Ls, r1, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  cases Ls with
  | nil =>
    rcases tr_D_0_halts (prependOnes (r1 + l1) (encRs Rs)) with ⟨cfg', hstep, hnone⟩
    refine ⟨cfg', evalD_drain_reach l1 [] r1 Rs ?_, hnone⟩
    dsimp only [evalCfg, prependOnes, encLs]
    exact hstep
  | cons b Ls' =>
    rcases b with ⟨c⟩
    cases h

theorem tr_F_1 (l r : zB) :
    (((1 : Fin 2) >> l) <{{(5 : Fin 6)}} r) [target_tm]⊢⁺
      (l <{{(5 : Fin 6)}} ((0 : Fin 2) >> r)) := by
  execute

theorem tr_F_0_11 (l r : zB) :
    (((0 : Fin 2) >> l) <{{(5 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> l) <{{(0 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> r)) := by
  execute

theorem tr_F_0_0 (l r : zB) :
    (((0 : Fin 2) >> l) <{{(5 : Fin 6)}} ((0 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> l) {{(1 : Fin 6)}}> r) := by
  execute

theorem evalF_drain_reach (l1 : ℕ) (L u : zB) {cfg' : Cfg (Fin 2) (Fin 6)}
    (h_end : (L <{{(5 : Fin 6)}} (prependZeros l1 u)) [target_tm]⊢⁺ cfg') :
    ((prependOnes l1 L) <{{(5 : Fin 6)}} u) [target_tm]⊢⁺ cfg' := by
  induction l1 generalizing u with
  | zero => exact h_end
  | succ k ih =>
    simp only [prependZeros, ← prependZeros_cons_right] at h_end
    exact stepPlus_trans (tr_F_1 (prependOnes k L) u) (ih ((0 : Fin 2) >> u) h_end)

/-- Zero-writing `.mF` sweep and turnaround. -/
def stepF (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) : SegState :=
  let p := popZeroL Ls
  match l1 with
  | 0 => (.mA, p.1 + 1, p.2, r1 + 2, Rs)
  | 1 => (.mB, p.1 + 2, p.2, r1 + 2, Rs)
  | z' + 2 => (.mB, p.1 + 2, p.2, 0, .mk z' r1 :: Rs)

theorem step_F_sound (l1 : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) :
    ValidSeg (stepF l1 Ls r1 Rs) ∧
      ((evalCfg (.mF, l1, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg (stepF l1 Ls r1 Rs)) := by
  dsimp only [stepF]
  rcases l1 with _ | _ | z'
  · refine ⟨trivial, ?_⟩
    dsimp only [evalCfg]
    refine evalF_drain_reach 0 _ _ ?_
    dsimp only [prependZeros, prependOnes]
    rw [encLs_eq_zero_cons Ls]
    exact tr_F_0_11 _ _
  · refine ⟨trivial, ?_⟩
    dsimp only [evalCfg]
    refine evalF_drain_reach 1 _ _ ?_
    dsimp only [prependZeros, prependOnes]
    rw [encLs_eq_zero_cons Ls]
    exact tr_F_0_0 _ _
  · refine ⟨trivial, ?_⟩
    dsimp only [evalCfg]
    refine evalF_drain_reach (z' + 2) _ _ ?_
    dsimp only [prependZeros, prependOnes, encRs]
    rw [encLs_eq_zero_cons Ls]
    exact tr_F_0_0 _ _

/-- Macro-transition function on `SegState`. -/
def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mA => some (stepA s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
  | .mB => some (stepB s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
  | .mD => stepD s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
  | .mF => some (stepF s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)

theorem segmented_step_sound (s s' : SegState) (_ : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, l1, Ls, r1, Rs⟩
  cases m with
  | mA =>
    simp only [stepMacro, Option.some.injEq] at h; subst h
    exact step_A_sound l1 Ls r1 Rs
  | mB =>
    simp only [stepMacro, Option.some.injEq] at h; subst h
    exact step_B_sound l1 Ls r1 Rs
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
    | mA => simp [stepMacro] at hsm
    | mB => simp [stepMacro] at hsm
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
    ⟨[.mA, .mB, .mD, .mF], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1LA_1LA1RC_1RD0RB_1LE1LD_HHH1LF_1RA0LF
