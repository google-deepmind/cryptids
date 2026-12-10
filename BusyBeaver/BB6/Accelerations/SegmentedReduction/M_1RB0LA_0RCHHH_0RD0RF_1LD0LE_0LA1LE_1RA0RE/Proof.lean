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
# Busy Beaver Machine `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LA_0RCHHH_0RD0RF_1LD0LE_0LA1LE_1RA0RE

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => none
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 4, Stmt.write 0 Dir.right)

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

/-- Six boundary head modes of `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE`. -/
inductive SegMode where
  | mAL
  | mDL
  | mDR00
  | mEL
  | mER000
  | mFR00
deriving DecidableEq, Repr

/-- Left half-tape block after leading `1^{l1}`: `.z1 d` encodes `0 1^{d+1}`, `.z2 d` encodes `00 1^{d+1}`. -/
inductive LBlock where
  | z1 (d : ℕ)
  | z2 (d : ℕ)
deriving DecidableEq, Repr

/-- Right half-tape block: `.mk z o` encodes `0^z 1^{o+1} 0`. -/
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

/-- Non-empty run of `d + 1` ones as a finite list. -/
def onesWord : ℕ → List (Fin 2)
  | 0 => [1]
  | d + 1 => 1 :: onesWord d

/-- Run of `o + 1` ones followed by `[0]`. -/
def oZeroWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | o + 1 => 1 :: oZeroWord o

/-- Curried helper for `rBlockWord` recursing on `z : ℕ`. -/
def rBlockAux : ℕ → ℕ → List (Fin 2)
  | 0, o => oZeroWord o
  | z + 1, o => 0 :: rBlockAux z o

/-- Codeword for `LBlock`: `0 :: 1^(d+1)` or `0 :: 0 :: 1^(d+1)`, forbidding `[0, 0, 0, 1]`. -/
def lBlockWord : LBlock → List (Fin 2)
  | .z1 d => 0 :: onesWord d
  | .z2 d => 0 :: 0 :: onesWord d

/-- Codeword for `RBlock`: `0^z ++ 1^(o+1) ++ [0]`. -/
def rBlockWord : RBlock → List (Fin 2)
  | .mk z o => rBlockAux z o

/-- Direct right-folded left block stack encoding. -/
def encLs : List LBlock → zB
  | [] => default
  | .z1 d :: Ls => (0 : Fin 2) >> (1 : Fin 2) >> prependOnes d (encLs Ls)
  | .z2 d :: Ls => (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> prependOnes d (encLs Ls)

/-- Direct right-folded right block stack encoding. -/
def encRs : List RBlock → zB
  | [] => default
  | .mk z o :: Rs => prependZeros z ((1 : Fin 2) >> prependOnes o ((0 : Fin 2) >> encRs Rs))

abbrev SegState := SegMode × ℕ × List LBlock × List RBlock

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Interior right-stack validity: every single-`1` block (`o = 0`) is either terminal or followed by `z = 0`. -/
def ValidRTail : List RBlock → Prop
  | [] => True
  | .mk _ (_ + 1) :: rest => ValidRTail rest
  | .mk _ 0 :: [] => True
  | .mk _ 0 :: .mk 0 o2 :: rest => ValidRTail (.mk 0 o2 :: rest)
  | .mk _ 0 :: .mk (_ + 1) _ :: _ => False

/-- Right-stack validity allowing a leading `.mk 0 0` head block. -/
def ValidRHead : List RBlock → Prop
  | .mk 0 0 :: rest => ValidRTail rest
  | Rs => ValidRTail Rs

/-- Weakened head validity implying `NoFactor [1, 0, 1, 0, 0, 1]` on `encRs Rs`. -/
def ValidRAnyHead : List RBlock → Prop
  | .mk _ 0 :: rest => ValidRTail rest
  | Rs => ValidRTail Rs

/-- Structural validity invariant on `SegState`. -/
def ValidSeg (s : SegState) : Prop :=
  (s.2.1 = 0 → s.2.2.1 = []) ∧
  match s.1 with
  | .mDL => match s.2.2.2 with
    | .mk 0 (_ + 2) :: _ => ValidRTail s.2.2.2
    | _ => False
  | .mEL => match s.2.2.2 with
    | .mk 1 (_ + 2) :: _ => ValidRTail s.2.2.2
    | _ => False
  | .mAL => match s.2.2.2 with
    | [] => True
    | .mk 0 _ :: _ => False
    | .mk 1 0 :: rest => (s.2.1 = 1 ∧ ValidRTail rest) ∨ ValidRTail (.mk 1 0 :: rest)
    | .mk (_ + 1) (_ + 1) :: _ => ValidRTail s.2.2.2
    | .mk (_ + 2) 0 :: _ => ValidRTail s.2.2.2
  | .mFR00 => match s.2.2.2 with
    | .mk 1 0 :: .mk (_ + 1) _ :: _ => False
    | _ => ValidRHead s.2.2.2
  | .mDR00 => ValidRHead s.2.2.2
  | .mER000 => ValidRHead s.2.2.2

/-- Two-region left half-tape: leading `[1]` run `.reg` plus `LBlock` stack `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.1.map lBlockWord)]

/-- Right half-tape `RBlock` stack `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.2.map rBlockWord)]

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

theorem onesWord_append (d : ℕ) (t : zB) :
    onesWord d +> t = (1 : Fin 2) >> prependOnes d t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [onesWord, ListBlank.append_cons]
    change (1 : Fin 2) >> (onesWord d +> t) =
      (1 : Fin 2) >> (1 : Fin 2) >> prependOnes d t
    rw [ih]

theorem oZeroWord_append (o : ℕ) (t : zB) :
    oZeroWord o +> t = (1 : Fin 2) >> prependOnes o ((0 : Fin 2) >> t) := by
  induction o with
  | zero => rfl
  | succ o ih =>
    simp only [oZeroWord, ListBlank.append_cons]
    change (1 : Fin 2) >> (oZeroWord o +> t) =
      (1 : Fin 2) >> (1 : Fin 2) >> prependOnes o ((0 : Fin 2) >> t)
    rw [ih]

theorem rBlockAux_append (z o : ℕ) (t : zB) :
    rBlockAux z o +> t = prependZeros z ((1 : Fin 2) >> prependOnes o ((0 : Fin 2) >> t)) := by
  induction z with
  | zero =>
    simp only [rBlockAux, prependZeros]
    exact oZeroWord_append o t
  | succ z ih =>
    simp only [rBlockAux, prependZeros, ListBlank.append_cons]
    change (0 : Fin 2) >> (rBlockAux z o +> t) = _
    rw [ih]

theorem lBlockWord_append (b : LBlock) (Ls : List LBlock) :
    lBlockWord b +> encLs Ls = encLs (b :: Ls) := by
  cases b with
  | z1 d =>
    simp only [lBlockWord, encLs, ListBlank.append_cons]
    change (0 : Fin 2) >> (onesWord d +> encLs Ls) = _
    rw [onesWord_append]
  | z2 d =>
    simp only [lBlockWord, encLs, ListBlank.append_cons]
    change (0 : Fin 2) >> (0 : Fin 2) >> (onesWord d +> encLs Ls) = _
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
  rcases s with ⟨_, l1, Ls, _⟩
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  change (([1] : List (Fin 2)) ^ l1) +> evalSegmentedHalf [.finWord (Ls.map lBlockWord)] = _
  rw [evalSegmentedHalf_lWord, ones_pow_append]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encRs s.2.2.2 := by
  rcases s with ⟨_, _, _, Rs⟩
  exact evalSegmentedHalf_rWord Rs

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
  | .z1 d :: rest => by
    have h1 := noFactor_0001_prependOnes (d + 1) (encLs rest) (noFactor_0001_encLs rest)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 0 _ h1 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  | .z2 d :: rest => by
    have h1 := noFactor_0001_prependOnes (d + 1) (encLs rest) (noFactor_0001_encLs rest)
    simp only [prependOnes] at h1
    have h01 := WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 0
      ((1 : Fin 2) >> prependOnes d (encLs rest)) h1 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 0 _ h01 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_0001_prependOnes s.2.1 _ (noFactor_0001_encLs s.2.2.1))

theorem validRTail_tail {b : RBlock} {rest : List RBlock}
    (h : ValidRTail (b :: rest)) : ValidRTail rest := by
  rcases b with ⟨z, _ | o⟩
  · rcases rest with _ | ⟨⟨_ | z2, o2⟩, rest'⟩
    · trivial
    · exact h
    · cases h
  · exact h

theorem validRTail_z_irrel (z z' o : ℕ) (rest : List RBlock) :
    ValidRTail (.mk z o :: rest) ↔ ValidRTail (.mk z' o :: rest) := by
  cases o with
  | zero =>
    rcases rest with _ | ⟨⟨_ | z2, o2⟩, rest'⟩ <;> rfl
  | succ o' => rfl

theorem validRHead_of_tail {Rs : List RBlock} (h : ValidRTail Rs) : ValidRHead Rs := by
  rcases Rs with _ | ⟨⟨_ | z, _ | o⟩, rest⟩
  · trivial
  · exact validRTail_tail h
  · exact h
  · exact h
  · exact h

theorem validRAnyHead_of_head {Rs : List RBlock} (h : ValidRHead Rs) : ValidRAnyHead Rs := by
  rcases Rs with _ | ⟨⟨_ | z, _ | o⟩, rest⟩
  · trivial
  · exact h
  · exact h
  · exact validRTail_tail h
  · exact h

theorem validSeg_implies_anyHead (s : SegState) (hv : ValidSeg s) : ValidRAnyHead s.2.2.2 := by
  rcases s with ⟨m, l1, Ls, Rs⟩
  rcases hv with ⟨_, hm⟩
  cases m with
  | mDL =>
    rcases Rs with _ | ⟨⟨_ | z, _ | _ | o⟩, rest⟩ <;> try cases hm
    exact hm
  | mEL =>
    rcases Rs with _ | ⟨⟨_ | _ | z, _ | _ | o⟩, rest⟩ <;> try cases hm
    exact hm
  | mAL =>
    rcases Rs with _ | ⟨⟨_ | _ | z, _ | o⟩, rest⟩
    · trivial
    · cases hm
    · cases hm
    · rcases hm with ⟨_, hrt⟩ | hrt
      · exact hrt
      · exact validRTail_tail hrt
    · exact hm
    · exact validRTail_tail hm
    · exact hm
  | mFR00 =>
    dsimp only [ValidSeg] at hm
    split at hm
    · cases hm
    · exact validRAnyHead_of_head hm
  | mDR00 => exact validRAnyHead_of_head hm
  | mER000 => exact validRAnyHead_of_head hm

theorem noFactor_101001_prependZeros (z : ℕ) (u : zB)
    (hu : WordRunStack.NoFactor [1, 0, 1, 0, 0, 1] u) :
    WordRunStack.NoFactor [1, 0, 1, 0, 0, 1] (prependZeros z u) := by
  induction z with
  | zero => exact hu
  | succ z ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [1, 0, 1, 0, 0, 1] 0 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_101001_prependOnes_1cons (o : ℕ) (v : zB)
    (hv : WordRunStack.NoFactor [1, 0, 1, 0, 0, 1] ((1 : Fin 2) >> v)) :
    WordRunStack.NoFactor [1, 0, 1, 0, 0, 1] ((1 : Fin 2) >> prependOnes o v) := by
  induction o with
  | zero => exact hv
  | succ o ih =>
    simp only [prependOnes]
    exact WordRunStack.noFactor_cons_of_nth_ne [1, 0, 1, 0, 0, 1] 1 _ ih 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

theorem noFactor_101001_10_encRs (rest : List RBlock)
    (hrest : ValidRTail rest)
    (ih : WordRunStack.NoFactor [1, 0, 1, 0, 0, 1] (encRs rest)) :
    WordRunStack.NoFactor [1, 0, 1, 0, 0, 1] ((1 : Fin 2) >> (0 : Fin 2) >> encRs rest) := by
  have h0 : WordRunStack.NoFactor [1, 0, 1, 0, 0, 1] ((0 : Fin 2) >> encRs rest) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 0, 1, 0, 0, 1] 0 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  rcases rest with _ | ⟨⟨_ | z1, _ | o1⟩, rest1⟩
  · exact WordRunStack.noFactor_cons_of_nth_ne [1, 0, 1, 0, 0, 1] 1 _ h0 2 (by decide)
      (by simp [encRs, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero])
  · rcases rest1 with _ | ⟨⟨_ | z2, o2⟩, rest2⟩
    · exact WordRunStack.noFactor_cons_of_nth_ne [1, 0, 1, 0, 0, 1] 1 _ h0 5 (by decide)
        (by simp [encRs, prependZeros, prependOnes, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero])
    · exact WordRunStack.noFactor_cons_of_nth_ne [1, 0, 1, 0, 0, 1] 1 _ h0 4 (by decide)
        (by simp [encRs, prependZeros, prependOnes, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero])
    · cases hrest
  · exact WordRunStack.noFactor_cons_of_nth_ne [1, 0, 1, 0, 0, 1] 1 _ h0 3 (by decide)
      (by simp [encRs, prependZeros, prependOnes, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero])
  · exact WordRunStack.noFactor_cons_of_nth_ne [1, 0, 1, 0, 0, 1] 1 _ h0 2 (by decide)
      (by simp [encRs, prependZeros, prependOnes, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero])
  · exact WordRunStack.noFactor_cons_of_nth_ne [1, 0, 1, 0, 0, 1] 1 _ h0 2 (by decide)
      (by simp [encRs, prependZeros, prependOnes, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero])

theorem noFactor_101001_encRs_tail :
    ∀ Rs : List RBlock, ValidRTail Rs → WordRunStack.NoFactor [1, 0, 1, 0, 0, 1] (encRs Rs)
  | [], _ => WordRunStack.noFactor_default [1, 0, 1, 0, 0, 1] 0 (by decide) (by decide)
  | .mk z o :: rest, h => by
    have hrest : ValidRTail rest := validRTail_tail h
    have ih := noFactor_101001_encRs_tail rest hrest
    have h10 := noFactor_101001_10_encRs rest hrest ih
    have h1s := noFactor_101001_prependOnes_1cons o ((0 : Fin 2) >> encRs rest) h10
    exact noFactor_101001_prependZeros z _ h1s

theorem noFactor_101001_encRs (Rs : List RBlock) (h : ValidRAnyHead Rs) :
    WordRunStack.NoFactor [1, 0, 1, 0, 0, 1] (encRs Rs) := by
  rcases Rs with _ | ⟨⟨z, _ | o⟩, rest⟩
  · exact WordRunStack.noFactor_default [1, 0, 1, 0, 0, 1] 0 (by decide) (by decide)
  · have ih := noFactor_101001_encRs_tail rest h
    have h10 := noFactor_101001_10_encRs rest h ih
    exact noFactor_101001_prependZeros z _ h10
  · exact noFactor_101001_encRs_tail (.mk z (o + 1) :: rest) h

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [1, 0, 1, 0, 0, 1]
    (fun s hv => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_101001_encRs s.2.2.2 (validSeg_implies_anyHead s hv))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Evaluates a segmented state into a concrete machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := prependOnes s.2.1 (encLs s.2.2.1)
  let Rb := encRs s.2.2.2
  match s.1 with
  | .mAL => Lb <{{(0 : Fin 6)}} Rb
  | .mDL => Lb <{{(3 : Fin 6)}} Rb
  | .mDR00 => ((0 : Fin 2) >> (0 : Fin 2) >> Lb) {{(3 : Fin 6)}}> Rb
  | .mEL => Lb <{{(4 : Fin 6)}} Rb
  | .mER000 => ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Lb) {{(4 : Fin 6)}}> Rb
  | .mFR00 => ((0 : Fin 2) >> (0 : Fin 2) >> Lb) {{(5 : Fin 6)}}> Rb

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
  | mAL =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mDL =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mDR00 =>
    refine ⟨3, .id [0, 0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mEL =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mER000 =>
    refine ⟨4, .id [0, 0, 0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mFR00 =>
    refine ⟨5, .id [0, 0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))

def s₀ : SegState := (.mDR00, 1, [], [])

theorem valid_s₀ : ValidSeg s₀ := ⟨fun h => absurd h (Nat.succ_ne_zero 0), trivial⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalCfg, s₀, prependOnes, encLs, encRs]
  execute

/-- Prepends `[1, 0]` onto `(l1, Ls)`, preserving `l1 = 0 → Ls = []`. -/
def push10L : ℕ → List LBlock → ℕ × List LBlock
  | 0, _ => (1, [])
  | d + 1, Ls => (1, .z1 d :: Ls)

/-- Prepends `[1, 0, 0]` onto `(l1, Ls)`, preserving `l1 = 0 → Ls = []`. -/
def push100L : ℕ → List LBlock → ℕ × List LBlock
  | 0, _ => (1, [])
  | d + 1, Ls => (1, .z2 d :: Ls)

/-- Prepends `[0]` onto `encRs Rs`. -/
def push0R : List RBlock → List RBlock
  | [] => []
  | .mk z o :: Rs => .mk (z + 1) o :: Rs

/-- Prepends `[1]` onto `encRs Rs`. -/
def push1R : List RBlock → List RBlock
  | [] => [.mk 0 0]
  | .mk 0 o :: Rs => .mk 0 (o + 1) :: Rs
  | .mk (z + 1) o :: Rs => .mk 0 0 :: .mk z o :: Rs

def push0RN : ℕ → List RBlock → List RBlock
  | 0, Rs => Rs
  | n + 1, Rs => push0RN n (push0R Rs)

def push1RN : ℕ → List RBlock → List RBlock
  | 0, Rs => Rs
  | n + 1, Rs => push1RN n (push1R Rs)

theorem cons_10_encL (l1 : ℕ) (Ls : List LBlock) (hl : l1 = 0 → Ls = []) :
    ((1 : Fin 2) >> (0 : Fin 2) >> prependOnes l1 (encLs Ls)) =
      prependOnes (push10L l1 Ls).1 (encLs (push10L l1 Ls).2) := by
  cases l1 with
  | zero =>
    rw [hl rfl]
    simp [push10L, prependOnes, encLs, zero_cons_default]
  | succ d => rfl

theorem cons_100_encL (l1 : ℕ) (Ls : List LBlock) (hl : l1 = 0 → Ls = []) :
    ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> prependOnes l1 (encLs Ls)) =
      prependOnes (push100L l1 Ls).1 (encLs (push100L l1 Ls).2) := by
  cases l1 with
  | zero =>
    rw [hl rfl]
    simp [push100L, prependOnes, encLs, zero_cons_default]
  | succ d => rfl

theorem cons_zero_encRs (Rs : List RBlock) :
    ((0 : Fin 2) >> encRs Rs) = encRs (push0R Rs) := by
  cases Rs with
  | nil => simp [push0R, encRs, zero_cons_default]
  | cons b rest =>
    cases b with
    | mk z o => rfl

theorem cons_one_encRs (Rs : List RBlock) :
    ((1 : Fin 2) >> encRs Rs) = encRs (push1R Rs) := by
  rcases Rs with _ | ⟨⟨_ | z, o⟩, rest⟩
  · simp [push1R, encRs, prependZeros, prependOnes, zero_cons_default]
  · rfl
  · rfl

theorem validRTail_push0R {Rs : List RBlock} (h : ValidRTail Rs) : ValidRTail (push0R Rs) := by
  cases Rs with
  | nil => trivial
  | cons b rest =>
    rcases b with ⟨z, o⟩
    exact (validRTail_z_irrel z (z + 1) o rest).mp h

theorem validRTail_push0RN (n : ℕ) {Rs : List RBlock} (h : ValidRTail Rs) :
    ValidRTail (push0RN n Rs) := by
  induction n generalizing Rs with
  | zero => exact h
  | succ n ih => exact ih (validRTail_push0R h)

theorem validRTail_push1RN_mEL (k o : ℕ) (rest : List RBlock)
    (h : ValidRTail (.mk 1 (o + 2) :: rest)) :
    ValidRTail (push0R (push1RN (k + 1) (.mk 1 (o + 2) :: rest))) := by
  have hrest : ValidRTail rest := h
  have h_aux : ∀ m d : ℕ, ValidRTail (push0R (push1RN m (.mk 0 d :: .mk 0 (o + 2) :: rest))) := by
    intro m
    induction m with
    | zero =>
      intro d
      cases d with
      | zero => exact hrest
      | succ d' => exact hrest
    | succ m ih =>
      intro d
      exact ih (d + 1)
  exact h_aux k 0

/-- Right-moving state-`B` dispatch (`Lb {{1}}> encRs Rs`), halting when `Rs = .mk 0 o :: _`. -/
def stepB (l1 : ℕ) (Ls : List LBlock) : List RBlock → Option SegState
  | [] => some (.mDR00, l1, Ls, [])
  | .mk 0 _ :: _ => none
  | .mk 1 0 :: rest => some (.mFR00, l1, Ls, push0R rest)
  | .mk 1 (o + 1) :: rest => some (.mFR00, l1, Ls, .mk 0 o :: rest)
  | .mk (z + 2) o :: rest => some (.mDR00, l1, Ls, .mk z o :: rest)

theorem step_B_some (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (s' : SegState)
    (h : stepB l1 Ls Rs = some s') :
    ((prependOnes l1 (encLs Ls)) {{(1 : Fin 6)}}> encRs Rs) [target_tm]⊢⁺ evalCfg s' := by
  rcases Rs with _ | ⟨⟨_ | _ | z, _ | o⟩, rest⟩
  · simp only [stepB, Option.some.injEq] at h; subst h
    dsimp only [evalCfg, encRs]
    execute
  · simp [stepB] at h
  · simp [stepB] at h
  · simp only [stepB, Option.some.injEq] at h; subst h
    dsimp only [evalCfg]
    rw [← cons_zero_encRs]
    dsimp only [encRs, prependZeros, prependOnes]
    execute
  · simp only [stepB, Option.some.injEq] at h; subst h
    dsimp only [evalCfg, encRs, prependZeros, prependOnes]
    execute
  · simp only [stepB, Option.some.injEq] at h; subst h
    dsimp only [evalCfg, encRs, prependZeros, prependOnes]
    execute
  · simp only [stepB, Option.some.injEq] at h; subst h
    dsimp only [evalCfg, encRs, prependZeros, prependOnes]
    execute

theorem step_B_none (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock)
    (h : stepB l1 Ls Rs = none) :
    (step target_tm ((prependOnes l1 (encLs Ls)) {{(1 : Fin 6)}}> encRs Rs)).isNone := by
  rcases Rs with _ | ⟨⟨_ | _ | z, _ | o⟩, rest⟩ <;>
    simp [stepB, step, target_tm, encRs, prependZeros, prependOnes,
      Turing.ListBlank.head_cons] at h ⊢

/-- Input right-stack condition ensuring `stepB` produces a `ValidSeg` successor. -/
def ValidStepBIn : List RBlock → Prop
  | .mk 2 0 :: rest => ValidRTail rest
  | Rs => ValidRTail Rs

theorem validStepBIn_of_tail {Rs : List RBlock} (hrt : ValidRTail Rs) : ValidStepBIn Rs := by
  rcases Rs with _ | ⟨⟨_ | _ | _ | z, _ | o⟩, rest⟩
  · trivial
  · exact hrt
  · exact hrt
  · exact hrt
  · exact hrt
  · exact validRTail_tail hrt
  · exact hrt
  · exact hrt
  · exact hrt

theorem step_B_valid {l1 : ℕ} {Ls : List LBlock} {Rs : List RBlock} {s' : SegState}
    (h : stepB l1 Ls Rs = some s') (hl : l1 = 0 → Ls = []) (hbin : ValidStepBIn Rs) :
    ValidSeg s' := by
  rcases Rs with _ | ⟨⟨_ | _ | z, _ | o⟩, rest⟩
  · simp only [stepB, Option.some.injEq] at h; subst h
    exact ⟨hl, trivial⟩
  · simp [stepB] at h
  · simp [stepB] at h
  · simp only [stepB, Option.some.injEq] at h; subst h
    refine ⟨hl, ?_⟩
    dsimp only [ValidStepBIn] at hbin
    rcases rest with _ | ⟨⟨_ | z2, _ | o2⟩, rest2⟩
    · trivial
    · rcases rest2 with _ | ⟨⟨_ | z3, o3⟩, rest3⟩
      · trivial
      · exact hbin
      · cases hbin
    · exact hbin
    · cases hbin
    · cases hbin
  · simp only [stepB, Option.some.injEq] at h; subst h
    refine ⟨hl, ?_⟩
    dsimp only [ValidStepBIn, ValidRTail] at hbin
    cases o with
    | zero => exact hbin
    | succ o' => exact hbin
  · simp only [stepB, Option.some.injEq] at h; subst h
    refine ⟨hl, ?_⟩
    cases z with
    | zero => exact hbin
    | succ z' =>
      dsimp only [ValidStepBIn] at hbin
      exact (validRTail_z_irrel (z' + 3) (z' + 1) 0 rest).mp hbin
  · simp only [stepB, Option.some.injEq] at h; subst h
    refine ⟨hl, ?_⟩
    cases z <;> exact hbin

theorem tr_AL_z2_pump (l r : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l)
      <{{(0 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) [target_tm]⊢⁺
      (((1 : Fin 2) >> l) <{{(0 : Fin 6)}}
        ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
          (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) := by
  execute

/-- Sweeps consecutive `(.z2 0)` blocks (`[0, 0, 1]`) from `List LBlock` in `.mAL` mode (`o -> o + 3`). -/
def stepAL1Sweep : List LBlock → ℕ → List RBlock → SegState
  | [], o, Rs' => (.mDR00, 1, [], .mk 0 0 :: .mk 0 o :: Rs')
  | .z1 d2 :: Ls', o, Rs' => (.mDR00, d2 + 2, Ls', .mk 0 0 :: .mk 0 o :: Rs')
  | .z2 0 :: Ls', o, Rs' => stepAL1Sweep Ls' (o + 3) Rs'
  | .z2 (d2 + 1) :: Ls', o, Rs' => (.mDR00, 1, .z1 (d2 + 1) :: Ls', .mk 0 0 :: .mk 0 o :: Rs')

theorem step_AL1_sweep (Ls : List LBlock) (o : ℕ) (Rs' : List RBlock)
    (hrt : ValidRTail (.mk 0 o :: Rs')) :
    ValidSeg (stepAL1Sweep Ls o Rs') ∧
      ((evalCfg (.mAL, 1, Ls, .mk 1 0 :: .mk 0 o :: Rs')) [target_tm]⊢⁺
        evalCfg (stepAL1Sweep Ls o Rs')) := by
  induction Ls generalizing o with
  | nil =>
    refine ⟨⟨fun hc => absurd hc (Nat.succ_ne_zero _), hrt⟩, ?_⟩
    dsimp only [stepAL1Sweep, evalCfg, prependOnes, encLs, encRs, prependZeros]
    execute
  | cons b Ls' ih =>
    cases b with
    | z1 d2 =>
      refine ⟨⟨fun hc => absurd hc (Nat.succ_ne_zero _), hrt⟩, ?_⟩
      dsimp only [stepAL1Sweep, evalCfg, prependOnes, encLs, encRs, prependZeros]
      execute
    | z2 d2 =>
      cases d2 with
      | zero =>
        have hrt_rs : ValidRTail Rs' := validRTail_tail hrt
        have hrt3 : ValidRTail (.mk 0 (o + 3) :: Rs') := hrt_rs
        rcases ih (o + 3) hrt3 with ⟨hv, hstep⟩
        refine ⟨hv, ?_⟩
        dsimp only [stepAL1Sweep]
        have hpump : (evalCfg (.mAL, 1, .z2 0 :: Ls', .mk 1 0 :: .mk 0 o :: Rs')) [target_tm]⊢⁺
            evalCfg (.mAL, 1, Ls', .mk 1 0 :: .mk 0 (o + 3) :: Rs') := by
          dsimp only [evalCfg, prependOnes, encLs, encRs, prependZeros]
          exact tr_AL_z2_pump _ _
        exact stepPlus_trans hpump hstep
      | succ d2' =>
        refine ⟨⟨fun hc => absurd hc (Nat.succ_ne_zero _), hrt⟩, ?_⟩
        dsimp only [stepAL1Sweep, evalCfg, prependOnes, encLs, encRs, prependZeros]
        execute

theorem tr_AL_1 (l : zB) (Rs : List RBlock) :
    (((1 : Fin 2) >> l) <{{(0 : Fin 6)}} encRs Rs) [target_tm]⊢⁺
      (l <{{(0 : Fin 6)}} encRs (push0R Rs)) := by
  rw [← cons_zero_encRs]
  execute

theorem evalAL_drain_reach (k : ℕ) (Ls : List LBlock) (Rs : List RBlock)
    {cfg' : Cfg (Fin 2) (Fin 6)}
    (h_end : (evalCfg (.mAL, 0, Ls, push0RN k Rs)) [target_tm]⊢⁺ cfg') :
    (evalCfg (.mAL, k, Ls, Rs)) [target_tm]⊢⁺ cfg' := by
  induction k generalizing Rs with
  | zero => exact h_end
  | succ k ih =>
    have h1 : (evalCfg (.mAL, k + 1, Ls, Rs)) [target_tm]⊢⁺
        evalCfg (.mAL, k, Ls, push0R Rs) := by
      dsimp only [evalCfg, prependOnes]
      exact tr_AL_1 _ Rs
    exact stepPlus_trans h1 (ih (push0R Rs) h_end)

/-- Post-drain turnaround from `(.mAL, 0, Ls, R1)` into `stepB`. -/
def stepALAfterDrain (Ls : List LBlock) (R1 : List RBlock) : Option SegState :=
  match Ls with
  | [] => stepB 1 [] R1
  | .z1 d2 :: Ls' => stepB (d2 + 2) Ls' R1
  | .z2 d2 :: Ls' => stepB 1 (.z1 d2 :: Ls') R1

/-- Leftward `.mAL` transition with `List LBlock` sweep at `l1 = 1, Rs = .mk 1 0 :: .mk 0 o :: Rs'`. -/
def stepAL (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) : Option SegState :=
  match l1 with
  | 0 => stepB 1 [] Rs
  | 1 =>
    match Rs with
    | .mk 1 0 :: .mk 0 o :: Rs' => some (stepAL1Sweep Ls o Rs')
    | _ => stepALAfterDrain Ls (push0R Rs)
  | d + 2 => stepALAfterDrain Ls (push0RN (d + 2) Rs)

theorem step_AL_after_drain_sound (Ls : List LBlock) (R1 : List RBlock) (s' : SegState)
    (hbin : ValidStepBIn R1) (h : stepALAfterDrain Ls R1 = some s') :
    ValidSeg s' ∧ ((evalCfg (.mAL, 0, Ls, R1)) [target_tm]⊢⁺ evalCfg s') := by
  cases Ls with
  | nil =>
    simp only [stepALAfterDrain] at h
    have hs1 : (evalCfg (.mAL, 0, [], R1)) [target_tm]⊢⁺
        ((prependOnes 1 (encLs [])) {{(1 : Fin 6)}}> encRs R1) := by
      dsimp only [evalCfg, prependOnes, encLs]; execute
    exact ⟨step_B_valid h (fun hc => absurd hc (Nat.succ_ne_zero _)) hbin,
      stepPlus_trans hs1 (step_B_some 1 [] R1 s' h)⟩
  | cons b Ls' =>
    cases b with
    | z1 d2 =>
      simp only [stepALAfterDrain] at h
      have hs1 : (evalCfg (.mAL, 0, .z1 d2 :: Ls', R1)) [target_tm]⊢⁺
          ((prependOnes (d2 + 2) (encLs Ls')) {{(1 : Fin 6)}}> encRs R1) := by
        dsimp only [evalCfg, prependOnes, encLs]; execute
      exact ⟨step_B_valid h (fun hc => absurd hc (Nat.succ_ne_zero _)) hbin,
        stepPlus_trans hs1 (step_B_some (d2 + 2) Ls' R1 s' h)⟩
    | z2 d2 =>
      simp only [stepALAfterDrain] at h
      have hs1 : (evalCfg (.mAL, 0, .z2 d2 :: Ls', R1)) [target_tm]⊢⁺
          ((prependOnes 1 (encLs (.z1 d2 :: Ls'))) {{(1 : Fin 6)}}> encRs R1) := by
        dsimp only [evalCfg, prependOnes, encLs]; execute
      exact ⟨step_B_valid h (fun hc => absurd hc (Nat.succ_ne_zero _)) hbin,
        stepPlus_trans hs1 (step_B_some 1 (.z1 d2 :: Ls') R1 s' h)⟩

theorem step_AL_after_drain_halts (Ls : List LBlock) (R1 : List RBlock)
    (h : stepALAfterDrain Ls R1 = none) :
    ∃ cfg', ((evalCfg (.mAL, 0, Ls, R1)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  cases Ls with
  | nil =>
    simp only [stepALAfterDrain] at h
    have hs1 : (evalCfg (.mAL, 0, [], R1)) [target_tm]⊢⁺
        ((prependOnes 1 (encLs [])) {{(1 : Fin 6)}}> encRs R1) := by
      dsimp only [evalCfg, prependOnes, encLs]; execute
    exact ⟨_, hs1, step_B_none 1 [] R1 h⟩
  | cons b Ls' =>
    cases b with
    | z1 d2 =>
      simp only [stepALAfterDrain] at h
      have hs1 : (evalCfg (.mAL, 0, .z1 d2 :: Ls', R1)) [target_tm]⊢⁺
          ((prependOnes (d2 + 2) (encLs Ls')) {{(1 : Fin 6)}}> encRs R1) := by
        dsimp only [evalCfg, prependOnes, encLs]; execute
      exact ⟨_, hs1, step_B_none (d2 + 2) Ls' R1 h⟩
    | z2 d2 =>
      simp only [stepALAfterDrain] at h
      have hs1 : (evalCfg (.mAL, 0, .z2 d2 :: Ls', R1)) [target_tm]⊢⁺
          ((prependOnes 1 (encLs (.z1 d2 :: Ls'))) {{(1 : Fin 6)}}> encRs R1) := by
        dsimp only [evalCfg, prependOnes, encLs]; execute
      exact ⟨_, hs1, step_B_none 1 (.z1 d2 :: Ls') R1 h⟩

theorem validStepBIn_push0R_of_validAL1 {Ls : List LBlock} {Rs : List RBlock}
    (hv : ValidSeg (.mAL, 1, Ls, Rs)) : ValidStepBIn (push0R Rs) := by
  rcases hv with ⟨_, hm⟩
  dsimp only [ValidSeg] at hm
  rcases Rs with _ | ⟨⟨_ | _ | z, _ | o⟩, rest⟩
  · trivial
  · cases hm
  · cases hm
  · rcases hm with ⟨_, hrt⟩ | hrt
    · exact hrt
    · exact validRTail_tail hrt
  · exact hm
  · cases z <;> exact (validRTail_z_irrel _ _ 0 rest).mp hm
  · cases z <;> exact hm

theorem step_AL_sound (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (s' : SegState)
    (hv : ValidSeg (.mAL, l1, Ls, Rs)) (h : stepAL l1 Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mAL, l1, Ls, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases l1 with _ | _ | d
  · rcases hv with ⟨hl, hm⟩
    have hLs : Ls = [] := hl rfl; subst hLs
    simp only [stepAL] at h
    have hrt : ValidRTail Rs := by
      dsimp only [ValidSeg] at hm
      rcases Rs with _ | ⟨⟨_ | _ | z, _ | o⟩, rest⟩
      · trivial
      · cases hm
      · cases hm
      · rcases hm with ⟨hl1, _⟩ | hrt
        · cases hl1
        · exact hrt
      · exact hm
      · exact hm
      · exact hm
    have hs1 : (evalCfg (.mAL, 0, [], Rs)) [target_tm]⊢⁺
        ((prependOnes 1 (encLs [])) {{(1 : Fin 6)}}> encRs Rs) := by
      dsimp only [evalCfg, prependOnes, encLs]; execute
    exact ⟨step_B_valid h (fun hc => absurd hc (Nat.succ_ne_zero _)) (validStepBIn_of_tail hrt),
      stepPlus_trans hs1 (step_B_some 1 [] Rs s' h)⟩
  · -- l1 = 1
    have hbin : ValidStepBIn (push0R Rs) := validStepBIn_push0R_of_validAL1 hv
    dsimp only [stepAL] at h
    split at h
    · rename_i o2 rest2
      simp only [Option.some.injEq] at h; subst h
      rcases hv with ⟨_, hm⟩
      dsimp only [ValidSeg] at hm
      have hrt : ValidRTail (.mk 0 o2 :: rest2) := by
        rcases hm with ⟨_, hrt⟩ | hrt
        · exact hrt
        · exact hrt
      exact step_AL1_sweep Ls o2 rest2 hrt
    · rcases step_AL_after_drain_sound Ls (push0R Rs) s' hbin h with ⟨hv', hstep⟩
      exact ⟨hv', evalAL_drain_reach 1 Ls Rs hstep⟩
  · -- l1 = d + 2
    rcases hv with ⟨_, hm⟩
    have hrt : ValidRTail Rs := by
      dsimp only [ValidSeg] at hm
      rcases Rs with _ | ⟨⟨_ | _ | z, _ | o⟩, rest⟩
      · trivial
      · cases hm
      · cases hm
      · rcases hm with ⟨hl1, _⟩ | hrt
        · cases hl1
        · exact hrt
      · exact hm
      · exact hm
      · exact hm
    have hbin : ValidStepBIn (push0RN (d + 2) Rs) :=
      validStepBIn_of_tail (validRTail_push0RN (d + 2) hrt)
    simp only [stepAL] at h
    rcases step_AL_after_drain_sound Ls (push0RN (d + 2) Rs) s' hbin h with ⟨hv', hstep⟩
    exact ⟨hv', evalAL_drain_reach (d + 2) Ls Rs hstep⟩

theorem step_AL_halts (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock)
    (hv : ValidSeg (.mAL, l1, Ls, Rs)) (h : stepAL l1 Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mAL, l1, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases l1 with _ | _ | d
  · rcases hv with ⟨hl, _⟩
    have hLs : Ls = [] := hl rfl; subst hLs
    simp only [stepAL] at h
    have hs1 : (evalCfg (.mAL, 0, [], Rs)) [target_tm]⊢⁺
        ((prependOnes 1 (encLs [])) {{(1 : Fin 6)}}> encRs Rs) := by
      dsimp only [evalCfg, prependOnes, encLs]; execute
    exact ⟨_, hs1, step_B_none 1 [] Rs h⟩
  · dsimp only [stepAL] at h
    split at h
    · cases h
    · rcases step_AL_after_drain_halts Ls (push0R Rs) h with ⟨cfg', hp, hn⟩
      exact ⟨cfg', evalAL_drain_reach 1 Ls Rs hp, hn⟩
  · simp only [stepAL] at h
    rcases step_AL_after_drain_halts Ls (push0RN (d + 2) Rs) h with ⟨cfg', hp, hn⟩
    exact ⟨cfg', evalAL_drain_reach (d + 2) Ls Rs hp, hn⟩

theorem tr_EL_1 (l : zB) (Rs : List RBlock) :
    (((1 : Fin 2) >> l) <{{(4 : Fin 6)}} encRs Rs) [target_tm]⊢⁺
      (l <{{(4 : Fin 6)}} encRs (push1R Rs)) := by
  rw [← cons_one_encRs]
  execute

theorem evalEL_drain_reach (k : ℕ) (Ls : List LBlock) (Rs : List RBlock)
    {cfg' : Cfg (Fin 2) (Fin 6)}
    (h_end : (evalCfg (.mEL, 0, Ls, push1RN k Rs)) [target_tm]⊢⁺ cfg') :
    (evalCfg (.mEL, k, Ls, Rs)) [target_tm]⊢⁺ cfg' := by
  induction k generalizing Rs with
  | zero => exact h_end
  | succ k ih =>
    have h1 : (evalCfg (.mEL, k + 1, Ls, Rs)) [target_tm]⊢⁺
        evalCfg (.mEL, k, Ls, push1R Rs) := by
      dsimp only [evalCfg, prependOnes]
      exact tr_EL_1 _ Rs
    exact stepPlus_trans h1 (ih (push1R Rs) h_end)

/-- Leftward `.mEL` transition. -/
def stepEL (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) : Option SegState :=
  match l1 with
  | 0 => some (.mAL, 0, [], push0R Rs)
  | d + 1 =>
    let R1 := push0R (push1RN (d + 1) Rs)
    match Ls with
    | [] => some (.mAL, 0, [], R1)
    | .z1 d2 :: Ls' => some (.mAL, d2 + 1, Ls', R1)
    | .z2 d2 :: Ls' => stepB (d2 + 2) Ls' R1

theorem validAL_of_push0R_nonempty {l1 : ℕ} {Ls : List LBlock} {R0 : List RBlock}
    (hl : l1 = 0 → Ls = []) (hne : R0 ≠ []) (hrt : ValidRTail (push0R R0)) :
    ValidSeg (.mAL, l1, Ls, push0R R0) := by
  rcases R0 with _ | ⟨⟨z, o⟩, rest⟩
  · exact absurd rfl hne
  · refine ⟨hl, ?_⟩
    simp only [push0R] at hrt ⊢
    rcases z with _ | z'
    · cases o with
      | zero => exact Or.inr hrt
      | succ o' => exact hrt
    · cases o <;> exact hrt

theorem push1RN_nonempty (k : ℕ) {Rs : List RBlock} (hne : Rs ≠ []) :
    push1RN k Rs ≠ [] := by
  induction k generalizing Rs with
  | zero => exact hne
  | succ k ih =>
    apply ih
    rcases Rs with _ | ⟨⟨_ | z, o⟩, rest⟩
    · exact absurd rfl hne
    · simp [push1R]
    · simp [push1R]

theorem step_EL_sound (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (s' : SegState)
    (hv : ValidSeg (.mEL, l1, Ls, Rs)) (h : stepEL l1 Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mEL, l1, Ls, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hl, hm⟩
  rcases Rs with _ | ⟨⟨_ | _ | z, _ | _ | o⟩, rest⟩ <;> try cases hm
  -- Now Rs = .mk 1 (o + 2) :: rest and hm : ValidRTail (.mk 1 (o + 2) :: rest)
  cases l1 with
  | zero =>
    have hLs : Ls = [] := hl rfl; subst hLs
    simp only [stepEL, Option.some.injEq] at h; subst h
    refine ⟨⟨fun _ => rfl, hm⟩, ?_⟩
    dsimp only [evalCfg, prependOnes, encLs]
    rw [← cons_zero_encRs]
    execute
  | succ d =>
    have hrt1 : ValidRTail (push0R (push1RN (d + 1) (.mk 1 (o + 2) :: rest))) :=
      validRTail_push1RN_mEL d o rest hm
    have hne1 : push1RN (d + 1) (.mk 1 (o + 2) :: rest) ≠ [] :=
      push1RN_nonempty (d + 1) (by simp)
    cases Ls with
    | nil =>
      simp only [stepEL, Option.some.injEq] at h; subst h
      refine ⟨validAL_of_push0R_nonempty (fun _ => rfl) hne1 hrt1,
        evalEL_drain_reach (d + 1) [] _ ?_⟩
      dsimp only [evalCfg, prependOnes, encLs]
      rw [← cons_zero_encRs]
      execute
    | cons b Ls' =>
      cases b with
      | z1 d2 =>
        simp only [stepEL, Option.some.injEq] at h; subst h
        refine ⟨validAL_of_push0R_nonempty (fun hc => absurd hc (Nat.succ_ne_zero _)) hne1 hrt1,
          evalEL_drain_reach (d + 1) (.z1 d2 :: Ls') _ ?_⟩
        dsimp only [evalCfg, prependOnes, encLs]
        rw [← cons_zero_encRs]
        execute
      | z2 d2 =>
        simp only [stepEL] at h
        have hmid : (evalCfg (.mEL, 0, .z2 d2 :: Ls', push1RN (d + 1) (.mk 1 (o + 2) :: rest)))
            [target_tm]⊢⁺
            ((prependOnes (d2 + 2) (encLs Ls')) {{(1 : Fin 6)}}>
              encRs (push0R (push1RN (d + 1) (.mk 1 (o + 2) :: rest)))) := by
          dsimp only [evalCfg, prependOnes, encLs]
          rw [← cons_zero_encRs]
          execute
        exact ⟨step_B_valid h (fun hc => absurd hc (Nat.succ_ne_zero _)) (validStepBIn_of_tail hrt1),
          stepPlus_trans (evalEL_drain_reach (d + 1) (.z2 d2 :: Ls') _ hmid)
            (step_B_some (d2 + 2) Ls' _ s' h)⟩

theorem step_EL_halts (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock)
    (hv : ValidSeg (.mEL, l1, Ls, Rs)) (h : stepEL l1 Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mEL, l1, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨hl, hm⟩
  rcases Rs with _ | ⟨⟨_ | _ | z, _ | _ | o⟩, rest⟩ <;> try cases hm
  cases l1 with
  | zero => simp [stepEL] at h
  | succ d =>
    cases Ls with
    | nil => simp [stepEL] at h
    | cons b Ls' =>
      cases b with
      | z1 d2 => simp [stepEL] at h
      | z2 d2 =>
        simp only [stepEL] at h
        have hmid : (evalCfg (.mEL, 0, .z2 d2 :: Ls', push1RN (d + 1) (.mk 1 (o + 2) :: rest)))
            [target_tm]⊢⁺
            ((prependOnes (d2 + 2) (encLs Ls')) {{(1 : Fin 6)}}>
              encRs (push0R (push1RN (d + 1) (.mk 1 (o + 2) :: rest)))) := by
          dsimp only [evalCfg, prependOnes, encLs]
          rw [← cons_zero_encRs]
          execute
        exact ⟨_, evalEL_drain_reach (d + 1) (.z2 d2 :: Ls') _ hmid,
          step_B_none (d2 + 2) Ls' _ h⟩

/-- Leftward `.mDL` transition. -/
def stepDL (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) : Option SegState :=
  match l1 with
  | 0 => some (.mDL, 0, [], push1R Rs)
  | 1 =>
    let R2 := push0R (push0R Rs)
    match Ls with
    | [] => some (.mAL, 0, [], R2)
    | .z1 d2 :: Ls' => some (.mAL, d2 + 1, Ls', R2)
    | .z2 d2 :: Ls' => stepB (d2 + 2) Ls' R2
  | d + 2 => some (.mEL, d + 1, Ls, push0R Rs)

theorem step_DL_sound (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (s' : SegState)
    (hv : ValidSeg (.mDL, l1, Ls, Rs)) (h : stepDL l1 Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mDL, l1, Ls, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hl, hm⟩
  rcases Rs with _ | ⟨⟨_ | z, _ | _ | o⟩, rest⟩ <;> try cases hm
  -- Rs = .mk 0 (o + 2) :: rest, hm : ValidRTail Rs
  rcases l1 with _ | _ | d
  · have hLs : Ls = [] := hl rfl; subst hLs
    simp only [stepDL, Option.some.injEq] at h; subst h
    refine ⟨⟨fun _ => rfl, hm⟩, ?_⟩
    dsimp only [evalCfg, prependOnes, encLs]
    rw [← cons_one_encRs]
    execute
  · cases Ls with
    | nil =>
      simp only [stepDL, Option.some.injEq] at h; subst h
      refine ⟨⟨fun _ => rfl, hm⟩, ?_⟩
      dsimp only [evalCfg, prependOnes, encLs]
      rw [← cons_zero_encRs, ← cons_zero_encRs]
      execute
    | cons b Ls' =>
      cases b with
      | z1 d2 =>
        simp only [stepDL, Option.some.injEq] at h; subst h
        refine ⟨⟨fun hc => absurd hc (Nat.succ_ne_zero _), hm⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, encLs]
        rw [← cons_zero_encRs, ← cons_zero_encRs]
        execute
      | z2 d2 =>
        simp only [stepDL] at h
        have hs1 : (evalCfg (.mDL, 1, .z2 d2 :: Ls', .mk 0 (o + 2) :: rest)) [target_tm]⊢⁺
            ((prependOnes (d2 + 2) (encLs Ls')) {{(1 : Fin 6)}}>
              encRs (push0R (push0R (.mk 0 (o + 2) :: rest)))) := by
          dsimp only [evalCfg, prependOnes, encLs]
          rw [← cons_zero_encRs, ← cons_zero_encRs]
          execute
        have hbin : ValidStepBIn (push0R (push0R (.mk 0 (o + 2) :: rest))) :=
          validStepBIn_of_tail (validRTail_push0R (validRTail_push0R hm))
        exact ⟨step_B_valid h (fun hc => absurd hc (Nat.succ_ne_zero _)) hbin,
          stepPlus_trans hs1 (step_B_some (d2 + 2) Ls' _ s' h)⟩
  · simp only [stepDL, Option.some.injEq] at h; subst h
    refine ⟨⟨fun hc => absurd hc (Nat.succ_ne_zero _), hm⟩, ?_⟩
    dsimp only [evalCfg, prependOnes]
    rw [← cons_zero_encRs]
    execute

theorem step_DL_halts (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock)
    (hv : ValidSeg (.mDL, l1, Ls, Rs)) (h : stepDL l1 Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mDL, l1, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨hl, hm⟩
  rcases Rs with _ | ⟨⟨_ | z, _ | _ | o⟩, rest⟩ <;> try cases hm
  rcases l1 with _ | _ | d
  · simp [stepDL] at h
  · cases Ls with
    | nil => simp [stepDL] at h
    | cons b Ls' =>
      cases b with
      | z1 d2 => simp [stepDL] at h
      | z2 d2 =>
        simp only [stepDL] at h
        have hs1 : (evalCfg (.mDL, 1, .z2 d2 :: Ls', .mk 0 (o + 2) :: rest)) [target_tm]⊢⁺
            ((prependOnes (d2 + 2) (encLs Ls')) {{(1 : Fin 6)}}>
              encRs (push0R (push0R (.mk 0 (o + 2) :: rest)))) := by
          dsimp only [evalCfg, prependOnes, encLs]
          rw [← cons_zero_encRs, ← cons_zero_encRs]
          execute
        exact ⟨_, hs1, step_B_none (d2 + 2) Ls' _ h⟩
  · simp [stepDL] at h

/-- Rightward `.mDR00` transition. -/
def stepDR00 (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) : Option SegState :=
  match Rs with
  | [] => some (.mDL, l1, Ls, [.mk 0 2])
  | .mk 0 0 :: rest => stepB (l1 + 1) Ls (push0R (push0R (push0R rest)))
  | .mk 0 (o + 1) :: rest => stepB (l1 + 1) Ls (push0R (push0R (.mk 0 o :: rest)))
  | .mk (z + 1) o :: rest => some (.mDL, l1, Ls, push1R (push1R (push1R (.mk z o :: rest))))

theorem step_DR00_sound (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (s' : SegState)
    (hv : ValidSeg (.mDR00, l1, Ls, Rs)) (h : stepDR00 l1 Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mDR00, l1, Ls, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hl, hm⟩
  dsimp only [ValidSeg] at hm
  rcases Rs with _ | ⟨⟨_ | z, _ | o⟩, rest⟩
  · simp only [stepDR00, Option.some.injEq] at h; subst h
    refine ⟨⟨hl, trivial⟩, ?_⟩
    dsimp only [evalCfg, encRs, prependZeros, prependOnes]
    execute
  · -- .mk 0 0 :: rest, hm : ValidRTail rest
    simp only [stepDR00] at h
    have hrt3 : ValidRTail (push0R (push0R (push0R rest))) :=
      validRTail_push0R (validRTail_push0R (validRTail_push0R hm))
    have hs1 : (evalCfg (.mDR00, l1, Ls, .mk 0 0 :: rest)) [target_tm]⊢⁺
        ((prependOnes (l1 + 1) (encLs Ls)) {{(1 : Fin 6)}}>
          encRs (push0R (push0R (push0R rest)))) := by
      dsimp only [evalCfg, prependOnes]
      rw [← cons_zero_encRs, ← cons_zero_encRs, ← cons_zero_encRs]
      dsimp only [encRs, prependZeros, prependOnes]
      execute
    exact ⟨step_B_valid h (fun hc => absurd hc (Nat.succ_ne_zero _)) (validStepBIn_of_tail hrt3),
      stepPlus_trans hs1 (step_B_some (l1 + 1) Ls _ s' h)⟩
  · -- .mk 0 (o + 1) :: rest, hm : ValidRTail rest
    simp only [stepDR00, push0R, stepB, Option.some.injEq] at h; subst h
    have hs1 : (evalCfg (.mDR00, l1, Ls, .mk 0 (o + 1) :: rest)) [target_tm]⊢⁺
        ((prependOnes (l1 + 1) (encLs Ls)) {{(1 : Fin 6)}}>
          encRs (.mk 2 o :: rest)) := by
      dsimp only [evalCfg, prependOnes, encRs, prependZeros]
      execute
    have hv' : ValidSeg (.mDR00, l1 + 1, Ls, .mk 0 o :: rest) := by
      refine ⟨fun hc => absurd hc (Nat.succ_ne_zero _), ?_⟩
      dsimp only [ValidRHead, ValidRTail] at hm
      cases o <;> exact hm
    exact ⟨hv', stepPlus_trans hs1 (step_B_some (l1 + 1) Ls (.mk 2 o :: rest) _ rfl)⟩
  · -- .mk (z + 1) 0 :: rest
    simp only [stepDR00, Option.some.injEq] at h; subst h
    dsimp only [ValidRHead] at hm
    refine ⟨⟨hl, ?_⟩, ?_⟩
    · cases z with
      | zero =>
        have hrt_rest : ValidRTail rest := validRTail_tail hm
        exact hrt_rest
      | succ z' => exact (validRTail_z_irrel (z' + 2) z' 0 rest).mp hm
    · dsimp only [evalCfg]
      rw [← cons_one_encRs, ← cons_one_encRs, ← cons_one_encRs]
      dsimp only [encRs, prependZeros]
      execute
  · -- .mk (z + 1) (o + 1) :: rest
    simp only [stepDR00, Option.some.injEq] at h; subst h
    dsimp only [ValidRHead, ValidRTail] at hm
    refine ⟨⟨hl, ?_⟩, ?_⟩
    · cases z <;> exact hm
    · dsimp only [evalCfg]
      rw [← cons_one_encRs, ← cons_one_encRs, ← cons_one_encRs]
      dsimp only [encRs, prependZeros]
      execute

theorem step_DR00_halts (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock)
    (_ : ValidSeg (.mDR00, l1, Ls, Rs)) (h : stepDR00 l1 Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mDR00, l1, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases Rs with _ | ⟨⟨_ | z, _ | o⟩, rest⟩
  · simp [stepDR00] at h
  · simp only [stepDR00] at h
    have hs1 : (evalCfg (.mDR00, l1, Ls, .mk 0 0 :: rest)) [target_tm]⊢⁺
        ((prependOnes (l1 + 1) (encLs Ls)) {{(1 : Fin 6)}}>
          encRs (push0R (push0R (push0R rest)))) := by
      dsimp only [evalCfg, prependOnes]
      rw [← cons_zero_encRs, ← cons_zero_encRs, ← cons_zero_encRs]
      dsimp only [encRs, prependZeros, prependOnes]
      execute
    exact ⟨_, hs1, step_B_none (l1 + 1) Ls _ h⟩
  · simp [stepDR00, push0R, stepB] at h
  · simp [stepDR00] at h
  · simp [stepDR00] at h

/-- Rightward `.mER000` transition. -/
def stepER000 (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) : Option SegState :=
  match Rs with
  | [] =>
    let p := push100L l1 Ls
    stepB p.1 p.2 []
  | .mk 0 0 :: rest =>
    let p := push10L l1 Ls
    stepB p.1 p.2 (push0R (push1R (push0R rest)))
  | .mk 0 (o + 1) :: rest =>
    let p := push10L l1 Ls
    stepB p.1 p.2 (push0R (push1R (.mk 0 o :: rest)))
  | .mk (z + 1) o :: rest =>
    let p := push100L l1 Ls
    stepB p.1 p.2 (.mk (z + 1) o :: rest)

theorem push10L_pos (l1 : ℕ) (Ls : List LBlock) : (push10L l1 Ls).1 = 0 → (push10L l1 Ls).2 = [] := by
  cases l1 <;> intro h <;> cases h

theorem push100L_pos (l1 : ℕ) (Ls : List LBlock) : (push100L l1 Ls).1 = 0 → (push100L l1 Ls).2 = [] := by
  cases l1 <;> intro h <;> cases h

theorem step_ER000_sound (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (s' : SegState)
    (hv : ValidSeg (.mER000, l1, Ls, Rs)) (h : stepER000 l1 Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mER000, l1, Ls, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hl, hm⟩
  dsimp only [ValidSeg] at hm
  rcases Rs with _ | ⟨⟨_ | z, _ | o⟩, rest⟩
  · simp only [stepER000] at h
    have hs1 : (evalCfg (.mER000, l1, Ls, [])) [target_tm]⊢⁺
        ((prependOnes (push100L l1 Ls).1 (encLs (push100L l1 Ls).2)) {{(1 : Fin 6)}}> encRs []) := by
      dsimp only [evalCfg, encRs]
      rw [← cons_100_encL l1 Ls hl]
      execute
    exact ⟨step_B_valid h (push100L_pos l1 Ls) trivial,
      stepPlus_trans hs1 (step_B_some _ _ [] s' h)⟩
  · -- .mk 0 0 :: rest, hm : ValidRTail rest
    simp only [stepER000] at h
    dsimp only [ValidRHead] at hm
    have hs1 : (evalCfg (.mER000, l1, Ls, .mk 0 0 :: rest)) [target_tm]⊢⁺
        ((prependOnes (push10L l1 Ls).1 (encLs (push10L l1 Ls).2)) {{(1 : Fin 6)}}>
          encRs (push0R (push1R (push0R rest)))) := by
      dsimp only [evalCfg]
      rw [← cons_10_encL l1 Ls hl, ← cons_zero_encRs, ← cons_one_encRs, ← cons_zero_encRs]
      dsimp only [encRs, prependZeros, prependOnes]
      execute
    have hv' : ValidSeg s' := by
      rcases rest with _ | ⟨⟨z1, o1⟩, rest1⟩
      · simp only [push0R, push1R, stepB, Option.some.injEq] at h; subst h
        exact ⟨push10L_pos l1 Ls, trivial⟩
      · simp only [push0R, push1R, stepB, Option.some.injEq] at h; subst h
        refine ⟨push10L_pos l1 Ls, ?_⟩
        have hrt1 : ValidRTail (.mk (z1 + 1) o1 :: rest1) :=
          (validRTail_z_irrel z1 (z1 + 1) o1 rest1).mp hm
        rcases z1 with _ | z1'
        · rcases o1 with _ | o1'
          · rcases rest1 with _ | ⟨⟨_ | z2, o2⟩, rest2⟩
            · trivial
            · exact validRHead_of_tail hrt1
            · cases hm
          · exact validRHead_of_tail hrt1
        · exact validRHead_of_tail hrt1
    exact ⟨hv', stepPlus_trans hs1 (step_B_some _ _ _ s' h)⟩
  · -- .mk 0 (o + 1) :: rest, hm : ValidRTail rest
    simp only [stepER000, push1R, push0R, stepB, Option.some.injEq] at h; subst h
    dsimp only [ValidRHead, ValidRTail] at hm
    have hs1 : (evalCfg (.mER000, l1, Ls, .mk 0 (o + 1) :: rest)) [target_tm]⊢⁺
        ((prependOnes (push10L l1 Ls).1 (encLs (push10L l1 Ls).2)) {{(1 : Fin 6)}}>
          encRs (.mk 1 (o + 1) :: rest)) := by
      dsimp only [evalCfg]
      rw [← cons_10_encL l1 Ls hl]
      dsimp only [encRs, prependZeros, prependOnes]
      execute
    have hv' : ValidSeg (.mFR00, (push10L l1 Ls).1, (push10L l1 Ls).2, .mk 0 o :: rest) := by
      refine ⟨push10L_pos l1 Ls, ?_⟩
      cases o <;> exact hm
    exact ⟨hv', stepPlus_trans hs1 (step_B_some _ _ (.mk 1 (o + 1) :: rest) _ rfl)⟩
  · -- .mk (z + 1) 0 :: rest
    simp only [stepER000] at h
    dsimp only [ValidRHead] at hm
    have hs1 : (evalCfg (.mER000, l1, Ls, .mk (z + 1) 0 :: rest)) [target_tm]⊢⁺
        ((prependOnes (push100L l1 Ls).1 (encLs (push100L l1 Ls).2)) {{(1 : Fin 6)}}>
          encRs (.mk (z + 1) 0 :: rest)) := by
      dsimp only [evalCfg]
      rw [← cons_100_encL l1 Ls hl]
      dsimp only [encRs, prependZeros, prependOnes]
      execute
    exact ⟨step_B_valid h (push100L_pos l1 Ls) (validStepBIn_of_tail hm),
      stepPlus_trans hs1 (step_B_some _ _ _ s' h)⟩
  · -- .mk (z + 1) (o + 1) :: rest
    simp only [stepER000] at h
    dsimp only [ValidRHead] at hm
    have hs1 : (evalCfg (.mER000, l1, Ls, .mk (z + 1) (o + 1) :: rest)) [target_tm]⊢⁺
        ((prependOnes (push100L l1 Ls).1 (encLs (push100L l1 Ls).2)) {{(1 : Fin 6)}}>
          encRs (.mk (z + 1) (o + 1) :: rest)) := by
      dsimp only [evalCfg]
      rw [← cons_100_encL l1 Ls hl]
      dsimp only [encRs, prependZeros, prependOnes]
      execute
    exact ⟨step_B_valid h (push100L_pos l1 Ls) (validStepBIn_of_tail hm),
      stepPlus_trans hs1 (step_B_some _ _ _ s' h)⟩

theorem step_ER000_halts (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock)
    (hv : ValidSeg (.mER000, l1, Ls, Rs)) (h : stepER000 l1 Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mER000, l1, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨hl, _⟩
  rcases Rs with _ | ⟨⟨_ | z, _ | o⟩, rest⟩
  · simp [stepER000, stepB] at h
  · rcases rest with _ | ⟨⟨z1, o1⟩, rest1⟩ <;> simp [stepER000, push0R, push1R, stepB] at h
  · simp [stepER000, push1R, push0R, stepB] at h
  · simp [stepER000, stepB] at h
    cases z <;> cases h
  · simp [stepER000, stepB] at h
    cases z <;> cases h

/-- Rightward `.mFR00` transition. -/
def stepFR00 (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) : Option SegState :=
  match Rs with
  | [] =>
    let p := push100L l1 Ls
    stepB (p.1 + 1) p.2 []
  | .mk 0 0 :: rest => some (.mER000, l1, Ls, push0R rest)
  | .mk 0 (o + 1) :: rest => some (.mER000, l1, Ls, .mk 0 o :: rest)
  | .mk 1 0 :: rest =>
    let p := push100L l1 Ls
    some (.mAL, p.1, p.2, push0R (push0R rest))
  | .mk 1 (o + 1) :: rest =>
    let p := push100L l1 Ls
    some (.mAL, p.1, p.2, push0R (.mk 0 o :: rest))
  | .mk (z + 2) o :: rest =>
    let p := push100L l1 Ls
    stepB (p.1 + 1) p.2 (.mk z o :: rest)

theorem push100L_fst_eq_one (l1 : ℕ) (Ls : List LBlock) : (push100L l1 Ls).1 = 1 := by
  cases l1 <;> rfl

theorem step_FR00_sound (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (s' : SegState)
    (hv : ValidSeg (.mFR00, l1, Ls, Rs)) (h : stepFR00 l1 Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mFR00, l1, Ls, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hl, hm⟩
  dsimp only [ValidSeg] at hm
  rcases Rs with _ | ⟨⟨_ | _ | z, _ | o⟩, rest⟩
  · simp only [stepFR00] at h
    have hs1 : (evalCfg (.mFR00, l1, Ls, [])) [target_tm]⊢⁺
        ((prependOnes ((push100L l1 Ls).1 + 1) (encLs (push100L l1 Ls).2))
          {{(1 : Fin 6)}}> encRs []) := by
      dsimp only [evalCfg, prependOnes, encRs]
      rw [← cons_100_encL l1 Ls hl]
      execute
    exact ⟨step_B_valid h (fun hc => absurd hc (Nat.succ_ne_zero _)) trivial,
      stepPlus_trans hs1 (step_B_some _ _ [] s' h)⟩
  · -- .mk 0 0 :: rest, hm : ValidRTail rest
    simp only [stepFR00, Option.some.injEq] at h; subst h
    dsimp only [ValidRHead] at hm
    refine ⟨⟨hl, validRHead_of_tail (validRTail_push0R hm)⟩, ?_⟩
    dsimp only [evalCfg]
    rw [← cons_zero_encRs]
    dsimp only [encRs, prependZeros, prependOnes]
    execute
  · -- .mk 0 (o + 1) :: rest, hm : ValidRTail rest
    simp only [stepFR00, Option.some.injEq] at h; subst h
    dsimp only [ValidRHead, ValidRTail] at hm
    have hv' : ValidRHead (.mk 0 o :: rest) := by
      cases o <;> exact hm
    refine ⟨⟨hl, hv'⟩, ?_⟩
    dsimp only [evalCfg, encRs, prependZeros, prependOnes]
    execute
  · -- .mk 1 0 :: rest
    simp only [stepFR00, Option.some.injEq] at h; subst h
    have hrt_rest : ValidRTail rest := by
      rcases rest with _ | ⟨⟨_ | z2, o2⟩, rest2⟩
      · trivial
      · exact hm
      · cases hm
    have hv' : ValidSeg (.mAL, (push100L l1 Ls).1, (push100L l1 Ls).2, push0R (push0R rest)) := by
      rcases rest with _ | ⟨⟨z2, o2⟩, rest2⟩
      · exact ⟨push100L_pos l1 Ls, trivial⟩
      · refine ⟨push100L_pos l1 Ls, ?_⟩
        simp only [push0R]
        have hrt2 := validRTail_push0R (validRTail_push0R hrt_rest)
        simp only [push0R] at hrt2
        cases o2 <;> exact hrt2
    refine ⟨hv', ?_⟩
    dsimp only [evalCfg]
    rw [← cons_100_encL l1 Ls hl, ← cons_zero_encRs, ← cons_zero_encRs]
    dsimp only [encRs, prependZeros, prependOnes]
    execute
  · -- .mk 1 (o + 1) :: rest, hm : ValidRTail rest
    simp only [stepFR00, Option.some.injEq] at h; subst h
    dsimp only [ValidRHead, ValidRTail] at hm
    have hv' : ValidSeg (.mAL, (push100L l1 Ls).1, (push100L l1 Ls).2, push0R (.mk 0 o :: rest)) := by
      refine ⟨push100L_pos l1 Ls, ?_⟩
      simp only [push0R]
      cases o with
      | zero => exact Or.inl ⟨push100L_fst_eq_one l1 Ls, hm⟩
      | succ o' => exact hm
    refine ⟨hv', ?_⟩
    dsimp only [evalCfg]
    rw [← cons_100_encL l1 Ls hl, ← cons_zero_encRs]
    dsimp only [encRs, prependZeros, prependOnes]
    execute
  · -- .mk (z + 2) 0 :: rest
    simp only [stepFR00] at h
    dsimp only [ValidRHead] at hm
    have hrt_z : ValidRTail (.mk z 0 :: rest) := (validRTail_z_irrel (z + 2) z 0 rest).mp hm
    have hs1 : (evalCfg (.mFR00, l1, Ls, .mk (z + 2) 0 :: rest)) [target_tm]⊢⁺
        ((prependOnes ((push100L l1 Ls).1 + 1) (encLs (push100L l1 Ls).2))
          {{(1 : Fin 6)}}> encRs (.mk z 0 :: rest)) := by
      dsimp only [evalCfg, prependOnes]
      rw [← cons_100_encL l1 Ls hl]
      dsimp only [encRs, prependZeros, prependOnes]
      execute
    exact ⟨step_B_valid h (fun hc => absurd hc (Nat.succ_ne_zero _)) (validStepBIn_of_tail hrt_z),
      stepPlus_trans hs1 (step_B_some _ _ _ s' h)⟩
  · -- .mk (z + 2) (o + 1) :: rest
    simp only [stepFR00] at h
    dsimp only [ValidRHead] at hm
    have hs1 : (evalCfg (.mFR00, l1, Ls, .mk (z + 2) (o + 1) :: rest)) [target_tm]⊢⁺
        ((prependOnes ((push100L l1 Ls).1 + 1) (encLs (push100L l1 Ls).2))
          {{(1 : Fin 6)}}> encRs (.mk z (o + 1) :: rest)) := by
      dsimp only [evalCfg, prependOnes]
      rw [← cons_100_encL l1 Ls hl]
      dsimp only [encRs, prependZeros, prependOnes]
      execute
    have hrt_zo : ValidRTail (.mk z (o + 1) :: rest) :=
      (validRTail_z_irrel (z + 2) z (o + 1) rest).mp hm
    exact ⟨step_B_valid h (fun hc => absurd hc (Nat.succ_ne_zero _)) (validStepBIn_of_tail hrt_zo),
      stepPlus_trans hs1 (step_B_some _ _ _ s' h)⟩

theorem step_FR00_halts (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock)
    (hv : ValidSeg (.mFR00, l1, Ls, Rs)) (h : stepFR00 l1 Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mFR00, l1, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨hl, _⟩
  rcases Rs with _ | ⟨⟨_ | _ | z, _ | o⟩, rest⟩
  · simp [stepFR00, stepB] at h
  · simp [stepFR00] at h
  · simp [stepFR00] at h
  · simp [stepFR00] at h
  · simp [stepFR00] at h
  · simp only [stepFR00] at h
    have hs1 : (evalCfg (.mFR00, l1, Ls, .mk (z + 2) 0 :: rest)) [target_tm]⊢⁺
        ((prependOnes ((push100L l1 Ls).1 + 1) (encLs (push100L l1 Ls).2))
          {{(1 : Fin 6)}}> encRs (.mk z 0 :: rest)) := by
      dsimp only [evalCfg, prependOnes]
      rw [← cons_100_encL l1 Ls hl]
      dsimp only [encRs, prependZeros, prependOnes]
      execute
    exact ⟨_, hs1, step_B_none _ _ _ h⟩
  · simp only [stepFR00] at h
    have hs1 : (evalCfg (.mFR00, l1, Ls, .mk (z + 2) (o + 1) :: rest)) [target_tm]⊢⁺
        ((prependOnes ((push100L l1 Ls).1 + 1) (encLs (push100L l1 Ls).2))
          {{(1 : Fin 6)}}> encRs (.mk z (o + 1) :: rest)) := by
      dsimp only [evalCfg, prependOnes]
      rw [← cons_100_encL l1 Ls hl]
      dsimp only [encRs, prependZeros, prependOnes]
      execute
    exact ⟨_, hs1, step_B_none _ _ _ h⟩

/-- Macro-transition function on `SegState`. -/
def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mAL => stepAL s.2.1 s.2.2.1 s.2.2.2
  | .mDL => stepDL s.2.1 s.2.2.1 s.2.2.2
  | .mDR00 => stepDR00 s.2.1 s.2.2.1 s.2.2.2
  | .mEL => stepEL s.2.1 s.2.2.1 s.2.2.2
  | .mER000 => stepER000 s.2.1 s.2.2.1 s.2.2.2
  | .mFR00 => stepFR00 s.2.1 s.2.2.1 s.2.2.2

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, l1, Ls, Rs⟩
  cases m with
  | mAL => exact step_AL_sound l1 Ls Rs s' hv h
  | mDL => exact step_DL_sound l1 Ls Rs s' hv h
  | mDR00 => exact step_DR00_sound l1 Ls Rs s' hv h
  | mEL => exact step_EL_sound l1 Ls Rs s' hv h
  | mER000 => exact step_ER000_sound l1 Ls Rs s' hv h
  | mFR00 => exact step_FR00_sound l1 Ls Rs s' hv h

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases hsm : stepMacro s with
  | some s' =>
    rcases segmented_step_sound s s' hv hsm with ⟨hv', hstep⟩
    exact ⟨evalCfg s', hstep, Or.inl ⟨s', hv', rfl⟩⟩
  | none =>
    rcases s with ⟨m, l1, Ls, Rs⟩
    cases m with
    | mAL =>
      rcases step_AL_halts l1 Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mDL =>
      rcases step_DL_halts l1 Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mDR00 =>
      rcases step_DR00_halts l1 Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mEL =>
      rcases step_EL_halts l1 Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mER000 =>
      rcases step_ER000_halts l1 Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mFR00 =>
      rcases step_FR00_halts l1 Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩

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
    ⟨[.mAL, .mDL, .mDR00, .mEL, .mER000, .mFR00], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LA_0RCHHH_0RD0RF_1LD0LE_0LA1LE_1RA0RE
