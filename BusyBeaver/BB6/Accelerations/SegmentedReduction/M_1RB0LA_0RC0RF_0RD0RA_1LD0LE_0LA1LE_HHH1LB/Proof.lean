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
# Busy Beaver Machine `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_HHH1LB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 1, Stmt.write 1 Dir.left)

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

/-- Boundary head modes for `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB`. -/
inductive SegMode where
  | mB
  | mE
deriving DecidableEq, Repr

/-- Left half-tape block after leading `1^a`: `.z1 d` (`0 1^{d+1}`) or `.z2 d` (`00 1^{d+1}`). -/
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

/-- Codeword for `LBlock`: `0^k :: 1^(d+1)` (`1 ≤ k ≤ 2`), forbidding `[0, 0, 0, 1]`. -/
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

/-- Right-stack validity: every single-`1` block (`o = 0`) is either terminal or followed by `z = 0`. -/
def ValidRTail : List RBlock → Prop
  | [] => True
  | .mk _ (_ + 1) :: rest => ValidRTail rest
  | .mk _ 0 :: [] => True
  | .mk _ 0 :: .mk 0 o2 :: rest => ValidRTail (.mk 0 o2 :: rest)
  | .mk _ 0 :: .mk (_ + 1) _ :: _ => False

/-- Structural validity invariant on `SegState`. -/
def ValidSeg (s : SegState) : Prop :=
  match s.1 with
  | .mB => ValidRTail s.2.2.2
  | .mE => match s.2.2.2 with
    | .mk 0 (_ + 2) :: _ => ValidRTail s.2.2.2
    | _ => False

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
  rcases s with ⟨_, a, Ls, _⟩
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  change (([1] : List (Fin 2)) ^ a) +> evalSegmentedHalf [.finWord (Ls.map lBlockWord)] = _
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
  | succ _ ih =>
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
  | succ _ => rfl

theorem validSeg_implies_tail (s : SegState) (hv : ValidSeg s) : ValidRTail s.2.2.2 := by
  rcases s with ⟨m, a, Ls, Rs⟩
  cases m with
  | mB => exact hv
  | mE =>
    rcases Rs with _ | ⟨⟨_ | z, _ | _ | o⟩, rest⟩ <;> try cases hv
    exact hv

theorem noFactor_101001_prependZeros (z : ℕ) (u : zB)
    (hu : WordRunStack.NoFactor [1, 0, 1, 0, 0, 1] u) :
    WordRunStack.NoFactor [1, 0, 1, 0, 0, 1] (prependZeros z u) := by
  induction z with
  | zero => exact hu
  | succ _ ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [1, 0, 1, 0, 0, 1] 0 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_101001_prependOnes_1cons (o : ℕ) (v : zB)
    (hv : WordRunStack.NoFactor [1, 0, 1, 0, 0, 1] ((1 : Fin 2) >> v)) :
    WordRunStack.NoFactor [1, 0, 1, 0, 0, 1] ((1 : Fin 2) >> prependOnes o v) := by
  induction o with
  | zero => exact hv
  | succ _ ih =>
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

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [1, 0, 1, 0, 0, 1]
    (fun s hv => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_101001_encRs_tail s.2.2.2 (validSeg_implies_tail s hv))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Evaluates a segmented state into a concrete machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := prependOnes s.2.1 (encLs s.2.2.1)
  let Rb := encRs s.2.2.2
  match s.1 with
  | .mB => ((1 : Fin 2) >> Lb) {{(1 : Fin 6)}}> Rb
  | .mE => Lb <{{(4 : Fin 6)}} ((0 : Fin 2) >> Rb)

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
    rintro ⟨_, a, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mE =>
    refine ⟨4, .id [], .id [0], by decide, by decide, ?_⟩
    rintro ⟨_, a, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))

def s₀ : SegState := (.mB, 0, [], [])

theorem valid_s₀ : ValidSeg s₀ := trivial

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalCfg, s₀, prependOnes, encLs, encRs]
  execute

/-- Prepends `[0]` onto `encRs Rs`. -/
def push0R : List RBlock → List RBlock
  | [] => []
  | .mk z o :: Rs => .mk (z + 1) o :: Rs

/-- Prepends `n` zeros onto `encRs Rs`. -/
def push0RN : ℕ → List RBlock → List RBlock
  | 0, Rs => Rs
  | n + 1, Rs => push0RN n (push0R Rs)

theorem cons_zero_encRs (Rs : List RBlock) :
    ((0 : Fin 2) >> encRs Rs) = encRs (push0R Rs) := by
  cases Rs with
  | nil => simp [push0R, encRs, zero_cons_default]
  | cons b rest =>
    cases b with
    | mk z o => rfl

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
  | succ _ ih => exact ih (validRTail_push0R h)

/-- Prepends `111` onto `encRs rest`. -/
def addTop3R : List RBlock → List RBlock
  | [] => [.mk 0 2]
  | .mk 0 o :: rest => .mk 0 (o + 3) :: rest
  | .mk (z + 1) o :: rest => .mk 0 2 :: .mk z o :: rest

theorem encRs_addTop3R (rest : List RBlock) :
    ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRs rest) = encRs (addTop3R rest) := by
  rcases rest with _ | ⟨⟨_ | z, o⟩, rest'⟩
  · simp [addTop3R, encRs, prependZeros, prependOnes, zero_cons_default]
  · rfl
  · rfl

theorem validSeg_mE_addTop3R (a : ℕ) (Ls : List LBlock) {rest : List RBlock}
    (h : ValidRTail rest) : ValidSeg (.mE, a, Ls, addTop3R rest) := by
  rcases rest with _ | ⟨⟨_ | z, o⟩, rest'⟩
  · trivial
  · dsimp only [ValidSeg, addTop3R, ValidRTail]
    exact validRTail_tail h
  · dsimp only [ValidSeg, addTop3R, ValidRTail]
    exact (validRTail_z_irrel (z + 1) z o rest').mp h

/-- Halting configuration at `F0` reached from `Rs = .mk 0 0 :: rest` in `.mB`. -/
def cfgHalt (l r : zB) : Cfg (Fin 2) (Fin 6) :=
  ((0 : Fin 2) >> (1 : Fin 2) >> l) {{(5 : Fin 6)}}> ((0 : Fin 2) >> r)

theorem step_cfgHalt_isNone (l r : zB) :
    (step target_tm (cfgHalt l r)).isNone := by
  simp [cfgHalt, step, target_tm, Turing.ListBlank.head_cons]

theorem step_mB_halt (a : ℕ) (Ls : List LBlock) (rest : List RBlock) :
    (evalCfg (.mB, a, Ls, .mk 0 0 :: rest)) [target_tm]⊢⁺
      cfgHalt (prependOnes a (encLs Ls)) (encRs rest) := by
  dsimp only [evalCfg, cfgHalt, encRs, prependZeros, prependOnes]
  execute

/-- Sweeps consecutive `.mk 0 1` (`110`) blocks on `List RBlock` from `.mB`. -/
def nextSweep2 : List RBlock → ℕ → List LBlock → SegState
  | [], a, Ls => (.mB, 0, .z2 a :: Ls, [])
  | .mk 0 1 :: rest, a, Ls => nextSweep2 rest 0 (.z2 a :: Ls)
  | .mk 0 0 :: rest, a, Ls => (.mB, 0, .z2 a :: Ls, .mk 0 0 :: rest)
  | .mk 0 (o + 2) :: rest, a, Ls => (.mB, 0, .z2 a :: Ls, .mk 0 (o + 2) :: rest)
  | .mk (z + 1) o :: rest, a, Ls => (.mB, 0, .z2 a :: Ls, .mk (z + 1) o :: rest)

theorem tr_mB_z0_o1 (a : ℕ) (Ls : List LBlock) (rest : List RBlock) :
    (evalCfg (.mB, a, Ls, .mk 0 1 :: rest)) [target_tm]⊢⁺
      evalCfg (.mB, 0, .z2 a :: Ls, rest) := by
  dsimp only [evalCfg, encRs, prependZeros, prependOnes, encLs]
  execute

theorem sweep_mB_z0_o1 (rest : List RBlock) (a : ℕ) (Ls : List LBlock) :
    (evalCfg (.mB, a, Ls, .mk 0 1 :: rest)) [target_tm]⊢⁺
      evalCfg (nextSweep2 rest a Ls) := by
  induction rest generalizing a Ls with
  | nil => exact tr_mB_z0_o1 a Ls []
  | cons b rest' ih =>
    rcases b with ⟨_ | z, _ | _ | o⟩
    · exact tr_mB_z0_o1 a Ls (.mk 0 0 :: rest')
    · exact stepPlus_trans (tr_mB_z0_o1 a Ls (.mk 0 1 :: rest')) (ih 0 (.z2 a :: Ls))
    · exact tr_mB_z0_o1 a Ls (.mk 0 (o + 2) :: rest')
    · exact tr_mB_z0_o1 a Ls (.mk (z + 1) 0 :: rest')
    · exact tr_mB_z0_o1 a Ls (.mk (z + 1) 1 :: rest')
    · exact tr_mB_z0_o1 a Ls (.mk (z + 1) (o + 2) :: rest')

theorem validSeg_nextSweep2 (rest : List RBlock) (a : ℕ) (Ls : List LBlock)
    (h : ValidRTail rest) : ValidSeg (nextSweep2 rest a Ls) := by
  induction rest generalizing a Ls with
  | nil => trivial
  | cons b rest' ih =>
    rcases b with ⟨_ | z, _ | _ | o⟩
    · exact h
    · exact ih 0 (.z2 a :: Ls) (validRTail_tail h)
    · exact h
    · exact h
    · exact h
    · exact h

/-- Closed-form right sweep across `0 1^{o+1} 0` from `.mB`. -/
def sweep0Pos : ℕ → ℕ → List LBlock → List RBlock → SegState
  | 0, a, Ls, rest => (.mB, 0, .z2 a :: Ls, rest)
  | 1, a, Ls, rest => (.mB, 0, .z1 a :: Ls, push0R (push0R rest))
  | o + 2, a, Ls, rest => sweep0Pos o 0 (.z1 a :: Ls) rest

theorem sweep0Pos_reach : ∀ (o a : ℕ) (Ls : List LBlock) (rest : List RBlock),
    ((((1 : Fin 2) >> prependOnes a (encLs Ls)) {{(1 : Fin 6)}}>
      ((0 : Fin 2) >> (1 : Fin 2) >> prependOnes o ((0 : Fin 2) >> encRs rest)))
      [target_tm]⊢⁺ evalCfg (sweep0Pos o a Ls rest))
  | 0, a, Ls, rest => by
    dsimp only [sweep0Pos, evalCfg, prependOnes, encLs]
    execute
  | 1, a, Ls, rest => by
    dsimp only [sweep0Pos, evalCfg, prependOnes, encLs]
    rw [← cons_zero_encRs, ← cons_zero_encRs]
    execute
  | o + 2, a, Ls, rest => by
    have h4 : (((1 : Fin 2) >> prependOnes a (encLs Ls)) {{(1 : Fin 6)}}>
        ((0 : Fin 2) >> (1 : Fin 2) >> prependOnes (o + 2) ((0 : Fin 2) >> encRs rest)))
        [target_tm]⊢⁺
        (((1 : Fin 2) >> prependOnes 0 (encLs (.z1 a :: Ls))) {{(1 : Fin 6)}}>
          ((0 : Fin 2) >> (1 : Fin 2) >> prependOnes o ((0 : Fin 2) >> encRs rest))) := by
      dsimp only [prependOnes, encLs]
      execute
    exact stepPlus_trans h4 (sweep0Pos_reach o 0 (.z1 a :: Ls) rest)

theorem validSeg_sweep0Pos : ∀ (o a : ℕ) (Ls : List LBlock) (rest : List RBlock),
    ValidRTail rest → ValidSeg (sweep0Pos o a Ls rest)
  | 0, _, _, _, h => h
  | 1, _, _, _, h => validRTail_push0R (validRTail_push0R h)
  | o + 2, a, Ls, rest, h => validSeg_sweep0Pos o 0 (.z1 a :: Ls) rest h

theorem step_mB_z0_o2 (a : ℕ) (Ls : List LBlock) (rest : List RBlock) :
    (evalCfg (.mB, a, Ls, .mk 0 2 :: rest)) [target_tm]⊢⁺
      evalCfg (.mB, 0, .z1 a :: Ls, push0R (push0R rest)) := by
  dsimp only [evalCfg, encRs, prependZeros, prependOnes, encLs]
  rw [← cons_zero_encRs, ← cons_zero_encRs]
  execute

theorem step_mB_z0_osucc3 (o a : ℕ) (Ls : List LBlock) (rest : List RBlock) :
    (evalCfg (.mB, a, Ls, .mk 0 (o + 3) :: rest)) [target_tm]⊢⁺
      evalCfg (sweep0Pos o 0 (.z1 a :: Ls) rest) := by
  have h6 : (evalCfg (.mB, a, Ls, .mk 0 (o + 3) :: rest)) [target_tm]⊢⁺
      (((1 : Fin 2) >> prependOnes 0 (encLs (.z1 a :: Ls))) {{(1 : Fin 6)}}>
        ((0 : Fin 2) >> (1 : Fin 2) >> prependOnes o ((0 : Fin 2) >> encRs rest))) := by
    dsimp only [evalCfg, encRs, prependZeros, prependOnes, encLs]
    execute
  exact stepPlus_trans h6 (sweep0Pos_reach o 0 (.z1 a :: Ls) rest)

theorem tr_turnaround_entry (a : ℕ) (Ls : List LBlock) (rest : List RBlock) :
    ((((1 : Fin 2) >> prependOnes a (encLs Ls)) {{(1 : Fin 6)}}>
      ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRs rest))
      [target_tm]⊢⁺ evalCfg (.mE, a, Ls, addTop3R rest)) := by
  dsimp only [evalCfg]
  rw [← encRs_addTop3R]
  execute

theorem step_mB_nil (a : ℕ) (Ls : List LBlock) :
    (evalCfg (.mB, a, Ls, [])) [target_tm]⊢⁺ evalCfg (.mE, a, Ls, addTop3R []) := by
  have heq : evalCfg (.mB, a, Ls, []) =
      (((1 : Fin 2) >> prependOnes a (encLs Ls)) {{(1 : Fin 6)}}>
        ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRs [])) := by
    simp [evalCfg, encRs, zero_cons_default]
  rw [heq]
  exact tr_turnaround_entry a Ls []

theorem drain00_reach (d a : ℕ) (l r : zB) {cfg' : Cfg (Fin 2) (Fin 6)}
    (h_end : (((1 : Fin 2) >> prependOnes (a + d) l) {{(1 : Fin 6)}}>
      ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) [target_tm]⊢⁺ cfg') :
    (((1 : Fin 2) >> prependOnes a l) {{(1 : Fin 6)}}>
      ((0 : Fin 2) >> (0 : Fin 2) >> prependOnes d ((0 : Fin 2) >> r))) [target_tm]⊢⁺ cfg' := by
  induction d generalizing a with
  | zero =>
    have ha : a + 0 = a := by omega
    rw [ha] at h_end
    simpa [prependOnes] using h_end
  | succ d' ih =>
    have h5 : (((1 : Fin 2) >> prependOnes a l) {{(1 : Fin 6)}}>
        ((0 : Fin 2) >> (0 : Fin 2) >> prependOnes (d' + 1) ((0 : Fin 2) >> r)))
        [target_tm]⊢⁺
        (((1 : Fin 2) >> prependOnes (a + 1) l) {{(1 : Fin 6)}}>
          ((0 : Fin 2) >> (0 : Fin 2) >> prependOnes d' ((0 : Fin 2) >> r))) := by
      dsimp only [prependOnes]
      execute
    have ha : a + 1 + d' = a + (d' + 1) := by omega
    rw [← ha] at h_end
    exact stepPlus_trans h5 (ih (a + 1) h_end)

theorem step_mB_z2 (a o : ℕ) (Ls : List LBlock) (rest : List RBlock) :
    (evalCfg (.mB, a, Ls, .mk 2 o :: rest)) [target_tm]⊢⁺
      evalCfg (.mE, a + (o + 1), Ls, addTop3R rest) := by
  dsimp only [evalCfg, encRs, prependZeros]
  exact drain00_reach (o + 1) a (encLs Ls) (encRs rest)
    (tr_turnaround_entry (a + (o + 1)) Ls rest)

theorem step_mB_zsucc3 (a z o : ℕ) (Ls : List LBlock) (rest : List RBlock) :
    (evalCfg (.mB, a, Ls, .mk (z + 3) o :: rest)) [target_tm]⊢⁺
      evalCfg (.mE, a, Ls, addTop3R (.mk z o :: rest)) :=
  tr_turnaround_entry a Ls (.mk z o :: rest)

/-- Right-stack state after `.mE` sweeps `a` ones and steps onto state `A`. -/
def afterERight : ℕ → List RBlock → List RBlock
  | 0, Rs => push0R (push0R Rs)
  | a + 1, Rs => .mk 1 a :: Rs

theorem encRs_afterERight (a : ℕ) (Rs : List RBlock) :
    ((0 : Fin 2) >> prependOnes a ((0 : Fin 2) >> encRs Rs)) = encRs (afterERight a Rs) := by
  cases a with
  | zero =>
    dsimp only [afterERight, prependOnes]
    rw [cons_zero_encRs, cons_zero_encRs]
  | succ _ => rfl

theorem validRTail_afterERight (a : ℕ) {Rs : List RBlock}
    (hv : ValidSeg (.mE, a, [], Rs)) : ValidRTail (afterERight a Rs) := by
  rcases Rs with _ | ⟨⟨_ | z, _ | _ | o2⟩, rest⟩ <;> try cases hv
  rcases a with _ | _ | a'
  · exact validRTail_push0R (validRTail_push0R hv)
  · exact hv
  · exact hv

theorem sweepE_reach (a : ℕ) (l r : zB) {cfg' : Cfg (Fin 2) (Fin 6)}
    (h_end : (l <{{(4 : Fin 6)}} prependOnes a r) [target_tm]⊢⁺ cfg') :
    (prependOnes a l <{{(4 : Fin 6)}} r) [target_tm]⊢⁺ cfg' := by
  induction a generalizing r with
  | zero => exact h_end
  | succ k ih =>
    have h1 : (prependOnes (k + 1) l <{{(4 : Fin 6)}} r) [target_tm]⊢⁺
        (prependOnes k l <{{(4 : Fin 6)}} ((1 : Fin 2) >> r)) := by
      dsimp only [prependOnes]
      execute
    dsimp only [prependOnes] at h_end
    rw [← prependOnes_cons_right k r] at h_end
    exact stepPlus_trans h1 (ih ((1 : Fin 2) >> r) h_end)

theorem sweepA_reach (k : ℕ) (l : zB) (Rs : List RBlock) {cfg' : Cfg (Fin 2) (Fin 6)}
    (h_end : (l <{{(0 : Fin 6)}} encRs (push0RN k Rs)) [target_tm]⊢⁺ cfg') :
    (prependOnes k l <{{(0 : Fin 6)}} encRs Rs) [target_tm]⊢⁺ cfg' := by
  induction k generalizing Rs with
  | zero => exact h_end
  | succ k' ih =>
    have h1 : (prependOnes (k' + 1) l <{{(0 : Fin 6)}} encRs Rs) [target_tm]⊢⁺
        (prependOnes k' l <{{(0 : Fin 6)}} encRs (push0R Rs)) := by
      dsimp only [prependOnes]
      rw [← cons_zero_encRs]
      execute
    exact stepPlus_trans h1 (ih (push0R Rs) h_end)

/-- Successor state after `.mE` completes its left sweep. -/
def stepEOut (a : ℕ) (Ls : List LBlock) (Rs : List RBlock) : SegState :=
  let R0 := afterERight a Rs
  match Ls with
  | [] => (.mB, 0, [], R0)
  | .z2 d :: Ls1 => (.mB, d + 1, Ls1, R0)
  | .z1 d :: [] => (.mB, 0, [], push0RN (d + 1) R0)
  | .z1 d :: .z1 c :: Ls2 => (.mB, c + 1, Ls2, push0RN (d + 1) R0)
  | .z1 d :: .z2 c :: Ls2 => (.mB, 0, .z1 c :: Ls2, push0RN (d + 1) R0)

theorem step_mE_sound (a : ℕ) (Ls : List LBlock) (Rs : List RBlock)
    (hv : ValidSeg (.mE, a, Ls, Rs)) :
    ValidSeg (stepEOut a Ls Rs) ∧
      ((evalCfg (.mE, a, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepEOut a Ls Rs)) := by
  have hR0 : ValidRTail (afterERight a Rs) := validRTail_afterERight a hv
  dsimp only [evalCfg]
  refine ⟨?_, sweepE_reach a (encLs Ls) ((0 : Fin 2) >> encRs Rs) ?_⟩
  · rcases Ls with _ | ⟨d | d, _ | ⟨c | c, Ls2⟩⟩
    · exact hR0
    · exact validRTail_push0RN (d + 1) hR0
    · exact validRTail_push0RN (d + 1) hR0
    · exact validRTail_push0RN (d + 1) hR0
    · exact hR0
    · exact hR0
    · exact hR0
  · rcases Ls with _ | ⟨d | d, Ls1⟩
    · dsimp only [stepEOut, evalCfg, prependOnes, encLs]
      rw [← encRs_afterERight]
      execute
    · have hE0 : (encLs (.z1 d :: Ls1) <{{(4 : Fin 6)}}
          prependOnes a ((0 : Fin 2) >> encRs Rs)) [target_tm]⊢⁺
          (prependOnes (d + 1) (encLs Ls1) <{{(0 : Fin 6)}} encRs (afterERight a Rs)) := by
        dsimp only [encLs, prependOnes]
        rw [← encRs_afterERight]
        execute
      refine stepPlus_trans hE0 (sweepA_reach (d + 1) (encLs Ls1) (afterERight a Rs) ?_)
      rcases Ls1 with _ | ⟨c | c, Ls2⟩
      · dsimp only [stepEOut, evalCfg, prependOnes, encLs]
        execute
      · dsimp only [stepEOut, evalCfg, prependOnes, encLs]
        execute
      · dsimp only [stepEOut, evalCfg, prependOnes, encLs]
        execute
    · dsimp only [stepEOut, evalCfg, prependOnes, encLs]
      rw [← encRs_afterERight]
      execute

theorem segmented_step_sound (m : SegMode) (a : ℕ) (Ls : List LBlock) (Rs : List RBlock)
    (hv : ValidSeg (m, a, Ls, Rs)) :
    ∃ cfg', ((evalCfg (m, a, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mE =>
    rcases step_mE_sound a Ls Rs hv with ⟨hv', hstep⟩
    exact ⟨evalCfg (stepEOut a Ls Rs), hstep, Or.inl ⟨stepEOut a Ls Rs, hv', rfl⟩⟩
  | mB =>
    rcases Rs with _ | ⟨⟨_ | _ | _ | z, o⟩, rest⟩
    · exact ⟨evalCfg (.mE, a, Ls, addTop3R []), step_mB_nil a Ls,
        Or.inl ⟨(.mE, a, Ls, addTop3R []), validSeg_mE_addTop3R a Ls trivial, rfl⟩⟩
    · rcases o with _ | _ | _ | o'
      · exact ⟨_, step_mB_halt a Ls rest, Or.inr (step_cfgHalt_isNone _ _)⟩
      · have hrest : ValidRTail rest := validRTail_tail hv
        exact ⟨evalCfg (nextSweep2 rest a Ls), sweep_mB_z0_o1 rest a Ls,
          Or.inl ⟨nextSweep2 rest a Ls, validSeg_nextSweep2 rest a Ls hrest, rfl⟩⟩
      · have hrest : ValidRTail rest := validRTail_tail hv
        exact ⟨evalCfg (.mB, 0, .z1 a :: Ls, push0R (push0R rest)), step_mB_z0_o2 a Ls rest,
          Or.inl ⟨(.mB, 0, .z1 a :: Ls, push0R (push0R rest)),
            validRTail_push0R (validRTail_push0R hrest), rfl⟩⟩
      · have hrest : ValidRTail rest := validRTail_tail hv
        exact ⟨evalCfg (sweep0Pos o' 0 (.z1 a :: Ls) rest), step_mB_z0_osucc3 o' a Ls rest,
          Or.inl ⟨sweep0Pos o' 0 (.z1 a :: Ls) rest,
            validSeg_sweep0Pos o' 0 (.z1 a :: Ls) rest hrest, rfl⟩⟩
    · have hrest : ValidRTail rest := validRTail_tail hv
      exact ⟨evalCfg (sweep0Pos o a Ls rest), sweep0Pos_reach o a Ls rest,
        Or.inl ⟨sweep0Pos o a Ls rest, validSeg_sweep0Pos o a Ls rest hrest, rfl⟩⟩
    · have hrest : ValidRTail rest := validRTail_tail hv
      exact ⟨evalCfg (.mE, a + (o + 1), Ls, addTop3R rest), step_mB_z2 a o Ls rest,
        Or.inl ⟨(.mE, a + (o + 1), Ls, addTop3R rest),
          validSeg_mE_addTop3R (a + (o + 1)) Ls hrest, rfl⟩⟩
    · have hz : ValidRTail (.mk z o :: rest) := (validRTail_z_irrel (z + 3) z o rest).mp hv
      exact ⟨evalCfg (.mE, a, Ls, addTop3R (.mk z o :: rest)), step_mB_zsucc3 a z o Ls rest,
        Or.inl ⟨(.mE, a, Ls, addTop3R (.mk z o :: rest)),
          validSeg_mE_addTop3R a Ls hz, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2.1 s.2.2.2 hv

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
    ⟨[.mB, .mE], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_HHH1LB
