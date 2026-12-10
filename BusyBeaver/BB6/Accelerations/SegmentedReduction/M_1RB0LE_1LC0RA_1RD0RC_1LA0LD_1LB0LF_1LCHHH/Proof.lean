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
# Busy Beaver Machine `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LCHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 5, 1 => none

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

/-- Six directed boundary modes of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`. -/
inductive SegMode where
  | mAR
  | mBR
  | mDL
  | mEL0
  | mEL1
  | mEL2
deriving DecidableEq, Repr

/-- Prepends `n` ones onto a `ListBlank (Fin 2)` half-tape. -/
def prependOnes : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (1 : Fin 2) >> prependOnes n t

/-- Prepends `n` zeros onto a `ListBlank (Fin 2)` half-tape. -/
def prependZeros : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (0 : Fin 2) >> prependZeros n t

/-- Prepends `k` leading `0`-blocks (`zWord 0 = [1]`) onto a zero-run stack. -/
def zeroBlocks : ℕ → List ℕ → List ℕ
  | 0, Zs => Zs
  | k + 1, Zs => 0 :: zeroBlocks k Zs

/-- Zero-run codeword `z ↦ 0^z ++ [1]`. -/
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | z + 1 => 0 :: zWord z

/-- Direct right-folded zero-run stack encoding on `ListBlank (Fin 2)`. -/
def encZs : List ℕ → zB
  | [] => default
  | z :: Zs => prependZeros z ((1 : Fin 2) >> encZs Zs)

abbrev SegState := SegMode × ℕ × List ℕ × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Deep left stack invariant bounding zero-runs by `z ≤ 2`. -/
def ValidLs2 : List ℕ → Prop
  | [] => True
  | 0 :: rest => ValidLs2 rest
  | 1 :: rest => ValidLs2 rest
  | 2 :: rest => ValidLs2 rest
  | (_ + 3) :: _ => False

/-- Deep right stack invariant: every `0` or `z ≥ 2` block is immediately followed by `y + 1`. -/
def ValidR1 : List ℕ → Prop
  | [] => True
  | 0 :: [] => False
  | 0 :: 0 :: _ => False
  | 0 :: (y + 1) :: rest => ValidR1 ((y + 1) :: rest)
  | 1 :: rest => ValidR1 rest
  | (_ + 2) :: [] => False
  | (_ + 2) :: 0 :: _ => False
  | (_ + 2) :: (y + 1) :: rest => ValidR1 ((y + 1) :: rest)

/-- Right stack shapes starting with `1` followed by `(y + 1)` or `0 :: (y + 1)`. -/
def ValidR1Pos (Rs : List ℕ) : Prop :=
  (∃ y R', Rs = 1 :: (y + 1) :: R' ∧ ValidR1 ((y + 1) :: R')) ∨
  (∃ y R', Rs = 1 :: 0 :: (y + 1) :: R' ∧ ValidR1 ((y + 1) :: R'))

/-- Right stack shapes at `.mAR` when `Ls = 1 :: Lt` with `ValidLs2 Lt`. -/
def ValidRAR (Rs : List ℕ) : Prop :=
  Rs = [] ∨ Rs = [3] ∨
  (∃ r y R', Rs = (r + 2) :: (y + 1) :: R' ∧ ValidR1 ((y + 1) :: R')) ∨
  (∃ y R', Rs = 3 :: 0 :: (y + 1) :: R' ∧ ValidR1 ((y + 1) :: R'))

/-- Right stack shapes at `.mAR` when `Ls = 1 :: 3 :: L''` with `ValidLs2 L''`. -/
def ValidRARb3 (Rs : List ℕ) : Prop :=
  (∃ y R', Rs = 2 :: (y + 2) :: R' ∧ ValidR1 ((y + 2) :: R')) ∨
  (∃ r y R', Rs = (r + 4) :: (y + 1) :: R' ∧ ValidR1 ((y + 1) :: R'))

/-- Right stack shapes at `.mBR` when `Ls = 1 :: Lt` with `ValidLs2 Lt`. -/
def ValidRBR (Rs : List ℕ) : Prop :=
  Rs = [] ∨ Rs = [2] ∨
  (∃ r y R', Rs = (r + 1) :: (y + 1) :: R' ∧ ValidR1 ((y + 1) :: R')) ∨
  (∃ y R', Rs = 2 :: 0 :: (y + 1) :: R' ∧ ValidR1 ((y + 1) :: R'))

/-- Right stack shapes at `.mBR` when `Ls = 1 :: 3 :: L''` with `ValidLs2 L''`. -/
def ValidRBRb3 (Rs : List ℕ) : Prop :=
  (∃ y R', Rs = 1 :: (y + 2) :: R' ∧ ValidR1 ((y + 2) :: R')) ∨
  (∃ r y R', Rs = (r + 3) :: (y + 1) :: R' ∧ ValidR1 ((y + 1) :: R'))

/-- Right stack shapes at `.mEL2` when `Ls = 2 :: Lt` with `ValidLs2 Lt`. -/
def ValidREL2_2 (Rs : List ℕ) : Prop :=
  (∃ r y R', Rs = (r + 1) :: (y + 2) :: R' ∧ ValidR1 ((y + 2) :: R')) ∨
  (∃ y R', Rs = 1 :: 0 :: (y + 2) :: R' ∧ ValidR1 ((y + 2) :: R'))

/-- Right stack shapes at `.mEL2` when `Ls = []` or `Ls = 3 :: Lt` with `ValidLs2 Lt`. -/
def ValidREL2 (Rs : List ℕ) : Prop :=
  Rs = [1] ∨ ValidR1Pos Rs ∨
  (∃ r y R', Rs = (r + 2) :: (y + 2) :: R' ∧ ValidR1 ((y + 2) :: R'))

/-- Closed structural validity invariant on `SegState`. -/
def ValidSeg : SegState → Prop
  | (.mAR, k, Ls, Rs) =>
      k = 0 ∧
      ((∃ Lt, Ls = 1 :: Lt ∧ ValidLs2 Lt ∧ ValidRAR Rs) ∨
       (∃ L'', Ls = 1 :: 3 :: L'' ∧ ValidLs2 L'' ∧ ValidRARb3 Rs))
  | (.mBR, k, Ls, Rs) =>
      k = 1 ∧
      ((∃ Lt, Ls = 1 :: Lt ∧ ValidLs2 Lt ∧ ValidRBR Rs) ∨
       (∃ L'', Ls = 1 :: 3 :: L'' ∧ ValidLs2 L'' ∧ ValidRBRb3 Rs))
  | (.mDL, k, Ls, Rs) =>
      1 ≤ k ∧
      ((ValidLs2 Ls ∧ ∃ r y R', Rs = (r + 1) :: (y + 1) :: R' ∧ ValidR1 ((y + 1) :: R')) ∨
       ((∃ L', Ls = 3 :: L' ∧ ValidLs2 L') ∧
         ∃ y R', Rs = 1 :: (y + 1) :: R' ∧ ValidR1 ((y + 1) :: R')) ∨
       (k = 1 ∧ (∃ L'', Ls = 1 :: 3 :: L'' ∧ ValidLs2 L'') ∧
         ∃ R', Rs = 1 :: 1 :: R' ∧ ValidR1 (1 :: R')))
  | (.mEL0, k, Ls, Rs) =>
      1 ≤ k ∧ ValidLs2 Ls ∧ ∃ y R', Rs = 1 :: (y + 2) :: R' ∧ ValidR1 ((y + 2) :: R')
  | (.mEL1, k, Ls, Rs) =>
      k = 0 ∧ (∃ Lt, Ls = 1 :: Lt ∧ ValidLs2 Lt) ∧
      (∃ r y R', Rs = (r + 1) :: (y + 2) :: R' ∧ ValidR1 ((y + 2) :: R'))
  | (.mEL2, k, Ls, Rs) =>
      k = 0 ∧
      ((Ls = [] ∧ ValidREL2 Rs) ∨
       ((∃ Lt, Ls = 2 :: Lt ∧ ValidLs2 Lt) ∧ ValidREL2_2 Rs) ∨
       ((∃ Lt, Ls = 3 :: Lt ∧ ValidLs2 Lt) ∧ ValidREL2 Rs) ∨
       ((∃ Lt, (Ls = 4 :: Lt ∨ Ls = 5 :: Lt) ∧ ValidLs2 Lt) ∧ ValidR1Pos Rs) ∨
       ((∃ L'', (Ls = 3 :: 3 :: L'' ∨ Ls = 4 :: 3 :: L'') ∧ ValidLs2 L'') ∧ ValidR1Pos Rs))

/-- Two-region left half-tape: leading `[1]^k` unary sweep run `.reg` plus `0^z 1` block stack `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.1.map zWord)]

/-- Right half-tape `0^z 1` block stack `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.2.map zWord)]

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

theorem prependOnes_encZs (k : ℕ) (Zs : List ℕ) :
    prependOnes k (encZs Zs) = encZs (zeroBlocks k Zs) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prependOnes, zeroBlocks, encZs, prependZeros, ih]

theorem zWord_append (z : ℕ) (t : zB) :
    zWord z +> t = prependZeros z ((1 : Fin 2) >> t) := by
  induction z with
  | zero => rfl
  | succ z ih =>
    simp only [zWord, ListBlank.append_cons]
    exact congrArg ((0 : Fin 2) >> ·) ih

theorem evalSegmentedHalf_zWord :
    ∀ Zs : List ℕ, evalSegmentedHalf [.finWord (Zs.map zWord)] = encZs Zs
  | [] => by simp [encZs, evalSegmentedHalf, evalSegRegion]
  | z :: rest => by
    have ih := evalSegmentedHalf_zWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc]
    simp only [evalSegmentedHalf] at ih
    rw [ih]
    exact zWord_append z (encZs rest)

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = prependOnes s.2.1 (encZs s.2.2.1) := by
  rcases s with ⟨_, k, Ls, _⟩
  have h1 := evalSegmentedHalf_zWord Ls
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  simp only [evalSegmentedHalf] at h1
  rw [h1, ones_pow_append]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encZs s.2.2.2 := by
  rcases s with ⟨_, _, _, Rs⟩
  exact evalSegmentedHalf_zWord Rs

/-- Upper bound `z ≤ 5` on all left zero-run blocks (`NoFactor [0, 0, 0, 0, 0, 0, 1]`). -/
def AllLe5 : List ℕ → Prop
  | [] => True
  | z :: rest => z ≤ 5 ∧ AllLe5 rest

theorem validLs2_allLe5 : ∀ Ls : List ℕ, ValidLs2 Ls → AllLe5 Ls
  | [], _ => trivial
  | 0 :: rest, hv => ⟨by omega, validLs2_allLe5 rest hv⟩
  | 1 :: rest, hv => ⟨by omega, validLs2_allLe5 rest hv⟩
  | 2 :: rest, hv => ⟨by omega, validLs2_allLe5 rest hv⟩
  | (_ + 3) :: _, hv => by cases hv

theorem allLe5_zeroBlocks (k : ℕ) (Ls : List ℕ) (hL : AllLe5 Ls) :
    AllLe5 (zeroBlocks k Ls) := by
  induction k with
  | zero => exact hL
  | succ _ ih => exact ⟨by omega, ih⟩

theorem validSeg_allLe5 (s : SegState) (hv : ValidSeg s) : AllLe5 s.2.2.1 := by
  rcases s with ⟨m, k, Ls, Rs⟩
  cases m with
  | mAR =>
    rcases hv.2 with ⟨Lt, rfl, hLt, _⟩ | ⟨L'', rfl, hL'', _⟩
    · exact ⟨by omega, validLs2_allLe5 Lt hLt⟩
    · exact ⟨by omega, by omega, validLs2_allLe5 L'' hL''⟩
  | mBR =>
    rcases hv.2 with ⟨Lt, rfl, hLt, _⟩ | ⟨L'', rfl, hL'', _⟩
    · exact ⟨by omega, validLs2_allLe5 Lt hLt⟩
    · exact ⟨by omega, by omega, validLs2_allLe5 L'' hL''⟩
  | mDL =>
    rcases hv.2 with ⟨hL, _⟩ | ⟨⟨L', rfl, hL'⟩, _⟩ | ⟨_, ⟨L'', rfl, hL''⟩, _⟩
    · exact validLs2_allLe5 Ls hL
    · exact ⟨by omega, validLs2_allLe5 L' hL'⟩
    · exact ⟨by omega, by omega, validLs2_allLe5 L'' hL''⟩
  | mEL0 => exact validLs2_allLe5 Ls hv.2.1
  | mEL1 =>
    rcases hv.2.1 with ⟨Lt, rfl, hLt⟩
    exact ⟨by omega, validLs2_allLe5 Lt hLt⟩
  | mEL2 =>
    rcases hv.2 with ⟨rfl, _⟩ | ⟨⟨Lt, rfl, hLt⟩, _⟩ | ⟨⟨Lt, rfl, hLt⟩, _⟩ |
        ⟨⟨Lt, rfl | rfl, hLt⟩, _⟩ | ⟨⟨L'', rfl | rfl, hL''⟩, _⟩
    · trivial
    · exact ⟨by omega, validLs2_allLe5 Lt hLt⟩
    · exact ⟨by omega, validLs2_allLe5 Lt hLt⟩
    · exact ⟨by omega, validLs2_allLe5 Lt hLt⟩
    · exact ⟨by omega, validLs2_allLe5 Lt hLt⟩
    · exact ⟨by omega, by omega, validLs2_allLe5 L'' hL''⟩
    · exact ⟨by omega, by omega, validLs2_allLe5 L'' hL''⟩

theorem noFactor_6z1_prependZeros (z : ℕ) (hz : z ≤ 5) (v : zB)
    (hv : WordRunStack.NoFactor [0, 0, 0, 0, 0, 0, 1] v) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 0, 1] (prependZeros z ((1 : Fin 2) >> v)) := by
  have h0 : WordRunStack.NoFactor [0, 0, 0, 0, 0, 0, 1] ((1 : Fin 2) >> v) :=
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 0, 1] 1 _ hv 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  rcases z with _ | _ | _ | _ | _ | _ | z
  · exact h0
  · dsimp only [prependZeros]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 0, 1] 0 _ h0 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  · dsimp only [prependZeros]
    have h1 := WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 0, 1] 0 _ h0 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 0, 1] 0 _ h1 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  · dsimp only [prependZeros]
    have h1 := WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 0, 1] 0 _ h0 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    have h2 := WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 0, 1] 0 _ h1 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 0, 1] 0 _ h2 3 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
        WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  · dsimp only [prependZeros]
    have h1 := WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 0, 1] 0 _ h0 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    have h2 := WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 0, 1] 0 _ h1 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    have h3 := WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 0, 1] 0 _ h2 3 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
        WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 0, 1] 0 _ h3 4 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
        WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  · dsimp only [prependZeros]
    have h1 := WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 0, 1] 0 _ h0 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    have h2 := WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 0, 1] 0 _ h1 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    have h3 := WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 0, 1] 0 _ h2 3 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
        WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    have h4 := WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 0, 1] 0 _ h3 4 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
        WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 0, 1] 0 _ h4 5 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
        WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  · omega

theorem noFactor_6z1_encZs :
    ∀ Zs : List ℕ, AllLe5 Zs → WordRunStack.NoFactor [0, 0, 0, 0, 0, 0, 1] (encZs Zs)
  | [], _ => WordRunStack.noFactor_default [0, 0, 0, 0, 0, 0, 1] 6 (by decide) (by decide)
  | z :: rest, ⟨hz, hrest⟩ =>
      noFactor_6z1_prependZeros z hz (encZs rest) (noFactor_6z1_encZs rest hrest)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 0, 0, 0, 1]
    (fun s hv => by
      rw [evalSegmentedHalf_segsL, prependOnes_encZs]
      exact noFactor_6z1_encZs (zeroBlocks s.2.1 s.2.2.1)
        (allLe5_zeroBlocks s.2.1 s.2.2.1 (validSeg_allLe5 s hv)))

/-- Right stack invariant ensuring every `0`-block is followed by `y + 1` (`NoFactor [1, 1, 1]`). -/
def No00 : List ℕ → Prop
  | [] => True
  | 0 :: [] => False
  | 0 :: 0 :: _ => False
  | 0 :: (y + 1) :: rest => No00 ((y + 1) :: rest)
  | (_ + 1) :: rest => No00 rest

theorem validR1_no00 : ∀ Rs : List ℕ, ValidR1 Rs → No00 Rs
  | [], _ => trivial
  | 0 :: [], hv => hv
  | 0 :: 0 :: _, hv => hv
  | 0 :: (y + 1) :: rest, hv => validR1_no00 ((y + 1) :: rest) hv
  | 1 :: rest, hv => validR1_no00 rest hv
  | (_ + 2) :: [], hv => by cases hv
  | (_ + 2) :: 0 :: _, hv => by cases hv
  | (_ + 2) :: (y + 1) :: rest, hv => validR1_no00 ((y + 1) :: rest) hv

theorem validR1Pos_no00 {Rs : List ℕ} (h : ValidR1Pos Rs) : No00 Rs := by
  rcases h with ⟨y, R', rfl, hR⟩ | ⟨y, R', rfl, hR⟩ <;> exact validR1_no00 ((y + 1) :: R') hR

theorem validSeg_no00 (s : SegState) (hv : ValidSeg s) : No00 s.2.2.2 := by
  rcases s with ⟨m, k, Ls, Rs⟩
  cases m with
  | mAR =>
    rcases hv.2 with ⟨_, _, _, rfl | rfl | ⟨r, y, R', rfl, hR⟩ | ⟨y, R', rfl, hR⟩⟩ |
        ⟨_, _, _, ⟨y, R', rfl, hR⟩ | ⟨r, y, R', rfl, hR⟩⟩
    · trivial
    · trivial
    · exact validR1_no00 ((y + 1) :: R') hR
    · exact validR1_no00 ((y + 1) :: R') hR
    · exact validR1_no00 ((y + 2) :: R') hR
    · exact validR1_no00 ((y + 1) :: R') hR
  | mBR =>
    rcases hv.2 with ⟨_, _, _, rfl | rfl | ⟨r, y, R', rfl, hR⟩ | ⟨y, R', rfl, hR⟩⟩ |
        ⟨_, _, _, ⟨y, R', rfl, hR⟩ | ⟨r, y, R', rfl, hR⟩⟩
    · trivial
    · trivial
    · exact validR1_no00 ((y + 1) :: R') hR
    · exact validR1_no00 ((y + 1) :: R') hR
    · exact validR1_no00 ((y + 2) :: R') hR
    · exact validR1_no00 ((y + 1) :: R') hR
  | mDL =>
    rcases hv.2 with ⟨_, r, y, R', rfl, hR⟩ | ⟨_, y, R', rfl, hR⟩ | ⟨_, _, R', rfl, hR⟩
    · exact validR1_no00 ((y + 1) :: R') hR
    · exact validR1_no00 ((y + 1) :: R') hR
    · exact validR1_no00 (1 :: R') hR
  | mEL0 =>
    rcases hv.2.2 with ⟨y, R', rfl, hR⟩
    exact validR1_no00 ((y + 2) :: R') hR
  | mEL1 =>
    rcases hv.2.2 with ⟨r, y, R', rfl, hR⟩
    exact validR1_no00 ((y + 2) :: R') hR
  | mEL2 =>
    rcases hv.2 with ⟨_, rfl | h1p | ⟨r, y, R', rfl, hR⟩⟩ |
        ⟨_, ⟨r, y, R', rfl, hR⟩ | ⟨y, R', rfl, hR⟩⟩ |
        ⟨_, rfl | h1p | ⟨r, y, R', rfl, hR⟩⟩ | ⟨_, h1p⟩ | ⟨_, h1p⟩
    · trivial
    · exact validR1Pos_no00 h1p
    · exact validR1_no00 ((y + 2) :: R') hR
    · exact validR1_no00 ((y + 2) :: R') hR
    · exact validR1_no00 ((y + 2) :: R') hR
    · trivial
    · exact validR1Pos_no00 h1p
    · exact validR1_no00 ((y + 2) :: R') hR
    · exact validR1Pos_no00 h1p
    · exact validR1Pos_no00 h1p

theorem noFactor_111_prependZeros (d : ℕ) (u : zB)
    (hu : WordRunStack.NoFactor [1, 1, 1] u) :
    WordRunStack.NoFactor [1, 1, 1] (prependZeros d u) := by
  induction d with
  | zero => exact hu
  | succ _ ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] 0 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_111_encZs :
    ∀ Rs : List ℕ, No00 Rs → WordRunStack.NoFactor [1, 1, 1] (encZs Rs)
  | [], _ => WordRunStack.noFactor_default [1, 1, 1] 0 (by decide) (by decide)
  | 0 :: [], hv => by cases hv
  | 0 :: 0 :: _, hv => by cases hv
  | 0 :: (y + 1) :: rest, hv => by
    have ih := noFactor_111_encZs ((y + 1) :: rest) hv
    exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] 1 _ ih 1 (by decide)
      (by rw [WordRunStack.nth_cons_one]; simp [encZs, prependZeros, WordRunStack.nth_cons_zero])
  | (z + 1) :: rest, hv => by
    have ih := noFactor_111_encZs rest hv
    have h1 : WordRunStack.NoFactor [1, 1, 1] ((1 : Fin 2) >> encZs rest) := by
      rcases rest with _ | ⟨_ | y, rest2⟩
      · exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] 1 _ ih 1 (by decide)
          (by rw [WordRunStack.nth_cons_one]; simp [encZs])
      · rcases rest2 with _ | ⟨_ | y2, rest3⟩
        · cases hv
        · cases hv
        · exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] 1 _ ih 2 (by decide)
            (by
              dsimp only [encZs, prependZeros]
              rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]
              decide)
      · exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] 1 _ ih 1 (by decide)
          (by rw [WordRunStack.nth_cons_one]; simp [encZs, prependZeros, WordRunStack.nth_cons_zero])
    exact noFactor_111_prependZeros (z + 1) ((1 : Fin 2) >> encZs rest) h1

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [1, 1, 1]
    (fun s hv => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_111_encZs s.2.2.2 (validSeg_no00 s hv))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Evaluates a segmented state into a concrete machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := prependOnes s.2.1 (encZs s.2.2.1)
  let Rb := encZs s.2.2.2
  match s.1 with
  | .mAR => Lb {{(0 : Fin 6)}}> Rb
  | .mBR => Lb {{(1 : Fin 6)}}> Rb
  | .mDL => Lb <{{(3 : Fin 6)}} Rb
  | .mEL0 => Lb <{{(4 : Fin 6)}} Rb
  | .mEL1 => Lb <{{(4 : Fin 6)}} Rb
  | .mEL2 => Lb <{{(4 : Fin 6)}} Rb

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
  | mAR =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mBR =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mDL =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mEL0 =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mEL1 =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mEL2 =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))

def s₀ : SegState := (.mAR, 0, [1], [2, 1])

theorem valid_s₀ : ValidSeg s₀ :=
  ⟨rfl, Or.inl ⟨[], rfl, trivial, Or.inr (Or.inr (Or.inl ⟨0, 0, [], rfl, trivial⟩))⟩⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prependOnes, encZs, prependZeros]
  execute

/-- Pops the leading bit from a zero-run encoded half-tape `Zs`. -/
def popBitZ : List ℕ → Fin 2 × List ℕ
  | [] => (0, [])
  | 0 :: Zs' => (1, Zs')
  | (z + 1) :: Zs' => (0, z :: Zs')

/-- Pushes a leading `0` onto a zero-run encoded half-tape `Zs`. -/
def pushZeroZ : List ℕ → List ℕ
  | [] => []
  | z :: Zs' => (z + 1) :: Zs'

theorem encZs_unfold (Zs : List ℕ) :
    encZs Zs = (popBitZ Zs).1 >> encZs (popBitZ Zs).2 := by
  rcases Zs with _ | ⟨_ | r, R'⟩
  · simp [encZs, popBitZ]
  · rfl
  · rfl

theorem encZs_pushZeroZ (Zs : List ℕ) :
    encZs (pushZeroZ Zs) = (0 : Fin 2) >> encZs Zs := by
  rcases Zs with _ | ⟨z, Zs'⟩
  · simp [pushZeroZ, encZs]
  · rfl

theorem popBitZ_pushZeroZ_fst (Zs : List ℕ) : (popBitZ (pushZeroZ Zs)).1 = 0 := by
  rcases Zs with _ | ⟨z, Zs'⟩ <;> rfl

theorem validR1_cons_pos (r y : ℕ) (R' : List ℕ) (hR : ValidR1 ((y + 1) :: R')) :
    ValidR1 ((r + 1) :: (y + 1) :: R') := by
  rcases r with _ | d <;> exact hR

theorem validR1_succ2_inv {y : ℕ} {R' : List ℕ} (hR : ValidR1 ((y + 2) :: R')) :
    ∃ z R2, R' = (z + 1) :: R2 ∧ ValidR1 ((z + 1) :: R2) := by
  rcases R' with _ | ⟨_ | z, R2⟩
  · cases hR
  · cases hR
  · exact ⟨z, R2, rfl, hR⟩

theorem validR1Pos_of_validR1_succ2 (y : ℕ) (R' : List ℕ) (hR : ValidR1 ((y + 2) :: R')) :
    ValidR1Pos (1 :: y :: R') := by
  rcases validR1_succ2_inv hR with ⟨z, R2, rfl, hRz⟩
  rcases y with _ | y'
  · exact Or.inr ⟨z, R2, rfl, hRz⟩
  · exact Or.inl ⟨y', (z + 1) :: R2, rfl, validR1_cons_pos y' z R2 hRz⟩

theorem validR1Pos_cons_any (r y : ℕ) (R' : List ℕ) (hR : ValidR1 ((y + 1) :: R')) :
    ValidR1Pos (1 :: r :: (y + 1) :: R') := by
  rcases r with _ | r'
  · exact Or.inr ⟨y, R', rfl, hR⟩
  · exact Or.inl ⟨r', (y + 1) :: R', rfl, validR1_cons_pos r' y R' hR⟩

theorem validRAR_pushZeroZ2 (R' : List ℕ) (hR : ValidR1 R') :
    ValidRAR (pushZeroZ (pushZeroZ R')) := by
  rcases R' with _ | ⟨_ | _ | d, R2⟩
  · exact Or.inl rfl
  · rcases R2 with _ | ⟨_ | z, R3⟩
    · cases hR
    · cases hR
    · exact Or.inr (Or.inr (Or.inl ⟨0, z, R3, rfl, hR⟩))
  · rcases R2 with _ | ⟨_ | z, R3⟩
    · exact Or.inr (Or.inl rfl)
    · rcases R3 with _ | ⟨_ | z2, R4⟩
      · cases hR
      · cases hR
      · exact Or.inr (Or.inr (Or.inr ⟨z2, R4, rfl, hR⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨1, z, R3, rfl, hR⟩))
  · rcases R2 with _ | ⟨_ | z, R3⟩
    · cases hR
    · cases hR
    · exact Or.inr (Or.inr (Or.inl ⟨d + 2, z, R3, rfl, hR⟩))

/-- Routes an `E<` boundary configuration `(k = 0, Ls, Rs)` to `.mEL0`, `.mEL1`, or `.mEL2`. -/
def dispatchEL : List ℕ → List ℕ → SegState
  | 0 :: Ls', Rs => (.mEL0, 1, Ls', Rs)
  | 1 :: Ls', Rs => (.mEL1, 0, 1 :: Ls', Rs)
  | Ls, Rs => (.mEL2, 0, Ls, Rs)

theorem evalCfg_dispatchEL (Ls Rs : List ℕ) :
    evalCfg (dispatchEL Ls Rs) = (encZs Ls) <{{(4 : Fin 6)}} (encZs Rs) := by
  rcases Ls with _ | ⟨_ | _ | z, Ls'⟩ <;> rfl

theorem validSeg_dispatchEL_ls2 {Ls : List ℕ} {y : ℕ} {R' : List ℕ}
    (hL : ValidLs2 Ls) (hR : ValidR1 ((y + 2) :: R')) :
    ValidSeg (dispatchEL Ls (1 :: (y + 2) :: R')) := by
  rcases Ls with _ | ⟨_ | _ | _ | _, Lt⟩
  · exact ⟨rfl, Or.inl ⟨rfl, Or.inr (Or.inl (Or.inl ⟨y + 1, R', rfl, hR⟩))⟩⟩
  · exact ⟨by omega, hL, ⟨y, R', rfl, hR⟩⟩
  · exact ⟨rfl, ⟨Lt, rfl, hL⟩, ⟨0, y, R', rfl, hR⟩⟩
  · exact ⟨rfl, Or.inr (Or.inl ⟨⟨Lt, rfl, hL⟩, Or.inl ⟨0, y, R', rfl, hR⟩⟩)⟩
  · cases hL

/-- Routes a `D<` configuration with `k = 1` by absorbing any leading `0` block into `k = 2`. -/
def dispatchDL1 : List ℕ → List ℕ → SegState
  | 0 :: L', Rs => (.mDL, 2, L', Rs)
  | L', Rs => (.mDL, 1, L', Rs)

theorem evalCfg_dispatchDL1 (L' Rs : List ℕ) :
    evalCfg (dispatchDL1 L' Rs) = ((1 : Fin 2) >> encZs L') <{{(3 : Fin 6)}} (encZs Rs) := by
  rcases L' with _ | ⟨_ | z, L''⟩ <;> rfl

/-- Completes a rightward `D>` turn from `((1 : Fin 2) >> encZs L_c) {{3}}> (encZs R_d)`. -/
def finishDRight (L_c R_d : List ℕ) : SegState :=
  let pR := popBitZ R_d
  if pR.1 = 0 then
    dispatchEL L_c (1 :: pR.2)
  else
    let R_d2 := pushZeroZ (pushZeroZ pR.2)
    let pL1 := popBitZ L_c
    let pL2 := popBitZ pL1.2
    if pL2.1 = 1 then
      dispatchEL pL2.2 (1 :: R_d2)
    else
      (.mAR, 0, 1 :: pL2.2, R_d2)

theorem reach_finishDRight (L_c R_d : List ℕ) (hL0 : (popBitZ L_c).1 = 0) :
    (((1 : Fin 2) >> encZs L_c) {{(3 : Fin 6)}}> (encZs R_d)) [target_tm]⊢⁺
      evalCfg (finishDRight L_c R_d) := by
  dsimp only [finishDRight]
  cases hbR : (popBitZ R_d).1 using Fin.cases with
  | zero =>
    change (((1 : Fin 2) >> encZs L_c) {{(3 : Fin 6)}}> (encZs R_d)) [target_tm]⊢⁺
      evalCfg (dispatchEL L_c (1 :: (popBitZ R_d).2))
    rw [evalCfg_dispatchEL, encZs_unfold R_d, hbR]
    dsimp only [encZs, prependZeros]
    execute
  | succ i =>
    have hi : i = 0 := Fin.ext (by omega); subst hi
    set R1 := (popBitZ R_d).2
    set R_d2 := pushZeroZ (pushZeroZ R1)
    set L1 := (popBitZ L_c).2
    change (((1 : Fin 2) >> encZs L_c) {{(3 : Fin 6)}}> (encZs R_d)) [target_tm]⊢⁺
      evalCfg (if (popBitZ L1).1 = 1 then dispatchEL (popBitZ L1).2 (1 :: R_d2)
        else (.mAR, 0, 1 :: (popBitZ L1).2, R_d2))
    cases hbL2 : (popBitZ L1).1 using Fin.cases with
    | succ j =>
      have hj : j = 0 := Fin.ext (by omega); subst hj
      change (((1 : Fin 2) >> encZs L_c) {{(3 : Fin 6)}}> (encZs R_d)) [target_tm]⊢⁺
        evalCfg (if (1 : Fin 2) = 1 then dispatchEL (popBitZ L1).2 (1 :: R_d2) else _)
      simp only [ite_true, evalCfg_dispatchEL]
      rw [encZs_unfold R_d, hbR, encZs_unfold L_c, hL0]
      change (((1 : Fin 2) >> (0 : Fin 2) >> encZs L1) {{(3 : Fin 6)}}> ((1 : Fin 2) >> encZs R1))
        [target_tm]⊢⁺ ((encZs (popBitZ L1).2) <{{(4 : Fin 6)}} (encZs (1 :: R_d2)))
      rw [encZs_unfold L1, hbL2]
      dsimp only [encZs, prependZeros]
      rw [encZs_pushZeroZ, encZs_pushZeroZ]
      execute
    | zero =>
      simp only [show ((0 : Fin 2) = 1) = False by decide, ite_false]
      dsimp only [evalCfg, prependOnes]
      rw [encZs_unfold R_d, hbR, encZs_unfold L_c, hL0]
      change (((1 : Fin 2) >> (0 : Fin 2) >> encZs L1) {{(3 : Fin 6)}}> ((1 : Fin 2) >> encZs R1))
        [target_tm]⊢⁺ ((encZs (1 :: (popBitZ L1).2)) {{(0 : Fin 6)}}> (encZs R_d2))
      rw [encZs_unfold L1, hbL2]
      dsimp only [encZs, prependZeros]
      rw [encZs_pushZeroZ, encZs_pushZeroZ]
      execute

/-- Runs `C>` across `1` (or `11`) on `R` and finishes through `finishDRight`. -/
def runCRight (L_c R_after_1 : List ℕ) : SegState :=
  let L1 := pushZeroZ L_c
  let p1 := popBitZ R_after_1
  if p1.1 = 1 then
    let L2 := pushZeroZ L1
    let p2 := popBitZ p1.2
    finishDRight L2 p2.2
  else
    finishDRight L1 p1.2

theorem reach_runCRight (L_c R_after_1 : List ℕ)
    (hR : (popBitZ R_after_1).1 = 1 → (popBitZ (popBitZ R_after_1).2).1 = 0) :
    ((encZs L_c) {{(2 : Fin 6)}}> ((1 : Fin 2) >> encZs R_after_1)) [target_tm]⊢⁺
      evalCfg (runCRight L_c R_after_1) := by
  dsimp only [runCRight]
  set L1 := pushZeroZ L_c
  cases hb1 : (popBitZ R_after_1).1 using Fin.cases with
  | zero =>
    simp only [show ((0 : Fin 2) = 1) = False by decide, ite_false]
    have hstep : ((encZs L_c) {{(2 : Fin 6)}}> ((1 : Fin 2) >> encZs R_after_1)) [target_tm]⊢⁺
        (((1 : Fin 2) >> encZs L1) {{(3 : Fin 6)}}> (encZs (popBitZ R_after_1).2)) := by
      rw [encZs_unfold R_after_1, hb1]
      change ((encZs L_c) {{(2 : Fin 6)}}>
          ((1 : Fin 2) >> (0 : Fin 2) >> encZs (popBitZ R_after_1).2)) [target_tm]⊢⁺
        (((1 : Fin 2) >> encZs (pushZeroZ L_c)) {{(3 : Fin 6)}}> (encZs (popBitZ R_after_1).2))
      rw [encZs_pushZeroZ]
      execute
    exact stepPlus_trans hstep (reach_finishDRight L1 (popBitZ R_after_1).2 (popBitZ_pushZeroZ_fst L_c))
  | succ i =>
    have hi : i = 0 := Fin.ext (by omega); subst hi
    have hb2 : (popBitZ (popBitZ R_after_1).2).1 = 0 := hR hb1
    change ((encZs L_c) {{(2 : Fin 6)}}> ((1 : Fin 2) >> encZs R_after_1)) [target_tm]⊢⁺
      evalCfg (if (1 : Fin 2) = 1 then finishDRight (pushZeroZ L1) (popBitZ (popBitZ R_after_1).2).2 else _)
    simp only [ite_true]
    set R1 := (popBitZ R_after_1).2
    set L2 := pushZeroZ L1
    have hstep : ((encZs L_c) {{(2 : Fin 6)}}> ((1 : Fin 2) >> encZs R_after_1)) [target_tm]⊢⁺
        (((1 : Fin 2) >> encZs L2) {{(3 : Fin 6)}}> (encZs (popBitZ R1).2)) := by
      rw [encZs_unfold R_after_1, hb1]
      change ((encZs L_c) {{(2 : Fin 6)}}> ((1 : Fin 2) >> (1 : Fin 2) >> encZs R1)) [target_tm]⊢⁺
        (((1 : Fin 2) >> encZs (pushZeroZ (pushZeroZ L_c))) {{(3 : Fin 6)}}> (encZs (popBitZ R1).2))
      rw [encZs_unfold R1, hb2, encZs_pushZeroZ, encZs_pushZeroZ]
      execute
    exact stepPlus_trans hstep (reach_finishDRight L2 (popBitZ R1).2 (popBitZ_pushZeroZ_fst L1))

/-- Macro-step from `.mAR`. -/
def stepAR (Ls Rs : List ℕ) : SegState :=
  (.mBR, 1, Ls, (popBitZ Rs).2)

theorem step_AR_sound (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mAR, k, Ls, Rs)) :
    ValidSeg (stepAR Ls Rs) ∧ ((evalCfg (.mAR, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepAR Ls Rs)) := by
  rcases hv with ⟨rfl, hcases⟩
  have hR0 : (popBitZ Rs).1 = 0 ∧ ValidSeg (stepAR Ls Rs) := by
    rcases hcases with ⟨Lt, rfl, hLt, rfl | rfl | ⟨r, y, R', rfl, hR⟩ | ⟨y, R', rfl, hR⟩⟩ |
        ⟨L'', rfl, hL'', ⟨y, R', rfl, hR⟩ | ⟨r, y, R', rfl, hR⟩⟩
    · exact ⟨rfl, ⟨rfl, Or.inl ⟨Lt, rfl, hLt, Or.inl rfl⟩⟩⟩
    · exact ⟨rfl, ⟨rfl, Or.inl ⟨Lt, rfl, hLt, Or.inr (Or.inl rfl)⟩⟩⟩
    · exact ⟨rfl, ⟨rfl, Or.inl ⟨Lt, rfl, hLt, Or.inr (Or.inr (Or.inl ⟨r, y, R', rfl, hR⟩))⟩⟩⟩
    · exact ⟨rfl, ⟨rfl, Or.inl ⟨Lt, rfl, hLt, Or.inr (Or.inr (Or.inr ⟨y, R', rfl, hR⟩))⟩⟩⟩
    · exact ⟨rfl, ⟨rfl, Or.inr ⟨L'', rfl, hL'', Or.inl ⟨y, R', rfl, hR⟩⟩⟩⟩
    · exact ⟨rfl, ⟨rfl, Or.inr ⟨L'', rfl, hL'', Or.inr ⟨r, y, R', rfl, hR⟩⟩⟩⟩
  refine ⟨hR0.2, ?_⟩
  dsimp only [evalCfg, stepAR, prependOnes]
  rw [encZs_unfold Rs, hR0.1]
  execute

/-- Macro-step from `.mBR`. -/
def stepBR (Ls Rs : List ℕ) : SegState :=
  runCRight (pushZeroZ Ls) (popBitZ Rs).2

theorem step_BR_sound (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mBR, k, Ls, Rs)) :
    ValidSeg (stepBR Ls Rs) ∧ ((evalCfg (.mBR, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepBR Ls Rs)) := by
  rcases hv with ⟨rfl, hcases⟩
  have hspec : (popBitZ Rs).1 = 0 ∧
      ((popBitZ (popBitZ Rs).2).1 = 1 → (popBitZ (popBitZ (popBitZ Rs).2).2).1 = 0) ∧
      ValidSeg (stepBR Ls Rs) := by
    rcases hcases with ⟨Lt, rfl, hLt, rfl | rfl | ⟨r, y, R', rfl, hR⟩ | ⟨y, R', rfl, hR⟩⟩ |
        ⟨L'', rfl, hL'', ⟨y, R', rfl, hR⟩ | ⟨r, y, R', rfl, hR⟩⟩
    · refine ⟨rfl, by simp [popBitZ], ?_⟩
      change ValidSeg (.mEL2, 0, 3 :: Lt, [1])
      exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨⟨Lt, rfl, hLt⟩, Or.inl rfl⟩))⟩
    · refine ⟨rfl, by simp [popBitZ], ?_⟩
      change ValidSeg (.mAR, 0, 1 :: 1 :: Lt, [])
      exact ⟨rfl, Or.inl ⟨1 :: Lt, rfl, hLt, Or.inl rfl⟩⟩
    · rcases r with _ | _ | r''
      · refine ⟨rfl, fun _ => rfl, ?_⟩
        rcases y with _ | y'
        · change ValidSeg (.mAR, 0, 1 :: 2 :: Lt, pushZeroZ (pushZeroZ R'))
          exact ⟨rfl, Or.inl ⟨2 :: Lt, rfl, hLt, validRAR_pushZeroZ2 R' hR⟩⟩
        · change ValidSeg (.mEL2, 0, 4 :: Lt, 1 :: y' :: R')
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl
            ⟨⟨Lt, Or.inl rfl, hLt⟩, validR1Pos_of_validR1_succ2 y' R' hR⟩)))⟩
      · refine ⟨rfl, by simp [popBitZ], ?_⟩
        change ValidSeg (.mAR, 0, 1 :: 1 :: Lt, (y + 3) :: R')
        rcases y with _ | y'
        · exact ⟨rfl, Or.inl ⟨1 :: Lt, rfl, hLt, validRAR_pushZeroZ2 (1 :: R') hR⟩⟩
        · rcases validR1_succ2_inv hR with ⟨z, R2, rfl, hRz⟩
          exact ⟨rfl, Or.inl ⟨1 :: Lt, rfl, hLt,
            Or.inr (Or.inr (Or.inl ⟨y' + 2, z, R2, rfl, hRz⟩))⟩⟩
      · refine ⟨rfl, by simp [popBitZ], ?_⟩
        change ValidSeg (.mEL2, 0, 3 :: Lt, 1 :: r'' :: (y + 1) :: R')
        exact ⟨rfl, Or.inr (Or.inr (Or.inl
          ⟨⟨Lt, rfl, hLt⟩, Or.inr (Or.inl (validR1Pos_cons_any r'' y R' hR))⟩))⟩
    · refine ⟨rfl, by simp [popBitZ], ?_⟩
      change ValidSeg (.mAR, 0, 1 :: 1 :: Lt, 2 :: (y + 1) :: R')
      exact ⟨rfl, Or.inl ⟨1 :: Lt, rfl, hLt, Or.inr (Or.inr (Or.inl ⟨0, y, R', rfl, hR⟩))⟩⟩
    · refine ⟨rfl, fun _ => rfl, ?_⟩
      change ValidSeg (.mEL2, 0, 4 :: 3 :: L'', 1 :: y :: R')
      exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr
        ⟨⟨L'', Or.inr rfl, hL''⟩, validR1Pos_of_validR1_succ2 y R' hR⟩)))⟩
    · refine ⟨rfl, by simp [popBitZ], ?_⟩
      change ValidSeg (.mEL2, 0, 3 :: 3 :: L'', 1 :: r :: (y + 1) :: R')
      exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr
        ⟨⟨L'', Or.inl rfl, hL''⟩, validR1Pos_cons_any r y R' hR⟩)))⟩
  refine ⟨hspec.2.2, ?_⟩
  have h1 : (evalCfg (.mBR, 1, Ls, Rs)) [target_tm]⊢⁺
      ((encZs (pushZeroZ Ls)) {{(2 : Fin 6)}}> ((1 : Fin 2) >> encZs (popBitZ Rs).2)) := by
    dsimp only [evalCfg, prependOnes]
    rw [encZs_unfold Rs, hspec.1, encZs_pushZeroZ]
    execute
  exact stepPlus_trans h1 (reach_runCRight (pushZeroZ Ls) (popBitZ Rs).2 hspec.2.1)

/-- Inductive leftward `D`-sweep over `Z : List ℕ` (consuming leading `0`-blocks = `1` bits on `L`). -/
def stepDLoop : List ℕ → ℕ → List ℕ → SegState
  | [], r, Rtail => (.mAR, 0, [1], (r + 1) :: Rtail)
  | 0 :: Z', r, Rtail => stepDLoop Z' (r + 1) Rtail
  | 1 :: Z', r, Rtail => dispatchEL Z' (1 :: (r + 1) :: Rtail)
  | (z + 2) :: Z', r, Rtail => (.mAR, 0, 1 :: z :: Z', (r + 1) :: Rtail)

theorem reach_DL_sweep (Z : List ℕ) (r : ℕ) (Rtail : List ℕ) :
    ((encZs Z) <{{(3 : Fin 6)}} (encZs ((r + 1) :: Rtail))) [target_tm]⊢⁺
      evalCfg (stepDLoop Z r Rtail) := by
  induction Z generalizing r with
  | nil =>
    dsimp only [stepDLoop, evalCfg, prependOnes, encZs, prependZeros]
    execute
  | cons z Z' ih =>
    rcases z with _ | _ | z'
    · have h1 : ((encZs (0 :: Z')) <{{(3 : Fin 6)}} (encZs ((r + 1) :: Rtail))) [target_tm]⊢⁺
          ((encZs Z') <{{(3 : Fin 6)}} (encZs ((r + 2) :: Rtail))) := by
        dsimp only [encZs, prependZeros]
        execute
      exact stepPlus_trans h1 (ih (r + 1))
    · dsimp only [stepDLoop]
      rw [evalCfg_dispatchEL]
      dsimp only [encZs, prependZeros]
      execute
    · dsimp only [stepDLoop, evalCfg, prependOnes, encZs, prependZeros]
      execute

theorem stepDLoop_zeroBlocks (k : ℕ) (Ls : List ℕ) (r : ℕ) (Rtail : List ℕ) :
    stepDLoop (zeroBlocks k Ls) r Rtail = stepDLoop Ls (r + k) Rtail := by
  induction k generalizing r with
  | zero => simp [zeroBlocks]
  | succ k ih =>
    simp only [zeroBlocks, stepDLoop]
    rw [ih (r + 1)]
    congr 1
    omega

theorem stepDLoop_validLs2 (Ls : List ℕ) (r' y : ℕ) (R' : List ℕ)
    (hL : ValidLs2 Ls) (hR : ValidR1 ((y + 1) :: R')) :
    ValidSeg (stepDLoop Ls (r' + 1) ((y + 1) :: R')) := by
  induction Ls generalizing r' with
  | nil =>
    exact ⟨rfl, Or.inl ⟨[], rfl, trivial, Or.inr (Or.inr (Or.inl ⟨r', y, R', rfl, hR⟩))⟩⟩
  | cons z Ls' ih =>
    rcases z with _ | _ | _ | _
    · exact ih (r' + 1) hL
    · exact validSeg_dispatchEL_ls2 hL (validR1_cons_pos (r' + 1) y R' hR)
    · exact ⟨rfl, Or.inl ⟨0 :: Ls', rfl, hL, Or.inr (Or.inr (Or.inl ⟨r', y, R', rfl, hR⟩))⟩⟩
    · cases hL

/-- Macro-step from `.mDL`. -/
def stepDL (k : ℕ) (Ls : List ℕ) : List ℕ → Option SegState
  | (r0 + 1) :: Rtail => some (stepDLoop (zeroBlocks k Ls) r0 Rtail)
  | _ => none

theorem step_DL_sound (k : ℕ) (Ls Rs : List ℕ) (s' : SegState)
    (hv : ValidSeg (.mDL, k, Ls, Rs)) (h : stepDL k Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mDL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hk, hcases⟩
  rcases Nat.exists_eq_add_of_le hk with ⟨k', rfl⟩
  have h1k : 1 + k' = k' + 1 := by omega
  rcases hcases with ⟨hL, r0, y, R', rfl, hR⟩ |
      ⟨⟨L', rfl, hL'⟩, y, R', rfl, hR⟩ | ⟨hk1, ⟨L'', rfl, hL''⟩, R', rfl, hR⟩
  · simp only [stepDL, Option.some.injEq] at h
    subst h
    refine ⟨?_, ?_⟩
    · rw [stepDLoop_zeroBlocks, show r0 + (1 + k') = (r0 + k') + 1 by omega]
      exact stepDLoop_validLs2 Ls (r0 + k') y R' hL hR
    · dsimp only [evalCfg]
      rw [prependOnes_encZs]
      exact reach_DL_sweep (zeroBlocks (1 + k') Ls) r0 ((y + 1) :: R')
  · simp only [stepDL, Option.some.injEq] at h
    subst h
    refine ⟨?_, ?_⟩
    · rw [stepDLoop_zeroBlocks, show 0 + (1 + k') = k' + 1 by omega]
      exact ⟨rfl, Or.inl ⟨1 :: L', rfl, hL', Or.inr (Or.inr (Or.inl ⟨k', y, R', rfl, hR⟩))⟩⟩
    · dsimp only [evalCfg]
      rw [prependOnes_encZs]
      exact reach_DL_sweep (zeroBlocks (1 + k') (3 :: L')) 0 ((y + 1) :: R')
  · have hk0 : k' = 0 := by omega
    subst hk0
    simp only [stepDL, Option.some.injEq] at h
    subst h
    refine ⟨?_, ?_⟩
    · change ValidSeg (.mEL2, 0, 3 :: L'', 1 :: 2 :: 1 :: R')
      exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨⟨L'', rfl, hL''⟩,
        Or.inr (Or.inl (Or.inl ⟨1, 1 :: R', rfl, hR⟩))⟩))⟩
    · dsimp only [evalCfg]
      rw [prependOnes_encZs]
      exact reach_DL_sweep (zeroBlocks 1 (1 :: 3 :: L'')) 0 (1 :: R')

theorem step_DL_halts (k : ℕ) (Ls Rs : List ℕ)
    (hv : ValidSeg (.mDL, k, Ls, Rs)) (h : stepDL k Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mDL, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv.2 with ⟨_, r0, y, R', rfl, _⟩ | ⟨_, y, R', rfl, _⟩ | ⟨_, _, R', rfl, _⟩ <;>
    simp [stepDL] at h

/-- Macro-step from `.mEL0` (with exact halting branch when `k ≥ 2` or `Ls = 0 :: _`). -/
def stepEL0 : ℕ → List ℕ → List ℕ → Option SegState
  | 1, Ls, 1 :: Rtail =>
    let p1 := popBitZ Ls
    if p1.1 = 1 then
      none
    else
      let p2 := popBitZ p1.2
      if p2.1 = 0 then
        some (.mDL, 1, p2.2, 3 :: Rtail)
      else
        some (runCRight (pushZeroZ p2.2) (2 :: Rtail))
  | _, _, _ => none

theorem step_EL0_sound (k : ℕ) (Ls Rs : List ℕ) (s' : SegState)
    (hv : ValidSeg (.mEL0, k, Ls, Rs)) (h : stepEL0 k Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mEL0, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hk, hL, y, R', rfl, hR⟩
  rcases k with _ | _ | k''
  · omega
  · rcases Ls with _ | ⟨_ | _ | _ | _, Lt⟩
    · simp only [stepEL0, popBitZ, show ((0 : Fin 2) = 1) = False by decide, ite_false,
        ite_true, Option.some.injEq] at h
      subst h
      refine ⟨⟨by omega, Or.inl ⟨trivial, 2, y + 1, R', rfl, hR⟩⟩, ?_⟩
      dsimp only [evalCfg, prependOnes, encZs, prependZeros]
      execute
    · simp [stepEL0, popBitZ] at h
    · simp only [stepEL0, popBitZ, show ((0 : Fin 2) = 1) = False by decide, ite_false,
        show ((1 : Fin 2) = 0) = False by decide, Option.some.injEq] at h
      subst h
      refine ⟨?_, ?_⟩
      · rcases Lt with _ | ⟨_ | _ | _ | _, L2⟩
        · change ValidSeg (.mEL2, 0, [], 1 :: 0 :: (y + 2) :: R')
          exact ⟨rfl, Or.inl ⟨rfl, Or.inr (Or.inl
            (Or.inr ⟨y + 1, R', rfl, hR⟩))⟩⟩
        · change ValidSeg (.mEL2, 0, 2 :: L2, 1 :: 0 :: (y + 2) :: R')
          exact ⟨rfl, Or.inr (Or.inl ⟨⟨L2, rfl, hL⟩, Or.inr ⟨y, R', rfl, hR⟩⟩)⟩
        · change ValidSeg (.mEL2, 0, 3 :: L2, 1 :: 0 :: (y + 2) :: R')
          exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨⟨L2, rfl, hL⟩,
            Or.inr (Or.inl (Or.inr ⟨y + 1, R', rfl, hR⟩))⟩))⟩
        · change ValidSeg (.mEL2, 0, 4 :: L2, 1 :: 0 :: (y + 2) :: R')
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl
            ⟨⟨L2, Or.inl rfl, hL⟩, Or.inr ⟨y + 1, R', rfl, hR⟩⟩)))⟩
        · cases hL
      · have h1 : (evalCfg (.mEL0, 1, 1 :: Lt, 1 :: (y + 2) :: R')) [target_tm]⊢⁺
            ((encZs (pushZeroZ Lt)) {{(2 : Fin 6)}}>
              ((1 : Fin 2) >> encZs (2 :: (y + 2) :: R'))) := by
          dsimp only [evalCfg, prependOnes, encZs, prependZeros]
          rw [encZs_pushZeroZ]
          execute
        exact stepPlus_trans h1 (reach_runCRight (pushZeroZ Lt) (2 :: (y + 2) :: R') (by simp [popBitZ]))
    · simp only [stepEL0, popBitZ, show ((0 : Fin 2) = 1) = False by decide, ite_false,
        ite_true, Option.some.injEq] at h
      subst h
      refine ⟨⟨by omega, Or.inl ⟨hL, 2, y + 1, R', rfl, hR⟩⟩, ?_⟩
      dsimp only [evalCfg, prependOnes, encZs, prependZeros]
      execute
    · cases hL
  · simp [stepEL0] at h

theorem step_EL0_halts (k : ℕ) (Ls Rs : List ℕ)
    (hv : ValidSeg (.mEL0, k, Ls, Rs)) (h : stepEL0 k Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mEL0, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨hk, hL, y, R', rfl, _⟩
  rcases k with _ | _ | k''
  · omega
  · rcases Ls with _ | ⟨_ | _ | _ | _, Lt⟩
    · simp [stepEL0, popBitZ] at h
    · refine ⟨(((1 : Fin 2) >> encZs Lt) <{{(5 : Fin 6)}} (encZs (2 :: (y + 2) :: R'))), ?_, ?_⟩
      · dsimp only [evalCfg, prependOnes, encZs, prependZeros]
        execute
      · simp [step, target_tm]
    · simp [stepEL0, popBitZ] at h
    · simp [stepEL0, popBitZ] at h
    · cases hL
  · refine ⟨(((1 : Fin 2) >> prependOnes k'' (encZs Ls)) <{{(5 : Fin 6)}}
        (encZs (2 :: (y + 2) :: R'))), ?_, ?_⟩
    · dsimp only [evalCfg, prependOnes, encZs, prependZeros]
      execute
    · simp [step, target_tm]

/-- Macro-step from `.mEL1`. -/
def stepEL1 : List ℕ → List ℕ → Option SegState
  | 1 :: Lt, (r + 1) :: Rtail => some (dispatchEL (pushZeroZ Lt) ((r + 2) :: Rtail))
  | _, _ => none

theorem step_EL1_sound (k : ℕ) (Ls Rs : List ℕ) (s' : SegState)
    (hv : ValidSeg (.mEL1, k, Ls, Rs)) (h : stepEL1 Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mEL1, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨rfl, ⟨Lt, rfl, hLt⟩, ⟨r, y, R', rfl, hR⟩⟩
  simp only [stepEL1, Option.some.injEq] at h
  subst h
  refine ⟨?_, ?_⟩
  · rcases Lt with _ | ⟨_ | _ | _ | _, L2⟩
    · exact ⟨rfl, Or.inl ⟨rfl, Or.inr (Or.inr ⟨r, y, R', rfl, hR⟩)⟩⟩
    · exact ⟨rfl, ⟨L2, rfl, hLt⟩, ⟨r + 1, y, R', rfl, hR⟩⟩
    · exact ⟨rfl, Or.inr (Or.inl ⟨⟨L2, rfl, hLt⟩, Or.inl ⟨r + 1, y, R', rfl, hR⟩⟩)⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨⟨L2, rfl, hLt⟩, Or.inr (Or.inr ⟨r, y, R', rfl, hR⟩)⟩))⟩
    · cases hLt
  · rw [evalCfg_dispatchEL]
    dsimp only [evalCfg, prependOnes, encZs, prependZeros]
    rw [encZs_pushZeroZ]
    execute

theorem step_EL1_halts (k : ℕ) (Ls Rs : List ℕ)
    (hv : ValidSeg (.mEL1, k, Ls, Rs)) (h : stepEL1 Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mEL1, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨_, ⟨Lt, rfl, _⟩, ⟨r, y, R', rfl, _⟩⟩
  simp [stepEL1] at h

/-- Macro-step from `.mEL2`. -/
def stepEL2 (Ls Rs : List ℕ) : SegState :=
  let p1 := popBitZ Ls
  let p2 := popBitZ p1.2
  let p3 := popBitZ p2.2
  if p3.1 = 0 then
    dispatchDL1 p3.2 (1 :: Rs)
  else
    runCRight (pushZeroZ p3.2) (0 :: Rs)

theorem reach_EL2 (Ls Rs : List ℕ)
    (hL1 : (popBitZ Ls).1 = 0)
    (hL2 : (popBitZ (popBitZ Ls).2).1 = 0)
    (hR0 : (popBitZ Rs).1 = 0) :
    ((evalCfg (.mEL2, 0, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepEL2 Ls Rs)) := by
  dsimp only [stepEL2]
  set L1 := (popBitZ Ls).2
  set L2 := (popBitZ L1).2
  cases hb3 : (popBitZ L2).1 using Fin.cases with
  | zero =>
    simp only [ite_true, evalCfg_dispatchDL1]
    dsimp only [evalCfg, prependOnes]
    rw [encZs_unfold Ls, hL1, encZs_unfold L1, hL2, encZs_unfold L2, hb3]
    dsimp only [encZs, prependZeros]
    execute
  | succ i =>
    have hi : i = 0 := Fin.ext (by omega); subst hi
    change (evalCfg (.mEL2, 0, Ls, Rs)) [target_tm]⊢⁺
      evalCfg (if (1 : Fin 2) = 1 then _ else runCRight (pushZeroZ (popBitZ L2).2) (0 :: Rs))
    simp only [show ((1 : Fin 2) = 0) = False by decide, ite_false]
    have hstep : (evalCfg (.mEL2, 0, Ls, Rs)) [target_tm]⊢⁺
        ((encZs (pushZeroZ (popBitZ L2).2)) {{(2 : Fin 6)}}> ((1 : Fin 2) >> encZs (0 :: Rs))) := by
      dsimp only [evalCfg, prependOnes]
      rw [encZs_unfold Ls, hL1, encZs_unfold L1, hL2, encZs_unfold L2, hb3, encZs_pushZeroZ]
      dsimp only [encZs, prependZeros]
      execute
    exact stepPlus_trans hstep (reach_runCRight (pushZeroZ (popBitZ L2).2) (0 :: Rs)
      (fun _ => hR0))

theorem validREL2_cons1 (Rs : List ℕ) (h : ValidREL2 Rs) :
    (popBitZ Rs).1 = 0 ∧ ValidR1 Rs := by
  rcases h with rfl | ⟨⟨y, R', rfl, hR⟩ | ⟨y, R', rfl, hR⟩⟩ | ⟨r, y, R', rfl, hR⟩
  · exact ⟨rfl, trivial⟩
  · exact ⟨rfl, hR⟩
  · exact ⟨rfl, hR⟩
  · exact ⟨rfl, hR⟩

theorem step_EL2_sound (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mEL2, k, Ls, Rs)) :
    ValidSeg (stepEL2 Ls Rs) ∧ ((evalCfg (.mEL2, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepEL2 Ls Rs)) := by
  rcases hv with ⟨rfl, hcases⟩
  have hspec : (popBitZ Ls).1 = 0 ∧ (popBitZ (popBitZ Ls).2).1 = 0 ∧
      (popBitZ Rs).1 = 0 ∧ ValidSeg (stepEL2 Ls Rs) := by
    rcases hcases with ⟨rfl, hR⟩ | ⟨⟨Lt, rfl, hLt⟩, hR⟩ | ⟨⟨Lt, rfl, hLt⟩, hR⟩ |
        ⟨⟨Lt, rfl | rfl, hLt⟩, ⟨y, R', rfl, hR⟩ | ⟨y, R', rfl, hR⟩⟩ |
        ⟨⟨L'', rfl | rfl, hL''⟩, ⟨y, R', rfl, hR⟩ | ⟨y, R', rfl, hR⟩⟩
    · rcases validREL2_cons1 Rs hR with ⟨hR0, hR1⟩
      rcases hR with rfl | ⟨⟨y, R', rfl, _⟩ | ⟨y, R', rfl, _⟩⟩ | ⟨r, y, R', rfl, _⟩
      · exact ⟨rfl, rfl, hR0, ⟨by omega, Or.inl ⟨trivial, 0, 0, [], rfl, hR1⟩⟩⟩
      · exact ⟨rfl, rfl, hR0, ⟨by omega, Or.inl ⟨trivial, 0, 0, (y + 1) :: R', rfl, hR1⟩⟩⟩
      · exact ⟨rfl, rfl, hR0, ⟨by omega, Or.inl ⟨trivial, 0, 0, 0 :: (y + 1) :: R', rfl, hR1⟩⟩⟩
      · exact ⟨rfl, rfl, hR0, ⟨by omega, Or.inl ⟨trivial, 0, r + 1, (y + 2) :: R', rfl, hR1⟩⟩⟩
    · rcases hR with ⟨r, y, R', rfl, hR⟩ | ⟨y, R', rfl, hR⟩
      · rcases r with _ | r'
        · rcases validR1_succ2_inv hR with ⟨z, R2, rfl, hRz⟩
          refine ⟨rfl, rfl, rfl, ?_⟩
          rcases Lt with _ | ⟨_ | _ | _ | _, L2⟩
          · change ValidSeg (.mAR, 0, [1], (y + 4) :: (z + 1) :: R2)
            exact ⟨rfl, Or.inl ⟨[], rfl, trivial,
              Or.inr (Or.inr (Or.inl ⟨y + 2, z, R2, rfl, hRz⟩))⟩⟩
          · change ValidSeg (.mAR, 0, 1 :: 1 :: L2, (y + 4) :: (z + 1) :: R2)
            exact ⟨rfl, Or.inl ⟨1 :: L2, rfl, hLt,
              Or.inr (Or.inr (Or.inl ⟨y + 2, z, R2, rfl, hRz⟩))⟩⟩
          · change ValidSeg (.mAR, 0, 1 :: 2 :: L2, (y + 4) :: (z + 1) :: R2)
            exact ⟨rfl, Or.inl ⟨2 :: L2, rfl, hLt,
              Or.inr (Or.inr (Or.inl ⟨y + 2, z, R2, rfl, hRz⟩))⟩⟩
          · change ValidSeg (.mAR, 0, 1 :: 3 :: L2, (y + 4) :: (z + 1) :: R2)
            exact ⟨rfl, Or.inr ⟨L2, rfl, hLt, Or.inr ⟨y, z, R2, rfl, hRz⟩⟩⟩
          · cases hLt
        · refine ⟨rfl, rfl, rfl, ?_⟩
          have h1p : ValidR1Pos (1 :: r' :: (y + 2) :: R') :=
            validR1Pos_cons_any r' (y + 1) R' hR
          rcases Lt with _ | ⟨_ | _ | _ | _, L2⟩
          · change ValidSeg (.mEL2, 0, [], 1 :: r' :: (y + 2) :: R')
            exact ⟨rfl, Or.inl ⟨rfl, Or.inr (Or.inl h1p)⟩⟩
          · change ValidSeg (.mEL2, 0, 3 :: L2, 1 :: r' :: (y + 2) :: R')
            exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨⟨L2, rfl, hLt⟩, Or.inr (Or.inl h1p)⟩))⟩
          · change ValidSeg (.mEL2, 0, 4 :: L2, 1 :: r' :: (y + 2) :: R')
            exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨L2, Or.inl rfl, hLt⟩, h1p⟩)))⟩
          · change ValidSeg (.mEL2, 0, 5 :: L2, 1 :: r' :: (y + 2) :: R')
            exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨L2, Or.inr rfl, hLt⟩, h1p⟩)))⟩
          · cases hLt
      · refine ⟨rfl, rfl, rfl, ?_⟩
        rcases Lt with _ | ⟨_ | _ | _ | _, L2⟩
        · change ValidSeg (.mAR, 0, [1], 2 :: (y + 2) :: R')
          exact ⟨rfl, Or.inl ⟨[], rfl, trivial,
            Or.inr (Or.inr (Or.inl ⟨0, y + 1, R', rfl, hR⟩))⟩⟩
        · change ValidSeg (.mAR, 0, 1 :: 1 :: L2, 2 :: (y + 2) :: R')
          exact ⟨rfl, Or.inl ⟨1 :: L2, rfl, hLt,
            Or.inr (Or.inr (Or.inl ⟨0, y + 1, R', rfl, hR⟩))⟩⟩
        · change ValidSeg (.mAR, 0, 1 :: 2 :: L2, 2 :: (y + 2) :: R')
          exact ⟨rfl, Or.inl ⟨2 :: L2, rfl, hLt,
            Or.inr (Or.inr (Or.inl ⟨0, y + 1, R', rfl, hR⟩))⟩⟩
        · change ValidSeg (.mAR, 0, 1 :: 3 :: L2, 2 :: (y + 2) :: R')
          exact ⟨rfl, Or.inr ⟨L2, rfl, hLt, Or.inl ⟨y, R', rfl, hR⟩⟩⟩
        · cases hLt
    · rcases validREL2_cons1 Rs hR with ⟨hR0, hR1⟩
      rcases hR with rfl | ⟨⟨y, R', rfl, _⟩ | ⟨y, R', rfl, _⟩⟩ | ⟨r, y, R', rfl, _⟩
      · exact ⟨rfl, rfl, hR0, ⟨by omega, Or.inl ⟨hLt, 0, 0, [], rfl, hR1⟩⟩⟩
      · exact ⟨rfl, rfl, hR0, ⟨by omega, Or.inl ⟨hLt, 0, 0, (y + 1) :: R', rfl, hR1⟩⟩⟩
      · exact ⟨rfl, rfl, hR0, ⟨by omega, Or.inl ⟨hLt, 0, 0, 0 :: (y + 1) :: R', rfl, hR1⟩⟩⟩
      · exact ⟨rfl, rfl, hR0, ⟨by omega, Or.inl ⟨hLt, 0, r + 1, (y + 2) :: R', rfl, hR1⟩⟩⟩
    · exact ⟨rfl, rfl, rfl, ⟨by omega, Or.inl ⟨hLt, 0, 0, (y + 1) :: R', rfl, hR⟩⟩⟩
    · exact ⟨rfl, rfl, rfl, ⟨by omega, Or.inl ⟨hLt, 0, 0, 0 :: (y + 1) :: R', rfl, hR⟩⟩⟩
    · exact ⟨rfl, rfl, rfl, ⟨by omega, Or.inl ⟨hLt, 0, 0, (y + 1) :: R', rfl, hR⟩⟩⟩
    · exact ⟨rfl, rfl, rfl, ⟨by omega, Or.inl ⟨hLt, 0, 0, 0 :: (y + 1) :: R', rfl, hR⟩⟩⟩
    · exact ⟨rfl, rfl, rfl, ⟨by omega, Or.inr (Or.inl ⟨⟨L'', rfl, hL''⟩, 0, (y + 1) :: R', rfl, hR⟩)⟩⟩
    · exact ⟨rfl, rfl, rfl, ⟨by omega, Or.inr (Or.inl ⟨⟨L'', rfl, hL''⟩, 0, 0 :: (y + 1) :: R', rfl, hR⟩)⟩⟩
    · exact ⟨rfl, rfl, rfl, ⟨by omega, Or.inr (Or.inr ⟨rfl, ⟨L'', rfl, hL''⟩, (y + 1) :: R', rfl, hR⟩)⟩⟩
    · exact ⟨rfl, rfl, rfl, ⟨by omega, Or.inr (Or.inr ⟨rfl, ⟨L'', rfl, hL''⟩, 0 :: (y + 1) :: R', rfl, hR⟩)⟩⟩
  exact ⟨hspec.2.2.2, reach_EL2 Ls Rs hspec.1 hspec.2.1 hspec.2.2.1⟩

/-- Macro-transition function on `SegState`. -/
def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mAR => some (stepAR s.2.2.1 s.2.2.2)
  | .mBR => some (stepBR s.2.2.1 s.2.2.2)
  | .mDL => stepDL s.2.1 s.2.2.1 s.2.2.2
  | .mEL0 => stepEL0 s.2.1 s.2.2.1 s.2.2.2
  | .mEL1 => stepEL1 s.2.2.1 s.2.2.2
  | .mEL2 => some (stepEL2 s.2.2.1 s.2.2.2)

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, Ls, Rs⟩
  cases m with
  | mAR =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact step_AR_sound k Ls Rs hv
  | mBR =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact step_BR_sound k Ls Rs hv
  | mDL => exact step_DL_sound k Ls Rs s' hv h
  | mEL0 => exact step_EL0_sound k Ls Rs s' hv h
  | mEL1 => exact step_EL1_sound k Ls Rs s' hv h
  | mEL2 =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact step_EL2_sound k Ls Rs hv

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases hsm : stepMacro s with
  | some s' =>
    rcases segmented_step_sound s s' hv hsm with ⟨hv', hstep⟩
    exact ⟨evalCfg s', hstep, Or.inl ⟨s', hv', rfl⟩⟩
  | none =>
    rcases s with ⟨m, k, Ls, Rs⟩
    cases m with
    | mAR => simp [stepMacro] at hsm
    | mBR => simp [stepMacro] at hsm
    | mDL =>
      rcases step_DL_halts k Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mEL0 =>
      rcases step_EL0_halts k Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mEL1 =>
      rcases step_EL1_halts k Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mEL2 => simp [stepMacro] at hsm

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
    ⟨[.mAR, .mBR, .mDL, .mEL0, .mEL1, .mEL2], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LCHHH
