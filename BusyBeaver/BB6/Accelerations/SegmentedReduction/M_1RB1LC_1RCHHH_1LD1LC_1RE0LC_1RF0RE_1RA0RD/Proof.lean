/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack

/-!
# Busy Beaver Machine `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LC_1RCHHH_1LD1LC_1RE0LC_1RF0RE_1RA0RD

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => none
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 3, Stmt.write 0 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

open Counter

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus
      (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl)
      ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, Tape.write, zero_cons_default, default_head,
      default_tail])
local macro "step1" : tactic =>
  `(tactic| try (any_goals (first | finish | gstep)))
local macro "execute" : tactic =>
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1))

/-- Three outer checkpoint modes of BB(6) Holdout 797:`1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` (608:`1RB0LD_1RC1RF_0RD1RA_1LE1RC_0LA0LD_0RC---`)
    (`1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD`). -/
inductive SegMode where
  | mEL0
  | mCR
  | mDL
deriving DecidableEq, Repr

/-- Bounded right half-tape tokens `1^(d+1) ++ [0]` (`d ≤ 4`). -/
inductive RTok4 where
  | r0
  | r1
  | r2
  | r3
  | r4
deriving DecidableEq, Repr

/-- Bounded one-run tokens `0^z ++ 1^(o+1) ++ [0]` (`o ≤ 4`) on the left half-tape. -/
inductive BATok where
  | o0 (z : ℕ)
  | o1 (z : ℕ)
  | o2 (z : ℕ)
  | o3 (z : ℕ)
  | o4 (z : ℕ)
deriving DecidableEq, Repr

@[simp]
def zSep : ℕ → List (Fin 2)
  | 0 => [0]
  | b + 1 => 0 :: zSep b

@[simp]
def onesSep : ℕ → ℕ → List (Fin 2)
  | 0, b => zSep b
  | d + 1, b => 1 :: onesSep d b

@[simp]
def ndWord (p : ℕ × ℕ) : List (Fin 2) :=
  1 :: onesSep p.1 p.2

@[simp]
def r4ToD : RTok4 → ℕ
  | .r0 => 0
  | .r1 => 1
  | .r2 => 2
  | .r3 => 3
  | .r4 => 4

@[simp]
def r4ToND (t : RTok4) : ℕ × ℕ :=
  (r4ToD t, 0)

@[simp]
def r4Word (t : RTok4) : List (Fin 2) :=
  ndWord (r4ToND t)

@[simp]
def baWord : BATok → List (Fin 2)
  | .o0 0 => [1, 0]
  | .o0 (z + 1) => 0 :: baWord (.o0 z)
  | .o1 0 => [1, 1, 0]
  | .o1 (z + 1) => 0 :: baWord (.o1 z)
  | .o2 0 => [1, 1, 1, 0]
  | .o2 (z + 1) => 0 :: baWord (.o2 z)
  | .o3 0 => [1, 1, 1, 1, 0]
  | .o3 (z + 1) => 0 :: baWord (.o3 z)
  | .o4 0 => [1, 1, 1, 1, 1, 0]
  | .o4 (z + 1) => 0 :: baWord (.o4 z)

@[simp]
def encND : List (ℕ × ℕ) → zB
  | [] => default
  | p :: Nt => ndWord p +> encND Nt

@[simp]
def encBA : List BATok → zB
  | [] => default
  | tok :: R => baWord tok +> encBA R

@[simp]
def NormND : List (ℕ × ℕ) → Prop
  | [] => True
  | [(_, b)] => b = 0
  | _ :: p :: Nt => NormND (p :: Nt)

@[simp]
def ValidBA : Bool → List BATok → Prop
  | _, [] => True
  | _, .o0 z :: R => ValidBA (z % 2 == 0) R
  | _, .o1 _ :: R => ValidBA false R
  | _, .o2 _ :: R => ValidBA false R
  | true, .o3 _ :: R => ValidBA false R
  | false, .o3 z :: R => z % 2 = 0 ∧ ValidBA false R
  | _, .o4 z :: R => z % 2 = 0 ∧ ValidBA false R

@[simp]
def NotOneSucc : ℕ × ℕ → Prop
  | (1, _ + 1) => False
  | _ => True

@[simp]
def ValidCRBA (d0 b0 : ℕ) (hasNt : Bool) : List BATok → Prop
  | .o1 1 :: R => b0 = 0 ∧ ValidBA false R
  | .o2 0 :: R => ValidBA false R
  | .o2 (_ + 1) :: R => b0 = 0 ∧ (d0 % 2 = 0 ∨ hasNt = true) ∧ ValidBA false R
  | .o3 z :: R => (z % 2 = 0 ∨ (b0 = 0 ∧ d0 % 2 = 0)) ∧ ValidBA false R
  | .o4 z :: R => z % 2 = 0 ∧ ValidBA false R
  | ba => ValidBA false ba

@[simp]
def ValidDL (nd : List (ℕ × ℕ)) : List BATok → Prop
  | .o0 0 :: R =>
    match nd with
    | (d, 0) :: _ => ValidBA (d % 2 == 0) R
    | _ => ValidBA false R
  | .o1 0 :: R =>
    match nd with
    | [] => False
    | p :: _ => NotOneSucc p ∧ ValidBA false R
  | .o2 0 :: R =>
    match nd with
    | (_, 0) :: _ => ValidBA false R
    | _ => False
  | .o3 0 :: R =>
    match nd with
    | (d, 0) :: Nt => (d % 2 = 0 ∨ Nt ≠ []) ∧ ValidBA false R
    | _ => False
  | .o4 0 :: R =>
    match nd with
    | (d, 0) :: _ => d % 2 = 0 ∧ ValidBA false R
    | _ => False
  | _ => False

@[simp]
def ValidELBA (ndEmpty : Bool) : List BATok → Prop
  | [] => True
  | .o0 0 :: R => ValidBA (!ndEmpty) R
  | .o1 0 :: R => ValidBA false R
  | _ => False

abbrev SegState := SegMode × List RTok4 × List BATok

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg : SegState → Prop
  | (.mEL0, R, ba) => R = [] ∧ ValidELBA true ba
  | (.mCR, [], _) => False
  | (.mCR, t :: Rt, ba) => ValidCRBA (r4ToD t) 0 (!Rt.isEmpty) ba
  | (.mDL, R, ba) => ValidDL (R.map r4ToND) ba

@[simp]
def topBA : List BATok → List (Fin 2)
  | [] => []
  | tok :: _ => baWord tok

@[simp]
def tailBA : List BATok → List (List (Fin 2))
  | [] => []
  | _ :: R => R.map baWord

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.gadget (topBA s.2.2), .finWord (tailBA s.2.2)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map r4Word)]

theorem evalSegRegion_r4Word (R : List RTok4) :
    evalSegRegion (.finWord (R.map r4Word)) +> (default : zB) =
      encND (R.map r4ToND) := by
  induction R with
  | nil => simp [evalSegRegion, encND, listblank_append_nil]
  | cons t rest ih =>
    simp only [List.map_cons, evalSegRegion, encND, r4Word, ← ih]
    exact listblank_append_right_assoc (ndWord (r4ToND t))
      (evalSegRegion (.finWord (rest.map r4Word))) default

theorem evalSegRegion_baWord (ba : List BATok) :
    evalSegRegion (.finWord (ba.map baWord)) +> (default : zB) = encBA ba := by
  induction ba with
  | nil => simp [evalSegRegion, encBA, listblank_append_nil]
  | cons tok rest ih =>
    simp only [List.map_cons, evalSegRegion, encBA, ← ih]
    exact listblank_append_right_assoc (baWord tok)
      (evalSegRegion (.finWord (rest.map baWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (R : List RTok4)
    (ba : List BATok) :
    evalSegmentedHalf (segsL (m, R, ba)) = encBA ba := by
  cases ba with
  | nil =>
    simp [segsL, topBA, tailBA, evalSegmentedHalf, evalSegRegion, encBA,
      listblank_append_nil]
  | cons tok rest =>
    simp only [segsL, topBA, tailBA, evalSegmentedHalf, evalSegRegion, encBA,
      evalSegRegion_baWord]

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (R : List RTok4)
    (ba : List BATok) :
    evalSegmentedHalf (segsR (m, R, ba)) = encND (R.map r4ToND) :=
  evalSegRegion_r4Word R

theorem noFactor_111111_zero_cons (u : zB)
    (hu : WordRunStack.NoFactor [1, 1, 1, 1, 1, 1] u) :
    WordRunStack.NoFactor [1, 1, 1, 1, 1, 1] ((0 : Fin 2) >> u) :=
  WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1, 1] (0 : Fin 2) u hu 0
    (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_111111_baWord (tok : BATok) (t : zB)
    (ht : WordRunStack.NoFactor [1, 1, 1, 1, 1, 1] t) :
    WordRunStack.NoFactor [1, 1, 1, 1, 1, 1] (baWord tok +> t) := by
  have h0 : WordRunStack.NoFactor [1, 1, 1, 1, 1, 1] ((0 : Fin 2) >> t) :=
    noFactor_111111_zero_cons t ht
  have h10 : WordRunStack.NoFactor [1, 1, 1, 1, 1, 1]
      ((1 : Fin 2) >> (0 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1, 1] (1 : Fin 2) _ h0 1
      (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  have h110 : WordRunStack.NoFactor [1, 1, 1, 1, 1, 1]
      ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1, 1] (1 : Fin 2) _ h10 2
      (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
            WordRunStack.nth_cons_zero]; decide)
  have h1110 : WordRunStack.NoFactor [1, 1, 1, 1, 1, 1]
      ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1, 1] (1 : Fin 2) _ h110 3
      (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
            WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  have h11110 : WordRunStack.NoFactor [1, 1, 1, 1, 1, 1]
      ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1, 1] (1 : Fin 2) _ h1110 4
      (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
            WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
            WordRunStack.nth_cons_zero]; decide)
  have h111110 : WordRunStack.NoFactor [1, 1, 1, 1, 1, 1]
      ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1, 1] (1 : Fin 2) _ h11110 5
      (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
            WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
            WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  cases tok with
  | o0 z =>
    induction z with
    | zero => simpa [baWord, ListBlank.append] using h10
    | succ z ih =>
      simpa [baWord, ListBlank.append] using noFactor_111111_zero_cons _ ih
  | o1 z =>
    induction z with
    | zero => simpa [baWord, ListBlank.append] using h110
    | succ z ih =>
      simpa [baWord, ListBlank.append] using noFactor_111111_zero_cons _ ih
  | o2 z =>
    induction z with
    | zero => simpa [baWord, ListBlank.append] using h1110
    | succ z ih =>
      simpa [baWord, ListBlank.append] using noFactor_111111_zero_cons _ ih
  | o3 z =>
    induction z with
    | zero => simpa [baWord, ListBlank.append] using h11110
    | succ z ih =>
      simpa [baWord, ListBlank.append] using noFactor_111111_zero_cons _ ih
  | o4 z =>
    induction z with
    | zero => simpa [baWord, ListBlank.append] using h111110
    | succ z ih =>
      simpa [baWord, ListBlank.append] using noFactor_111111_zero_cons _ ih

theorem noFactor_111111_encBA :
    ∀ ba : List BATok, WordRunStack.NoFactor [1, 1, 1, 1, 1, 1] (encBA ba)
  | [] =>
    WordRunStack.noFactor_default [1, 1, 1, 1, 1, 1] 0 (by decide) (by decide)
  | tok :: R =>
    noFactor_111111_baWord tok (encBA R) (noFactor_111111_encBA R)

theorem noFactor_001_one_cons (u : zB)
    (hu : WordRunStack.NoFactor [0, 0, 1] u) :
    WordRunStack.NoFactor [0, 0, 1] ((1 : Fin 2) >> u) :=
  WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) u hu 0
    (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_zero_encR4 (Rt : List RTok4)
    (hu : WordRunStack.NoFactor [0, 0, 1] (encND (Rt.map r4ToND))) :
    WordRunStack.NoFactor [0, 0, 1] ((0 : Fin 2) >> encND (Rt.map r4ToND)) := by
  cases Rt with
  | nil =>
    simpa only [List.map_nil, encND, zero_cons_default] using hu
  | cons t2 Rt2 =>
    refine WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (0 : Fin 2)
      (encND ((t2 :: Rt2).map r4ToND)) hu 1 (by decide) ?_
    simp only [List.map_cons, encND, ndWord, ListBlank.append]
    rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]
    decide

theorem noFactor_001_encR4 :
    ∀ R : List RTok4, WordRunStack.NoFactor [0, 0, 1] (encND (R.map r4ToND))
  | [] =>
    WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | t :: Rt => by
    have ih := noFactor_001_encR4 Rt
    have h0 := noFactor_001_zero_encR4 Rt ih
    cases t with
    | r0 =>
      simpa [encND, r4ToND, r4ToD, ndWord, onesSep, zSep, ListBlank.append] using
        noFactor_001_one_cons _ h0
    | r1 =>
      simpa [encND, r4ToND, r4ToD, ndWord, onesSep, zSep, ListBlank.append] using
        noFactor_001_one_cons _ (noFactor_001_one_cons _ h0)
    | r2 =>
      simpa [encND, r4ToND, r4ToD, ndWord, onesSep, zSep, ListBlank.append] using
        noFactor_001_one_cons _ (noFactor_001_one_cons _ (noFactor_001_one_cons _ h0))
    | r3 =>
      simpa [encND, r4ToND, r4ToD, ndWord, onesSep, zSep, ListBlank.append] using
        noFactor_001_one_cons _
          (noFactor_001_one_cons _ (noFactor_001_one_cons _ (noFactor_001_one_cons _ h0)))
    | r4 =>
      simpa [encND, r4ToND, r4ToD, ndWord, onesSep, zSep, ListBlank.append] using
        noFactor_001_one_cons _
          (noFactor_001_one_cons _
            (noFactor_001_one_cons _ (noFactor_001_one_cons _ (noFactor_001_one_cons _ h0))))

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [1, 1, 1, 1, 1, 1]
    (fun ⟨_, _, ba⟩ _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_111111_encBA ba)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 1]
    (fun ⟨_, R, _⟩ _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_001_encR4 R)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def cfgAtND (q : Fin 6) (tND tBA : zB) : Cfg (Fin 2) (Fin 6) :=
  tBA {{q}}> tND

@[simp]
def evalSegCfg : SegMode → List RTok4 → List BATok → Cfg (Fin 2) (Fin 6)
  | .mEL0, R, ba => cfgAtND 5 (encND (R.map r4ToND)) (encBA ba)
  | .mCR, R, ba => (encBA ba) <{{3}} (encND (R.map r4ToND))
  | .mDL, R, ba => cfgAtND 4 (encND (R.map r4ToND)) (encBA ba)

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
  | mEL0 =>
    refine ⟨5, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, R, ba⟩ _ rfl
    simp only [evalCfg, evalSegCfg, cfgAtND, applyView, listblank_append_nil,
      evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr trivial)
  | mCR =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, R, ba⟩ _ rfl
    simp only [evalCfg, evalSegCfg, cfgAtND, applyView, listblank_append_nil,
      evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl trivial)
  | mDL =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, R, ba⟩ _ rfl
    simp only [evalCfg, evalSegCfg, cfgAtND, applyView, listblank_append_nil,
      evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr trivial)

/-- Internal 3-mode macro state used during an `.mDL → .mEL0` era. -/
inductive IntMode where
  | iCR
  | iDL
  | iEL
deriving DecidableEq, Repr

abbrev IntState := IntMode × List (ℕ × ℕ) × List BATok

@[simp]
def evalIntCfg : IntMode → List (ℕ × ℕ) → List BATok → Cfg (Fin 2) (Fin 6)
  | .iCR, nd, ba => (encBA ba) <{{3}} (encND nd)
  | .iDL, nd, ba => cfgAtND 4 (encND nd) (encBA ba)
  | .iEL, nd, ba => cfgAtND 5 (encND nd) (encBA ba)

@[simp]
def IntValid : IntState → Prop
  | (.iCR, [], _) => False
  | (.iCR, (d0, b0) :: Nt, ba) =>
    NormND ((d0, b0) :: Nt) ∧ NotOneSucc (d0, b0) ∧ ValidCRBA d0 b0 (!Nt.isEmpty) ba
  | (.iDL, nd, ba) => NormND nd ∧ ValidDL nd ba
  | (.iEL, nd, ba) => NormND nd ∧ ValidELBA nd.isEmpty ba

@[simp]
def mkNDCons (d b : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(d, 0)]
  | p :: Nt => (d, b) :: p :: Nt

@[simp]
def shiftZ (d : ℕ) : List BATok → List BATok
  | .o0 _ :: R => .o0 d :: R
  | .o1 _ :: R => .o1 d :: R
  | .o2 _ :: R => .o2 d :: R
  | .o3 _ :: R => .o3 d :: R
  | .o4 _ :: R => .o4 d :: R
  | ba => ba

@[simp]
def zerosCons : ℕ → zB → zB
  | 0, t => t
  | d + 1, t => (0 : Fin 2) >> zerosCons d t

theorem zSep_default (b : ℕ) : zSep b +> (default : zB) = (default : zB) := by
  induction b with
  | zero => simp [zSep, ListBlank.append, zero_cons_default]
  | succ b ih => simp [zSep, ListBlank.append, ih, zero_cons_default]

theorem onesSep_singleton (d b : ℕ) :
    onesSep d b +> (default : zB) = onesSep d 0 +> (default : zB) := by
  induction d with
  | zero => simp [onesSep, zSep_default]
  | succ d ih => simp only [onesSep, ListBlank.append, ih]

theorem ndWord_singleton (d b : ℕ) :
    ndWord (d, b) +> (default : zB) = ndWord (d, 0) +> (default : zB) := by
  simp only [ndWord, ListBlank.append, onesSep_singleton d b]

theorem encND_mkNDCons (d b : ℕ) (Nt : List (ℕ × ℕ)) :
    encND (mkNDCons d b Nt) = ndWord (d, b) +> encND Nt := by
  rcases Nt with _ | ⟨p, Nt⟩
  · simp only [mkNDCons, encND, ndWord_singleton d b]
  · rfl

theorem normND_map_r4ToND : ∀ R : List RTok4, NormND (R.map r4ToND)
  | [] => trivial
  | [_] => rfl
  | _ :: t2 :: Rt => normND_map_r4ToND (t2 :: Rt)

theorem normND_cons_zero (d : ℕ) {Nt : List (ℕ × ℕ)} (h : NormND Nt) :
    NormND ((d, 0) :: Nt) := by
  rcases Nt with _ | ⟨p, Nt⟩
  · rfl
  · exact h

theorem normND_mkNDCons (d b : ℕ) {Nt : List (ℕ × ℕ)} (h : NormND Nt) :
    NormND (mkNDCons d b Nt) := by
  rcases Nt with _ | ⟨p, Nt⟩
  · rfl
  · exact h

theorem normND_chg_head (d' : ℕ) {d b : ℕ} {Nt : List (ℕ × ℕ)}
    (h : NormND ((d, b) :: Nt)) : NormND ((d', b) :: Nt) := by
  rcases Nt with _ | ⟨p, Nt⟩ <;> exact h

theorem normND_tail {p : ℕ × ℕ} {Nt : List (ℕ × ℕ)} (h : NormND (p :: Nt)) :
    NormND Nt := by
  rcases Nt with _ | ⟨q, Nt⟩
  · trivial
  · exact h

theorem validBA_mono (allow : Bool) (R : List BATok) (h : ValidBA false R) :
    ValidBA allow R := by
  cases allow
  · exact h
  · rcases R with _ | ⟨tok, R⟩
    · trivial
    · cases tok with
      | o0 _ => exact h
      | o1 _ => exact h
      | o2 _ => exact h
      | o3 _ => exact h.2
      | o4 _ => exact h

theorem mod2_add_two (z : ℕ) : ((z + 2) % 2 == 0) = (z % 2 == 0) := by
  rw [Nat.add_mod_right]

theorem validBA_elba (ndEmpty : Bool) (ba : List BATok) (h : ValidELBA ndEmpty ba) :
    ValidBA false ba := by
  rcases ba with _ | ⟨tok, R⟩
  · trivial
  · cases tok with
    | o0 z =>
      rcases z with _ | z
      · cases ndEmpty
        · exact h
        · exact validBA_mono true R h
      · simp [ValidELBA] at h
    | o1 z =>
      rcases z with _ | z
      · exact h
      · simp [ValidELBA] at h
    | o2 _ => simp [ValidELBA] at h
    | o3 _ => simp [ValidELBA] at h
    | o4 _ => simp [ValidELBA] at h

@[simp]
def ValidSEBA : List BATok → Prop
  | .o0 0 :: R1 => ValidBA false R1 ∧ (∀ Rt, R1 ≠ .o1 1 :: Rt) ∧ (∀ z Rt, R1 ≠ .o2 (z + 1) :: Rt)
  | .o1 0 :: R1 => ValidBA false R1 ∧ (∀ Rt, R1 ≠ .o1 1 :: Rt) ∧ (∀ z Rt, R1 ≠ .o2 (z + 1) :: Rt)
  | _ => False

theorem validCRBA_of_seba_tail (d0 b0 : ℕ) (hasNt : Bool) (R1 : List BATok)
    (hR1 : ValidBA false R1) (hne1 : ∀ Rt, R1 ≠ .o1 1 :: Rt)
    (hne2 : ∀ z Rt, R1 ≠ .o2 (z + 1) :: Rt) :
    ValidCRBA d0 b0 hasNt R1 := by
  rcases R1 with _ | ⟨tok, Rt⟩
  · trivial
  · cases tok with
    | o0 _ => exact hR1
    | o1 z =>
      rcases z with _ | _ | z
      · exact hR1
      · exact False.elim (hne1 Rt rfl)
      · exact hR1
    | o2 z =>
      rcases z with _ | z
      · exact hR1
      · exact False.elim (hne2 z Rt rfl)
    | o3 _ => exact ⟨Or.inl hR1.1, hR1.2⟩
    | o4 _ => exact hR1

theorem validCRBA_zero_zero (R : List BATok) (h : ValidBA true R) :
    ValidCRBA 0 0 true R := by
  rcases R with _ | ⟨tok, Rt⟩
  · trivial
  · cases tok with
    | o0 _ => exact h
    | o1 z => rcases z with _ | _ | z <;> simpa [ValidCRBA, ValidBA] using h
    | o2 z =>
      rcases z with _ | z
      · exact h
      · exact ⟨rfl, Or.inl rfl, h⟩
    | o3 _ => exact ⟨Or.inr ⟨rfl, rfl⟩, h⟩
    | o4 _ => exact h

theorem validDL_o0_of_false (nd : List (ℕ × ℕ)) (R : List BATok)
    (h : ValidBA false R) : ValidDL nd (.o0 0 :: R) := by
  rcases nd with _ | ⟨⟨d0, _ | b0⟩, Nt⟩
  · exact h
  · exact validBA_mono (d0 % 2 == 0) R h
  · exact h

theorem validCRBA_zero_of_false (d0 : ℕ) (R1 : List BATok)
    (h : ValidBA false R1) : ValidCRBA d0 0 true R1 := by
  rcases R1 with _ | ⟨tok, Rt⟩
  · trivial
  · cases tok with
    | o0 _ => exact h
    | o1 z =>
      rcases z with _ | _ | z
      · exact h
      · exact ⟨rfl, h⟩
      · exact h
    | o2 z =>
      rcases z with _ | z
      · exact h
      · exact ⟨rfl, Or.inr rfl, h⟩
    | o3 _ => exact ⟨Or.inl h.1, h.2⟩
    | o4 _ => exact h

theorem validCRBA_any_elba (d0 b0 : ℕ) (hasNt : Bool) (ba : List BATok)
    (h : ValidELBA false ba) : ValidCRBA d0 b0 hasNt ba := by
  rcases ba with _ | ⟨tok, R⟩
  · trivial
  · cases tok with
    | o0 z =>
      rcases z with _ | z
      · exact h
      · simp [ValidELBA] at h
    | o1 z =>
      rcases z with _ | z
      · exact h
      · simp [ValidELBA] at h
    | o2 _ => simp [ValidELBA] at h
    | o3 _ => simp [ValidELBA] at h
    | o4 _ => simp [ValidELBA] at h

theorem zerosCons_succ_right (d : ℕ) (t : zB) :
    zerosCons (d + 1) t = zerosCons d ((0 : Fin 2) >> t) := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    calc
      zerosCons (d + 2) t = (0 : Fin 2) >> zerosCons (d + 1) t := rfl
      _ = (0 : Fin 2) >> zerosCons d ((0 : Fin 2) >> t) := by rw [ih]
      _ = zerosCons (d + 1) ((0 : Fin 2) >> t) := rfl

theorem zerosCons_o0 (d : ℕ) (R : List BATok) :
    zerosCons d (encBA (.o0 0 :: R)) = encBA (.o0 d :: R) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [zerosCons]
    rw [ih]
    simp [encBA, baWord, ListBlank.append]

theorem zerosCons_o1 (d : ℕ) (R : List BATok) :
    zerosCons d (encBA (.o1 0 :: R)) = encBA (.o1 d :: R) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [zerosCons]
    rw [ih]
    simp [encBA, baWord, ListBlank.append]

theorem zerosCons_o2 (d : ℕ) (R : List BATok) :
    zerosCons d (encBA (.o2 0 :: R)) = encBA (.o2 d :: R) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [zerosCons]
    rw [ih]
    simp [encBA, baWord, ListBlank.append]

theorem zerosCons_o3 (d : ℕ) (R : List BATok) :
    zerosCons d (encBA (.o3 0 :: R)) = encBA (.o3 d :: R) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [zerosCons]
    rw [ih]
    simp [encBA, baWord, ListBlank.append]

theorem zerosCons_o4 (d : ℕ) (R : List BATok) :
    zerosCons d (encBA (.o4 0 :: R)) = encBA (.o4 d :: R) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [zerosCons]
    rw [ih]
    simp [encBA, baWord, ListBlank.append]

theorem step_sD_one (tND accBA : zB) :
    (cfgAtND 4 ((1 : Fin 2) >> tND) accBA) [target_tm]⊢⁺
      cfgAtND 4 tND ((0 : Fin 2) >> accBA) := by
  simp only [cfgAtND, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem sweep_sD (d b : ℕ) (tND accBA : zB) :
    (cfgAtND 4 (ndWord (d, b) +> tND) accBA) [target_tm]⊢⁺
      cfgAtND 4 (zSep b +> tND) (zerosCons (d + 1) accBA) := by
  induction d generalizing accBA with
  | zero =>
    simpa only [ndWord, onesSep, zerosCons, ListBlank.append] using
      step_sD_one (zSep b +> tND) accBA
  | succ d ih =>
    rw [zerosCons_succ_right]
    have h1 : (cfgAtND 4 (ndWord (d + 1, b) +> tND) accBA) [target_tm]⊢⁺
        cfgAtND 4 (ndWord (d, b) +> tND) ((0 : Fin 2) >> accBA) := by
      simpa only [ndWord, onesSep, ListBlank.append] using
        step_sD_one (ndWord (d, b) +> tND) accBA
    exact stepPlus_trans h1 (ih ((0 : Fin 2) >> accBA))

theorem sweep_sD_to_sE (d : ℕ) (uND : zB) (ba : List BATok)
    (hEq : zerosCons d (encBA ba) = encBA (shiftZ d ba)) :
    (cfgAtND 4 (ndWord (d, 0) +> uND) (encBA ba)) [target_tm]⊢⁺
      cfgAtND 5 uND (encBA (.o0 0 :: shiftZ d ba)) := by
  have hsw := sweep_sD d 0 uND (encBA ba)
  simp only [zerosCons, hEq, zSep, ListBlank.append] at hsw
  refine stepPlus_trans hsw ?_
  simp only [cfgAtND, encBA, baWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default,
    default_head, default_tail]
  execute

theorem sweep_sD_succ_to_sE (d k : ℕ) (tND : zB) (ba : List BATok)
    (hEq : zerosCons d (encBA ba) = encBA (shiftZ d ba)) :
    (cfgAtND 4 (ndWord (d, k + 1) +> tND) (encBA ba)) [target_tm]⊢⁺
      cfgAtND 5 (zSep k +> tND) (encBA (.o0 0 :: shiftZ d ba)) := by
  have hsw := sweep_sD d (k + 1) tND (encBA ba)
  simp only [zerosCons, hEq, zSep, ListBlank.append] at hsw
  refine stepPlus_trans hsw ?_
  simp only [cfgAtND, encBA, baWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default,
    default_head, default_tail]
  execute

@[simp]
def stepFromSE0 (d2 b2 : ℕ) (Nt2 : List (ℕ × ℕ)) (ba1 : List BATok) :
    ℕ → Option IntState
  | 0 =>
    match ba1 with
    | .o0 0 :: R1 => some (.iCR, (d2 + 3, b2) :: Nt2, R1)
    | .o1 0 :: R1 => some (.iCR, (d2 + 4, b2) :: Nt2, R1)
    | _ => none
  | 1 => none
  | 2 =>
    match ba1 with
    | .o0 0 :: R1 => some (.iCR, (d2 + 5, b2) :: Nt2, R1)
    | .o1 0 :: R1 => some (.iCR, (d2 + 6, b2) :: Nt2, R1)
    | _ => none
  | 3 =>
    match ba1 with
    | .o0 0 :: R1 => some (.iCR, (3, 0) :: (d2 + 1, b2) :: Nt2, R1)
    | .o1 0 :: R1 => some (.iCR, (4, 0) :: (d2 + 1, b2) :: Nt2, R1)
    | _ => none
  | m + 4 =>
    match ba1 with
    | .o0 0 :: R1 => some (.iCR, (3, 0) :: (0, m) :: (d2, b2) :: Nt2, R1)
    | .o1 0 :: R1 => some (.iCR, (4, 0) :: (0, m) :: (d2, b2) :: Nt2, R1)
    | _ => none

@[simp]
def stepInt : IntMode → List (ℕ × ℕ) → List BATok → Option IntState
  | .iCR, [], _ => none
  | .iCR, nd, [] => some (.iDL, nd, [.o0 0])
  | .iCR, nd, .o0 0 :: R => some (.iCR, (0, 0) :: nd, R)
  | .iCR, nd, .o0 1 :: R => some (.iDL, nd, .o1 0 :: R)
  | .iCR, nd, .o0 (z + 2) :: R => some (.iDL, nd, .o0 0 :: .o0 z :: R)
  | .iCR, nd, .o1 0 :: R => some (.iCR, (1, 0) :: nd, R)
  | .iCR, nd, .o1 1 :: R => some (.iDL, nd, .o2 0 :: R)
  | .iCR, nd, .o1 (z + 2) :: R => some (.iDL, nd, .o0 0 :: .o1 z :: R)
  | .iCR, nd, .o2 0 :: R => some (.iCR, (2, 0) :: nd, R)
  | .iCR, nd, .o2 1 :: R => some (.iDL, nd, .o3 0 :: R)
  | .iCR, nd, .o2 (z + 2) :: R => some (.iDL, nd, .o0 0 :: .o2 z :: R)
  | .iCR, nd, .o3 0 :: R => some (.iCR, (3, 0) :: nd, R)
  | .iCR, nd, .o3 1 :: R => some (.iDL, nd, .o4 0 :: R)
  | .iCR, nd, .o3 (z + 2) :: R => some (.iDL, nd, .o0 0 :: .o3 z :: R)
  | .iCR, nd, .o4 0 :: R => some (.iCR, (4, 0) :: nd, R)
  | .iCR, nd, .o4 1 :: _ => none
  | .iCR, nd, .o4 (z + 2) :: R => some (.iDL, nd, .o0 0 :: .o4 z :: R)
  | .iDL, [], _ => none
  | .iDL, (d, 0) :: Nt, ba => some (.iEL, Nt, .o0 0 :: shiftZ d ba)
  | .iDL, (d, k + 1) :: (d2, b2) :: Nt2, ba =>
    stepFromSE0 d2 b2 Nt2 (.o0 0 :: shiftZ d ba) k
  | .iDL, (_, _ + 1) :: [], _ => none
  | .iEL, [], _ => none
  | .iEL, (0, 0) :: Nt, ba => some (.iDL, Nt, .o0 0 :: ba)
  | .iEL, (0, 1) :: Nt, ba => some (.iEL, Nt, .o1 0 :: ba)
  | .iEL, (0, k + 2) :: (d2, b2) :: Nt2, ba =>
    stepFromSE0 d2 b2 Nt2 (.o1 0 :: ba) k
  | .iEL, (0, _ + 2) :: [], _ => none
  | .iEL, (1, b) :: Nt, ba => some (.iCR, mkNDCons 0 (b + 1) Nt, ba)
  | .iEL, (d + 2, b) :: Nt, ba =>
    some (.iCR, (0, 0) :: mkNDCons d b Nt, ba)

@[simp]
def s₀ : SegState := (.mCR, [.r0], [.o1 0])

theorem valid_s₀ : ValidSeg s₀ := by simp [s₀]

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) =
      ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [s₀, evalCfg, evalSegCfg, cfgAtND, List.map_nil, List.map_cons,
    r4ToND, r4ToD, encND, encBA, ndWord, onesSep, zSep, baWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_fromSE0_sound (k d2 b2 : ℕ) (Nt2 : List (ℕ × ℕ))
    (ba1 : List BATok) (hN : NormND ((d2, b2) :: Nt2))
    (hba1 : ValidSEBA ba1) (st' : IntState)
    (h : stepFromSE0 d2 b2 Nt2 ba1 k = some st') :
    ((cfgAtND 5 (zSep k +> encND ((d2, b2) :: Nt2)) (encBA ba1)) [target_tm]⊢⁺
      evalIntCfg st'.1 st'.2.1 st'.2.2) ∧ IntValid st' := by
  rcases k with _ | _ | _ | _ | m
  · rcases ba1 with _ | ⟨tok, R1⟩
    · simp [ValidSEBA] at hba1
    · cases tok with
      | o0 z =>
        rcases z with _ | z
        · simp only [stepFromSE0, Option.some.injEq] at h; subst h
          rcases hba1 with ⟨hR1, hne1, hne2⟩
          refine ⟨?_, ⟨normND_chg_head _ hN, trivial,
            validCRBA_of_seba_tail _ b2 _ R1 hR1 hne1 hne2⟩⟩
          simp only [cfgAtND, evalIntCfg, zSep, encND, ndWord, onesSep,
            encBA, baWord, ListBlank.append, Turing.ListBlank.head_cons,
            Turing.ListBlank.tail_cons, zero_cons_default, default_head,
            default_tail]
          execute; execute
        · simp [ValidSEBA] at hba1
      | o1 z =>
        rcases z with _ | z
        · simp only [stepFromSE0, Option.some.injEq] at h; subst h
          rcases hba1 with ⟨hR1, hne1, hne2⟩
          refine ⟨?_, ⟨normND_chg_head _ hN, trivial,
            validCRBA_of_seba_tail _ b2 _ R1 hR1 hne1 hne2⟩⟩
          simp only [cfgAtND, evalIntCfg, zSep, encND, ndWord, onesSep,
            encBA, baWord, ListBlank.append, Turing.ListBlank.head_cons,
            Turing.ListBlank.tail_cons, zero_cons_default, default_head,
            default_tail]
          execute; execute
        · simp [ValidSEBA] at hba1
      | o2 _ => simp [ValidSEBA] at hba1
      | o3 _ => simp [ValidSEBA] at hba1
      | o4 _ => simp [ValidSEBA] at hba1
  · simp [stepFromSE0] at h
  · rcases ba1 with _ | ⟨tok, R1⟩
    · simp [ValidSEBA] at hba1
    · cases tok with
      | o0 z =>
        rcases z with _ | z
        · simp only [stepFromSE0, Option.some.injEq] at h; subst h
          rcases hba1 with ⟨hR1, hne1, hne2⟩
          refine ⟨?_, ⟨normND_chg_head _ hN, trivial,
            validCRBA_of_seba_tail _ b2 _ R1 hR1 hne1 hne2⟩⟩
          simp only [cfgAtND, evalIntCfg, zSep, encND, ndWord, onesSep,
            encBA, baWord, ListBlank.append, Turing.ListBlank.head_cons,
            Turing.ListBlank.tail_cons, zero_cons_default, default_head,
            default_tail]
          execute; execute
        · simp [ValidSEBA] at hba1
      | o1 z =>
        rcases z with _ | z
        · simp only [stepFromSE0, Option.some.injEq] at h; subst h
          rcases hba1 with ⟨hR1, hne1, hne2⟩
          refine ⟨?_, ⟨normND_chg_head _ hN, trivial,
            validCRBA_of_seba_tail _ b2 _ R1 hR1 hne1 hne2⟩⟩
          simp only [cfgAtND, evalIntCfg, zSep, encND, ndWord, onesSep,
            encBA, baWord, ListBlank.append, Turing.ListBlank.head_cons,
            Turing.ListBlank.tail_cons, zero_cons_default, default_head,
            default_tail]
          execute; execute
        · simp [ValidSEBA] at hba1
      | o2 _ => simp [ValidSEBA] at hba1
      | o3 _ => simp [ValidSEBA] at hba1
      | o4 _ => simp [ValidSEBA] at hba1
  · rcases ba1 with _ | ⟨tok, R1⟩
    · simp [ValidSEBA] at hba1
    · cases tok with
      | o0 z =>
        rcases z with _ | z
        · simp only [stepFromSE0, Option.some.injEq] at h; subst h
          rcases hba1 with ⟨hR1, hne1, hne2⟩
          refine ⟨?_, ⟨normND_cons_zero 3 (normND_chg_head _ hN), trivial,
            validCRBA_of_seba_tail 3 0 _ R1 hR1 hne1 hne2⟩⟩
          simp only [cfgAtND, evalIntCfg, zSep, encND, ndWord, onesSep,
            encBA, baWord, ListBlank.append, Turing.ListBlank.head_cons,
            Turing.ListBlank.tail_cons, zero_cons_default, default_head,
            default_tail]
          execute; execute
        · simp [ValidSEBA] at hba1
      | o1 z =>
        rcases z with _ | z
        · simp only [stepFromSE0, Option.some.injEq] at h; subst h
          rcases hba1 with ⟨hR1, hne1, hne2⟩
          refine ⟨?_, ⟨normND_cons_zero 4 (normND_chg_head _ hN), trivial,
            validCRBA_of_seba_tail 4 0 _ R1 hR1 hne1 hne2⟩⟩
          simp only [cfgAtND, evalIntCfg, zSep, encND, ndWord, onesSep,
            encBA, baWord, ListBlank.append, Turing.ListBlank.head_cons,
            Turing.ListBlank.tail_cons, zero_cons_default, default_head,
            default_tail]
          execute; execute
        · simp [ValidSEBA] at hba1
      | o2 _ => simp [ValidSEBA] at hba1
      | o3 _ => simp [ValidSEBA] at hba1
      | o4 _ => simp [ValidSEBA] at hba1
  · rcases ba1 with _ | ⟨tok, R1⟩
    · simp [ValidSEBA] at hba1
    · cases tok with
      | o0 z =>
        rcases z with _ | z
        · simp only [stepFromSE0, Option.some.injEq] at h; subst h
          rcases hba1 with ⟨hR1, hne1, hne2⟩
          refine ⟨?_, ⟨hN, trivial,
            validCRBA_of_seba_tail 3 0 _ R1 hR1 hne1 hne2⟩⟩
          simp only [cfgAtND, evalIntCfg, zSep, encND, ndWord, onesSep,
            encBA, baWord, ListBlank.append, Turing.ListBlank.head_cons,
            Turing.ListBlank.tail_cons, zero_cons_default, default_head,
            default_tail]
          execute; execute
        · simp [ValidSEBA] at hba1
      | o1 z =>
        rcases z with _ | z
        · simp only [stepFromSE0, Option.some.injEq] at h; subst h
          rcases hba1 with ⟨hR1, hne1, hne2⟩
          refine ⟨?_, ⟨hN, trivial,
            validCRBA_of_seba_tail 4 0 _ R1 hR1 hne1 hne2⟩⟩
          simp only [cfgAtND, evalIntCfg, zSep, encND, ndWord, onesSep,
            encBA, baWord, ListBlank.append, Turing.ListBlank.head_cons,
            Turing.ListBlank.tail_cons, zero_cons_default, default_head,
            default_tail]
          execute; execute
        · simp [ValidSEBA] at hba1
      | o2 _ => simp [ValidSEBA] at hba1
      | o3 _ => simp [ValidSEBA] at hba1
      | o4 _ => simp [ValidSEBA] at hba1

theorem step_mEL0_sound (ba : List BATok) (hel : ValidELBA true ba) :
    ∃ (R' : List RTok4) (ba' : List BATok),
      ((evalCfg (.mEL0, [], ba)) [target_tm]⊢⁺ evalCfg (.mCR, R', ba')) ∧
      ValidSeg (.mCR, R', ba') := by
  rcases ba with _ | ⟨tok, R1⟩
  · refine ⟨[.r2, .r0], [], ?_, trivial⟩
    simp only [evalCfg, evalSegCfg, cfgAtND, List.map_nil, List.map_cons,
      r4ToND, r4ToD, encND, ndWord, onesSep, zSep, encBA, baWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute; execute
  · cases tok with
    | o0 z =>
      rcases z with _ | z
      · refine ⟨[.r3, .r0], R1, ?_, validCRBA_zero_of_false 3 R1 hel⟩
        simp only [evalCfg, evalSegCfg, cfgAtND, List.map_nil, List.map_cons,
          r4ToND, r4ToD, encND, ndWord, onesSep, zSep, encBA, baWord,
          ListBlank.append, Turing.ListBlank.head_cons,
          Turing.ListBlank.tail_cons, zero_cons_default, default_head,
          default_tail]
        execute; execute
      · simp [ValidELBA] at hel
    | o1 z =>
      rcases z with _ | z
      · refine ⟨[.r4, .r0], R1, ?_, validCRBA_zero_of_false 4 R1 hel⟩
        simp only [evalCfg, evalSegCfg, cfgAtND, List.map_nil, List.map_cons,
          r4ToND, r4ToD, encND, ndWord, onesSep, zSep, encBA, baWord,
          ListBlank.append, Turing.ListBlank.head_cons,
          Turing.ListBlank.tail_cons, zero_cons_default, default_head,
          default_tail]
        execute; execute
      · simp [ValidELBA] at hel
    | o2 _ => simp [ValidELBA] at hel
    | o3 _ => simp [ValidELBA] at hel
    | o4 _ => simp [ValidELBA] at hel

/-- Dynamically-live `List`-inductive `.mCR` sweep draining leading `z = 0` tokens onto `R`
    and bouncing into `.mDL`. -/
theorem step_mCR_drain (t : RTok4) (Rt : List RTok4) (ba : List BATok)
    (hcr : ValidCRBA (r4ToD t) 0 (!Rt.isEmpty) ba) :
    ∃ (R' : List RTok4) (ba' : List BATok),
      ((evalCfg (.mCR, t :: Rt, ba)) [target_tm]⊢⁺ evalCfg (.mDL, R', ba')) ∧
      ValidSeg (.mDL, R', ba') := by
  induction ba generalizing t Rt with
  | nil =>
    refine ⟨t :: Rt, [.o0 0], ?_,
      validDL_o0_of_false ((t :: Rt).map r4ToND) [] trivial⟩
    simp only [evalCfg, evalSegCfg, cfgAtND, encBA, baWord, ListBlank.append,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  | cons tok R1 ih =>
    cases tok with
    | o0 z =>
      rcases z with _ | _ | z
      · have h1 : (evalCfg (.mCR, t :: Rt, .o0 0 :: R1)) [target_tm]⊢⁺
            evalCfg (.mCR, .r0 :: t :: Rt, R1) := by
          simp only [evalCfg, evalSegCfg, List.map_cons, r4ToND, r4ToD, encND,
            ndWord, onesSep, zSep, encBA, baWord, ListBlank.append,
            Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
            zero_cons_default, default_head, default_tail]
          execute
        rcases ih .r0 (t :: Rt) (validCRBA_zero_zero R1 hcr) with
          ⟨R', ba', h2, hv'⟩
        exact ⟨R', ba', stepPlus_trans h1 h2, hv'⟩
      · refine ⟨t :: Rt, .o1 0 :: R1, ?_, ?_⟩
        · simp only [evalCfg, evalSegCfg, cfgAtND, encBA, baWord,
            ListBlank.append, Turing.ListBlank.head_cons,
            Turing.ListBlank.tail_cons, zero_cons_default, default_head,
            default_tail]
          execute
        · simp only [ValidSeg, List.map_cons, ValidDL]
          exact ⟨by cases t <;> trivial, hcr⟩
      · have hz : ValidBA false (.o0 z :: R1) := by
          simpa [ValidCRBA, ValidBA, mod2_add_two] using hcr
        refine ⟨t :: Rt, .o0 0 :: .o0 z :: R1, ?_,
          validDL_o0_of_false ((t :: Rt).map r4ToND) (.o0 z :: R1) hz⟩
        simp only [evalCfg, evalSegCfg, cfgAtND, encBA, baWord,
          ListBlank.append, Turing.ListBlank.head_cons,
          Turing.ListBlank.tail_cons, zero_cons_default, default_head,
          default_tail]
        execute
    | o1 z =>
      rcases z with _ | _ | z
      · have h1 : (evalCfg (.mCR, t :: Rt, .o1 0 :: R1)) [target_tm]⊢⁺
            evalCfg (.mCR, .r1 :: t :: Rt, R1) := by
          simp only [evalCfg, evalSegCfg, List.map_cons, r4ToND, r4ToD, encND,
            ndWord, onesSep, zSep, encBA, baWord, ListBlank.append,
            Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
            zero_cons_default, default_head, default_tail]
          execute
        rcases ih .r1 (t :: Rt) (validCRBA_zero_of_false 1 R1 hcr) with
          ⟨R', ba', h2, hv'⟩
        exact ⟨R', ba', stepPlus_trans h1 h2, hv'⟩
      · rcases hcr with ⟨_, hR⟩
        refine ⟨t :: Rt, .o2 0 :: R1, ?_, hR⟩
        simp only [evalCfg, evalSegCfg, cfgAtND, encBA, baWord,
          ListBlank.append, Turing.ListBlank.head_cons,
          Turing.ListBlank.tail_cons, zero_cons_default, default_head,
          default_tail]
        execute
      · refine ⟨t :: Rt, .o0 0 :: .o1 z :: R1, ?_,
          validDL_o0_of_false ((t :: Rt).map r4ToND) (.o1 z :: R1) hcr⟩
        simp only [evalCfg, evalSegCfg, cfgAtND, encBA, baWord,
          ListBlank.append, Turing.ListBlank.head_cons,
          Turing.ListBlank.tail_cons, zero_cons_default, default_head,
          default_tail]
        execute
    | o2 z =>
      rcases z with _ | _ | z
      · have h1 : (evalCfg (.mCR, t :: Rt, .o2 0 :: R1)) [target_tm]⊢⁺
            evalCfg (.mCR, .r2 :: t :: Rt, R1) := by
          simp only [evalCfg, evalSegCfg, List.map_cons, r4ToND, r4ToD, encND,
            ndWord, onesSep, zSep, encBA, baWord, ListBlank.append,
            Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
            zero_cons_default, default_head, default_tail]
          execute
        rcases ih .r2 (t :: Rt) (validCRBA_zero_of_false 2 R1 hcr) with
          ⟨R', ba', h2, hv'⟩
        exact ⟨R', ba', stepPlus_trans h1 h2, hv'⟩
      · rcases hcr with ⟨_, htcond, hR⟩
        refine ⟨t :: Rt, .o3 0 :: R1, ?_, ?_⟩
        · simp only [evalCfg, evalSegCfg, cfgAtND, encBA, baWord,
            ListBlank.append, Turing.ListBlank.head_cons,
            Turing.ListBlank.tail_cons, zero_cons_default, default_head,
            default_tail]
          execute
        · simp only [ValidSeg, List.map_cons, r4ToND, ValidDL]
          refine ⟨?_, hR⟩
          rcases htcond with hev | hne
          · exact Or.inl hev
          · right
            rcases Rt with _ | ⟨_, _⟩
            · simp at hne
            · simp
      · rcases hcr with ⟨_, _, hR⟩
        refine ⟨t :: Rt, .o0 0 :: .o2 z :: R1, ?_,
          validDL_o0_of_false ((t :: Rt).map r4ToND) (.o2 z :: R1) hR⟩
        simp only [evalCfg, evalSegCfg, cfgAtND, encBA, baWord,
          ListBlank.append, Turing.ListBlank.head_cons,
          Turing.ListBlank.tail_cons, zero_cons_default, default_head,
          default_tail]
        execute
    | o3 z =>
      rcases z with _ | _ | z
      · rcases hcr with ⟨_, hR⟩
        have h1 : (evalCfg (.mCR, t :: Rt, .o3 0 :: R1)) [target_tm]⊢⁺
            evalCfg (.mCR, .r3 :: t :: Rt, R1) := by
          simp only [evalCfg, evalSegCfg, List.map_cons, r4ToND, r4ToD, encND,
            ndWord, onesSep, zSep, encBA, baWord, ListBlank.append,
            Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
            zero_cons_default, default_head, default_tail]
          execute
        rcases ih .r3 (t :: Rt) (validCRBA_zero_of_false 3 R1 hR) with
          ⟨R', ba', h2, hv'⟩
        exact ⟨R', ba', stepPlus_trans h1 h2, hv'⟩
      · rcases hcr with ⟨hcond, hR⟩
        have hev : r4ToD t % 2 = 0 := by
          rcases hcond with h1 | ⟨_, hd⟩
          · omega
          · exact hd
        refine ⟨t :: Rt, .o4 0 :: R1, ?_, ?_⟩
        · simp only [evalCfg, evalSegCfg, cfgAtND, encBA, baWord,
            ListBlank.append, Turing.ListBlank.head_cons,
            Turing.ListBlank.tail_cons, zero_cons_default, default_head,
            default_tail]
          execute
        · exact ⟨hev, hR⟩
      · rcases hcr with ⟨hcond, hR⟩
        refine ⟨t :: Rt, .o0 0 :: .o3 z :: R1, ?_, ?_⟩
        · simp only [evalCfg, evalSegCfg, cfgAtND, encBA, baWord,
            ListBlank.append, Turing.ListBlank.head_cons,
            Turing.ListBlank.tail_cons, zero_cons_default, default_head,
            default_tail]
          execute
        · rcases hcond with hz | ⟨_, hd⟩
          · exact validDL_o0_of_false ((t :: Rt).map r4ToND) (.o3 z :: R1)
              ⟨by omega, hR⟩
          · simp only [ValidSeg, List.map_cons, r4ToND, ValidDL, hd,
              beq_self_eq_true, ValidBA]
            exact hR
    | o4 z =>
      rcases z with _ | _ | z
      · rcases hcr with ⟨_, hR⟩
        have h1 : (evalCfg (.mCR, t :: Rt, .o4 0 :: R1)) [target_tm]⊢⁺
            evalCfg (.mCR, .r4 :: t :: Rt, R1) := by
          simp only [evalCfg, evalSegCfg, List.map_cons, r4ToND, r4ToD, encND,
            ndWord, onesSep, zSep, encBA, baWord, ListBlank.append,
            Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
            zero_cons_default, default_head, default_tail]
          execute
        rcases ih .r4 (t :: Rt) (validCRBA_zero_of_false 4 R1 hR) with
          ⟨R', ba', h2, hv'⟩
        exact ⟨R', ba', stepPlus_trans h1 h2, hv'⟩
      · exfalso; have := hcr.1; omega
      · rcases hcr with ⟨hz, hR⟩
        refine ⟨t :: Rt, .o0 0 :: .o4 z :: R1, ?_,
          validDL_o0_of_false ((t :: Rt).map r4ToND) (.o4 z :: R1) ⟨by omega, hR⟩⟩
        simp only [evalCfg, evalSegCfg, cfgAtND, encBA, baWord,
          ListBlank.append, Turing.ListBlank.head_cons,
          Turing.ListBlank.tail_cons, zero_cons_default, default_head,
          default_tail]
        execute

theorem step_sE_zSep1_halts (d2 b2 : ℕ) (Nt2 : List (ℕ × ℕ))
    (ba1 : List BATok) :
    ∃ cfg', ((cfgAtND 5 (zSep 1 +> encND ((d2, b2) :: Nt2))
      (encBA ba1)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨cfgAtND 1 ((1 : Fin 2) >> (onesSep d2 b2 +> encND Nt2))
      ((1 : Fin 2) >> (1 : Fin 2) >> encBA ba1), ?_, ?_⟩
  · simp only [cfgAtND, zSep, encND, ndWord, onesSep, ListBlank.append,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  · simp [cfgAtND, step, target_tm]

theorem dl_zeros_eq (d b : ℕ) (Nt : List (ℕ × ℕ)) (ba : List BATok)
    (hdl : ValidDL ((d, b) :: Nt) ba) :
    zerosCons d (encBA ba) = encBA (shiftZ d ba) ∧
      ValidBA (!Nt.isEmpty) (shiftZ d ba) := by
  rcases ba with _ | ⟨tok, R⟩
  · simp [ValidDL] at hdl
  · cases tok with
    | o0 z =>
      rcases z with _ | z
      · refine ⟨zerosCons_o0 d R, ?_⟩
        rcases b with _ | b'
        · simpa [shiftZ, ValidBA] using hdl
        · exact validBA_mono (d % 2 == 0) R hdl
      · simp [ValidDL] at hdl
    | o1 z =>
      rcases z with _ | z
      · exact ⟨zerosCons_o1 d R, hdl.2⟩
      · simp [ValidDL] at hdl
    | o2 z =>
      rcases z with _ | z
      · rcases b with _ | b'
        · exact ⟨zerosCons_o2 d R, hdl⟩
        · simp [ValidDL] at hdl
      · simp [ValidDL] at hdl
    | o3 z =>
      rcases z with _ | z
      · rcases b with _ | b'
        · refine ⟨zerosCons_o3 d R, ?_⟩
          rcases hdl with ⟨hcond, hR⟩
          cases hNt : Nt with
          | nil =>
            rcases hcond with hev | hne
            · exact ⟨hev, hR⟩
            · exact False.elim (hne hNt)
          | cons _ _ =>
            simpa [shiftZ, ValidBA] using hR
        · simp [ValidDL] at hdl
      · simp [ValidDL] at hdl
    | o4 z =>
      rcases z with _ | z
      · rcases b with _ | b'
        · exact ⟨zerosCons_o4 d R, hdl⟩
        · simp [ValidDL] at hdl
      · simp [ValidDL] at hdl

theorem dl_succ_seba (d k : ℕ) (Nt : List (ℕ × ℕ)) (ba : List BATok)
    (hdl : ValidDL ((d, k + 1) :: Nt) ba) :
    ValidSEBA (.o0 0 :: shiftZ d ba) := by
  rcases ba with _ | ⟨tok, R⟩
  · simp [ValidDL] at hdl
  · cases tok with
    | o0 z =>
      rcases z with _ | z
      · refine ⟨validBA_mono (d % 2 == 0) R hdl,
          (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
      · simp [ValidDL] at hdl
    | o1 z =>
      rcases z with _ | z
      · refine ⟨hdl.2, ?_, fun _ _ h => by cases h⟩
        intro Rt hEq
        simp only [shiftZ, List.cons.injEq, BATok.o1.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        exact hdl.1
      · simp [ValidDL] at hdl
    | o2 z => rcases z with _ | z <;> simp [ValidDL] at hdl
    | o3 z => rcases z with _ | z <;> simp [ValidDL] at hdl
    | o4 z => rcases z with _ | z <;> simp [ValidDL] at hdl

theorem el_seba (ba : List BATok) (hba : ValidELBA false ba) :
    ValidSEBA (.o1 0 :: ba) := by
  refine ⟨validBA_elba false ba hba, ?_, ?_⟩
  · rintro Rt rfl
    simp [ValidELBA] at hba
  · rintro z Rt rfl
    simp [ValidELBA] at hba

theorem int_step_sound (m : IntMode) (nd : List (ℕ × ℕ)) (ba : List BATok)
    (hv : IntValid (m, nd, ba)) (st' : IntState)
    (h : stepInt m nd ba = some st') :
    ((evalIntCfg m nd ba) [target_tm]⊢⁺ evalIntCfg st'.1 st'.2.1 st'.2.2) ∧
      IntValid st' := by
  cases m with
  | iCR =>
    rcases nd with _ | ⟨⟨d0, b0⟩, Nt⟩
    · simp [IntValid] at hv
    · rcases hv with ⟨hN, hno1, hcr⟩
      rcases ba with _ | ⟨tok, R⟩
      · simp only [stepInt, Option.some.injEq] at h; subst h
        refine ⟨?_, ⟨hN, validDL_o0_of_false _ [] trivial⟩⟩
        simp only [evalIntCfg, cfgAtND, encBA, baWord,
          ListBlank.append, Turing.ListBlank.head_cons,
          Turing.ListBlank.tail_cons, zero_cons_default, default_head,
          default_tail]
        execute
      · cases tok with
        | o0 z =>
          rcases z with _ | _ | z
          · simp only [stepInt, Option.some.injEq] at h; subst h
            refine ⟨?_, ⟨hN, trivial, validCRBA_zero_zero R hcr⟩⟩
            simp only [evalIntCfg, encND, ndWord, onesSep, zSep, encBA,
              baWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head,
              default_tail]
            execute
          · simp only [stepInt, Option.some.injEq] at h; subst h
            refine ⟨?_, ⟨hN, hno1, hcr⟩⟩
            simp only [evalIntCfg, cfgAtND, encBA, baWord,
              ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head,
              default_tail]
            execute
          · simp only [stepInt, Option.some.injEq] at h; subst h
            have hz : ValidBA false (.o0 z :: R) := by
              simpa [ValidCRBA, ValidBA, mod2_add_two] using hcr
            refine ⟨?_, ⟨hN, validDL_o0_of_false _ _ hz⟩⟩
            simp only [evalIntCfg, cfgAtND, encBA, baWord,
              ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head,
              default_tail]
            execute
        | o1 z =>
          rcases z with _ | _ | z
          · simp only [stepInt, Option.some.injEq] at h; subst h
            refine ⟨?_, ⟨hN, trivial, validCRBA_zero_of_false 1 R hcr⟩⟩
            simp only [evalIntCfg, encND, ndWord, onesSep, zSep, encBA,
              baWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head,
              default_tail]
            execute
          · simp only [stepInt, Option.some.injEq] at h; subst h
            rcases hcr with ⟨rfl, hR⟩
            refine ⟨?_, ⟨hN, hR⟩⟩
            simp only [evalIntCfg, cfgAtND, encBA, baWord,
              ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head,
              default_tail]
            execute
          · simp only [stepInt, Option.some.injEq] at h; subst h
            refine ⟨?_, ⟨hN, validDL_o0_of_false _ _ hcr⟩⟩
            simp only [evalIntCfg, cfgAtND, encBA, baWord,
              ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head,
              default_tail]
            execute
        | o2 z =>
          rcases z with _ | _ | z
          · simp only [stepInt, Option.some.injEq] at h; subst h
            refine ⟨?_, ⟨hN, trivial, validCRBA_zero_of_false 2 R hcr⟩⟩
            simp only [evalIntCfg, encND, ndWord, onesSep, zSep, encBA,
              baWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head,
              default_tail]
            execute
          · simp only [stepInt, Option.some.injEq] at h; subst h
            rcases hcr with ⟨rfl, hcond, hR⟩
            refine ⟨?_, ⟨hN, ?_, hR⟩⟩
            · simp only [evalIntCfg, cfgAtND, encBA, baWord,
                ListBlank.append, Turing.ListBlank.head_cons,
                Turing.ListBlank.tail_cons, zero_cons_default, default_head,
                default_tail]
              execute
            · rcases hcond with hev | hne
              · exact Or.inl hev
              · right
                rcases Nt with _ | ⟨_, _⟩
                · simp at hne
                · simp
          · simp only [stepInt, Option.some.injEq] at h; subst h
            rcases hcr with ⟨rfl, _, hR⟩
            refine ⟨?_, ⟨hN, validDL_o0_of_false ((d0, 0) :: Nt) (.o2 z :: R) hR⟩⟩
            simp only [evalIntCfg, cfgAtND, encBA, baWord,
              ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head,
              default_tail]
            execute
        | o3 z =>
          rcases z with _ | _ | z
          · simp only [stepInt, Option.some.injEq] at h; subst h
            rcases hcr with ⟨_, hR⟩
            refine ⟨?_, ⟨hN, trivial, validCRBA_zero_of_false 3 R hR⟩⟩
            simp only [evalIntCfg, encND, ndWord, onesSep, zSep, encBA,
              baWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head,
              default_tail]
            execute
          · simp only [stepInt, Option.some.injEq] at h; subst h
            rcases hcr with ⟨hcond, hR⟩
            rcases hcond with h1 | ⟨rfl, hd⟩
            · omega
            · refine ⟨?_, ⟨hN, ⟨hd, hR⟩⟩⟩
              simp only [evalIntCfg, cfgAtND, encBA, baWord,
                ListBlank.append, Turing.ListBlank.head_cons,
                Turing.ListBlank.tail_cons, zero_cons_default, default_head,
                default_tail]
              execute
          · simp only [stepInt, Option.some.injEq] at h; subst h
            rcases hcr with ⟨hcond, hR⟩
            refine ⟨?_, ⟨hN, ?_⟩⟩
            · simp only [evalIntCfg, cfgAtND, encBA, baWord,
                ListBlank.append, Turing.ListBlank.head_cons,
                Turing.ListBlank.tail_cons, zero_cons_default, default_head,
                default_tail]
              execute
            · rcases hcond with hz | ⟨rfl, hd⟩
              · exact validDL_o0_of_false ((d0, b0) :: Nt) (.o3 z :: R)
                  ⟨by omega, hR⟩
              · simp only [ValidDL, hd, beq_self_eq_true, ValidBA]
                exact hR
        | o4 z =>
          rcases z with _ | _ | z
          · simp only [stepInt, Option.some.injEq] at h; subst h
            rcases hcr with ⟨_, hR⟩
            refine ⟨?_, ⟨hN, trivial, validCRBA_zero_of_false 4 R hR⟩⟩
            simp only [evalIntCfg, encND, ndWord, onesSep, zSep, encBA,
              baWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head,
              default_tail]
            execute
          · simp [stepInt] at h
          · simp only [stepInt, Option.some.injEq] at h; subst h
            rcases hcr with ⟨hz, hR⟩
            refine ⟨?_, ⟨hN, validDL_o0_of_false ((d0, b0) :: Nt) (.o4 z :: R)
              ⟨by omega, hR⟩⟩⟩
            simp only [evalIntCfg, cfgAtND, encBA, baWord,
              ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head,
              default_tail]
            execute
  | iDL =>
    rcases hv with ⟨hN, hdl⟩
    rcases nd with _ | ⟨⟨d, _ | k⟩, Nt⟩
    · simp [stepInt] at h
    · simp only [stepInt, Option.some.injEq] at h; subst h
      rcases dl_zeros_eq d 0 Nt ba hdl with ⟨hEq, htr⟩
      refine ⟨sweep_sD_to_sE d (encND Nt) ba hEq, ⟨normND_tail hN, htr⟩⟩
    · rcases Nt with _ | ⟨⟨d2, b2⟩, Nt2⟩
      · simp [NormND] at hN
      · simp only [stepInt] at h
        rcases dl_zeros_eq d (k + 1) ((d2, b2) :: Nt2) ba hdl with ⟨hEq, _⟩
        have hseba := dl_succ_seba d k ((d2, b2) :: Nt2) ba hdl
        have h1 := sweep_sD_succ_to_sE d k (encND ((d2, b2) :: Nt2)) ba hEq
        rcases step_fromSE0_sound k d2 b2 Nt2 (.o0 0 :: shiftZ d ba) hN hseba
          st' h with ⟨h2, hv'⟩
        exact ⟨stepPlus_trans h1 h2, hv'⟩
  | iEL =>
    rcases hv with ⟨hN, hel⟩
    rcases nd with _ | ⟨⟨_ | _ | d, b⟩, Nt⟩
    · simp [stepInt] at h
    · rcases b with _ | _ | k
      · simp only [stepInt, Option.some.injEq] at h; subst h
        refine ⟨?_,
          ⟨normND_tail hN, validDL_o0_of_false Nt ba (validBA_elba false ba hel)⟩⟩
        simp only [evalIntCfg, cfgAtND, encND, ndWord, onesSep, zSep,
          encBA, baWord, ListBlank.append, Turing.ListBlank.head_cons,
          Turing.ListBlank.tail_cons, zero_cons_default, default_head,
          default_tail]
        execute
      · simp only [stepInt, Option.some.injEq] at h; subst h
        refine ⟨?_, ⟨normND_tail hN, validBA_elba false ba hel⟩⟩
        simp only [evalIntCfg, cfgAtND, encND, ndWord, onesSep, zSep,
          encBA, baWord, ListBlank.append, Turing.ListBlank.head_cons,
          Turing.ListBlank.tail_cons, zero_cons_default, default_head,
          default_tail]
        execute
      · rcases Nt with _ | ⟨⟨d2, b2⟩, Nt2⟩
        · simp [NormND] at hN
        · simp only [stepInt] at h
          have h1 : (evalIntCfg .iEL ((0, k + 2) :: (d2, b2) :: Nt2) ba)
              [target_tm]⊢⁺
              cfgAtND 5 (zSep k +> encND ((d2, b2) :: Nt2))
                (encBA (.o1 0 :: ba)) := by
            simp only [evalIntCfg, cfgAtND, encND, ndWord, onesSep,
              zSep, encBA, baWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head,
              default_tail]
            execute
          rcases step_fromSE0_sound k d2 b2 Nt2 (.o1 0 :: ba) hN
            (el_seba ba hel) st' h with ⟨h2, hv'⟩
          exact ⟨stepPlus_trans h1 h2, hv'⟩
    · simp only [stepInt, Option.some.injEq] at h; subst h
      refine ⟨?_, ?_⟩
      · simp only [evalIntCfg, cfgAtND, encND_mkNDCons, encND, ndWord,
          onesSep, zSep, ListBlank.append, Turing.ListBlank.head_cons,
          Turing.ListBlank.tail_cons, zero_cons_default, default_head,
          default_tail]
        execute
      · rcases Nt with _ | ⟨p, Nt⟩
        · exact ⟨rfl, trivial, validCRBA_any_elba 0 0 false ba hel⟩
        · exact ⟨hN, trivial, validCRBA_any_elba 0 (b + 1) true ba hel⟩
    · simp only [stepInt, Option.some.injEq] at h; subst h
      refine ⟨?_, ⟨normND_cons_zero 0 (normND_mkNDCons d b (normND_tail hN)),
        trivial, validCRBA_any_elba 0 0 _ ba hel⟩⟩
      simp only [evalIntCfg, cfgAtND, encND_mkNDCons, encND, ndWord,
        onesSep, zSep, ListBlank.append, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, zero_cons_default, default_head,
        default_tail]
      execute

/-! ### 1-Step Universal Era-Termination Measure `(mainVal, subNat)` -/

def stepND (d b x : ℕ) : ℕ :=
  if d % 2 = 0 then
    if b = 0 then
      if d = 0 then x + 2
      else (2 ^ (d / 2)) * x + 8 * (d / 2)
    else
      (2 ^ (8 * b + d / 2)) * x + 2 ^ (8 * b) +
        (64 + 10 * (d / 2)) * 2 ^ (7 * (b - 1))
  else
    (2 ^ (8 * (b + 1) + (d / 2 - 1))) * x + 2 ^ (8 * (b + 1)) +
      (72 + 10 * (d / 2)) * 2 ^ (7 * b)

@[simp]
def evalND : List (ℕ × ℕ) → ℕ
  | [] => 16
  | (d, b) :: Nt => stepND d b (evalND Nt)

@[simp]
def baIdx : BATok → ℕ
  | .o0 _ => 0
  | .o1 _ => 1
  | .o2 _ => 2
  | .o3 _ => 3
  | .o4 _ => 4

@[simp]
def baZ : BATok → ℕ
  | .o0 z => z
  | .o1 z => z
  | .o2 z => z
  | .o3 z => z
  | .o4 z => z

def stepBARaw (idx z acc : ℕ) : ℕ :=
  if (idx + z) % 2 = 0 then
    if idx + z = 0 then acc + 2
    else
      (2 ^ ((idx + z) / 2)) * acc + 8 * ((idx + z) / 2) +
        (if idx = 2 then 1 else 2)
  else
    (2 ^ (8 + ((idx + z) / 2 - 1))) * acc + 320 +
      10 * ((idx + z) / 2) + (20 - 3 * idx)

@[simp]
def stepBA (tok : BATok) (acc : ℕ) : ℕ :=
  stepBARaw (baIdx tok) (baZ tok) acc

@[simp]
def evalBA : List BATok → ℕ → ℕ
  | [], acc => acc
  | tok :: R, acc => evalBA R (stepBA tok acc)

@[simp]
def mainVal : IntState → ℕ
  | (.iCR, nd, ba) => evalBA ba (evalND nd)
  | (.iDL, nd, ba) => evalBA ba (evalND nd - 4)
  | (.iEL, nd, ba) => evalBA ba (evalND nd - 4)

@[simp]
def subNat : IntState → ℕ
  | (.iCR, _, ba) => ba.length
  | (.iDL, nd, _) => 2 * nd.length + 1
  | (.iEL, nd, _) => 2 * nd.length

theorem pow2_pos (n : ℕ) : 1 ≤ 2 ^ n := Nat.one_le_two_pow

theorem pow2_succ (n : ℕ) : 2 ^ (n + 1) = 2 * 2 ^ n := by
  rw [Nat.pow_succ]; ring

theorem pow2_add2 (n : ℕ) : 2 ^ (n + 2) = 4 * 2 ^ n := by
  rw [Nat.pow_succ, Nat.pow_succ]; ring

theorem pow2_7_add (n : ℕ) : 2 ^ (7 + n) = 128 * 2 ^ n :=
  Nat.pow_add 2 7 n

theorem pow2_8_add (n : ℕ) : 2 ^ (8 + n) = 256 * 2 ^ n :=
  Nat.pow_add 2 8 n

theorem pow2_16_add (n : ℕ) : 2 ^ (16 + n) = 65536 * 2 ^ n :=
  Nat.pow_add 2 16 n

theorem pow2_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem pow2_ge_two {q : ℕ} (hq : 1 ≤ q) : 2 ≤ 2 ^ q := by
  calc
    2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ q := pow2_mono hq

theorem pow2_ge_256 {e : ℕ} (he : 8 ≤ e) : 256 ≤ 2 ^ e := by
  calc
    256 = 2 ^ 8 := by decide
    _ ≤ 2 ^ e := pow2_mono he

theorem pow2_ge_65536 {e : ℕ} (he : 16 ≤ e) : 65536 ≤ 2 ^ e := by
  calc
    65536 = 2 ^ 16 := by decide
    _ ≤ 2 ^ e := pow2_mono he

theorem mul_sub_eq (P x k : ℕ) (hx : k ≤ x) :
    P * (x - k) + k * P = P * x := by
  rw [Nat.mul_comm k P, ← Nat.mul_add, Nat.sub_add_cancel hx]

theorem stepBARaw_00 (u : ℕ) : stepBARaw 0 0 u = u + 2 := by
  unfold stepBARaw; norm_num; try omega

theorem stepBARaw_01 (u : ℕ) : stepBARaw 0 1 u = 256 * u + 340 := by
  unfold stepBARaw; norm_num; try omega

theorem stepBARaw_10 (u : ℕ) : stepBARaw 1 0 u = 256 * u + 337 := by
  unfold stepBARaw; norm_num; try omega

theorem stepBARaw_11 (u : ℕ) : stepBARaw 1 1 u = 2 * u + 10 := by
  unfold stepBARaw; norm_num; try omega

theorem stepBARaw_20 (u : ℕ) : stepBARaw 2 0 u = 2 * u + 9 := by
  unfold stepBARaw; norm_num; try omega

theorem stepBARaw_21 (u : ℕ) : stepBARaw 2 1 u = 256 * u + 344 := by
  unfold stepBARaw; norm_num; try omega

theorem stepBARaw_30 (u : ℕ) : stepBARaw 3 0 u = 256 * u + 341 := by
  unfold stepBARaw; norm_num; try omega

theorem stepBARaw_31 (u : ℕ) : stepBARaw 3 1 u = 4 * u + 18 := by
  unfold stepBARaw; norm_num; try omega

theorem stepBARaw_40 (u : ℕ) : stepBARaw 4 0 u = 4 * u + 18 := by
  unfold stepBARaw; norm_num; try omega

theorem stepND_00 (u : ℕ) : stepND 0 0 u = u + 2 := by
  unfold stepND; norm_num; try omega

theorem stepND_10 (u : ℕ) : stepND 1 0 u = 256 * u + 328 := by
  unfold stepND; norm_num; try omega

theorem stepND_20 (u : ℕ) : stepND 2 0 u = 2 * u + 8 := by
  unfold stepND; norm_num; try omega

theorem stepND_30 (u : ℕ) : stepND 3 0 u = 256 * u + 338 := by
  unfold stepND; norm_num; try omega

theorem stepND_40 (u : ℕ) : stepND 4 0 u = 4 * u + 16 := by
  unfold stepND; norm_num; try omega

theorem stepND_01 (u : ℕ) : stepND 0 1 u = 256 * u + 320 := by
  unfold stepND; norm_num; try omega

theorem stepND_02 (u : ℕ) : stepND 0 2 u = 65536 * u + 73728 := by
  unfold stepND; norm_num; try omega

theorem stepND_ge_eighteen {x : ℕ} (d b : ℕ) (hx : 16 ≤ x) :
    18 ≤ stepND d b x := by
  unfold stepND
  split_ifs with hev hb0 hd0
  · omega
  · exact Nat.le_trans (by omega : 18 ≤ 2 * 16)
      (Nat.le_trans (Nat.mul_le_mul (pow2_ge_two (by omega)) hx)
        (Nat.le_add_right _ _))
  · exact Nat.le_trans (by omega : 18 ≤ 2 * 16)
      (Nat.le_trans (Nat.mul_le_mul (pow2_ge_two (by omega)) hx)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  · exact Nat.le_trans (by omega : 18 ≤ 2 * 16)
      (Nat.le_trans (Nat.mul_le_mul (pow2_ge_two (by omega)) hx)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

theorem evalND_ge_sixteen : ∀ nd : List (ℕ × ℕ), 16 ≤ evalND nd
  | [] => by decide
  | (d, b) :: Nt => by
    have ih := evalND_ge_sixteen Nt
    have h18 := stepND_ge_eighteen d b ih
    simp only [evalND]
    omega

theorem stepBARaw_strictMono (idx z : ℕ) {a b : ℕ} (hab : a < b) :
    stepBARaw idx z a < stepBARaw idx z b := by
  unfold stepBARaw
  split_ifs
  · omega
  · have hm := Nat.mul_lt_mul_of_pos_left hab (pow2_pos ((idx + z) / 2))
    omega
  · have hm := Nat.mul_lt_mul_of_pos_left hab (pow2_pos ((idx + z) / 2))
    omega
  · have hm := Nat.mul_lt_mul_of_pos_left hab (pow2_pos (8 + ((idx + z) / 2 - 1)))
    omega

theorem evalBA_strictMono : ∀ (ba : List BATok) {a b : ℕ}, a < b →
    evalBA ba a < evalBA ba b
  | [], _, _, hab => hab
  | tok :: R, _, _, hab =>
    evalBA_strictMono R (stepBARaw_strictMono (baIdx tok) (baZ tok) hab)

theorem evalBA_mono (ba : List BATok) {a b : ℕ} (hab : a ≤ b) :
    evalBA ba a ≤ evalBA ba b := by
  rcases Nat.lt_or_eq_of_le hab with hlt | rfl
  · exact Nat.le_of_lt (evalBA_strictMono ba hlt)
  · exact Nat.le_refl _

theorem stepBARaw_mono (idx z : ℕ) {a b : ℕ} (hab : a ≤ b) :
    stepBARaw idx z a ≤ stepBARaw idx z b := by
  rcases Nat.lt_or_eq_of_le hab with hlt | rfl
  · exact Nat.le_of_lt (stepBARaw_strictMono idx z hlt)
  · exact Nat.le_refl _

theorem stepBA_shift2 (idx z x : ℕ) (hx : 16 ≤ x) (hidx : idx ≤ 4) :
    stepBARaw idx z (x - 2) < stepBARaw idx (z + 2) x := by
  unfold stepBARaw
  have hmod : (idx + (z + 2)) % 2 = (idx + z) % 2 := by omega
  have hdiv : (idx + (z + 2)) / 2 = (idx + z) / 2 + 1 := by omega
  have hne0 : ¬ (idx + (z + 2) = 0) := by omega
  rw [hmod, hdiv]
  simp only [hne0, ↓reduceIte]
  split_ifs with hev hs0 hidx2
  · have hq0 : (idx + z) / 2 = 0 := by omega
    rw [hq0]
    have h1 : (2 : ℕ) ^ (0 + 1) = 2 := by decide
    rw [h1]; omega
  · have hq0 : (idx + z) / 2 = 0 := by omega
    rw [hq0]
    have h1 : (2 : ℕ) ^ (0 + 1) = 2 := by decide
    rw [h1]; omega
  · set q := (idx + z) / 2
    rw [pow2_succ, Nat.mul_assoc 2]
    have hsub := mul_sub_eq (2 ^ q) x 2 (by omega)
    have hPx := Nat.mul_le_mul (pow2_pos q) hx
    omega
  · set q := (idx + z) / 2
    rw [pow2_succ, Nat.mul_assoc 2]
    have hsub := mul_sub_eq (2 ^ q) x 2 (by omega)
    have hPx := Nat.mul_le_mul (pow2_pos q) hx
    omega
  · set q := (idx + z) / 2
    rcases q with _ | q'
    · omega
    · have hsub1 : q' + 1 + 1 - 1 = (q' + 1 - 1) + 1 := by omega
      rw [hsub1, ← Nat.add_assoc 8, pow2_succ, Nat.mul_assoc 2]
      have hsub := mul_sub_eq (2 ^ (8 + (q' + 1 - 1))) x 2 (by omega)
      have hPx := Nat.mul_le_mul (pow2_pos (8 + (q' + 1 - 1))) hx
      omega

theorem dec_dl_b0_o0 (d x : ℕ) (hx : 16 ≤ x) :
    stepBARaw 0 d (x - 2) ≤ stepBARaw 0 0 (stepND d 0 x - 4) := by
  rw [stepBARaw_00]
  rcases Nat.eq_or_lt_of_le (Nat.zero_le d) with rfl | hdpos
  · rw [stepBARaw_00, stepND_00]; omega
  · by_cases hev : d % 2 = 0
    · have hne : ¬ (d = 0) := by omega
      have hP : 2 ≤ 2 ^ (d / 2) := pow2_ge_two (by omega)
      unfold stepND stepBARaw
      simp only [Nat.zero_add, hev, hne, ↓reduceIte]
      have hsub := mul_sub_eq (2 ^ (d / 2)) x 2 (by omega)
      have hPx := Nat.mul_le_mul hP hx
      split_ifs <;> omega
    · unfold stepND stepBARaw
      simp only [Nat.zero_add, hev, ↓reduceIte, Nat.zero_mul, Nat.sub_zero,
        Nat.pow_zero, Nat.mul_one]
      have hP : 256 ≤ 2 ^ (8 + (d / 2 - 1)) := pow2_ge_256 (by omega)
      have hsub := mul_sub_eq (2 ^ (8 + (d / 2 - 1))) x 2 (by omega)
      have hPx := Nat.mul_le_mul hP hx
      omega

theorem dec_dl_b0_o1 (d x : ℕ) (hx : 16 ≤ x) :
    stepBARaw 1 d (x - 2) ≤ stepBARaw 1 0 (stepND d 0 x - 4) := by
  rw [stepBARaw_10]
  rcases Nat.eq_or_lt_of_le (Nat.zero_le d) with rfl | hdpos
  · rw [stepBARaw_10, stepND_00]; omega
  · by_cases hev : d % 2 = 0
    · have hne : ¬ (d = 0) := by omega
      have hq : 1 ≤ d / 2 := by omega
      have h1ev : ¬ ((1 + d) % 2 = 0) := by omega
      have h1div : (1 + d) / 2 = d / 2 := by omega
      unfold stepND stepBARaw
      simp only [hev, hne, h1ev, h1div, ↓reduceIte]
      have hexp : 8 + (d / 2 - 1) = 7 + d / 2 := by omega
      rw [hexp, pow2_7_add]
      have hP : 2 ≤ 2 ^ (d / 2) := pow2_ge_two hq
      have hsub := mul_sub_eq (128 * 2 ^ (d / 2)) x 2 (by omega)
      have hmul : (128 * 2 ^ (d / 2)) * x = 128 * (2 ^ (d / 2) * x) := by ring
      have hPx := Nat.mul_le_mul hP hx
      omega
    · have h1ev : (1 + d) % 2 = 0 := by omega
      have h1div : (1 + d) / 2 = d / 2 + 1 := by omega
      have h1ne : ¬ (1 + d = 0) := by omega
      unfold stepND stepBARaw
      simp only [Nat.zero_add, Nat.mul_one, hev, h1ev, h1div, h1ne, ↓reduceIte,
        Nat.zero_mul, Nat.pow_zero]
      have hdom : 2 ^ (d / 2 + 1) ≤ 2 ^ (8 + (d / 2 - 1)) := pow2_mono (by omega)
      have hdomx := Nat.mul_le_mul_right (x - 2) hdom
      have hP : 256 ≤ 2 ^ (8 + (d / 2 - 1)) := pow2_ge_256 (by omega)
      have hsub := mul_sub_eq (2 ^ (8 + (d / 2 - 1))) x 2 (by omega)
      have hPx := Nat.mul_le_mul hP hx
      split_ifs <;> omega

theorem dec_dl_b0_o2 (d x : ℕ) (hx : 16 ≤ x) :
    stepBARaw 2 d (x - 2) ≤ stepBARaw 2 0 (stepND d 0 x - 4) := by
  rw [stepBARaw_20]
  rcases Nat.eq_or_lt_of_le (Nat.zero_le d) with rfl | hdpos
  · rw [stepBARaw_20, stepND_00]; omega
  · by_cases hev : d % 2 = 0
    · have hne : ¬ (d = 0) := by omega
      have hq : 1 ≤ d / 2 := by omega
      have h2ev : (2 + d) % 2 = 0 := by omega
      have h2div : (2 + d) / 2 = d / 2 + 1 := by omega
      have h2ne : ¬ (2 + d = 0) := by omega
      unfold stepND stepBARaw
      simp only [hev, hne, h2ev, h2div, h2ne, ↓reduceIte]
      rw [pow2_succ]
      have hP : 2 ≤ 2 ^ (d / 2) := pow2_ge_two hq
      have hsub := mul_sub_eq (2 * 2 ^ (d / 2)) x 2 (by omega)
      have hmul : (2 * 2 ^ (d / 2)) * x = 2 * (2 ^ (d / 2) * x) := by ring
      have hPx := Nat.mul_le_mul hP hx
      omega
    · have h2ev : ¬ ((2 + d) % 2 = 0) := by omega
      have h2div : (2 + d) / 2 = d / 2 + 1 := by omega
      unfold stepND stepBARaw
      simp only [Nat.zero_add, Nat.mul_one, hev, h2ev, h2div, ↓reduceIte,
        Nat.zero_mul, Nat.pow_zero, Nat.add_sub_cancel]
      have hdom : 2 ^ (8 + d / 2) ≤ 2 * 2 ^ (8 + (d / 2 - 1)) := by
        calc
          2 ^ (8 + d / 2) ≤ 2 ^ ((8 + (d / 2 - 1)) + 1) := pow2_mono (by omega)
          _ = 2 * 2 ^ (8 + (d / 2 - 1)) := pow2_succ _
      have hdomx := Nat.mul_le_mul_right (x - 2) hdom
      have hP : 256 ≤ 2 ^ (8 + (d / 2 - 1)) := pow2_ge_256 (by omega)
      have hsub := mul_sub_eq (2 * 2 ^ (8 + (d / 2 - 1))) x 2 (by omega)
      have hmul : (2 * 2 ^ (8 + (d / 2 - 1))) * x =
          2 * (2 ^ (8 + (d / 2 - 1)) * x) := by ring
      have hPx := Nat.mul_le_mul hP hx
      omega

theorem dec_dl_b0_o3 (d x : ℕ) (hx : 16 ≤ x) :
    stepBARaw 3 d (x - 2) ≤ stepBARaw 3 0 (stepND d 0 x - 4) := by
  rw [stepBARaw_30]
  rcases Nat.eq_or_lt_of_le (Nat.zero_le d) with rfl | hdpos
  · rw [stepBARaw_30, stepND_00]; omega
  · by_cases hev : d % 2 = 0
    · have hne : ¬ (d = 0) := by omega
      have hq : 1 ≤ d / 2 := by omega
      have h3ev : ¬ ((3 + d) % 2 = 0) := by omega
      have h3div : (3 + d) / 2 = d / 2 + 1 := by omega
      unfold stepND stepBARaw
      simp only [hev, hne, h3ev, h3div, ↓reduceIte, Nat.add_sub_cancel]
      rw [pow2_8_add]
      have hP : 2 ≤ 2 ^ (d / 2) := pow2_ge_two hq
      have hsub := mul_sub_eq (256 * 2 ^ (d / 2)) x 2 (by omega)
      have hmul : (256 * 2 ^ (d / 2)) * x = 256 * (2 ^ (d / 2) * x) := by ring
      have hPx := Nat.mul_le_mul hP hx
      omega
    · have h3ev : (3 + d) % 2 = 0 := by omega
      have h3div : (3 + d) / 2 = d / 2 + 2 := by omega
      have h3ne : ¬ (3 + d = 0) := by omega
      have h32 : ¬ ((3 : ℕ) = 2) := by decide
      unfold stepND stepBARaw
      simp only [Nat.zero_add, Nat.mul_one, hev, h3ev, h3div, h3ne, h32,
        ↓reduceIte, Nat.zero_mul, Nat.pow_zero]
      have hdom : 2 ^ (d / 2 + 2) ≤ 2 ^ (8 + (d / 2 - 1)) := pow2_mono (by omega)
      have hdomx := Nat.mul_le_mul_right (x - 2) hdom
      have hP : 256 ≤ 2 ^ (8 + (d / 2 - 1)) := pow2_ge_256 (by omega)
      have hsub := mul_sub_eq (2 ^ (8 + (d / 2 - 1))) x 2 (by omega)
      have hPx := Nat.mul_le_mul hP hx
      omega

theorem dec_dl_b0_o4 (d x : ℕ) (hx : 16 ≤ x) (hd : d % 2 = 0) :
    stepBARaw 4 d (x - 2) ≤ stepBARaw 4 0 (stepND d 0 x - 4) := by
  rw [stepBARaw_40]
  rcases Nat.eq_or_lt_of_le (Nat.zero_le d) with rfl | hdpos
  · rw [stepBARaw_40, stepND_00]; omega
  · have hne : ¬ (d = 0) := by omega
    have hq : 1 ≤ d / 2 := by omega
    have h4ev : (4 + d) % 2 = 0 := by omega
    have h4div : (4 + d) / 2 = d / 2 + 2 := by omega
    have h4ne : ¬ (4 + d = 0) := by omega
    have h42 : ¬ ((4 : ℕ) = 2) := by decide
    unfold stepND stepBARaw
    simp only [hd, hne, h4ev, h4div, h4ne, h42, ↓reduceIte]
    rw [pow2_add2]
    have hP : 2 ≤ 2 ^ (d / 2) := pow2_ge_two hq
    have hsub := mul_sub_eq (4 * 2 ^ (d / 2)) x 2 (by omega)
    have hmul : (4 * 2 ^ (d / 2)) * x = 4 * (2 ^ (d / 2) * x) := by ring
    have hPx := Nat.mul_le_mul hP hx
    omega

theorem stepND_mono_b0 (d b x : ℕ) (hx : 16 ≤ x) :
    stepND d 0 x ≤ stepND d b x := by
  rcases b with _ | b'
  · exact Nat.le_refl _
  · by_cases hev : d % 2 = 0
    · rcases Nat.eq_or_lt_of_le (Nat.zero_le d) with rfl | hdpos
      · rw [stepND_00]
        unfold stepND
        simp only [Nat.zero_mod, Nat.zero_div, Nat.add_zero, Nat.succ_ne_zero,
          ↓reduceIte]
        have hP : 256 ≤ 2 ^ (8 * (b' + 1)) := pow2_ge_256 (by omega)
        have hPx := Nat.mul_le_mul_right x hP
        have hD := pow2_pos (7 * (b' + 1 - 1))
        omega
      · have hne : ¬ (d = 0) := by omega
        unfold stepND
        simp only [hev, hne, Nat.succ_ne_zero, ↓reduceIte]
        have hdom : 2 ^ (d / 2) ≤ 2 ^ (8 * (b' + 1) + d / 2) := pow2_mono (by omega)
        have hdomx := Nat.mul_le_mul_right x hdom
        have hB := pow2_pos (8 * (b' + 1))
        have hS : 1 ≤ 2 ^ (7 * (b' + 1 - 1)) := pow2_pos _
        have hmulS := Nat.mul_le_mul_left (64 + 10 * (d / 2)) hS
        omega
    · unfold stepND
      simp only [Nat.zero_add, Nat.mul_one, hev, ↓reduceIte, Nat.zero_mul,
        Nat.pow_zero]
      have hdom : 2 ^ (8 + (d / 2 - 1)) ≤
          2 ^ (8 * (b' + 1 + 1) + (d / 2 - 1)) := pow2_mono (by omega)
      have hdomx := Nat.mul_le_mul_right x hdom
      have hC : 256 ≤ 2 ^ (8 * (b' + 1 + 1)) := pow2_ge_256 (by omega)
      have hS : 1 ≤ 2 ^ (7 * (b' + 1)) := pow2_pos _
      have hmulS := Nat.mul_le_mul_left (72 + 10 * (d / 2)) hS
      omega

theorem stepND_add2_gt (d b x : ℕ) (hx : 16 ≤ x) :
    stepND d b x + 6 < stepND (d + 2) b x := by
  have hmod : (d + 2) % 2 = d % 2 := by omega
  have hdiv : (d + 2) / 2 = d / 2 + 1 := by omega
  have hne : ¬ (d + 2 = 0) := by omega
  unfold stepND
  rw [hmod, hdiv]
  simp only [hne, ↓reduceIte]
  split_ifs with hev hb0 hd0
  · subst hd0
    have h1 : (2 : ℕ) ^ (0 / 2 + 1) = 2 := by decide
    have h0 : (0 : ℕ) / 2 = 0 := rfl
    rw [h1, h0]; omega
  · rw [pow2_succ]
    have hP : 2 ≤ 2 ^ (d / 2) := pow2_ge_two (by omega)
    have hPx := Nat.mul_le_mul hP hx
    have hmul : (2 * 2 ^ (d / 2)) * x = 2 * (2 ^ (d / 2) * x) := by ring
    omega
  · rw [← Nat.add_assoc, pow2_succ]
    have hPx := Nat.mul_le_mul (pow2_pos (8 * b + d / 2)) hx
    have hmul : (2 * 2 ^ (8 * b + d / 2)) * x =
        2 * (2 ^ (8 * b + d / 2) * x) := by ring
    have hS : 1 ≤ 2 ^ (7 * (b - 1)) := pow2_pos _
    have hmulS : (64 + 10 * (d / 2)) * 2 ^ (7 * (b - 1)) + 10 * 2 ^ (7 * (b - 1)) =
        (64 + 10 * (d / 2 + 1)) * 2 ^ (7 * (b - 1)) := by ring
    omega
  · set q := d / 2
    have hS : 1 ≤ 2 ^ (7 * b) := pow2_pos _
    have hmulS : (72 + 10 * q) * 2 ^ (7 * b) + 10 * 2 ^ (7 * b) =
        (72 + 10 * (q + 1)) * 2 ^ (7 * b) := by ring
    rcases q with _ | q'
    · have hA := Nat.zero_le (2 ^ (8 * (b + 1)) * x)
      have hB := pow2_pos (8 * (b + 1))
      have hD := Nat.zero_le (72 * 2 ^ (7 * b))
      simp only [Nat.zero_sub, Nat.sub_self, Nat.add_zero, Nat.mul_zero] at hmulS ⊢
      omega
    · have hsub1 : q' + 1 + 1 - 1 = (q' + 1 - 1) + 1 := by omega
      rw [hsub1, ← Nat.add_assoc, pow2_succ]
      have hPx := Nat.mul_le_mul (pow2_pos (8 * (b + 1) + (q' + 1 - 1))) hx
      have hmul : (2 * 2 ^ (8 * (b + 1) + (q' + 1 - 1))) * x =
          2 * (2 ^ (8 * (b + 1) + (q' + 1 - 1)) * x) := by ring
      omega

theorem stepND_add3_lt (d2 b2 x2 : ℕ) (hx2 : 16 ≤ x2) :
    stepND (d2 + 3) b2 x2 < 256 * stepND d2 b2 x2 := by
  by_cases hev : d2 % 2 = 0
  · have h3ev : ¬ ((d2 + 3) % 2 = 0) := by omega
    have hdiv3 : (d2 + 3) / 2 = d2 / 2 + 1 := by omega
    rcases b2 with _ | b'
    · rcases Nat.eq_or_lt_of_le (Nat.zero_le d2) with rfl | hdpos
      · rw [stepND_30, stepND_00]; omega
      · have hne : ¬ (d2 = 0) := by omega
        have hq : 1 ≤ d2 / 2 := by omega
        unfold stepND
        simp only [hev, h3ev, hdiv3, hne, ↓reduceIte, Nat.add_sub_cancel,
          Nat.zero_mul, Nat.pow_zero, Nat.mul_one]
        have h8 : (2 : ℕ) ^ (8 * 1) = 256 := by decide
        have hexp : 8 * 1 + d2 / 2 = 8 + d2 / 2 := by omega
        rw [hexp, pow2_8_add, h8]
        have hmul : (256 * 2 ^ (d2 / 2)) * x2 = 256 * (2 ^ (d2 / 2) * x2) := by ring
        omega
    · unfold stepND
      simp only [hev, h3ev, hdiv3, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel]
      have hE : 8 * (b' + 1 + 1) + d2 / 2 = 8 + (8 * (b' + 1) + d2 / 2) := by omega
      have hC : 8 * (b' + 1 + 1) = 8 + 8 * (b' + 1) := by omega
      have hS : 7 * (b' + 1) = 7 + 7 * b' := by omega
      rw [hE, hC, hS, pow2_8_add, pow2_8_add, pow2_7_add]
      have hmul : (256 * 2 ^ (8 * (b' + 1) + d2 / 2)) * x2 =
          256 * (2 ^ (8 * (b' + 1) + d2 / 2) * x2) := by ring
      have hSpos : 1 ≤ 2 ^ (7 * b') := pow2_pos _
      have hdist1 : (72 + 10 * (d2 / 2 + 1)) * (128 * 2 ^ (7 * b')) =
          (10496 + 1280 * (d2 / 2)) * 2 ^ (7 * b') := by ring
      have hdist2 : (64 + 10 * (d2 / 2)) * 2 ^ (7 * b') =
          64 * 2 ^ (7 * b') + 10 * ((d2 / 2) * 2 ^ (7 * b')) := by ring
      have hdist3 : (10496 + 1280 * (d2 / 2)) * 2 ^ (7 * b') =
          10496 * 2 ^ (7 * b') + 1280 * ((d2 / 2) * 2 ^ (7 * b')) := by ring
      omega
  · have h3ev : (d2 + 3) % 2 = 0 := by omega
    have hdiv3 : (d2 + 3) / 2 = d2 / 2 + 2 := by omega
    have hne3 : ¬ (d2 + 3 = 0) := by omega
    rcases b2 with _ | b'
    · unfold stepND
      simp only [hev, h3ev, hdiv3, hne3, ↓reduceIte, Nat.zero_mul,
        Nat.pow_zero, Nat.mul_one]
      rw [pow2_add2]
      have h8 : (2 : ℕ) ^ (8 * 1) = 256 := by decide
      have hexp : 8 * 1 + (d2 / 2 - 1) = 8 + (d2 / 2 - 1) := by omega
      rw [hexp, h8]
      have hdom : 4 * 2 ^ (d2 / 2) ≤ 128 * 2 ^ (8 + (d2 / 2 - 1)) := by
        calc
          4 * 2 ^ (d2 / 2) = 2 ^ (d2 / 2 + 2) := (pow2_add2 _).symm
          _ ≤ 2 ^ (7 + (8 + (d2 / 2 - 1))) := pow2_mono (by omega)
          _ = 128 * 2 ^ (8 + (d2 / 2 - 1)) := pow2_7_add _
      have hdomx := Nat.mul_le_mul_right x2 hdom
      have hmul : (128 * 2 ^ (8 + (d2 / 2 - 1))) * x2 =
          128 * (2 ^ (8 + (d2 / 2 - 1)) * x2) := by ring
      omega
    · unfold stepND
      simp only [hev, h3ev, hdiv3, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel]
      have hdom : 2 ^ (8 * (b' + 1) + (d2 / 2 + 2)) ≤
          2 ^ (8 * (b' + 1 + 1) + (d2 / 2 - 1)) := pow2_mono (by omega)
      have hdomx := Nat.mul_le_mul_right x2 hdom
      have hC1 := pow2_pos (8 * (b' + 1))
      have hC : 2 ^ (8 * (b' + 1)) ≤ 2 ^ (8 * (b' + 1 + 1)) := pow2_mono (by omega)
      have hSpos := pow2_pos (7 * b')
      have hS : 7 * (b' + 1) = 7 + 7 * b' := by omega
      rw [hS, pow2_7_add]
      have hdist1 : (64 + 10 * (d2 / 2 + 2)) * 2 ^ (7 * b') =
          84 * 2 ^ (7 * b') + 10 * ((d2 / 2) * 2 ^ (7 * b')) := by ring
      have hdist2 : (72 + 10 * (d2 / 2)) * (128 * 2 ^ (7 * b')) =
          9216 * 2 ^ (7 * b') + 1280 * ((d2 / 2) * 2 ^ (7 * b')) := by ring
      omega

theorem stepND_add4_lt (d2 b2 x2 : ℕ) (hx2 : 16 ≤ x2) :
    stepND (d2 + 4) b2 x2 < 8 * stepND d2 b2 x2 := by
  have hmod : (d2 + 4) % 2 = d2 % 2 := by omega
  have hdiv : (d2 + 4) / 2 = d2 / 2 + 2 := by omega
  have hne4 : ¬ (d2 + 4 = 0) := by omega
  unfold stepND
  rw [hmod, hdiv]
  simp only [hne4, ↓reduceIte]
  split_ifs with hev hb0 hd0
  · subst hd0
    have h4 : (2 : ℕ) ^ (0 / 2 + 2) = 4 := by decide
    have h0 : (0 : ℕ) / 2 = 0 := rfl
    rw [h4, h0]; omega
  · rw [pow2_add2]
    have hmul : (4 * 2 ^ (d2 / 2)) * x2 = 4 * (2 ^ (d2 / 2) * x2) := by ring
    have hP : 2 ≤ 2 ^ (d2 / 2) := pow2_ge_two (by omega)
    have hPx := Nat.mul_le_mul hP hx2
    omega
  · rw [← Nat.add_assoc, pow2_add2]
    have hmul : (4 * 2 ^ (8 * b2 + d2 / 2)) * x2 =
        4 * (2 ^ (8 * b2 + d2 / 2) * x2) := by ring
    have hBpos := pow2_pos (8 * b2)
    have hSpos := pow2_pos (7 * (b2 - 1))
    have hC : 20 * 2 ^ (7 * (b2 - 1)) ≤ 2 ^ (8 * b2) := by
      calc
        20 * 2 ^ (7 * (b2 - 1)) ≤ 256 * 2 ^ (7 * (b2 - 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (8 + 7 * (b2 - 1)) := (pow2_8_add _).symm
        _ ≤ 2 ^ (8 * b2) := pow2_mono (by omega)
    have hdist : (64 + 10 * (d2 / 2 + 2)) * 2 ^ (7 * (b2 - 1)) =
        (64 + 10 * (d2 / 2)) * 2 ^ (7 * (b2 - 1)) +
          20 * 2 ^ (7 * (b2 - 1)) := by ring
    omega
  · have hdom : 2 ^ (8 * (b2 + 1) + (d2 / 2 + 2 - 1)) ≤
        4 * 2 ^ (8 * (b2 + 1) + (d2 / 2 - 1)) := by
      calc
        2 ^ (8 * (b2 + 1) + (d2 / 2 + 2 - 1)) ≤
            2 ^ ((8 * (b2 + 1) + (d2 / 2 - 1)) + 2) := pow2_mono (by omega)
        _ = 4 * 2 ^ (8 * (b2 + 1) + (d2 / 2 - 1)) := pow2_add2 _
    have hdomx := Nat.mul_le_mul_right x2 hdom
    have hmul : (4 * 2 ^ (8 * (b2 + 1) + (d2 / 2 - 1))) * x2 =
        4 * (2 ^ (8 * (b2 + 1) + (d2 / 2 - 1)) * x2) := by ring
    have hBpos := pow2_pos (8 * (b2 + 1))
    have hSpos := pow2_pos (7 * b2)
    have hC : 20 * 2 ^ (7 * b2) ≤ 2 ^ (8 * (b2 + 1)) := by
      calc
        20 * 2 ^ (7 * b2) ≤ 256 * 2 ^ (7 * b2) :=
          Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (8 + 7 * b2) := (pow2_8_add _).symm
        _ ≤ 2 ^ (8 * (b2 + 1)) := pow2_mono (by omega)
    have hdist : (72 + 10 * (d2 / 2 + 2)) * 2 ^ (7 * b2) =
        (72 + 10 * (d2 / 2)) * 2 ^ (7 * b2) + 20 * 2 ^ (7 * b2) := by ring
    omega

theorem stepND_add1_lt (d2 b2 x2 : ℕ) (hx2 : 16 ≤ x2) :
    stepND (d2 + 1) b2 x2 < 256 * stepND d2 b2 x2 := by
  have h1 : stepND (d2 + 1) b2 x2 + 6 < stepND (d2 + 3) b2 x2 := by
    simpa [Nat.add_assoc] using stepND_add2_gt (d2 + 1) b2 x2 hx2
  have h2 : stepND (d2 + 3) b2 x2 < 256 * stepND d2 b2 x2 :=
    stepND_add3_lt d2 b2 x2 hx2
  omega

theorem stepND_three_zero_m_bound (m x1 : ℕ) (hx1 : 18 ≤ x1) :
    256 * stepND 0 m x1 + 338 ≤ 2 ^ (8 * (m + 4)) * x1 := by
  rcases m with _ | m'
  · rw [stepND_00]
    have h32 : (2 : ℕ) ^ (8 * (0 + 4)) = 4294967296 := by decide
    rw [h32]; omega
  · unfold stepND
    have hev0 : (0 : ℕ) % 2 = 0 := rfl
    have hdiv0 : (0 : ℕ) / 2 = 0 := rfl
    simp only [hev0, hdiv0, Nat.succ_ne_zero, ↓reduceIte, Nat.add_zero,
      Nat.mul_zero, Nat.add_sub_cancel]
    have hCpos := pow2_pos (8 * (m' + 1))
    have hS : 2 ^ (7 * m') ≤ 2 ^ (8 * (m' + 1)) := pow2_mono (by omega)
    have hPx : 18 * 2 ^ (8 * (m' + 1)) ≤ 2 ^ (8 * (m' + 1)) * x1 := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left (2 ^ (8 * (m' + 1))) hx1
    have hdom : 2048 * 2 ^ (8 * (m' + 1)) ≤ 2 ^ (8 * (m' + 1 + 4)) := by
      calc
        2048 * 2 ^ (8 * (m' + 1)) ≤ 65536 * 2 ^ (8 * (m' + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (16 + 8 * (m' + 1)) := (pow2_16_add _).symm
        _ ≤ 2 ^ (8 * (m' + 1 + 4)) := pow2_mono (by omega)
    have hdomx := Nat.mul_le_mul_right x1 hdom
    have hmul : (2048 * 2 ^ (8 * (m' + 1))) * x1 =
        2048 * (2 ^ (8 * (m' + 1)) * x1) := by ring
    omega

theorem dec_dl_bsucc_k0 (idx d x1 : ℕ) (hx1 : 18 ≤ x1)
    (hidx : idx = 0 ∨ (idx = 1 ∧ d ≠ 1)) :
    stepBARaw idx d (256 * x1 - 1) < stepBARaw idx 0 (stepND d 1 x1 - 4) := by
  rcases hidx with rfl | ⟨rfl, hd1⟩
  · rw [stepBARaw_00]
    by_cases hev : d % 2 = 0
    · rcases Nat.eq_or_lt_of_le (Nat.zero_le d) with rfl | hdpos
      · rw [stepBARaw_00, stepND_01]; omega
      · have hne : ¬ (d = 0) := by omega
        have h02 : ¬ ((0 : ℕ) = 2) := by decide
        unfold stepND stepBARaw
        simp only [Nat.zero_add, Nat.one_mul, hev, hne, h02, one_ne_zero,
          ↓reduceIte, Nat.sub_self, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
        have h8 : (2 : ℕ) ^ 8 = 256 := by decide
        rw [pow2_8_add, h8]
        have hsub := mul_sub_eq (2 ^ (d / 2)) (256 * x1) 1 (by omega)
        have hmul : 2 ^ (d / 2) * (256 * x1) =
            256 * (2 ^ (d / 2) * x1) := by ring
        have hmul2 : (256 * 2 ^ (d / 2)) * x1 =
            256 * (2 ^ (d / 2) * x1) := by ring
        have hPx := Nat.mul_le_mul (pow2_pos (d / 2)) hx1
        omega
    · unfold stepND stepBARaw
      simp only [Nat.zero_add, hev, ↓reduceIte]
      have h16c : (2 : ℕ) ^ (8 * (1 + 1)) = 65536 := by decide
      have h7 : (2 : ℕ) ^ (7 * 1) = 128 := by decide
      have hexp : 8 * (1 + 1) + (d / 2 - 1) = 8 + (8 + (d / 2 - 1)) := by omega
      rw [hexp, pow2_8_add (8 + (d / 2 - 1)), h16c, h7]
      have hsub := mul_sub_eq (2 ^ (8 + (d / 2 - 1))) (256 * x1) 1 (by omega)
      have hmul : 2 ^ (8 + (d / 2 - 1)) * (256 * x1) =
          256 * (2 ^ (8 + (d / 2 - 1)) * x1) := by ring
      have hmul2 : (256 * 2 ^ (8 + (d / 2 - 1))) * x1 =
          256 * (2 ^ (8 + (d / 2 - 1)) * x1) := by ring
      have hP : 256 ≤ 2 ^ (8 + (d / 2 - 1)) := pow2_ge_256 (by omega)
      have hPx := Nat.mul_le_mul hP hx1
      omega
  · rw [stepBARaw_10]
    by_cases hev : d % 2 = 0
    · have h1ev : ¬ ((1 + d) % 2 = 0) := by omega
      have h1div : (1 + d) / 2 = d / 2 := by omega
      unfold stepND stepBARaw
      simp only [Nat.one_mul, hev, h1ev, h1div, one_ne_zero, ↓reduceIte,
        Nat.sub_self, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
      have h8 : (2 : ℕ) ^ 8 = 256 := by decide
      rw [h8]
      have hdom : 2 ^ (8 + (d / 2 - 1)) ≤ 2 ^ (8 + d / 2) := pow2_mono (by omega)
      have hdomx := Nat.mul_le_mul_right (256 * x1 - 1) hdom
      have hsub := mul_sub_eq (2 ^ (8 + d / 2)) (256 * x1) 1 (by omega)
      have hmul : 2 ^ (8 + d / 2) * (256 * x1) =
          256 * (2 ^ (8 + d / 2) * x1) := by ring
      have hP : 256 ≤ 2 ^ (8 + d / 2) := pow2_ge_256 (by omega)
      have hPx := Nat.mul_le_mul hP hx1
      omega
    · have hq : 1 ≤ d / 2 := by omega
      have h1ev : (1 + d) % 2 = 0 := by omega
      have h1div : (1 + d) / 2 = d / 2 + 1 := by omega
      have h1ne : ¬ (1 + d = 0) := by omega
      have h12 : ¬ ((1 : ℕ) = 2) := by decide
      unfold stepND stepBARaw
      simp only [hev, h1ev, h1div, h1ne, h12, ↓reduceIte]
      have h16c : (2 : ℕ) ^ (8 * (1 + 1)) = 65536 := by decide
      have h7 : (2 : ℕ) ^ (7 * 1) = 128 := by decide
      rw [h16c, h7]
      have hdom : 2 ^ (d / 2 + 1) ≤ 2 ^ (8 * (1 + 1) + (d / 2 - 1)) :=
        pow2_mono (by omega)
      have hdomx := Nat.mul_le_mul_right (256 * x1 - 1) hdom
      have hsub := mul_sub_eq (2 ^ (8 * (1 + 1) + (d / 2 - 1))) (256 * x1) 1 (by omega)
      have hmul : 2 ^ (8 * (1 + 1) + (d / 2 - 1)) * (256 * x1) =
          256 * (2 ^ (8 * (1 + 1) + (d / 2 - 1)) * x1) := by ring
      have hP : 65536 ≤ 2 ^ (8 * (1 + 1) + (d / 2 - 1)) := pow2_ge_65536 (by omega)
      have hPx := Nat.mul_le_mul hP hx1
      omega

theorem dec_dl_bsucc_k2 (idx d k x1 : ℕ) (hx1 : 18 ≤ x1) (hk : 2 ≤ k)
    (hidx : idx = 0 ∨ idx = 1) :
    stepBARaw idx d (2 ^ (8 * k) * x1) <
      stepBARaw idx 0 (stepND d (k + 1) x1 - 4) := by
  have hub : stepBARaw idx d (2 ^ (8 * k) * x1) < stepND d (k + 1) x1 - 4 := by
    by_cases hev : d % 2 = 0
    · unfold stepND
      simp only [hev, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rcases hidx with rfl | rfl
      · rcases Nat.eq_or_lt_of_le (Nat.zero_le d) with rfl | hdpos
        · rw [stepBARaw_00]
          have h0 : (0 : ℕ) / 2 = 0 := rfl
          have hexp : 8 * (k + 1) + 0 = 8 + 8 * k := by omega
          rw [h0, hexp, pow2_8_add]
          have hmul : (256 * 2 ^ (8 * k)) * x1 =
              256 * (2 ^ (8 * k) * x1) := by ring
          have hPx := Nat.mul_le_mul (pow2_pos (8 * k)) hx1
          have hC := pow2_pos (8 * (k + 1))
          have hS := pow2_pos (7 * k)
          omega
        · have hne : ¬ (d = 0) := by omega
          have h02 : ¬ ((0 : ℕ) = 2) := by decide
          unfold stepBARaw
          simp only [Nat.zero_add, hev, hne, h02, ↓reduceIte]
          have hexp : 8 * (k + 1) + d / 2 = 8 + (d / 2 + 8 * k) := by omega
          rw [hexp, pow2_8_add, Nat.pow_add]
          have hmul1 : 2 ^ (d / 2) * (2 ^ (8 * k) * x1) =
              (2 ^ (d / 2) * 2 ^ (8 * k)) * x1 := by ring
          have hmul2 : (256 * (2 ^ (d / 2) * 2 ^ (8 * k))) * x1 =
              256 * ((2 ^ (d / 2) * 2 ^ (8 * k)) * x1) := by ring
          rw [hmul1, hmul2]
          have hC := pow2_pos (8 * (k + 1))
          have hS : 1 ≤ 2 ^ (7 * k) := pow2_pos _
          have hmulS := Nat.mul_le_mul_left (64 + 10 * (d / 2)) hS
          have hPx := Nat.mul_le_mul
            (Nat.mul_pos (pow2_pos (d / 2)) (pow2_pos (8 * k))) hx1
          omega
      · have h1ev : ¬ ((1 + d) % 2 = 0) := by omega
        have h1div : (1 + d) / 2 = d / 2 := by omega
        unfold stepBARaw
        simp only [h1ev, h1div, ↓reduceIte]
        have hmul1 : 2 ^ (8 + (d / 2 - 1)) * (2 ^ (8 * k) * x1) =
            (2 ^ ((8 + (d / 2 - 1)) + 8 * k)) * x1 := by
          rw [Nat.pow_add]; ring
        rw [hmul1]
        have hdom : 2 ^ ((8 + (d / 2 - 1)) + 8 * k) ≤
            2 ^ (8 * (k + 1) + d / 2) := pow2_mono (by omega)
        have hdomx := Nat.mul_le_mul_right x1 hdom
        have hC : 65536 ≤ 2 ^ (8 * (k + 1)) := pow2_ge_65536 (by omega)
        have hS : 1 ≤ 2 ^ (7 * k) := pow2_pos _
        have hmulS := Nat.mul_le_mul_left (64 + 10 * (d / 2)) hS
        omega
    · unfold stepND
      simp only [hev, ↓reduceIte]
      rcases hidx with rfl | rfl
      · unfold stepBARaw
        simp only [Nat.zero_add, hev, ↓reduceIte]
        have hexp : 8 * (k + 1 + 1) + (d / 2 - 1) =
            8 + ((8 + (d / 2 - 1)) + 8 * k) := by omega
        rw [hexp, pow2_8_add ((8 + (d / 2 - 1)) + 8 * k),
          Nat.pow_add 2 (8 + (d / 2 - 1)) (8 * k)]
        have hmul1 : 2 ^ (8 + (d / 2 - 1)) * (2 ^ (8 * k) * x1) =
            (2 ^ (8 + (d / 2 - 1)) * 2 ^ (8 * k)) * x1 := by ring
        have hmul2 : (256 * (2 ^ (8 + (d / 2 - 1)) * 2 ^ (8 * k))) * x1 =
            256 * ((2 ^ (8 + (d / 2 - 1)) * 2 ^ (8 * k)) * x1) := by ring
        rw [hmul1, hmul2]
        have hPx := Nat.mul_le_mul
          (Nat.mul_pos (pow2_pos (8 + (d / 2 - 1))) (pow2_pos (8 * k))) hx1
        have hS : 1 ≤ 2 ^ (7 * (k + 1)) := pow2_pos _
        have hmulS := Nat.mul_le_mul_left (72 + 10 * (d / 2)) hS
        have hC : 65536 ≤ 2 ^ (8 * (k + 1 + 1)) := pow2_ge_65536 (by omega)
        omega
      · have h1ev : (1 + d) % 2 = 0 := by omega
        have h1div : (1 + d) / 2 = d / 2 + 1 := by omega
        have h1ne : ¬ (1 + d = 0) := by omega
        unfold stepBARaw
        simp only [h1ev, h1div, h1ne, ↓reduceIte]
        have hmul1 : 2 ^ (d / 2 + 1) * (2 ^ (8 * k) * x1) =
            (2 ^ ((d / 2 + 1) + 8 * k)) * x1 := by
          rw [Nat.pow_add]; ring
        rw [hmul1]
        have hdom : 2 ^ ((d / 2 + 1) + 8 * k) ≤
            2 ^ (8 * (k + 1 + 1) + (d / 2 - 1)) := pow2_mono (by omega)
        have hdomx := Nat.mul_le_mul_right x1 hdom
        have hC : 65536 ≤ 2 ^ (8 * (k + 1 + 1)) := pow2_ge_65536 (by omega)
        have hS : 1 ≤ 2 ^ (7 * (k + 1)) := pow2_pos _
        have hmulS := Nat.mul_le_mul_left (72 + 10 * (d / 2)) hS
        split_ifs <;> omega
  rcases hidx with rfl | rfl
  · rw [stepBARaw_00]; omega
  · rw [stepBARaw_10]; omega

theorem dec_el_0k2_gt (k x1 : ℕ) (hx1 : 18 ≤ x1) (hk : 2 ≤ k) :
    stepBARaw 1 0 (2 ^ (8 * k) * x1) < stepND 0 (k + 2) x1 - 4 := by
  rw [stepBARaw_10]
  unfold stepND
  have hev0 : (0 : ℕ) % 2 = 0 := rfl
  have hdiv0 : (0 : ℕ) / 2 = 0 := rfl
  simp only [hev0, hdiv0, Nat.succ_ne_zero, ↓reduceIte, Nat.add_zero]
  have hexp : 8 * (k + 2) = 16 + 8 * k := by omega
  rw [hexp, pow2_16_add]
  have hmul : (65536 * 2 ^ (8 * k)) * x1 = 65536 * (2 ^ (8 * k) * x1) := by ring
  have hPx := Nat.mul_le_mul (pow2_pos (8 * k)) hx1
  omega

theorem int_step_decreases (m : IntMode) (nd : List (ℕ × ℕ)) (ba : List BATok)
    (hv : IntValid (m, nd, ba)) (st' : IntState)
    (h : stepInt m nd ba = some st') :
    mainVal st' < mainVal (m, nd, ba) ∨
      (mainVal st' = mainVal (m, nd, ba) ∧ subNat st' < subNat (m, nd, ba)) := by
  cases m with
  | iCR =>
    rcases nd with _ | ⟨⟨d0, b0⟩, Nt⟩
    · simp [IntValid] at hv
    · have hx : 18 ≤ stepND d0 b0 (evalND Nt) :=
        stepND_ge_eighteen d0 b0 (evalND_ge_sixteen Nt)
      rcases ba with _ | ⟨tok, R⟩
      · simp only [stepInt, Option.some.injEq] at h; subst h
        left
        simp only [mainVal, evalBA, evalND, stepBA, baIdx, baZ, stepBARaw_00]
        omega
      · cases tok with
        | o0 z =>
          rcases z with _ | _ | z
          · simp only [stepInt, Option.some.injEq] at h; subst h
            right
            refine ⟨?_, by simp [subNat]⟩
            simp only [mainVal, evalBA, evalND, stepBA, baIdx, baZ,
              stepBARaw_00, stepND_00]
          · simp only [stepInt, Option.some.injEq] at h; subst h
            left
            simp only [mainVal, evalBA, evalND]
            refine evalBA_strictMono R ?_
            simp only [stepBA, baIdx, baZ]
            rw [stepBARaw_10, stepBARaw_01]
            omega
          · simp only [stepInt, Option.some.injEq] at h; subst h
            left
            simp only [mainVal, evalBA, evalND]
            refine evalBA_strictMono R ?_
            simp only [stepBA, baIdx, baZ, stepBARaw_00]
            have hsub2 : stepND d0 b0 (evalND Nt) - 4 + 2 =
                stepND d0 b0 (evalND Nt) - 2 := by omega
            rw [hsub2]
            exact stepBA_shift2 0 z _ (by omega) (by omega)
        | o1 z =>
          rcases z with _ | _ | z
          · simp only [stepInt, Option.some.injEq] at h; subst h
            left
            simp only [mainVal, evalBA, evalND]
            refine evalBA_strictMono R ?_
            simp only [stepBA, baIdx, baZ]
            rw [stepBARaw_10, stepND_10]
            omega
          · simp only [stepInt, Option.some.injEq] at h; subst h
            left
            simp only [mainVal, evalBA, evalND]
            refine evalBA_strictMono R ?_
            simp only [stepBA, baIdx, baZ]
            rw [stepBARaw_20, stepBARaw_11]
            omega
          · simp only [stepInt, Option.some.injEq] at h; subst h
            left
            simp only [mainVal, evalBA, evalND]
            refine evalBA_strictMono R ?_
            simp only [stepBA, baIdx, baZ, stepBARaw_00]
            have hsub2 : stepND d0 b0 (evalND Nt) - 4 + 2 =
                stepND d0 b0 (evalND Nt) - 2 := by omega
            rw [hsub2]
            exact stepBA_shift2 1 z _ (by omega) (by omega)
        | o2 z =>
          rcases z with _ | _ | z
          · simp only [stepInt, Option.some.injEq] at h; subst h
            left
            simp only [mainVal, evalBA, evalND]
            refine evalBA_strictMono R ?_
            simp only [stepBA, baIdx, baZ]
            rw [stepBARaw_20, stepND_20]
            omega
          · simp only [stepInt, Option.some.injEq] at h; subst h
            left
            simp only [mainVal, evalBA, evalND]
            refine evalBA_strictMono R ?_
            simp only [stepBA, baIdx, baZ]
            rw [stepBARaw_30, stepBARaw_21]
            omega
          · simp only [stepInt, Option.some.injEq] at h; subst h
            left
            simp only [mainVal, evalBA, evalND]
            refine evalBA_strictMono R ?_
            simp only [stepBA, baIdx, baZ, stepBARaw_00]
            have hsub2 : stepND d0 b0 (evalND Nt) - 4 + 2 =
                stepND d0 b0 (evalND Nt) - 2 := by omega
            rw [hsub2]
            exact stepBA_shift2 2 z _ (by omega) (by omega)
        | o3 z =>
          rcases z with _ | _ | z
          · simp only [stepInt, Option.some.injEq] at h; subst h
            left
            simp only [mainVal, evalBA, evalND]
            refine evalBA_strictMono R ?_
            simp only [stepBA, baIdx, baZ, stepBARaw_30, stepND_30]
            omega
          · simp only [stepInt, Option.some.injEq] at h; subst h
            left
            simp only [mainVal, evalBA, evalND]
            refine evalBA_strictMono R ?_
            simp only [stepBA, baIdx, baZ]
            rw [stepBARaw_40, stepBARaw_31]
            omega
          · simp only [stepInt, Option.some.injEq] at h; subst h
            left
            simp only [mainVal, evalBA, evalND]
            refine evalBA_strictMono R ?_
            simp only [stepBA, baIdx, baZ, stepBARaw_00]
            have hsub2 : stepND d0 b0 (evalND Nt) - 4 + 2 =
                stepND d0 b0 (evalND Nt) - 2 := by omega
            rw [hsub2]
            exact stepBA_shift2 3 z _ (by omega) (by omega)
        | o4 z =>
          rcases z with _ | _ | z
          · simp only [stepInt, Option.some.injEq] at h; subst h
            left
            simp only [mainVal, evalBA, evalND]
            refine evalBA_strictMono R ?_
            simp only [stepBA, baIdx, baZ, stepBARaw_40, stepND_40]
            omega
          · simp [stepInt] at h
          · simp only [stepInt, Option.some.injEq] at h; subst h
            left
            simp only [mainVal, evalBA, evalND]
            refine evalBA_strictMono R ?_
            simp only [stepBA, baIdx, baZ, stepBARaw_00]
            have hsub2 : stepND d0 b0 (evalND Nt) - 4 + 2 =
                stepND d0 b0 (evalND Nt) - 2 := by omega
            rw [hsub2]
            exact stepBA_shift2 4 z _ (by omega) (by omega)
  | iDL =>
    rcases hv with ⟨hN, hdl⟩
    rcases nd with _ | ⟨⟨d, _ | k⟩, Nt⟩
    · simp [stepInt] at h
    · simp only [stepInt, Option.some.injEq] at h; subst h
      have hx : 16 ≤ evalND Nt := evalND_ge_sixteen Nt
      have hsub2 : evalND Nt - 4 + 2 = evalND Nt - 2 := by omega
      have hle : mainVal (.iEL, Nt, .o0 0 :: shiftZ d ba) ≤
          mainVal (.iDL, (d, 0) :: Nt, ba) := by
        rcases ba with _ | ⟨tok, R⟩
        · simp [ValidDL] at hdl
        · cases tok with
          | o0 z =>
            rcases z with _ | z
            · simp only [mainVal, shiftZ, evalBA, evalND, stepBA, baIdx, baZ]
              rw [stepBARaw_00 (evalND Nt - 4), hsub2]
              exact evalBA_mono R (dec_dl_b0_o0 d (evalND Nt) hx)
            · simp [ValidDL] at hdl
          | o1 z =>
            rcases z with _ | z
            · simp only [mainVal, shiftZ, evalBA, evalND, stepBA, baIdx, baZ]
              rw [stepBARaw_00 (evalND Nt - 4), hsub2]
              exact evalBA_mono R (dec_dl_b0_o1 d (evalND Nt) hx)
            · simp [ValidDL] at hdl
          | o2 z =>
            rcases z with _ | z
            · simp only [mainVal, shiftZ, evalBA, evalND, stepBA, baIdx, baZ]
              rw [stepBARaw_00 (evalND Nt - 4), hsub2]
              exact evalBA_mono R (dec_dl_b0_o2 d (evalND Nt) hx)
            · simp [ValidDL] at hdl
          | o3 z =>
            rcases z with _ | z
            · simp only [mainVal, shiftZ, evalBA, evalND, stepBA, baIdx, baZ]
              rw [stepBARaw_00 (evalND Nt - 4), hsub2]
              exact evalBA_mono R (dec_dl_b0_o3 d (evalND Nt) hx)
            · simp [ValidDL] at hdl
          | o4 z =>
            rcases z with _ | z
            · simp only [mainVal, shiftZ, evalBA, evalND, stepBA, baIdx, baZ]
              rw [stepBARaw_00 (evalND Nt - 4), hsub2]
              exact evalBA_mono R (dec_dl_b0_o4 d (evalND Nt) hx hdl.1)
            · simp [ValidDL] at hdl
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, by simp [subNat]; omega⟩
    · rcases Nt with _ | ⟨⟨d2, b2⟩, Nt2⟩
      · simp [NormND] at hN
      · left
        have hx2 : 16 ≤ evalND Nt2 := evalND_ge_sixteen Nt2
        have hx1 : 18 ≤ stepND d2 b2 (evalND Nt2) := stepND_ge_eighteen d2 b2 hx2
        have hadd3 : stepND (d2 + 3) b2 (evalND Nt2) ≤
            256 * stepND d2 b2 (evalND Nt2) - 1 := by
          have := stepND_add3_lt d2 b2 (evalND Nt2) hx2
          omega
        rcases ba with _ | ⟨tok, R⟩
        · simp [ValidDL] at hdl
        · have htok : (tok = .o0 0 ∧ shiftZ d (tok :: R) = .o0 d :: R) ∨
              (tok = .o1 0 ∧ d ≠ 1 ∧ shiftZ d (tok :: R) = .o1 d :: R) := by
            cases tok with
            | o0 z =>
              rcases z with _ | z
              · exact Or.inl ⟨rfl, rfl⟩
              · simp [ValidDL] at hdl
            | o1 z =>
              rcases z with _ | z
              · refine Or.inr ⟨rfl, ?_, rfl⟩
                rintro rfl; exact hdl.1
              · simp [ValidDL] at hdl
            | o2 z => rcases z with _ | z <;> simp [ValidDL] at hdl
            | o3 z => rcases z with _ | z <;> simp [ValidDL] at hdl
            | o4 z => rcases z with _ | z <;> simp [ValidDL] at hdl
          rcases k with _ | _ | _ | _ | m
          · rcases htok with ⟨rfl, hsh⟩ | ⟨rfl, hd1, hsh⟩
            · simp only [stepInt, hsh, stepFromSE0, Option.some.injEq] at h
              subst h
              simp only [mainVal, evalBA, evalND, stepBA, baIdx, baZ]
              refine evalBA_strictMono R ?_
              exact Nat.lt_of_le_of_lt (stepBARaw_mono 0 d hadd3)
                (dec_dl_bsucc_k0 0 d _ hx1 (Or.inl rfl))
            · simp only [stepInt, hsh, stepFromSE0, Option.some.injEq] at h
              subst h
              simp only [mainVal, evalBA, evalND, stepBA, baIdx, baZ]
              refine evalBA_strictMono R ?_
              exact Nat.lt_of_le_of_lt (stepBARaw_mono 1 d hadd3)
                (dec_dl_bsucc_k0 1 d _ hx1 (Or.inr ⟨rfl, hd1⟩))
          · simp [stepInt, stepFromSE0] at h
          · have hub : stepND (d2 + 5) b2 (evalND Nt2) ≤
                2 ^ (8 * 2) * stepND d2 b2 (evalND Nt2) := by
              have h5 : stepND (d2 + 5) b2 (evalND Nt2) <
                  8 * stepND (d2 + 1) b2 (evalND Nt2) := by
                simpa [Nat.add_assoc] using stepND_add4_lt (d2 + 1) b2 (evalND Nt2) hx2
              have h1 := stepND_add1_lt d2 b2 (evalND Nt2) hx2
              have h16c : (2 : ℕ) ^ (8 * 2) = 65536 := by decide
              rw [h16c]; omega
            rcases htok with ⟨rfl, hsh⟩ | ⟨rfl, _, hsh⟩
            · simp only [stepInt, hsh, stepFromSE0, Option.some.injEq] at h
              subst h
              simp only [mainVal, evalBA, evalND, stepBA, baIdx, baZ]
              refine evalBA_strictMono R ?_
              exact Nat.lt_of_le_of_lt (stepBARaw_mono 0 d hub)
                (dec_dl_bsucc_k2 0 d 2 _ hx1 (by omega) (Or.inl rfl))
            · simp only [stepInt, hsh, stepFromSE0, Option.some.injEq] at h
              subst h
              simp only [mainVal, evalBA, evalND, stepBA, baIdx, baZ]
              refine evalBA_strictMono R ?_
              exact Nat.lt_of_le_of_lt (stepBARaw_mono 1 d hub)
                (dec_dl_bsucc_k2 1 d 2 _ hx1 (by omega) (Or.inr rfl))
          · have hub : stepND 3 0 (stepND (d2 + 1) b2 (evalND Nt2)) ≤
                2 ^ (8 * 3) * stepND d2 b2 (evalND Nt2) := by
              have h1 := stepND_add1_lt d2 b2 (evalND Nt2) hx2
              rw [stepND_30]
              have h24 : (2 : ℕ) ^ (8 * 3) = 16777216 := by decide
              rw [h24]; omega
            rcases htok with ⟨rfl, hsh⟩ | ⟨rfl, _, hsh⟩
            · simp only [stepInt, hsh, stepFromSE0, Option.some.injEq] at h
              subst h
              simp only [mainVal, evalBA, evalND, stepBA, baIdx, baZ]
              refine evalBA_strictMono R ?_
              exact Nat.lt_of_le_of_lt (stepBARaw_mono 0 d hub)
                (dec_dl_bsucc_k2 0 d 3 _ hx1 (by omega) (Or.inl rfl))
            · simp only [stepInt, hsh, stepFromSE0, Option.some.injEq] at h
              subst h
              simp only [mainVal, evalBA, evalND, stepBA, baIdx, baZ]
              refine evalBA_strictMono R ?_
              exact Nat.lt_of_le_of_lt (stepBARaw_mono 1 d hub)
                (dec_dl_bsucc_k2 1 d 3 _ hx1 (by omega) (Or.inr rfl))
          · have hub : stepND 3 0 (stepND 0 m (stepND d2 b2 (evalND Nt2))) ≤
                2 ^ (8 * (m + 4)) * stepND d2 b2 (evalND Nt2) := by
              rw [stepND_30]
              exact stepND_three_zero_m_bound m _ hx1
            rcases htok with ⟨rfl, hsh⟩ | ⟨rfl, _, hsh⟩
            · simp only [stepInt, hsh, stepFromSE0, Option.some.injEq] at h
              subst h
              simp only [mainVal, evalBA, evalND, stepBA, baIdx, baZ]
              refine evalBA_strictMono R ?_
              exact Nat.lt_of_le_of_lt (stepBARaw_mono 0 d hub)
                (dec_dl_bsucc_k2 0 d (m + 4) _ hx1 (by omega) (Or.inl rfl))
            · simp only [stepInt, hsh, stepFromSE0, Option.some.injEq] at h
              subst h
              simp only [mainVal, evalBA, evalND, stepBA, baIdx, baZ]
              refine evalBA_strictMono R ?_
              exact Nat.lt_of_le_of_lt (stepBARaw_mono 1 d hub)
                (dec_dl_bsucc_k2 1 d (m + 4) _ hx1 (by omega) (Or.inr rfl))
  | iEL =>
    rcases hv with ⟨hN, hel⟩
    rcases nd with _ | ⟨⟨_ | _ | d, b⟩, Nt⟩
    · simp [stepInt] at h
    · rcases b with _ | _ | k
      · simp only [stepInt, Option.some.injEq] at h; subst h
        right
        refine ⟨?_, by simp [subNat]; omega⟩
        have hx : 16 ≤ evalND Nt := evalND_ge_sixteen Nt
        simp only [mainVal, evalBA, evalND, stepBA, baIdx, baZ,
          stepBARaw_00, stepND_00]
        congr 1; omega
      · simp only [stepInt, Option.some.injEq] at h; subst h
        left
        have hx : 16 ≤ evalND Nt := evalND_ge_sixteen Nt
        simp only [mainVal, evalBA, evalND]
        refine evalBA_strictMono ba ?_
        simp only [stepBA, baIdx, baZ]
        rw [stepBARaw_10, stepND_01]
        omega
      · rcases Nt with _ | ⟨⟨d2, b2⟩, Nt2⟩
        · simp [NormND] at hN
        · left
          have hx2 : 16 ≤ evalND Nt2 := evalND_ge_sixteen Nt2
          have hx1 : 18 ≤ stepND d2 b2 (evalND Nt2) :=
            stepND_ge_eighteen d2 b2 hx2
          rcases k with _ | _ | _ | _ | m
          · simp only [stepInt, stepFromSE0, Option.some.injEq] at h; subst h
            simp only [mainVal, evalND]
            refine evalBA_strictMono ba ?_
            have hadd4 := stepND_add4_lt d2 b2 (evalND Nt2) hx2
            rw [stepND_02]
            omega
          · simp [stepInt, stepFromSE0] at h
          · simp only [stepInt, stepFromSE0, Option.some.injEq] at h; subst h
            simp only [mainVal, evalND]
            refine evalBA_strictMono ba ?_
            change stepND (d2 + 6) b2 (evalND Nt2) <
              stepND 0 (2 + 2) (stepND d2 b2 (evalND Nt2)) - 4
            have hlt := dec_el_0k2_gt 2 _ hx1 (by omega)
            have h6 : stepND (d2 + 6) b2 (evalND Nt2) <
                8 * stepND (d2 + 2) b2 (evalND Nt2) := by
              simpa [Nat.add_assoc] using stepND_add4_lt (d2 + 2) b2 (evalND Nt2) hx2
            have h24 : stepND (d2 + 2) b2 (evalND Nt2) + 6 <
                stepND (d2 + 4) b2 (evalND Nt2) := by
              simpa [Nat.add_assoc] using stepND_add2_gt (d2 + 2) b2 (evalND Nt2) hx2
            have h4 := stepND_add4_lt d2 b2 (evalND Nt2) hx2
            rw [stepBARaw_10] at hlt
            have h16c : (2 : ℕ) ^ (8 * 2) = 65536 := by decide
            rw [h16c] at hlt; omega
          · simp only [stepInt, stepFromSE0, Option.some.injEq] at h; subst h
            simp only [mainVal, evalND]
            refine evalBA_strictMono ba ?_
            change stepND 4 0 (stepND (d2 + 1) b2 (evalND Nt2)) <
              stepND 0 (3 + 2) (stepND d2 b2 (evalND Nt2)) - 4
            have hlt := dec_el_0k2_gt 3 _ hx1 (by omega)
            have h1 := stepND_add1_lt d2 b2 (evalND Nt2) hx2
            rw [stepND_40]
            rw [stepBARaw_10] at hlt
            have h24 : (2 : ℕ) ^ (8 * 3) = 16777216 := by decide
            rw [h24] at hlt; omega
          · simp only [stepInt, stepFromSE0, Option.some.injEq] at h; subst h
            simp only [mainVal, evalND]
            refine evalBA_strictMono ba ?_
            change stepND 4 0 (stepND 0 m (stepND d2 b2 (evalND Nt2))) <
              stepND 0 (m + 4 + 2) (stepND d2 b2 (evalND Nt2)) - 4
            have hlt := dec_el_0k2_gt (m + 4) _ hx1 (by omega)
            have hub := stepND_three_zero_m_bound m (stepND d2 b2 (evalND Nt2)) hx1
            rw [stepND_40]
            rw [stepBARaw_10] at hlt
            omega
    · simp only [stepInt, Option.some.injEq] at h; subst h
      left
      simp only [mainVal, evalND]
      refine evalBA_strictMono ba ?_
      rcases Nt with _ | ⟨p, Nt'⟩
      · simp only [mkNDCons, evalND, stepND_00]
        change 16 + 2 < stepND 1 b 16 - 4
        unfold stepND
        have hod1 : ¬ ((1 : ℕ) % 2 = 0) := by decide
        have hdiv1 : (1 : ℕ) / 2 = 0 := rfl
        simp only [hod1, hdiv1, ↓reduceIte, Nat.zero_sub, Nat.add_zero]
        have hP : 256 ≤ 2 ^ (8 * (b + 1)) := pow2_ge_256 (by omega)
        omega
      · simp only [mkNDCons, evalND]
        set x := stepND p.1 p.2 (evalND Nt')
        change stepND 0 (b + 1) x < stepND 1 b x - 4
        unfold stepND
        have hev0 : (0 : ℕ) % 2 = 0 := rfl
        have hod1 : ¬ ((1 : ℕ) % 2 = 0) := by decide
        have hdiv0 : (0 : ℕ) / 2 = 0 := rfl
        have hdiv1 : (1 : ℕ) / 2 = 0 := rfl
        simp only [hev0, hod1, hdiv0, hdiv1, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, Nat.zero_sub, Nat.add_zero, Nat.mul_zero]
        have hS : 1 ≤ 2 ^ (7 * b) := pow2_pos _
        omega
    · simp only [stepInt, Option.some.injEq] at h; subst h
      left
      simp only [mainVal, evalND]
      refine evalBA_strictMono ba ?_
      have hx : 16 ≤ evalND Nt := evalND_ge_sixteen Nt
      rw [stepND_00]
      change evalND (mkNDCons d b Nt) + 2 < stepND (d + 2) b (evalND Nt) - 4
      have hgt := stepND_add2_gt d b (evalND Nt) hx
      rcases Nt with _ | ⟨p, Nt'⟩
      · simp only [mkNDCons, evalND]
        have hm := stepND_mono_b0 d b 16 (by omega)
        simp only [evalND] at hgt
        omega
      · simp only [mkNDCons, evalND] at hgt ⊢
        omega

theorem era_return_aux :
    ∀ (M : ℕ),
      ∀ (S : ℕ) (m : IntMode) (nd : List (ℕ × ℕ)) (ba : List BATok),
        mainVal (m, nd, ba) = M →
        subNat (m, nd, ba) = S →
        IntValid (m, nd, ba) →
        ¬ (m = .iEL ∧ nd = []) →
        ∃ cfg', ((evalIntCfg m nd ba) [target_tm]⊢⁺ cfg') ∧
          ((∃ ba', ValidELBA true ba' ∧ cfg' = evalIntCfg .iEL [] ba') ∨
            (step target_tm cfg').isNone) := by
  intro M
  refine Nat.strongRecOn M (fun M ihM => ?_)
  intro S
  refine Nat.strongRecOn S (fun S ihS m nd ba hM hS hv hnot => ?_)
  cases m with
  | iDL =>
    rcases nd with _ | ⟨⟨d, b⟩, Nt⟩
    · rcases hv with ⟨_, hdl⟩
      rcases ba with _ | ⟨tok, R⟩
      · simp [ValidDL] at hdl
      · cases tok with
        | o0 z =>
          rcases z with _ | z
          · refine ⟨evalIntCfg .iEL [] (.o1 0 :: R), ?_,
              Or.inl ⟨.o1 0 :: R, hdl, rfl⟩⟩
            simp only [evalIntCfg, cfgAtND, encND, encBA, baWord,
              ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head,
              default_tail]
            execute
          · simp [ValidDL] at hdl
        | o1 z => rcases z with _ | z <;> simp [ValidDL] at hdl
        | o2 z => rcases z with _ | z <;> simp [ValidDL] at hdl
        | o3 z => rcases z with _ | z <;> simp [ValidDL] at hdl
        | o4 z => rcases z with _ | z <;> simp [ValidDL] at hdl
    · cases hsm : stepInt .iDL ((d, b) :: Nt) ba with
      | some st' =>
        rcases int_step_sound .iDL ((d, b) :: Nt) ba hv st' hsm with
          ⟨h1, hv'⟩
        rcases st' with ⟨m', nd', ba'⟩
        cases m' with
        | iEL =>
          cases nd' with
          | nil =>
            exact ⟨evalIntCfg .iEL [] ba', h1, Or.inl ⟨ba', hv'.2, rfl⟩⟩
          | cons p' Nt' =>
            have hdec := int_step_decreases .iDL ((d, b) :: Nt) ba hv
              (.iEL, p' :: Nt', ba') hsm
            rw [hM, hS] at hdec
            rcases hdec with hltM | ⟨heqM, hltS⟩
            · rcases ihM _ hltM _ .iEL (p' :: Nt') ba' rfl rfl hv'
                (by rintro ⟨_, hnil⟩; cases hnil) with ⟨cfg', h2, hend⟩
              exact ⟨cfg', stepPlus_trans h1 h2, hend⟩
            · rcases ihS _ hltS .iEL (p' :: Nt') ba' heqM rfl hv'
                (by rintro ⟨_, hnil⟩; cases hnil) with ⟨cfg', h2, hend⟩
              exact ⟨cfg', stepPlus_trans h1 h2, hend⟩
        | iCR =>
          have hdec := int_step_decreases .iDL ((d, b) :: Nt) ba hv
            (.iCR, nd', ba') hsm
          rw [hM, hS] at hdec
          rcases hdec with hltM | ⟨heqM, hltS⟩
          · rcases ihM _ hltM _ .iCR nd' ba' rfl rfl hv'
              (by rintro ⟨hm, _⟩; cases hm) with ⟨cfg', h2, hend⟩
            exact ⟨cfg', stepPlus_trans h1 h2, hend⟩
          · rcases ihS _ hltS .iCR nd' ba' heqM rfl hv'
              (by rintro ⟨hm, _⟩; cases hm) with ⟨cfg', h2, hend⟩
            exact ⟨cfg', stepPlus_trans h1 h2, hend⟩
        | iDL =>
          have hdec := int_step_decreases .iDL ((d, b) :: Nt) ba hv
            (.iDL, nd', ba') hsm
          rw [hM, hS] at hdec
          rcases hdec with hltM | ⟨heqM, hltS⟩
          · rcases ihM _ hltM _ .iDL nd' ba' rfl rfl hv'
              (by rintro ⟨hm, _⟩; cases hm) with ⟨cfg', h2, hend⟩
            exact ⟨cfg', stepPlus_trans h1 h2, hend⟩
          · rcases ihS _ hltS .iDL nd' ba' heqM rfl hv'
              (by rintro ⟨hm, _⟩; cases hm) with ⟨cfg', h2, hend⟩
            exact ⟨cfg', stepPlus_trans h1 h2, hend⟩
      | none =>
        rcases hv with ⟨hN, hdl⟩
        rcases b with _ | _ | _ | m
        · simp [stepInt] at hsm
        · rcases Nt with _ | ⟨⟨d2, b2⟩, Nt2⟩
          · simp [NormND] at hN
          · have hseba := dl_succ_seba d 0 ((d2, b2) :: Nt2) ba hdl
            rcases shiftZ d ba with _ | ⟨tok, R1⟩
            · simp [stepInt, stepFromSE0] at hsm
            · simp [stepInt, stepFromSE0] at hsm
        · rcases Nt with _ | ⟨⟨d2, b2⟩, Nt2⟩
          · simp [NormND] at hN
          · rcases dl_zeros_eq d 2 ((d2, b2) :: Nt2) ba hdl with ⟨hEq, _⟩
            have h1 := sweep_sD_succ_to_sE d 1 (encND ((d2, b2) :: Nt2)) ba hEq
            rcases step_sE_zSep1_halts d2 b2 Nt2 (.o0 0 :: shiftZ d ba) with
              ⟨cfg', h2, hh⟩
            exact ⟨cfg', stepPlus_trans h1 h2, Or.inr hh⟩
        · rcases Nt with _ | ⟨⟨d2, b2⟩, Nt2⟩
          · simp [NormND] at hN
          · rcases m with _ | _ | m'' <;> simp [stepInt, stepFromSE0] at hsm
  | iCR =>
    cases hsm : stepInt .iCR nd ba with
    | some st' =>
      rcases int_step_sound .iCR nd ba hv st' hsm with ⟨h1, hv'⟩
      rcases st' with ⟨m', nd', ba'⟩
      have hnot' : ¬ (m' = .iEL ∧ nd' = []) := by
        rcases nd with _ | ⟨p, Nt⟩
        · simp [IntValid] at hv
        · rcases ba with _ | ⟨tok, R⟩
          · simp only [stepInt, Option.some.injEq] at hsm
            rcases hsm with ⟨rfl, _, _⟩
            rintro ⟨hm, _⟩; cases hm
          · cases tok with
            | o0 z =>
              rcases z with _ | _ | z <;>
                (simp only [stepInt, Option.some.injEq] at hsm;
                 rcases hsm with ⟨rfl, _, _⟩; rintro ⟨hm, _⟩; cases hm)
            | o1 z =>
              rcases z with _ | _ | z <;>
                (simp only [stepInt, Option.some.injEq] at hsm;
                 rcases hsm with ⟨rfl, _, _⟩; rintro ⟨hm, _⟩; cases hm)
            | o2 z =>
              rcases z with _ | _ | z <;>
                (simp only [stepInt, Option.some.injEq] at hsm;
                 rcases hsm with ⟨rfl, _, _⟩; rintro ⟨hm, _⟩; cases hm)
            | o3 z =>
              rcases z with _ | _ | z <;>
                (simp only [stepInt, Option.some.injEq] at hsm;
                 rcases hsm with ⟨rfl, _, _⟩; rintro ⟨hm, _⟩; cases hm)
            | o4 z =>
              rcases z with _ | _ | z
              · simp only [stepInt, Option.some.injEq] at hsm
                rcases hsm with ⟨rfl, _, _⟩
                rintro ⟨hm, _⟩; cases hm
              · simp [stepInt] at hsm
              · simp only [stepInt, Option.some.injEq] at hsm
                rcases hsm with ⟨rfl, _, _⟩
                rintro ⟨hm, _⟩; cases hm
      have hdec := int_step_decreases .iCR nd ba hv (m', nd', ba') hsm
      rw [hM, hS] at hdec
      rcases hdec with hltM | ⟨heqM, hltS⟩
      · rcases ihM _ hltM _ m' nd' ba' rfl rfl hv' hnot' with ⟨cfg', h2, hend⟩
        exact ⟨cfg', stepPlus_trans h1 h2, hend⟩
      · rcases ihS _ hltS m' nd' ba' heqM rfl hv' hnot' with ⟨cfg', h2, hend⟩
        exact ⟨cfg', stepPlus_trans h1 h2, hend⟩
    | none =>
      rcases nd with _ | ⟨p, Nt⟩
      · simp [IntValid] at hv
      · rcases ba with _ | ⟨tok, R⟩
        · simp [stepInt] at hsm
        · cases tok with
          | o0 z => rcases z with _ | _ | z <;> simp [stepInt] at hsm
          | o1 z => rcases z with _ | _ | z <;> simp [stepInt] at hsm
          | o2 z => rcases z with _ | _ | z <;> simp [stepInt] at hsm
          | o3 z => rcases z with _ | _ | z <;> simp [stepInt] at hsm
          | o4 z =>
            rcases z with _ | _ | z
            · simp [stepInt] at hsm
            · exfalso; have := hv.2.2.1; omega
            · simp [stepInt] at hsm
  | iEL =>
    rcases nd with _ | ⟨⟨d0, b⟩, Nt⟩
    · exact False.elim (hnot ⟨rfl, rfl⟩)
    · cases hsm : stepInt .iEL ((d0, b) :: Nt) ba with
      | some st' =>
        rcases int_step_sound .iEL ((d0, b) :: Nt) ba hv st' hsm with ⟨h1, hv'⟩
        rcases st' with ⟨m', nd', ba'⟩
        cases m' with
        | iEL =>
          cases nd' with
          | nil =>
            exact ⟨evalIntCfg .iEL [] ba', h1, Or.inl ⟨ba', hv'.2, rfl⟩⟩
          | cons p' Nt' =>
            have hdec := int_step_decreases .iEL ((d0, b) :: Nt) ba hv
              (.iEL, p' :: Nt', ba') hsm
            rw [hM, hS] at hdec
            rcases hdec with hltM | ⟨heqM, hltS⟩
            · rcases ihM _ hltM _ .iEL (p' :: Nt') ba' rfl rfl hv'
                (by rintro ⟨_, hnil⟩; cases hnil) with ⟨cfg', h2, hend⟩
              exact ⟨cfg', stepPlus_trans h1 h2, hend⟩
            · rcases ihS _ hltS .iEL (p' :: Nt') ba' heqM rfl hv'
                (by rintro ⟨_, hnil⟩; cases hnil) with ⟨cfg', h2, hend⟩
              exact ⟨cfg', stepPlus_trans h1 h2, hend⟩
        | iCR =>
          have hdec := int_step_decreases .iEL ((d0, b) :: Nt) ba hv
            (.iCR, nd', ba') hsm
          rw [hM, hS] at hdec
          rcases hdec with hltM | ⟨heqM, hltS⟩
          · rcases ihM _ hltM _ .iCR nd' ba' rfl rfl hv'
              (by rintro ⟨hm, _⟩; cases hm) with ⟨cfg', h2, hend⟩
            exact ⟨cfg', stepPlus_trans h1 h2, hend⟩
          · rcases ihS _ hltS .iCR nd' ba' heqM rfl hv'
              (by rintro ⟨hm, _⟩; cases hm) with ⟨cfg', h2, hend⟩
            exact ⟨cfg', stepPlus_trans h1 h2, hend⟩
        | iDL =>
          have hdec := int_step_decreases .iEL ((d0, b) :: Nt) ba hv
            (.iDL, nd', ba') hsm
          rw [hM, hS] at hdec
          rcases hdec with hltM | ⟨heqM, hltS⟩
          · rcases ihM _ hltM _ .iDL nd' ba' rfl rfl hv'
              (by rintro ⟨hm, _⟩; cases hm) with ⟨cfg', h2, hend⟩
            exact ⟨cfg', stepPlus_trans h1 h2, hend⟩
          · rcases ihS _ hltS .iDL nd' ba' heqM rfl hv'
              (by rintro ⟨hm, _⟩; cases hm) with ⟨cfg', h2, hend⟩
            exact ⟨cfg', stepPlus_trans h1 h2, hend⟩
      | none =>
        rcases hv with ⟨hN, hel⟩
        rcases d0 with _ | _ | d
        · rcases b with _ | _ | _ | _ | m
          · simp [stepInt] at hsm
          · simp [stepInt] at hsm
          · rcases Nt with _ | ⟨⟨d2, b2⟩, Nt2⟩
            · simp [NormND] at hN
            · simp [stepInt, stepFromSE0] at hsm
          · rcases Nt with _ | ⟨⟨d2, b2⟩, Nt2⟩
            · simp [NormND] at hN
            · have h1 : (evalIntCfg .iEL ((0, 3) :: (d2, b2) :: Nt2) ba)
                  [target_tm]⊢⁺
                  cfgAtND 5 (zSep 1 +> encND ((d2, b2) :: Nt2))
                    (encBA (.o1 0 :: ba)) := by
                simp only [evalIntCfg, cfgAtND, encND, ndWord, onesSep,
                  zSep, encBA, baWord, ListBlank.append,
                  Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
                  zero_cons_default, default_head, default_tail]
                execute
              rcases step_sE_zSep1_halts d2 b2 Nt2 (.o1 0 :: ba) with
                ⟨cfg', h2, hh⟩
              exact ⟨cfg', stepPlus_trans h1 h2, Or.inr hh⟩
          · rcases Nt with _ | ⟨⟨d2, b2⟩, Nt2⟩
            · simp [NormND] at hN
            · rcases m with _ | _ | m'' <;> simp [stepInt, stepFromSE0] at hsm
        · simp [stepInt] at hsm
        · simp [stepInt] at hsm

theorem segmented_step_sound (m : SegMode) (R : List RTok4) (ba : List BATok)
    (hv : ValidSeg (m, R, ba)) :
    ∃ cfg', ((evalCfg (m, R, ba)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨
        (step target_tm cfg').isNone) := by
  cases m with
  | mEL0 =>
    rcases hv with ⟨rfl, hel⟩
    rcases step_mEL0_sound ba hel with ⟨R', ba', hstep, hv'⟩
    exact ⟨evalCfg (.mCR, R', ba'), hstep, Or.inl ⟨(.mCR, R', ba'), hv', rfl⟩⟩
  | mCR =>
    rcases R with _ | ⟨t, Rt⟩
    · simp [ValidSeg] at hv
    · rcases step_mCR_drain t Rt ba hv with ⟨R', ba', hstep, hv'⟩
      exact ⟨evalCfg (.mDL, R', ba'), hstep, Or.inl ⟨(.mDL, R', ba'), hv', rfl⟩⟩
  | mDL =>
    have hiv : IntValid (.iDL, R.map r4ToND, ba) :=
      ⟨normND_map_r4ToND R, hv⟩
    rcases era_return_aux (mainVal (.iDL, R.map r4ToND, ba))
        (subNat (.iDL, R.map r4ToND, ba)) .iDL (R.map r4ToND) ba rfl rfl hiv
        (by rintro ⟨hm, _⟩; cases hm) with ⟨cfg', hstep, hend⟩
    rcases hend with ⟨ba', hel', rfl⟩ | hh
    · exact ⟨evalCfg (.mEL0, [], ba'), hstep,
        Or.inl ⟨(.mEL0, [], ba'), ⟨rfl, hel'⟩, rfl⟩⟩
    · exact ⟨cfg', hstep, Or.inr hh⟩

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨
        (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2 hv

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
    ⟨[.mEL0, .mCR, .mDL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1LC_1RCHHH_1LD1LC_1RE0LC_1RF0RE_1RA0RD
