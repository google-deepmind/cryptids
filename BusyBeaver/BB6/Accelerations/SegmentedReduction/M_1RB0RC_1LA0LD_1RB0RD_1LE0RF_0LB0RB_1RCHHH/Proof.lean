/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack
public import BusyBeaver.Calculi.ProofKit

/-!
# Busy Beaver Machine `1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC---` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.ProofKit`
and defines `target_tm` for `1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RCHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 800000
set_option maxRecDepth 20000

open BusyBeaver
open scoped BusyBeaver.ProofKit

inductive SegMode where
  | mL3
  | mR2
deriving DecidableEq, Repr

inductive ZTok where
  | z0
  | z1
  | z2
  | z3
  | z4
deriving DecidableEq, Repr

def zWord : ZTok → List (Fin 2)
  | .z0 => [1]
  | .z1 => [0, 1]
  | .z2 => [0, 0, 1]
  | .z3 => [0, 0, 0, 1]
  | .z4 => [0, 0, 0, 0, 1]

def encZ : List ZTok → zB
  | [] => default
  | t :: ts => zWord t +> encZ ts

abbrev SegState := SegMode × List ZTok × List ZTok

@[simp]
def modeOf (s : SegState) : SegMode := s.1

def stepL (t : ZTok) (q : Fin 23) : Fin 23 :=
  match t with
  | .z0 => if q.val < 11 then
      if q.val < 5 then
        if q.val < 2 then if q.val < 1 then 1 else 2 else if q.val < 3 then 22 else 2
      else
        if q.val < 8 then
          if q.val < 6 then 2 else 3
        else
          if q.val < 9 then 3 else if q.val < 10 then 3 else 4
    else
      if q.val < 17 then
        if q.val < 14 then 4 else 5
      else
        if q.val < 20 then if q.val < 18 then 5 else 22 else 22
  | .z1 => if q.val < 11 then
      if q.val < 5 then
        if q.val < 2 then if q.val < 1 then 6 else 22 else 22
      else
        if q.val < 8 then
          if q.val < 6 then 22 else 7
        else
          if q.val < 9 then 7 else if q.val < 10 then 7 else 8
    else
      if q.val < 17 then
        if q.val < 14 then 8 else 9
      else
        if q.val < 20 then if q.val < 18 then 9 else 22 else 22
  | .z2 => if q.val < 11 then
      if q.val < 5 then
        if q.val < 2 then if q.val < 1 then 10 else 22 else 22
      else
        if q.val < 8 then
          if q.val < 6 then 22 else 11
        else
          if q.val < 9 then 11 else if q.val < 10 then 11 else 12
    else
      if q.val < 17 then
        if q.val < 14 then 12 else 13
      else
        if q.val < 20 then if q.val < 18 then 13 else 22 else 22
  | .z3 => if q.val < 11 then
      if q.val < 5 then
        if q.val < 2 then if q.val < 1 then 14 else 22 else 22
      else
        if q.val < 8 then
          if q.val < 6 then 22 else 15
        else
          if q.val < 9 then 15 else if q.val < 10 then 15 else 16
    else
      if q.val < 17 then
        if q.val < 14 then 16 else 17
      else
        if q.val < 20 then if q.val < 18 then 17 else 22 else 22
  | .z4 => if q.val < 11 then
      if q.val < 5 then
        if q.val < 2 then if q.val < 1 then 18 else 22 else 22
      else
        if q.val < 8 then
          if q.val < 6 then 22 else 19
        else
          if q.val < 9 then 19 else if q.val < 10 then 19 else 20
    else
      if q.val < 17 then
        if q.val < 14 then 20 else 21
      else
        if q.val < 20 then if q.val < 18 then 21 else 22 else 22

def dfaL : List ZTok → Fin 23
  | [] => 0
  | t :: ts => stepL t (dfaL ts)

def stepR (t : ZTok) (q : Fin 27) : Fin 27 :=
  match t with
  | .z0 => if q.val < 13 then
      if q.val < 6 then
        if q.val < 3 then if q.val < 1 then 1 else 2 else 2
      else
        if q.val < 9 then 3 else if q.val < 11 then 3 else 4
    else
      if q.val < 20 then
        if q.val < 16 then 4 else 5
      else
        if q.val < 23 then if q.val < 21 then 5 else 26 else 26
  | .z1 => if q.val < 13 then
      if q.val < 6 then
        if q.val < 3 then if q.val < 1 then 6 else 7 else 7
      else
        if q.val < 9 then 8 else if q.val < 11 then 8 else 9
    else
      if q.val < 20 then
        if q.val < 16 then 9 else 10
      else
        if q.val < 23 then if q.val < 21 then 10 else 26 else 26
  | .z2 => if q.val < 13 then
      if q.val < 6 then
        if q.val < 3 then if q.val < 1 then 11 else 12 else 12
      else
        if q.val < 9 then 13 else if q.val < 11 then 13 else 14
    else
      if q.val < 20 then
        if q.val < 16 then 14 else 15
      else
        if q.val < 23 then if q.val < 21 then 15 else 26 else 26
  | .z3 => if q.val < 13 then
      if q.val < 6 then
        if q.val < 3 then if q.val < 1 then 16 else 17 else 17
      else
        if q.val < 9 then 18 else if q.val < 11 then 18 else 19
    else
      if q.val < 20 then
        if q.val < 16 then 19 else 20
      else
        if q.val < 23 then if q.val < 21 then 20 else 26 else 26
  | .z4 => if q.val < 13 then
      if q.val < 6 then
        if q.val < 3 then if q.val < 1 then 21 else 22 else 22
      else
        if q.val < 9 then 23 else if q.val < 11 then 23 else 24
    else
      if q.val < 20 then
        if q.val < 16 then 24 else 25
      else
        if q.val < 23 then if q.val < 21 then 25 else 26 else 26

def dfaR : List ZTok → Fin 27
  | [] => 0
  | t :: ts => stepR t (dfaR ts)

def ok (m : SegMode) (ql : Fin 23) (qr : Fin 27) : Bool :=
  match m with
  | .mL3 =>
    if ql.val < 11 then
      if ql.val < 5 then
        if ql.val < 2 then
          if ql.val < 1 then
            if qr.val < 13 then
        false
      else
        if qr.val < 20 then
          if qr.val < 16 then if qr.val < 14 then false else true else true
        else
          if qr.val < 23 then if qr.val < 21 then true else false else false
          else
            if qr.val < 13 then
        if qr.val < 6 then
          false
        else
          if qr.val < 9 then false else if qr.val < 11 then false else true
      else
        if qr.val < 20 then
          if qr.val < 16 then if qr.val < 14 then false else true else false
        else
          false
        else
          if ql.val < 3 then
            if qr.val < 13 then
        if qr.val < 6 then
          if qr.val < 3 then if qr.val < 1 then true else false else false
        else
          true
      else
        if qr.val < 20 then
          true
        else
          if qr.val < 23 then
            true
          else
            if qr.val < 25 then true else if qr.val < 26 then true else false
          else
            if qr.val < 13 then
        if qr.val < 6 then
          false
        else
          if qr.val < 9 then
            false
          else
            if qr.val < 11 then false else if qr.val < 12 then false else true
      else
        false
      else
        if ql.val < 8 then
          if ql.val < 6 then
            false
          else
            if qr.val < 13 then
        if qr.val < 6 then
          false
        else
          if qr.val < 9 then false else if qr.val < 11 then false else true
      else
        if qr.val < 20 then if qr.val < 16 then true else false else false
        else
          if ql.val < 9 then
            if qr.val < 13 then
        if qr.val < 6 then
          false
        else
          if qr.val < 9 then false else if qr.val < 11 then false else true
      else
        if qr.val < 20 then if qr.val < 16 then true else false else false
          else
            if ql.val < 10 then
              if qr.val < 13 then
        if qr.val < 6 then
          false
        else
          if qr.val < 9 then false else if qr.val < 11 then false else true
      else
        if qr.val < 20 then if qr.val < 16 then true else false else false
            else
              if qr.val < 13 then
        if qr.val < 6 then
          false
        else
          if qr.val < 9 then false else if qr.val < 11 then false else true
      else
        if qr.val < 20 then
          true
        else
          if qr.val < 23 then if qr.val < 21 then true else false else false
    else
      if ql.val < 17 then
        if qr.val < 13 then
        if qr.val < 6 then
          false
        else
          if qr.val < 9 then false else if qr.val < 11 then false else true
      else
        if qr.val < 20 then
          true
        else
          if qr.val < 23 then if qr.val < 21 then true else false else false
      else
        if ql.val < 20 then
          if ql.val < 18 then
            if qr.val < 13 then
        if qr.val < 6 then
          false
        else
          if qr.val < 9 then false else if qr.val < 11 then false else true
      else
        if qr.val < 20 then
          true
        else
          if qr.val < 23 then if qr.val < 21 then true else false else false
          else
            if qr.val < 13 then
        false
      else
        if qr.val < 20 then
          if qr.val < 16 then false else true
        else
          if qr.val < 23 then if qr.val < 21 then true else false else false
        else
          if ql.val < 21 then
            if qr.val < 13 then
        false
      else
        if qr.val < 20 then
          if qr.val < 16 then false else true
        else
          if qr.val < 23 then if qr.val < 21 then true else false else false
          else
            if ql.val < 22 then
              if qr.val < 13 then
        false
      else
        if qr.val < 20 then
          if qr.val < 16 then false else true
        else
          if qr.val < 23 then if qr.val < 21 then true else false else false
            else
              false
  | .mR2 =>
    if ql.val < 11 then
      if ql.val < 5 then
        if ql.val < 2 then
          if ql.val < 1 then
            if qr.val < 13 then
        if qr.val < 6 then
          if qr.val < 3 then
            if qr.val < 1 then false else if qr.val < 2 then true else false
          else
            if qr.val < 4 then true else false
        else
          false
      else
        false
          else
            if qr.val < 13 then
        if qr.val < 6 then
          false
        else
          if qr.val < 9 then
            if qr.val < 7 then true else if qr.val < 8 then true else false
          else
            if qr.val < 11 then true else false
      else
        false
        else
          if ql.val < 3 then
            false
          else
            if ql.val < 4 then
              if qr.val < 13 then
        true
      else
        if qr.val < 20 then
          true
        else
          if qr.val < 23 then if qr.val < 21 then true else false else false
            else
              if qr.val < 13 then
        true
      else
        if qr.val < 20 then if qr.val < 16 then true else false else false
      else
        if ql.val < 8 then
          if ql.val < 6 then
            if qr.val < 13 then
        true
      else
        if qr.val < 20 then if qr.val < 16 then true else false else false
          else
            if ql.val < 7 then
              false
            else
              if qr.val < 13 then
        if qr.val < 6 then
          if qr.val < 3 then
            if qr.val < 1 then false else true
          else
            if qr.val < 4 then true else false
        else
          false
      else
        false
        else
          if ql.val < 9 then
            if qr.val < 13 then
        if qr.val < 6 then
          if qr.val < 3 then if qr.val < 1 then false else true else false
        else
          false
      else
        false
          else
            if ql.val < 10 then
              if qr.val < 13 then
        if qr.val < 6 then
          if qr.val < 3 then if qr.val < 1 then false else true else false
        else
          false
      else
        false
            else
              if qr.val < 13 then
        if qr.val < 6 then
          if qr.val < 3 then false else if qr.val < 4 then true else false
        else
          false
      else
        false
    else
      if ql.val < 17 then
        if qr.val < 13 then
        if qr.val < 6 then
          if qr.val < 3 then false else if qr.val < 4 then true else false
        else
          false
      else
        false
      else
        if ql.val < 20 then
          if qr.val < 13 then
        if qr.val < 6 then
          if qr.val < 3 then false else if qr.val < 4 then true else false
        else
          false
      else
        false
        else
          if ql.val < 21 then
            if qr.val < 13 then
        if qr.val < 6 then
          if qr.val < 3 then false else if qr.val < 4 then true else false
        else
          false
      else
        false
          else
            if ql.val < 22 then
              if qr.val < 13 then
        if qr.val < 6 then
          if qr.val < 3 then false else if qr.val < 4 then true else false
        else
          false
      else
        false
            else
              false

def ValidSeg (s : SegState) : Prop :=
  ok s.1 (dfaL s.2.1) (dfaR s.2.2) = true

def topWord : List ZTok → List (Fin 2)
  | [] => []
  | t :: _ => zWord t

def restWords : List ZTok → List (List (Fin 2))
  | [] => []
  | _ :: ts => ts.map zWord

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.gadget (topWord s.2.1), .finWord (restWords s.2.1)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map zWord)]

theorem evalSegmentedHalf_zWord :
    ∀ xs : List ZTok, evalSegmentedHalf [.finWord (xs.map zWord)] = encZ xs
  | [] => by simp [encZ, evalSegmentedHalf, evalSegRegion]
  | t :: rest => by
    have ih := evalSegmentedHalf_zWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc]
    simp only [evalSegmentedHalf] at ih
    rw [ih, encZ]

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encZ s.2.1 := by
  rcases s with ⟨_, _ | ⟨t, Lt⟩, _⟩
  · simp [segsL, topWord, restWords, encZ, evalSegmentedHalf, evalSegRegion]
  · simp only [segsL, topWord, restWords, evalSegmentedHalf, evalSegRegion]
    change zWord t +> evalSegmentedHalf [.finWord (Lt.map zWord)] = encZ (t :: Lt)
    rw [evalSegmentedHalf_zWord, encZ]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encZ s.2.2 :=
  evalSegmentedHalf_zWord s.2.2

def badWord : List (Fin 2) := [0, 0, 0, 0, 0, 1]

theorem noFactor_bad_default : WordRunStack.NoFactor badWord default :=
  WordRunStack.noFactor_default badWord 5 (by decide) (by decide)

theorem noFactor_bad_z0 {t : zB} (ht : WordRunStack.NoFactor badWord t) :
    WordRunStack.NoFactor badWord ((1 : Fin 2) >> t) :=
  WordRunStack.noFactor_cons_of_nth_ne badWord 1 t ht 0 (by decide)
    (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_bad_z1 {t : zB} (ht : WordRunStack.NoFactor badWord t) :
    WordRunStack.NoFactor badWord ((0 : Fin 2) >> ((1 : Fin 2) >> t)) :=
  WordRunStack.noFactor_cons_of_nth_ne badWord 0 ((1 : Fin 2) >> t) (noFactor_bad_z0 ht) 1 (by decide)
    (by simp only [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)

theorem noFactor_bad_z2 {t : zB} (ht : WordRunStack.NoFactor badWord t) :
    WordRunStack.NoFactor badWord ((0 : Fin 2) >> ((0 : Fin 2) >> (1 : Fin 2) >> t)) :=
  WordRunStack.noFactor_cons_of_nth_ne badWord 0 ((0 : Fin 2) >> (1 : Fin 2) >> t) (noFactor_bad_z1 ht) 2 (by decide)
    (by simp only [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)

theorem noFactor_bad_z3 {t : zB} (ht : WordRunStack.NoFactor badWord t) :
    WordRunStack.NoFactor badWord ((0 : Fin 2) >> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t)) :=
  WordRunStack.noFactor_cons_of_nth_ne badWord 0 ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t) (noFactor_bad_z2 ht) 3 (by decide)
    (by simp only [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)

theorem noFactor_bad_z4 {t : zB} (ht : WordRunStack.NoFactor badWord t) :
    WordRunStack.NoFactor badWord ((0 : Fin 2) >> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t)) :=
  WordRunStack.noFactor_cons_of_nth_ne badWord 0 ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t) (noFactor_bad_z3 ht) 4 (by decide)
    (by simp only [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)

theorem noFactor_bad_zWord (z : ZTok) {t : zB} (ht : WordRunStack.NoFactor badWord t) :
    WordRunStack.NoFactor badWord (zWord z +> t) := by
  cases z
  · simpa only [zWord, listblank_append_cons, listblank_append_nil] using noFactor_bad_z0 ht
  · simpa only [zWord, listblank_append_cons, listblank_append_nil] using noFactor_bad_z1 ht
  · simpa only [zWord, listblank_append_cons, listblank_append_nil] using noFactor_bad_z2 ht
  · simpa only [zWord, listblank_append_cons, listblank_append_nil] using noFactor_bad_z3 ht
  · simpa only [zWord, listblank_append_cons, listblank_append_nil] using noFactor_bad_z4 ht

theorem noFactor_bad_encZ : ∀ xs : List ZTok, WordRunStack.NoFactor badWord (encZ xs)
  | [] => noFactor_bad_default
  | z :: xs => noFactor_bad_zWord z (noFactor_bad_encZ xs)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL badWord
    (fun s _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_bad_encZ s.2.1)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR badWord
    (fun s _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_bad_encZ s.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  match s.1 with
  | .mL3 => (encZ s.2.1) <{{(3 : Fin 6)}} (encZ s.2.2)
  | .mR2 => (encZ s.2.1) {{(2 : Fin 6)}}> (encZ s.2.2)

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
  | mL3 =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mR2 =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))

def s₀ : SegState := (.mR2, [], [.z0])

theorem valid_s₀ : ValidSeg s₀ := rfl

theorem init_reaches_segmented_system : (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  change ((default : zB) {{(0 : Fin 6)}}> default) [target_tm]⊢⁺ evalCfg s₀
  simp only [s₀, evalCfg, encZ, zWord, listblank_append_cons,
    listblank_append_nil, zero_cons_default]
  execute

theorem step_mL3_1 (Rt : List ZTok) :
    ((evalCfg (.mL3, [], Rt)) [target_tm]⊢⁺ evalCfg (.mL3, [.z0], .z2 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_1 (qr : Fin 27) :
    ok .mL3 0 qr = true → ok .mL3 (stepL .z0 0) (stepR .z2 qr) = true := by decide +revert

theorem step_mL3_2 (Lt : List ZTok) :
    ((evalCfg (.mL3, .z0 :: .z0 :: Lt, [])) [target_tm]⊢⁺ evalCfg (.mR2, .z0 :: .z1 :: Lt, [])) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_2 (ql : Fin 23) :
    ok .mL3 (stepL .z0 (stepL .z0 ql)) 0 = true → ok .mR2 (stepL .z0 (stepL .z1 ql)) 0 = true := by decide +revert

theorem step_mL3_3 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL3, .z0 :: .z0 :: Lt, .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z0 :: .z1 :: Lt, .z0 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_3 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z0 ql)) (stepR .z1 qr) = true → ok .mR2 (stepL .z0 (stepL .z1 ql)) (stepR .z0 qr) = true := by decide +revert

theorem step_mL3_4 (Rt : List ZTok) :
    ((evalCfg (.mL3, [.z0], .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR2, [.z0], .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_4 (qr : Fin 27) :
    ok .mL3 (stepL .z0 0) (stepR .z2 qr) = true → ok .mR2 (stepL .z0 0) (stepR .z1 qr) = true := by decide +revert

theorem step_mL3_5 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL3, .z0 :: .z0 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z0 :: .z1 :: Lt, .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_5 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z0 ql)) (stepR .z2 qr) = true → ok .mR2 (stepL .z0 (stepL .z1 ql)) (stepR .z1 qr) = true := by decide +revert

theorem step_mL3_6 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL3, .z0 :: .z1 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z0 :: .z2 :: Lt, .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_6 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z1 ql)) (stepR .z2 qr) = true → ok .mR2 (stepL .z0 (stepL .z2 ql)) (stepR .z1 qr) = true := by decide +revert

theorem step_mL3_7 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL3, .z0 :: .z2 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z0 :: .z3 :: Lt, .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_7 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z2 ql)) (stepR .z2 qr) = true → ok .mR2 (stepL .z0 (stepL .z3 ql)) (stepR .z1 qr) = true := by decide +revert

theorem step_mL3_8 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL3, .z0 :: .z0 :: Lt, .z3 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z0 :: .z1 :: Lt, .z2 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_8 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z0 ql)) (stepR .z3 qr) = true → ok .mR2 (stepL .z0 (stepL .z1 ql)) (stepR .z2 qr) = true := by decide +revert

theorem step_mL3_9 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL3, .z0 :: .z0 :: Lt, .z4 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z0 :: .z1 :: Lt, .z3 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_9 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z0 ql)) (stepR .z4 qr) = true → ok .mR2 (stepL .z0 (stepL .z1 ql)) (stepR .z3 qr) = true := by decide +revert

theorem step_mL3_10 (Rt : List ZTok) :
    ((evalCfg (.mL3, [.z1], .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL3, [], .z3 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_10 (qr : Fin 27) :
    ok .mL3 (stepL .z1 0) (stepR .z2 qr) = true → ok .mL3 0 (stepR .z3 qr) = true := by decide +revert

theorem step_mL3_11 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL3, .z1 :: .z1 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL3, .z2 :: Lt, .z3 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_11 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z1 (stepL .z1 ql)) (stepR .z2 qr) = true → ok .mL3 (stepL .z2 ql) (stepR .z3 qr) = true := by decide +revert

theorem step_mL3_12 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL3, .z1 :: .z2 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL3, .z3 :: Lt, .z3 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_12 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z1 (stepL .z2 ql)) (stepR .z2 qr) = true → ok .mL3 (stepL .z3 ql) (stepR .z3 qr) = true := by decide +revert

theorem step_mL3_13 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL3, .z1 :: .z3 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL3, .z4 :: Lt, .z3 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_13 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z1 (stepL .z3 ql)) (stepR .z2 qr) = true → ok .mL3 (stepL .z4 ql) (stepR .z3 qr) = true := by decide +revert

theorem step_mL3_14 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL3, .z2 :: Lt, Rt)) [target_tm]⊢⁺ evalCfg (.mL3, Lt, .z2 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_14 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z2 ql) qr = true → ok .mL3 ql (stepR .z2 qr) = true := by decide +revert

theorem step_mL3_15 (Rt : List ZTok) :
    ((evalCfg (.mL3, [.z3], Rt)) [target_tm]⊢⁺ evalCfg (.mR2, [], .z0 :: .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_15 (qr : Fin 27) :
    ok .mL3 (stepL .z3 0) qr = true → ok .mR2 0 (stepR .z0 (stepR .z1 qr)) = true := by decide +revert

theorem step_mL3_16 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL3, .z3 :: .z1 :: Lt, Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z2 :: Lt, .z0 :: .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_16 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z3 (stepL .z1 ql)) qr = true → ok .mR2 (stepL .z2 ql) (stepR .z0 (stepR .z1 qr)) = true := by decide +revert

theorem step_mL3_17 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL3, .z3 :: .z2 :: Lt, Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z3 :: Lt, .z0 :: .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_17 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z3 (stepL .z2 ql)) qr = true → ok .mR2 (stepL .z3 ql) (stepR .z0 (stepR .z1 qr)) = true := by decide +revert

theorem step_mL3_18 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL3, .z3 :: .z3 :: Lt, Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z4 :: Lt, .z0 :: .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_18 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z3 (stepL .z3 ql)) qr = true → ok .mR2 (stepL .z4 ql) (stepR .z0 (stepR .z1 qr)) = true := by decide +revert

theorem step_mL3_19 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL3, .z4 :: Lt, Rt)) [target_tm]⊢⁺ evalCfg (.mL3, .z0 :: .z0 :: Lt, .z2 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL3_19 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z4 ql) qr = true → ok .mL3 (stepL .z0 (stepL .z0 ql)) (stepR .z2 qr) = true := by decide +revert

theorem imp_mL3_20 :
    ok .mL3 (stepL .z0 0) 0 = true → False := by decide

theorem imp_mL3_21 (ql : Fin 23) :
    ok .mL3 (stepL .z0 (stepL .z1 ql)) 0 = true → False := by decide +revert

theorem imp_mL3_22 (ql : Fin 23) :
    ok .mL3 (stepL .z0 (stepL .z2 ql)) 0 = true → False := by decide +revert

theorem imp_mL3_23 (ql : Fin 23) :
    ok .mL3 (stepL .z0 (stepL .z3 ql)) 0 = true → False := by decide +revert

theorem imp_mL3_24 (ql : Fin 23) :
    ok .mL3 (stepL .z0 (stepL .z4 ql)) 0 = true → False := by decide +revert

theorem imp_mL3_25 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 ql) (stepR .z0 qr) = true → False := by decide +revert

theorem imp_mL3_26 (qr : Fin 27) :
    ok .mL3 (stepL .z0 0) (stepR .z1 qr) = true → False := by decide +revert

theorem imp_mL3_27 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z1 ql)) (stepR .z1 qr) = true → False := by decide +revert

theorem imp_mL3_28 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z2 ql)) (stepR .z1 qr) = true → False := by decide +revert

theorem imp_mL3_29 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z3 ql)) (stepR .z1 qr) = true → False := by decide +revert

theorem imp_mL3_30 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z4 ql)) (stepR .z1 qr) = true → False := by decide +revert

theorem imp_mL3_31 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z3 ql)) (stepR .z2 qr) = true → False := by decide +revert

theorem imp_mL3_32 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z4 ql)) (stepR .z2 qr) = true → False := by decide +revert

theorem imp_mL3_33 (qr : Fin 27) :
    ok .mL3 (stepL .z0 0) (stepR .z3 qr) = true → False := by decide +revert

theorem imp_mL3_34 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z1 ql)) (stepR .z3 qr) = true → False := by decide +revert

theorem imp_mL3_35 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z2 ql)) (stepR .z3 qr) = true → False := by decide +revert

theorem imp_mL3_36 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z3 ql)) (stepR .z3 qr) = true → False := by decide +revert

theorem imp_mL3_37 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z4 ql)) (stepR .z3 qr) = true → False := by decide +revert

theorem imp_mL3_38 (qr : Fin 27) :
    ok .mL3 (stepL .z0 0) (stepR .z4 qr) = true → False := by decide +revert

theorem imp_mL3_39 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z1 ql)) (stepR .z4 qr) = true → False := by decide +revert

theorem imp_mL3_40 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z2 ql)) (stepR .z4 qr) = true → False := by decide +revert

theorem imp_mL3_41 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z3 ql)) (stepR .z4 qr) = true → False := by decide +revert

theorem imp_mL3_42 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z0 (stepL .z4 ql)) (stepR .z4 qr) = true → False := by decide +revert

theorem imp_mL3_43 :
    ok .mL3 (stepL .z1 0) 0 = true → False := by decide

theorem imp_mL3_44 (qr : Fin 27) :
    ok .mL3 (stepL .z1 0) (stepR .z0 qr) = true → False := by decide +revert

theorem imp_mL3_45 (qr : Fin 27) :
    ok .mL3 (stepL .z1 0) (stepR .z1 qr) = true → False := by decide +revert

theorem imp_mL3_46 (qr : Fin 27) :
    ok .mL3 (stepL .z1 0) (stepR .z3 qr) = true → False := by decide +revert

theorem imp_mL3_47 (qr : Fin 27) :
    ok .mL3 (stepL .z1 0) (stepR .z4 qr) = true → False := by decide +revert

theorem imp_mL3_48 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z1 (stepL .z0 ql)) qr = true → False := by decide +revert

theorem imp_mL3_49 (ql : Fin 23) :
    ok .mL3 (stepL .z1 (stepL .z1 ql)) 0 = true → False := by decide +revert

theorem imp_mL3_50 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z1 (stepL .z1 ql)) (stepR .z0 qr) = true → False := by decide +revert

theorem imp_mL3_51 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z1 (stepL .z1 ql)) (stepR .z1 qr) = true → False := by decide +revert

theorem imp_mL3_52 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z1 (stepL .z1 ql)) (stepR .z3 qr) = true → False := by decide +revert

theorem imp_mL3_53 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z1 (stepL .z1 ql)) (stepR .z4 qr) = true → False := by decide +revert

theorem imp_mL3_54 (ql : Fin 23) :
    ok .mL3 (stepL .z1 (stepL .z2 ql)) 0 = true → False := by decide +revert

theorem imp_mL3_55 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z1 (stepL .z2 ql)) (stepR .z0 qr) = true → False := by decide +revert

theorem imp_mL3_56 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z1 (stepL .z2 ql)) (stepR .z1 qr) = true → False := by decide +revert

theorem imp_mL3_57 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z1 (stepL .z2 ql)) (stepR .z3 qr) = true → False := by decide +revert

theorem imp_mL3_58 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z1 (stepL .z2 ql)) (stepR .z4 qr) = true → False := by decide +revert

theorem imp_mL3_59 (ql : Fin 23) :
    ok .mL3 (stepL .z1 (stepL .z3 ql)) 0 = true → False := by decide +revert

theorem imp_mL3_60 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z1 (stepL .z3 ql)) (stepR .z0 qr) = true → False := by decide +revert

theorem imp_mL3_61 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z1 (stepL .z3 ql)) (stepR .z1 qr) = true → False := by decide +revert

theorem imp_mL3_62 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z1 (stepL .z3 ql)) (stepR .z3 qr) = true → False := by decide +revert

theorem imp_mL3_63 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z1 (stepL .z3 ql)) (stepR .z4 qr) = true → False := by decide +revert

theorem imp_mL3_64 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z1 (stepL .z4 ql)) qr = true → False := by decide +revert

theorem imp_mL3_65 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z3 (stepL .z0 ql)) qr = true → False := by decide +revert

theorem imp_mL3_66 (ql : Fin 23) (qr : Fin 27) :
    ok .mL3 (stepL .z3 (stepL .z4 ql)) qr = true → False := by decide +revert

theorem step_mR2_67 (Lt : List ZTok) :
    ((evalCfg (.mR2, .z0 :: Lt, [])) [target_tm]⊢⁺ evalCfg (.mR2, .z1 :: Lt, [.z0])) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_67 (ql : Fin 23) :
    ok .mR2 (stepL .z0 ql) 0 = true → ok .mR2 (stepL .z1 ql) (stepR .z0 0) = true := by decide +revert

theorem step_mR2_68 :
    ((evalCfg (.mR2, [], [.z0])) [target_tm]⊢⁺ evalCfg (.mL3, [.z0], [.z2])) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_68 :
    ok .mR2 0 (stepR .z0 0) = true → ok .mL3 (stepL .z0 0) (stepR .z2 0) = true := by decide

theorem step_mR2_69 (Lt : List ZTok) :
    ((evalCfg (.mR2, .z0 :: Lt, [.z0])) [target_tm]⊢⁺ evalCfg (.mL3, Lt, [.z2])) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_69 (ql : Fin 23) :
    ok .mR2 (stepL .z0 ql) (stepR .z0 0) = true → ok .mL3 ql (stepR .z2 0) = true := by decide +revert

theorem step_mR2_70 (Lt : List ZTok) :
    ((evalCfg (.mR2, .z1 :: .z1 :: Lt, [.z0])) [target_tm]⊢⁺ evalCfg (.mR2, .z2 :: Lt, [.z0, .z1])) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_70 (ql : Fin 23) :
    ok .mR2 (stepL .z1 (stepL .z1 ql)) (stepR .z0 0) = true → ok .mR2 (stepL .z2 ql) (stepR .z0 (stepR .z1 0)) = true := by decide +revert

theorem step_mR2_71 (Lt : List ZTok) :
    ((evalCfg (.mR2, .z1 :: .z2 :: Lt, [.z0])) [target_tm]⊢⁺ evalCfg (.mR2, .z3 :: Lt, [.z0, .z1])) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_71 (ql : Fin 23) :
    ok .mR2 (stepL .z1 (stepL .z2 ql)) (stepR .z0 0) = true → ok .mR2 (stepL .z3 ql) (stepR .z0 (stepR .z1 0)) = true := by decide +revert

theorem step_mR2_72 (Lt : List ZTok) :
    ((evalCfg (.mR2, .z1 :: .z3 :: Lt, [.z0])) [target_tm]⊢⁺ evalCfg (.mR2, .z4 :: Lt, [.z0, .z1])) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_72 (ql : Fin 23) :
    ok .mR2 (stepL .z1 (stepL .z3 ql)) (stepR .z0 0) = true → ok .mR2 (stepL .z4 ql) (stepR .z0 (stepR .z1 0)) = true := by decide +revert

theorem step_mR2_73 (Lt : List ZTok) :
    ((evalCfg (.mR2, .z0 :: Lt, [.z0, .z0])) [target_tm]⊢⁺ evalCfg (.mR2, .z0 :: .z2 :: Lt, [])) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_73 (ql : Fin 23) :
    ok .mR2 (stepL .z0 ql) (stepR .z0 (stepR .z0 0)) = true → ok .mR2 (stepL .z0 (stepL .z2 ql)) 0 = true := by decide +revert

theorem step_mR2_74 (Lt : List ZTok) :
    ((evalCfg (.mR2, .z1 :: Lt, [.z0, .z0])) [target_tm]⊢⁺ evalCfg (.mR2, .z0 :: .z3 :: Lt, [])) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_74 (ql : Fin 23) :
    ok .mR2 (stepL .z1 ql) (stepR .z0 (stepR .z0 0)) = true → ok .mR2 (stepL .z0 (stepL .z3 ql)) 0 = true := by decide +revert

theorem halt_mR2_75 (Lt : List ZTok) (Rt : List ZTok) :
    ∃ cfg', ((evalCfg (.mR2, Lt, .z0 :: .z0 :: .z0 :: Rt)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨([(0 : Fin 2), (0 : Fin 2)] +> encZ Lt) {{(5 : Fin 6)}}> ([(1 : Fin 2)] +> encZ Rt), ?_, ?_⟩
  · simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
    execute
  · simp [step, target_tm, Cfg.headRight, Cfg.headLeft, listblank_append_cons, listblank_append_nil,
      Turing.ListBlank.head_cons, zero_cons_default, default_head]

theorem step_mR2_76 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, .z0 :: Lt, .z0 :: .z0 :: .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z0 :: .z2 :: Lt, .z0 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_76 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z0 ql) (stepR .z0 (stepR .z0 (stepR .z1 qr))) = true → ok .mR2 (stepL .z0 (stepL .z2 ql)) (stepR .z0 qr) = true := by decide +revert

theorem step_mR2_77 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, .z1 :: Lt, .z0 :: .z0 :: .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z0 :: .z3 :: Lt, .z0 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_77 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z1 ql) (stepR .z0 (stepR .z0 (stepR .z1 qr))) = true → ok .mR2 (stepL .z0 (stepL .z3 ql)) (stepR .z0 qr) = true := by decide +revert

theorem step_mR2_78 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, .z0 :: Lt, .z0 :: .z0 :: .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z0 :: .z2 :: Lt, .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_78 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z0 ql) (stepR .z0 (stepR .z0 (stepR .z2 qr))) = true → ok .mR2 (stepL .z0 (stepL .z2 ql)) (stepR .z1 qr) = true := by decide +revert

theorem step_mR2_79 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, .z1 :: Lt, .z0 :: .z0 :: .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z0 :: .z3 :: Lt, .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_79 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z1 ql) (stepR .z0 (stepR .z0 (stepR .z2 qr))) = true → ok .mR2 (stepL .z0 (stepL .z3 ql)) (stepR .z1 qr) = true := by decide +revert

theorem step_mR2_80 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, .z0 :: Lt, .z0 :: .z0 :: .z3 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z0 :: .z2 :: Lt, .z2 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_80 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z0 ql) (stepR .z0 (stepR .z0 (stepR .z3 qr))) = true → ok .mR2 (stepL .z0 (stepL .z2 ql)) (stepR .z2 qr) = true := by decide +revert

theorem step_mR2_81 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, .z1 :: Lt, .z0 :: .z0 :: .z3 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z0 :: .z3 :: Lt, .z2 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_81 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z1 ql) (stepR .z0 (stepR .z0 (stepR .z3 qr))) = true → ok .mR2 (stepL .z0 (stepL .z3 ql)) (stepR .z2 qr) = true := by decide +revert

theorem step_mR2_82 (Rt : List ZTok) :
    ((evalCfg (.mR2, [], .z0 :: .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL3, [.z0], .z2 :: .z0 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_82 (qr : Fin 27) :
    ok .mR2 0 (stepR .z0 (stepR .z1 qr)) = true → ok .mL3 (stepL .z0 0) (stepR .z2 (stepR .z0 qr)) = true := by decide +revert

theorem step_mR2_83 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, .z0 :: Lt, .z0 :: .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL3, Lt, .z2 :: .z0 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_83 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z0 ql) (stepR .z0 (stepR .z1 qr)) = true → ok .mL3 ql (stepR .z2 (stepR .z0 qr)) = true := by decide +revert

theorem step_mR2_84 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, .z1 :: .z1 :: Lt, .z0 :: .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z2 :: Lt, .z0 :: .z1 :: .z0 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_84 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z1 (stepL .z1 ql)) (stepR .z0 (stepR .z1 qr)) = true → ok .mR2 (stepL .z2 ql) (stepR .z0 (stepR .z1 (stepR .z0 qr))) = true := by decide +revert

theorem step_mR2_85 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, .z2 :: Lt, .z0 :: .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL3, .z0 :: .z0 :: Lt, .z2 :: .z0 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_85 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z2 ql) (stepR .z0 (stepR .z1 qr)) = true → ok .mL3 (stepL .z0 (stepL .z0 ql)) (stepR .z2 (stepR .z0 qr)) = true := by decide +revert

theorem step_mR2_86 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, .z3 :: Lt, .z0 :: .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL3, .z0 :: .z1 :: Lt, .z2 :: .z0 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_86 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z3 ql) (stepR .z0 (stepR .z1 qr)) = true → ok .mL3 (stepL .z0 (stepL .z1 ql)) (stepR .z2 (stepR .z0 qr)) = true := by decide +revert

theorem step_mR2_87 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, .z4 :: Lt, .z0 :: .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL3, .z0 :: .z2 :: Lt, .z2 :: .z0 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_87 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z4 ql) (stepR .z0 (stepR .z1 qr)) = true → ok .mL3 (stepL .z0 (stepL .z2 ql)) (stepR .z2 (stepR .z0 qr)) = true := by decide +revert

theorem step_mR2_88 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, .z0 :: Lt, .z0 :: .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL3, Lt, .z2 :: .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_88 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z0 ql) (stepR .z0 (stepR .z2 qr)) = true → ok .mL3 ql (stepR .z2 (stepR .z1 qr)) = true := by decide +revert

theorem step_mR2_89 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, .z0 :: Lt, .z0 :: .z3 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL3, Lt, .z2 :: .z2 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_89 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z0 ql) (stepR .z0 (stepR .z3 qr)) = true → ok .mL3 ql (stepR .z2 (stepR .z2 qr)) = true := by decide +revert

theorem step_mR2_90 (Lt : List ZTok) :
    ((evalCfg (.mR2, Lt, [.z1])) [target_tm]⊢⁺ evalCfg (.mL3, .z0 :: Lt, [])) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_90 (ql : Fin 23) :
    ok .mR2 ql (stepR .z1 0) = true → ok .mL3 (stepL .z0 ql) 0 = true := by decide +revert

theorem step_mR2_91 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, Lt, .z1 :: .z0 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL3, .z0 :: Lt, .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_91 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 ql (stepR .z1 (stepR .z0 qr)) = true → ok .mL3 (stepL .z0 ql) (stepR .z1 qr) = true := by decide +revert

theorem step_mR2_92 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, Lt, .z1 :: .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL3, .z0 :: Lt, .z2 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_92 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 ql (stepR .z1 (stepR .z1 qr)) = true → ok .mL3 (stepL .z0 ql) (stepR .z2 qr) = true := by decide +revert

theorem step_mR2_93 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, Lt, .z1 :: .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL3, .z0 :: Lt, .z3 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_93 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 ql (stepR .z1 (stepR .z2 qr)) = true → ok .mL3 (stepL .z0 ql) (stepR .z3 qr) = true := by decide +revert

theorem step_mR2_94 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, Lt, .z1 :: .z3 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL3, .z0 :: Lt, .z4 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_94 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 ql (stepR .z1 (stepR .z3 qr)) = true → ok .mL3 (stepL .z0 ql) (stepR .z4 qr) = true := by decide +revert

theorem step_mR2_95 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, .z0 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z1 :: Lt, .z0 :: .z0 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_95 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z0 ql) (stepR .z2 qr) = true → ok .mR2 (stepL .z1 ql) (stepR .z0 (stepR .z0 qr)) = true := by decide +revert

theorem step_mR2_96 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR2, .z0 :: Lt, .z3 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR2, .z1 :: Lt, .z0 :: .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR2_96 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z0 ql) (stepR .z3 qr) = true → ok .mR2 (stepL .z1 ql) (stepR .z0 (stepR .z1 qr)) = true := by decide +revert

theorem imp_mR2_97 :
    ok .mR2 0 0 = true → False := by decide

theorem imp_mR2_98 (ql : Fin 23) :
    ok .mR2 (stepL .z1 ql) 0 = true → False := by decide +revert

theorem imp_mR2_99 (ql : Fin 23) :
    ok .mR2 (stepL .z2 ql) 0 = true → False := by decide +revert

theorem imp_mR2_100 (ql : Fin 23) :
    ok .mR2 (stepL .z3 ql) 0 = true → False := by decide +revert

theorem imp_mR2_101 (ql : Fin 23) :
    ok .mR2 (stepL .z4 ql) 0 = true → False := by decide +revert

theorem imp_mR2_102 :
    ok .mR2 (stepL .z1 0) (stepR .z0 0) = true → False := by decide

theorem imp_mR2_103 (ql : Fin 23) :
    ok .mR2 (stepL .z1 (stepL .z0 ql)) (stepR .z0 0) = true → False := by decide +revert

theorem imp_mR2_104 (ql : Fin 23) :
    ok .mR2 (stepL .z1 (stepL .z4 ql)) (stepR .z0 0) = true → False := by decide +revert

theorem imp_mR2_105 (ql : Fin 23) :
    ok .mR2 (stepL .z2 ql) (stepR .z0 0) = true → False := by decide +revert

theorem imp_mR2_106 (ql : Fin 23) :
    ok .mR2 (stepL .z3 ql) (stepR .z0 0) = true → False := by decide +revert

theorem imp_mR2_107 (ql : Fin 23) :
    ok .mR2 (stepL .z4 ql) (stepR .z0 0) = true → False := by decide +revert

theorem imp_mR2_108 :
    ok .mR2 0 (stepR .z0 (stepR .z0 0)) = true → False := by decide

theorem imp_mR2_109 (ql : Fin 23) :
    ok .mR2 (stepL .z2 ql) (stepR .z0 (stepR .z0 0)) = true → False := by decide +revert

theorem imp_mR2_110 (ql : Fin 23) :
    ok .mR2 (stepL .z3 ql) (stepR .z0 (stepR .z0 0)) = true → False := by decide +revert

theorem imp_mR2_111 (ql : Fin 23) :
    ok .mR2 (stepL .z4 ql) (stepR .z0 (stepR .z0 0)) = true → False := by decide +revert

theorem imp_mR2_112 (qr : Fin 27) :
    ok .mR2 0 (stepR .z0 (stepR .z0 (stepR .z1 qr))) = true → False := by decide +revert

theorem imp_mR2_113 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z2 ql) (stepR .z0 (stepR .z0 (stepR .z1 qr))) = true → False := by decide +revert

theorem imp_mR2_114 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z3 ql) (stepR .z0 (stepR .z0 (stepR .z1 qr))) = true → False := by decide +revert

theorem imp_mR2_115 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z4 ql) (stepR .z0 (stepR .z0 (stepR .z1 qr))) = true → False := by decide +revert

theorem imp_mR2_116 (qr : Fin 27) :
    ok .mR2 0 (stepR .z0 (stepR .z0 (stepR .z2 qr))) = true → False := by decide +revert

theorem imp_mR2_117 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z2 ql) (stepR .z0 (stepR .z0 (stepR .z2 qr))) = true → False := by decide +revert

theorem imp_mR2_118 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z3 ql) (stepR .z0 (stepR .z0 (stepR .z2 qr))) = true → False := by decide +revert

theorem imp_mR2_119 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z4 ql) (stepR .z0 (stepR .z0 (stepR .z2 qr))) = true → False := by decide +revert

theorem imp_mR2_120 (qr : Fin 27) :
    ok .mR2 0 (stepR .z0 (stepR .z0 (stepR .z3 qr))) = true → False := by decide +revert

theorem imp_mR2_121 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z2 ql) (stepR .z0 (stepR .z0 (stepR .z3 qr))) = true → False := by decide +revert

theorem imp_mR2_122 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z3 ql) (stepR .z0 (stepR .z0 (stepR .z3 qr))) = true → False := by decide +revert

theorem imp_mR2_123 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z4 ql) (stepR .z0 (stepR .z0 (stepR .z3 qr))) = true → False := by decide +revert

theorem imp_mR2_124 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 ql (stepR .z0 (stepR .z0 (stepR .z4 qr))) = true → False := by decide +revert

theorem imp_mR2_125 (qr : Fin 27) :
    ok .mR2 (stepL .z1 0) (stepR .z0 (stepR .z1 qr)) = true → False := by decide +revert

theorem imp_mR2_126 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z1 (stepL .z0 ql)) (stepR .z0 (stepR .z1 qr)) = true → False := by decide +revert

theorem imp_mR2_127 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z1 (stepL .z2 ql)) (stepR .z0 (stepR .z1 qr)) = true → False := by decide +revert

theorem imp_mR2_128 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z1 (stepL .z3 ql)) (stepR .z0 (stepR .z1 qr)) = true → False := by decide +revert

theorem imp_mR2_129 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z1 (stepL .z4 ql)) (stepR .z0 (stepR .z1 qr)) = true → False := by decide +revert

theorem imp_mR2_130 (qr : Fin 27) :
    ok .mR2 0 (stepR .z0 (stepR .z2 qr)) = true → False := by decide +revert

theorem imp_mR2_131 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z1 ql) (stepR .z0 (stepR .z2 qr)) = true → False := by decide +revert

theorem imp_mR2_132 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z2 ql) (stepR .z0 (stepR .z2 qr)) = true → False := by decide +revert

theorem imp_mR2_133 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z3 ql) (stepR .z0 (stepR .z2 qr)) = true → False := by decide +revert

theorem imp_mR2_134 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z4 ql) (stepR .z0 (stepR .z2 qr)) = true → False := by decide +revert

theorem imp_mR2_135 (qr : Fin 27) :
    ok .mR2 0 (stepR .z0 (stepR .z3 qr)) = true → False := by decide +revert

theorem imp_mR2_136 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z1 ql) (stepR .z0 (stepR .z3 qr)) = true → False := by decide +revert

theorem imp_mR2_137 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z2 ql) (stepR .z0 (stepR .z3 qr)) = true → False := by decide +revert

theorem imp_mR2_138 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z3 ql) (stepR .z0 (stepR .z3 qr)) = true → False := by decide +revert

theorem imp_mR2_139 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z4 ql) (stepR .z0 (stepR .z3 qr)) = true → False := by decide +revert

theorem imp_mR2_140 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 ql (stepR .z0 (stepR .z4 qr)) = true → False := by decide +revert

theorem imp_mR2_141 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 ql (stepR .z1 (stepR .z4 qr)) = true → False := by decide +revert

theorem imp_mR2_142 (qr : Fin 27) :
    ok .mR2 0 (stepR .z2 qr) = true → False := by decide +revert

theorem imp_mR2_143 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z1 ql) (stepR .z2 qr) = true → False := by decide +revert

theorem imp_mR2_144 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z2 ql) (stepR .z2 qr) = true → False := by decide +revert

theorem imp_mR2_145 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z3 ql) (stepR .z2 qr) = true → False := by decide +revert

theorem imp_mR2_146 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z4 ql) (stepR .z2 qr) = true → False := by decide +revert

theorem imp_mR2_147 (qr : Fin 27) :
    ok .mR2 0 (stepR .z3 qr) = true → False := by decide +revert

theorem imp_mR2_148 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z1 ql) (stepR .z3 qr) = true → False := by decide +revert

theorem imp_mR2_149 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z2 ql) (stepR .z3 qr) = true → False := by decide +revert

theorem imp_mR2_150 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z3 ql) (stepR .z3 qr) = true → False := by decide +revert

theorem imp_mR2_151 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 (stepL .z4 ql) (stepR .z3 qr) = true → False := by decide +revert

theorem imp_mR2_152 (ql : Fin 23) (qr : Fin 27) :
    ok .mR2 ql (stepR .z4 qr) = true → False := by decide +revert

theorem sweep_mL3 (L R : List ZTok) (hv : ValidSeg (.mL3, L, R)) :
    ∃ cfg', ((evalCfg (.mL3, L, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction L generalizing R with
  | nil =>
    exact ⟨evalCfg (.mL3, [.z0], .z2 :: R), step_mL3_1 R, Or.inl ⟨(.mL3, [.z0], .z2 :: R), pres_mL3_1 (dfaR R) hv, rfl⟩⟩
  | cons l0 Lt ih =>
    cases l0 with
    | z0 =>
      rcases R with _ | ⟨t_R, Rt⟩
      · rcases Lt with _ | ⟨t_Lt, Ltt⟩
        · exact False.elim (imp_mL3_20 hv)
        · cases t_Lt with
          | z0 =>
            exact ⟨evalCfg (.mR2, .z0 :: .z1 :: Ltt, []), step_mL3_2 Ltt, Or.inl ⟨(.mR2, .z0 :: .z1 :: Ltt, []), pres_mL3_2 (dfaL Ltt) hv, rfl⟩⟩
          | z1 =>
            exact False.elim (imp_mL3_21 (dfaL Ltt) hv)
          | z2 =>
            exact False.elim (imp_mL3_22 (dfaL Ltt) hv)
          | z3 =>
            exact False.elim (imp_mL3_23 (dfaL Ltt) hv)
          | z4 =>
            exact False.elim (imp_mL3_24 (dfaL Ltt) hv)
      · cases t_R with
        | z0 =>
          exact False.elim (imp_mL3_25 (dfaL Lt) (dfaR Rt) hv)
        | z1 =>
          rcases Lt with _ | ⟨t_Lt, Ltt⟩
          · exact False.elim (imp_mL3_26 (dfaR Rt) hv)
          · cases t_Lt with
            | z0 =>
              exact ⟨evalCfg (.mR2, .z0 :: .z1 :: Ltt, .z0 :: Rt), step_mL3_3 Ltt Rt, Or.inl ⟨(.mR2, .z0 :: .z1 :: Ltt, .z0 :: Rt), pres_mL3_3 (dfaL Ltt) (dfaR Rt) hv, rfl⟩⟩
            | z1 =>
              exact False.elim (imp_mL3_27 (dfaL Ltt) (dfaR Rt) hv)
            | z2 =>
              exact False.elim (imp_mL3_28 (dfaL Ltt) (dfaR Rt) hv)
            | z3 =>
              exact False.elim (imp_mL3_29 (dfaL Ltt) (dfaR Rt) hv)
            | z4 =>
              exact False.elim (imp_mL3_30 (dfaL Ltt) (dfaR Rt) hv)
        | z2 =>
          rcases Lt with _ | ⟨t_Lt, Ltt⟩
          · exact ⟨evalCfg (.mR2, [.z0], .z1 :: Rt), step_mL3_4 Rt, Or.inl ⟨(.mR2, [.z0], .z1 :: Rt), pres_mL3_4 (dfaR Rt) hv, rfl⟩⟩
          · cases t_Lt with
            | z0 =>
              exact ⟨evalCfg (.mR2, .z0 :: .z1 :: Ltt, .z1 :: Rt), step_mL3_5 Ltt Rt, Or.inl ⟨(.mR2, .z0 :: .z1 :: Ltt, .z1 :: Rt), pres_mL3_5 (dfaL Ltt) (dfaR Rt) hv, rfl⟩⟩
            | z1 =>
              exact ⟨evalCfg (.mR2, .z0 :: .z2 :: Ltt, .z1 :: Rt), step_mL3_6 Ltt Rt, Or.inl ⟨(.mR2, .z0 :: .z2 :: Ltt, .z1 :: Rt), pres_mL3_6 (dfaL Ltt) (dfaR Rt) hv, rfl⟩⟩
            | z2 =>
              exact ⟨evalCfg (.mR2, .z0 :: .z3 :: Ltt, .z1 :: Rt), step_mL3_7 Ltt Rt, Or.inl ⟨(.mR2, .z0 :: .z3 :: Ltt, .z1 :: Rt), pres_mL3_7 (dfaL Ltt) (dfaR Rt) hv, rfl⟩⟩
            | z3 =>
              exact False.elim (imp_mL3_31 (dfaL Ltt) (dfaR Rt) hv)
            | z4 =>
              exact False.elim (imp_mL3_32 (dfaL Ltt) (dfaR Rt) hv)
        | z3 =>
          rcases Lt with _ | ⟨t_Lt, Ltt⟩
          · exact False.elim (imp_mL3_33 (dfaR Rt) hv)
          · cases t_Lt with
            | z0 =>
              exact ⟨evalCfg (.mR2, .z0 :: .z1 :: Ltt, .z2 :: Rt), step_mL3_8 Ltt Rt, Or.inl ⟨(.mR2, .z0 :: .z1 :: Ltt, .z2 :: Rt), pres_mL3_8 (dfaL Ltt) (dfaR Rt) hv, rfl⟩⟩
            | z1 =>
              exact False.elim (imp_mL3_34 (dfaL Ltt) (dfaR Rt) hv)
            | z2 =>
              exact False.elim (imp_mL3_35 (dfaL Ltt) (dfaR Rt) hv)
            | z3 =>
              exact False.elim (imp_mL3_36 (dfaL Ltt) (dfaR Rt) hv)
            | z4 =>
              exact False.elim (imp_mL3_37 (dfaL Ltt) (dfaR Rt) hv)
        | z4 =>
          rcases Lt with _ | ⟨t_Lt, Ltt⟩
          · exact False.elim (imp_mL3_38 (dfaR Rt) hv)
          · cases t_Lt with
            | z0 =>
              exact ⟨evalCfg (.mR2, .z0 :: .z1 :: Ltt, .z3 :: Rt), step_mL3_9 Ltt Rt, Or.inl ⟨(.mR2, .z0 :: .z1 :: Ltt, .z3 :: Rt), pres_mL3_9 (dfaL Ltt) (dfaR Rt) hv, rfl⟩⟩
            | z1 =>
              exact False.elim (imp_mL3_39 (dfaL Ltt) (dfaR Rt) hv)
            | z2 =>
              exact False.elim (imp_mL3_40 (dfaL Ltt) (dfaR Rt) hv)
            | z3 =>
              exact False.elim (imp_mL3_41 (dfaL Ltt) (dfaR Rt) hv)
            | z4 =>
              exact False.elim (imp_mL3_42 (dfaL Ltt) (dfaR Rt) hv)
    | z1 =>
      rcases Lt with _ | ⟨t_Lt, Ltt⟩
      · rcases R with _ | ⟨t_R, Rt⟩
        · exact False.elim (imp_mL3_43 hv)
        · cases t_R with
          | z0 =>
            exact False.elim (imp_mL3_44 (dfaR Rt) hv)
          | z1 =>
            exact False.elim (imp_mL3_45 (dfaR Rt) hv)
          | z2 =>
            exact ⟨evalCfg (.mL3, [], .z3 :: Rt), step_mL3_10 Rt, Or.inl ⟨(.mL3, [], .z3 :: Rt), pres_mL3_10 (dfaR Rt) hv, rfl⟩⟩
          | z3 =>
            exact False.elim (imp_mL3_46 (dfaR Rt) hv)
          | z4 =>
            exact False.elim (imp_mL3_47 (dfaR Rt) hv)
      · cases t_Lt with
        | z0 =>
          exact False.elim (imp_mL3_48 (dfaL Ltt) (dfaR R) hv)
        | z1 =>
          rcases R with _ | ⟨t_R, Rt⟩
          · exact False.elim (imp_mL3_49 (dfaL Ltt) hv)
          · cases t_R with
            | z0 =>
              exact False.elim (imp_mL3_50 (dfaL Ltt) (dfaR Rt) hv)
            | z1 =>
              exact False.elim (imp_mL3_51 (dfaL Ltt) (dfaR Rt) hv)
            | z2 =>
              exact ⟨evalCfg (.mL3, .z2 :: Ltt, .z3 :: Rt), step_mL3_11 Ltt Rt, Or.inl ⟨(.mL3, .z2 :: Ltt, .z3 :: Rt), pres_mL3_11 (dfaL Ltt) (dfaR Rt) hv, rfl⟩⟩
            | z3 =>
              exact False.elim (imp_mL3_52 (dfaL Ltt) (dfaR Rt) hv)
            | z4 =>
              exact False.elim (imp_mL3_53 (dfaL Ltt) (dfaR Rt) hv)
        | z2 =>
          rcases R with _ | ⟨t_R, Rt⟩
          · exact False.elim (imp_mL3_54 (dfaL Ltt) hv)
          · cases t_R with
            | z0 =>
              exact False.elim (imp_mL3_55 (dfaL Ltt) (dfaR Rt) hv)
            | z1 =>
              exact False.elim (imp_mL3_56 (dfaL Ltt) (dfaR Rt) hv)
            | z2 =>
              exact ⟨evalCfg (.mL3, .z3 :: Ltt, .z3 :: Rt), step_mL3_12 Ltt Rt, Or.inl ⟨(.mL3, .z3 :: Ltt, .z3 :: Rt), pres_mL3_12 (dfaL Ltt) (dfaR Rt) hv, rfl⟩⟩
            | z3 =>
              exact False.elim (imp_mL3_57 (dfaL Ltt) (dfaR Rt) hv)
            | z4 =>
              exact False.elim (imp_mL3_58 (dfaL Ltt) (dfaR Rt) hv)
        | z3 =>
          rcases R with _ | ⟨t_R, Rt⟩
          · exact False.elim (imp_mL3_59 (dfaL Ltt) hv)
          · cases t_R with
            | z0 =>
              exact False.elim (imp_mL3_60 (dfaL Ltt) (dfaR Rt) hv)
            | z1 =>
              exact False.elim (imp_mL3_61 (dfaL Ltt) (dfaR Rt) hv)
            | z2 =>
              exact ⟨evalCfg (.mL3, .z4 :: Ltt, .z3 :: Rt), step_mL3_13 Ltt Rt, Or.inl ⟨(.mL3, .z4 :: Ltt, .z3 :: Rt), pres_mL3_13 (dfaL Ltt) (dfaR Rt) hv, rfl⟩⟩
            | z3 =>
              exact False.elim (imp_mL3_62 (dfaL Ltt) (dfaR Rt) hv)
            | z4 =>
              exact False.elim (imp_mL3_63 (dfaL Ltt) (dfaR Rt) hv)
        | z4 =>
          exact False.elim (imp_mL3_64 (dfaL Ltt) (dfaR R) hv)
    | z2 =>
      have hnext : ValidSeg (.mL3, Lt, .z2 :: R) := pres_mL3_14 (dfaL Lt) (dfaR R) hv
      rcases ih (.z2 :: R) hnext with ⟨cfg', hp, hpost⟩
      exact ⟨cfg', ReachesPlus.trans (step_mL3_14 Lt R) hp, hpost⟩
    | z3 =>
      rcases Lt with _ | ⟨t_Lt, Ltt⟩
      · exact ⟨evalCfg (.mR2, [], .z0 :: .z1 :: R), step_mL3_15 R, Or.inl ⟨(.mR2, [], .z0 :: .z1 :: R), pres_mL3_15 (dfaR R) hv, rfl⟩⟩
      · cases t_Lt with
        | z0 =>
          exact False.elim (imp_mL3_65 (dfaL Ltt) (dfaR R) hv)
        | z1 =>
          exact ⟨evalCfg (.mR2, .z2 :: Ltt, .z0 :: .z1 :: R), step_mL3_16 Ltt R, Or.inl ⟨(.mR2, .z2 :: Ltt, .z0 :: .z1 :: R), pres_mL3_16 (dfaL Ltt) (dfaR R) hv, rfl⟩⟩
        | z2 =>
          exact ⟨evalCfg (.mR2, .z3 :: Ltt, .z0 :: .z1 :: R), step_mL3_17 Ltt R, Or.inl ⟨(.mR2, .z3 :: Ltt, .z0 :: .z1 :: R), pres_mL3_17 (dfaL Ltt) (dfaR R) hv, rfl⟩⟩
        | z3 =>
          exact ⟨evalCfg (.mR2, .z4 :: Ltt, .z0 :: .z1 :: R), step_mL3_18 Ltt R, Or.inl ⟨(.mR2, .z4 :: Ltt, .z0 :: .z1 :: R), pres_mL3_18 (dfaL Ltt) (dfaR R) hv, rfl⟩⟩
        | z4 =>
          exact False.elim (imp_mL3_66 (dfaL Ltt) (dfaR R) hv)
    | z4 =>
      exact ⟨evalCfg (.mL3, .z0 :: .z0 :: Lt, .z2 :: R), step_mL3_19 Lt R, Or.inl ⟨(.mL3, .z0 :: .z0 :: Lt, .z2 :: R), pres_mL3_19 (dfaL Lt) (dfaR R) hv, rfl⟩⟩

theorem step_mode_mR2 (L R : List ZTok) (hv : ValidSeg (.mR2, L, R)) :
    ∃ cfg', ((evalCfg (.mR2, L, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨t_R, Rt⟩
  · rcases L with _ | ⟨t_L, Lt⟩
    · exact False.elim (imp_mR2_97 hv)
    · cases t_L with
      | z0 =>
        exact ⟨evalCfg (.mR2, .z1 :: Lt, [.z0]), step_mR2_67 Lt, Or.inl ⟨(.mR2, .z1 :: Lt, [.z0]), pres_mR2_67 (dfaL Lt) hv, rfl⟩⟩
      | z1 =>
        exact False.elim (imp_mR2_98 (dfaL Lt) hv)
      | z2 =>
        exact False.elim (imp_mR2_99 (dfaL Lt) hv)
      | z3 =>
        exact False.elim (imp_mR2_100 (dfaL Lt) hv)
      | z4 =>
        exact False.elim (imp_mR2_101 (dfaL Lt) hv)
  · cases t_R with
    | z0 =>
      rcases Rt with _ | ⟨t_Rt, Rtt⟩
      · rcases L with _ | ⟨t_L, Lt⟩
        · exact ⟨evalCfg (.mL3, [.z0], [.z2]), step_mR2_68, Or.inl ⟨(.mL3, [.z0], [.z2]), pres_mR2_68 hv, rfl⟩⟩
        · cases t_L with
          | z0 =>
            exact ⟨evalCfg (.mL3, Lt, [.z2]), step_mR2_69 Lt, Or.inl ⟨(.mL3, Lt, [.z2]), pres_mR2_69 (dfaL Lt) hv, rfl⟩⟩
          | z1 =>
            rcases Lt with _ | ⟨t_Lt, Ltt⟩
            · exact False.elim (imp_mR2_102 hv)
            · cases t_Lt with
              | z0 =>
                exact False.elim (imp_mR2_103 (dfaL Ltt) hv)
              | z1 =>
                exact ⟨evalCfg (.mR2, .z2 :: Ltt, [.z0, .z1]), step_mR2_70 Ltt, Or.inl ⟨(.mR2, .z2 :: Ltt, [.z0, .z1]), pres_mR2_70 (dfaL Ltt) hv, rfl⟩⟩
              | z2 =>
                exact ⟨evalCfg (.mR2, .z3 :: Ltt, [.z0, .z1]), step_mR2_71 Ltt, Or.inl ⟨(.mR2, .z3 :: Ltt, [.z0, .z1]), pres_mR2_71 (dfaL Ltt) hv, rfl⟩⟩
              | z3 =>
                exact ⟨evalCfg (.mR2, .z4 :: Ltt, [.z0, .z1]), step_mR2_72 Ltt, Or.inl ⟨(.mR2, .z4 :: Ltt, [.z0, .z1]), pres_mR2_72 (dfaL Ltt) hv, rfl⟩⟩
              | z4 =>
                exact False.elim (imp_mR2_104 (dfaL Ltt) hv)
          | z2 =>
            exact False.elim (imp_mR2_105 (dfaL Lt) hv)
          | z3 =>
            exact False.elim (imp_mR2_106 (dfaL Lt) hv)
          | z4 =>
            exact False.elim (imp_mR2_107 (dfaL Lt) hv)
      · cases t_Rt with
        | z0 =>
          rcases Rtt with _ | ⟨t_Rtt, Rttt⟩
          · rcases L with _ | ⟨t_L, Lt⟩
            · exact False.elim (imp_mR2_108 hv)
            · cases t_L with
              | z0 =>
                exact ⟨evalCfg (.mR2, .z0 :: .z2 :: Lt, []), step_mR2_73 Lt, Or.inl ⟨(.mR2, .z0 :: .z2 :: Lt, []), pres_mR2_73 (dfaL Lt) hv, rfl⟩⟩
              | z1 =>
                exact ⟨evalCfg (.mR2, .z0 :: .z3 :: Lt, []), step_mR2_74 Lt, Or.inl ⟨(.mR2, .z0 :: .z3 :: Lt, []), pres_mR2_74 (dfaL Lt) hv, rfl⟩⟩
              | z2 =>
                exact False.elim (imp_mR2_109 (dfaL Lt) hv)
              | z3 =>
                exact False.elim (imp_mR2_110 (dfaL Lt) hv)
              | z4 =>
                exact False.elim (imp_mR2_111 (dfaL Lt) hv)
          · cases t_Rtt with
            | z0 =>
              rcases halt_mR2_75 L Rttt with ⟨cfg', hp, hn⟩
              exact ⟨cfg', hp, Or.inr hn⟩
            | z1 =>
              rcases L with _ | ⟨t_L, Lt⟩
              · exact False.elim (imp_mR2_112 (dfaR Rttt) hv)
              · cases t_L with
                | z0 =>
                  exact ⟨evalCfg (.mR2, .z0 :: .z2 :: Lt, .z0 :: Rttt), step_mR2_76 Lt Rttt, Or.inl ⟨(.mR2, .z0 :: .z2 :: Lt, .z0 :: Rttt), pres_mR2_76 (dfaL Lt) (dfaR Rttt) hv, rfl⟩⟩
                | z1 =>
                  exact ⟨evalCfg (.mR2, .z0 :: .z3 :: Lt, .z0 :: Rttt), step_mR2_77 Lt Rttt, Or.inl ⟨(.mR2, .z0 :: .z3 :: Lt, .z0 :: Rttt), pres_mR2_77 (dfaL Lt) (dfaR Rttt) hv, rfl⟩⟩
                | z2 =>
                  exact False.elim (imp_mR2_113 (dfaL Lt) (dfaR Rttt) hv)
                | z3 =>
                  exact False.elim (imp_mR2_114 (dfaL Lt) (dfaR Rttt) hv)
                | z4 =>
                  exact False.elim (imp_mR2_115 (dfaL Lt) (dfaR Rttt) hv)
            | z2 =>
              rcases L with _ | ⟨t_L, Lt⟩
              · exact False.elim (imp_mR2_116 (dfaR Rttt) hv)
              · cases t_L with
                | z0 =>
                  exact ⟨evalCfg (.mR2, .z0 :: .z2 :: Lt, .z1 :: Rttt), step_mR2_78 Lt Rttt, Or.inl ⟨(.mR2, .z0 :: .z2 :: Lt, .z1 :: Rttt), pres_mR2_78 (dfaL Lt) (dfaR Rttt) hv, rfl⟩⟩
                | z1 =>
                  exact ⟨evalCfg (.mR2, .z0 :: .z3 :: Lt, .z1 :: Rttt), step_mR2_79 Lt Rttt, Or.inl ⟨(.mR2, .z0 :: .z3 :: Lt, .z1 :: Rttt), pres_mR2_79 (dfaL Lt) (dfaR Rttt) hv, rfl⟩⟩
                | z2 =>
                  exact False.elim (imp_mR2_117 (dfaL Lt) (dfaR Rttt) hv)
                | z3 =>
                  exact False.elim (imp_mR2_118 (dfaL Lt) (dfaR Rttt) hv)
                | z4 =>
                  exact False.elim (imp_mR2_119 (dfaL Lt) (dfaR Rttt) hv)
            | z3 =>
              rcases L with _ | ⟨t_L, Lt⟩
              · exact False.elim (imp_mR2_120 (dfaR Rttt) hv)
              · cases t_L with
                | z0 =>
                  exact ⟨evalCfg (.mR2, .z0 :: .z2 :: Lt, .z2 :: Rttt), step_mR2_80 Lt Rttt, Or.inl ⟨(.mR2, .z0 :: .z2 :: Lt, .z2 :: Rttt), pres_mR2_80 (dfaL Lt) (dfaR Rttt) hv, rfl⟩⟩
                | z1 =>
                  exact ⟨evalCfg (.mR2, .z0 :: .z3 :: Lt, .z2 :: Rttt), step_mR2_81 Lt Rttt, Or.inl ⟨(.mR2, .z0 :: .z3 :: Lt, .z2 :: Rttt), pres_mR2_81 (dfaL Lt) (dfaR Rttt) hv, rfl⟩⟩
                | z2 =>
                  exact False.elim (imp_mR2_121 (dfaL Lt) (dfaR Rttt) hv)
                | z3 =>
                  exact False.elim (imp_mR2_122 (dfaL Lt) (dfaR Rttt) hv)
                | z4 =>
                  exact False.elim (imp_mR2_123 (dfaL Lt) (dfaR Rttt) hv)
            | z4 =>
              exact False.elim (imp_mR2_124 (dfaL L) (dfaR Rttt) hv)
        | z1 =>
          rcases L with _ | ⟨t_L, Lt⟩
          · exact ⟨evalCfg (.mL3, [.z0], .z2 :: .z0 :: Rtt), step_mR2_82 Rtt, Or.inl ⟨(.mL3, [.z0], .z2 :: .z0 :: Rtt), pres_mR2_82 (dfaR Rtt) hv, rfl⟩⟩
          · cases t_L with
            | z0 =>
              exact ⟨evalCfg (.mL3, Lt, .z2 :: .z0 :: Rtt), step_mR2_83 Lt Rtt, Or.inl ⟨(.mL3, Lt, .z2 :: .z0 :: Rtt), pres_mR2_83 (dfaL Lt) (dfaR Rtt) hv, rfl⟩⟩
            | z1 =>
              rcases Lt with _ | ⟨t_Lt, Ltt⟩
              · exact False.elim (imp_mR2_125 (dfaR Rtt) hv)
              · cases t_Lt with
                | z0 =>
                  exact False.elim (imp_mR2_126 (dfaL Ltt) (dfaR Rtt) hv)
                | z1 =>
                  exact ⟨evalCfg (.mR2, .z2 :: Ltt, .z0 :: .z1 :: .z0 :: Rtt), step_mR2_84 Ltt Rtt, Or.inl ⟨(.mR2, .z2 :: Ltt, .z0 :: .z1 :: .z0 :: Rtt), pres_mR2_84 (dfaL Ltt) (dfaR Rtt) hv, rfl⟩⟩
                | z2 =>
                  exact False.elim (imp_mR2_127 (dfaL Ltt) (dfaR Rtt) hv)
                | z3 =>
                  exact False.elim (imp_mR2_128 (dfaL Ltt) (dfaR Rtt) hv)
                | z4 =>
                  exact False.elim (imp_mR2_129 (dfaL Ltt) (dfaR Rtt) hv)
            | z2 =>
              exact ⟨evalCfg (.mL3, .z0 :: .z0 :: Lt, .z2 :: .z0 :: Rtt), step_mR2_85 Lt Rtt, Or.inl ⟨(.mL3, .z0 :: .z0 :: Lt, .z2 :: .z0 :: Rtt), pres_mR2_85 (dfaL Lt) (dfaR Rtt) hv, rfl⟩⟩
            | z3 =>
              exact ⟨evalCfg (.mL3, .z0 :: .z1 :: Lt, .z2 :: .z0 :: Rtt), step_mR2_86 Lt Rtt, Or.inl ⟨(.mL3, .z0 :: .z1 :: Lt, .z2 :: .z0 :: Rtt), pres_mR2_86 (dfaL Lt) (dfaR Rtt) hv, rfl⟩⟩
            | z4 =>
              exact ⟨evalCfg (.mL3, .z0 :: .z2 :: Lt, .z2 :: .z0 :: Rtt), step_mR2_87 Lt Rtt, Or.inl ⟨(.mL3, .z0 :: .z2 :: Lt, .z2 :: .z0 :: Rtt), pres_mR2_87 (dfaL Lt) (dfaR Rtt) hv, rfl⟩⟩
        | z2 =>
          rcases L with _ | ⟨t_L, Lt⟩
          · exact False.elim (imp_mR2_130 (dfaR Rtt) hv)
          · cases t_L with
            | z0 =>
              exact ⟨evalCfg (.mL3, Lt, .z2 :: .z1 :: Rtt), step_mR2_88 Lt Rtt, Or.inl ⟨(.mL3, Lt, .z2 :: .z1 :: Rtt), pres_mR2_88 (dfaL Lt) (dfaR Rtt) hv, rfl⟩⟩
            | z1 =>
              exact False.elim (imp_mR2_131 (dfaL Lt) (dfaR Rtt) hv)
            | z2 =>
              exact False.elim (imp_mR2_132 (dfaL Lt) (dfaR Rtt) hv)
            | z3 =>
              exact False.elim (imp_mR2_133 (dfaL Lt) (dfaR Rtt) hv)
            | z4 =>
              exact False.elim (imp_mR2_134 (dfaL Lt) (dfaR Rtt) hv)
        | z3 =>
          rcases L with _ | ⟨t_L, Lt⟩
          · exact False.elim (imp_mR2_135 (dfaR Rtt) hv)
          · cases t_L with
            | z0 =>
              exact ⟨evalCfg (.mL3, Lt, .z2 :: .z2 :: Rtt), step_mR2_89 Lt Rtt, Or.inl ⟨(.mL3, Lt, .z2 :: .z2 :: Rtt), pres_mR2_89 (dfaL Lt) (dfaR Rtt) hv, rfl⟩⟩
            | z1 =>
              exact False.elim (imp_mR2_136 (dfaL Lt) (dfaR Rtt) hv)
            | z2 =>
              exact False.elim (imp_mR2_137 (dfaL Lt) (dfaR Rtt) hv)
            | z3 =>
              exact False.elim (imp_mR2_138 (dfaL Lt) (dfaR Rtt) hv)
            | z4 =>
              exact False.elim (imp_mR2_139 (dfaL Lt) (dfaR Rtt) hv)
        | z4 =>
          exact False.elim (imp_mR2_140 (dfaL L) (dfaR Rtt) hv)
    | z1 =>
      rcases Rt with _ | ⟨t_Rt, Rtt⟩
      · exact ⟨evalCfg (.mL3, .z0 :: L, []), step_mR2_90 L, Or.inl ⟨(.mL3, .z0 :: L, []), pres_mR2_90 (dfaL L) hv, rfl⟩⟩
      · cases t_Rt with
        | z0 =>
          exact ⟨evalCfg (.mL3, .z0 :: L, .z1 :: Rtt), step_mR2_91 L Rtt, Or.inl ⟨(.mL3, .z0 :: L, .z1 :: Rtt), pres_mR2_91 (dfaL L) (dfaR Rtt) hv, rfl⟩⟩
        | z1 =>
          exact ⟨evalCfg (.mL3, .z0 :: L, .z2 :: Rtt), step_mR2_92 L Rtt, Or.inl ⟨(.mL3, .z0 :: L, .z2 :: Rtt), pres_mR2_92 (dfaL L) (dfaR Rtt) hv, rfl⟩⟩
        | z2 =>
          exact ⟨evalCfg (.mL3, .z0 :: L, .z3 :: Rtt), step_mR2_93 L Rtt, Or.inl ⟨(.mL3, .z0 :: L, .z3 :: Rtt), pres_mR2_93 (dfaL L) (dfaR Rtt) hv, rfl⟩⟩
        | z3 =>
          exact ⟨evalCfg (.mL3, .z0 :: L, .z4 :: Rtt), step_mR2_94 L Rtt, Or.inl ⟨(.mL3, .z0 :: L, .z4 :: Rtt), pres_mR2_94 (dfaL L) (dfaR Rtt) hv, rfl⟩⟩
        | z4 =>
          exact False.elim (imp_mR2_141 (dfaL L) (dfaR Rtt) hv)
    | z2 =>
      rcases L with _ | ⟨t_L, Lt⟩
      · exact False.elim (imp_mR2_142 (dfaR Rt) hv)
      · cases t_L with
        | z0 =>
          exact ⟨evalCfg (.mR2, .z1 :: Lt, .z0 :: .z0 :: Rt), step_mR2_95 Lt Rt, Or.inl ⟨(.mR2, .z1 :: Lt, .z0 :: .z0 :: Rt), pres_mR2_95 (dfaL Lt) (dfaR Rt) hv, rfl⟩⟩
        | z1 =>
          exact False.elim (imp_mR2_143 (dfaL Lt) (dfaR Rt) hv)
        | z2 =>
          exact False.elim (imp_mR2_144 (dfaL Lt) (dfaR Rt) hv)
        | z3 =>
          exact False.elim (imp_mR2_145 (dfaL Lt) (dfaR Rt) hv)
        | z4 =>
          exact False.elim (imp_mR2_146 (dfaL Lt) (dfaR Rt) hv)
    | z3 =>
      rcases L with _ | ⟨t_L, Lt⟩
      · exact False.elim (imp_mR2_147 (dfaR Rt) hv)
      · cases t_L with
        | z0 =>
          exact ⟨evalCfg (.mR2, .z1 :: Lt, .z0 :: .z1 :: Rt), step_mR2_96 Lt Rt, Or.inl ⟨(.mR2, .z1 :: Lt, .z0 :: .z1 :: Rt), pres_mR2_96 (dfaL Lt) (dfaR Rt) hv, rfl⟩⟩
        | z1 =>
          exact False.elim (imp_mR2_148 (dfaL Lt) (dfaR Rt) hv)
        | z2 =>
          exact False.elim (imp_mR2_149 (dfaL Lt) (dfaR Rt) hv)
        | z3 =>
          exact False.elim (imp_mR2_150 (dfaL Lt) (dfaR Rt) hv)
        | z4 =>
          exact False.elim (imp_mR2_151 (dfaL Lt) (dfaR Rt) hv)
    | z4 =>
      exact False.elim (imp_mR2_152 (dfaL L) (dfaR Rt) hv)

theorem segmented_step_sound (m : SegMode) (L R : List ZTok) (hv : ValidSeg (m, L, R)) :
    ∃ cfg', ((evalCfg (m, L, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mL3 => exact sweep_mL3 L R hv
  | mR2 => exact step_mode_mR2 L R hv

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2 hv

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
    ⟨[.mL3, .mR2], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RCHHH
