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
public import BusyBeaver.Calculi.ProofKit

/-!
# Busy Beaver Machine `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.ProofKit`
and defines `target_tm` for `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RF_1LC0LA_HHH0LD_1LE1RB_0RA0LB_1RE0RE

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 2, 0 => none
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 1, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 4, Stmt.write 0 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 800000
set_option maxRecDepth 20000

open BusyBeaver BusyBeaver.ProofKit

inductive SegMode where
  | mR5
  | mL0
  | mL1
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

def stepL (t : ZTok) (q : Fin 20) : Fin 20 :=
  match t with
  | .z0 => if q.val < 10 then
      if q.val < 5 then
        if q.val < 2 then if q.val < 1 then 1 else 2 else 19
      else
        if q.val < 7 then 3 else if q.val < 8 then 3 else 4
    else
      if q.val < 15 then
        if q.val < 12 then 5 else if q.val < 13 then 5 else if q.val < 14 then 6 else 7
      else
        if q.val < 17 then
          if q.val < 16 then 7 else 8
        else
          if q.val < 18 then 9 else if q.val < 19 then 9 else 19
  | .z1 => if q.val < 10 then
      if q.val < 5 then
        if q.val < 2 then if q.val < 1 then 19 else 10 else 19
      else
        if q.val < 7 then 11 else if q.val < 8 then 11 else 12
    else
      if q.val < 15 then
        if q.val < 12 then 13 else if q.val < 13 then 13 else 19
      else
        if q.val < 17 then
          if q.val < 16 then 19 else 14
        else
          if q.val < 18 then 15 else if q.val < 19 then 15 else 19
  | .z2 => if q.val < 10 then
      19
    else
      if q.val < 15 then
        if q.val < 12 then 16 else if q.val < 13 then 16 else 19
      else
        if q.val < 17 then
          if q.val < 16 then 19 else 17
        else
          if q.val < 18 then 18 else if q.val < 19 then 18 else 19
  | .z3 => 19
  | .z4 => 19

def dfaL : List ZTok → Fin 20
  | [] => 0
  | t :: ts => stepL t (dfaL ts)

def stepR (t : ZTok) (q : Fin 35) : Fin 35 :=
  match t with
  | .z0 => if q.val < 17 then
      if q.val < 8 then
        if q.val < 4 then
          34
        else
          if q.val < 6 then if q.val < 5 then 1 else 34 else if q.val < 7 then 2 else 3
      else
        if q.val < 12 then
          if q.val < 10 then if q.val < 9 then 3 else 4 else 4
        else
          if q.val < 14 then if q.val < 13 then 4 else 5 else 34
    else
      34
  | .z1 => if q.val < 17 then
      if q.val < 8 then
        if q.val < 4 then
          if q.val < 2 then if q.val < 1 then 6 else 7 else 8
        else
          if q.val < 6 then 8 else if q.val < 7 then 9 else 10
      else
        if q.val < 12 then
          if q.val < 10 then if q.val < 9 then 10 else 11 else 11
        else
          if q.val < 14 then if q.val < 13 then 11 else 12 else 34
    else
      if q.val < 26 then if q.val < 21 then 13 else 34 else 34
  | .z2 => if q.val < 17 then
      if q.val < 8 then
        if q.val < 4 then
          if q.val < 2 then if q.val < 1 then 14 else 15 else 16
        else
          if q.val < 6 then 16 else if q.val < 7 then 17 else 18
      else
        if q.val < 12 then
          if q.val < 10 then if q.val < 9 then 18 else 19 else 19
        else
          if q.val < 14 then if q.val < 13 then 19 else 20 else 34
    else
      if q.val < 26 then if q.val < 21 then 21 else 34 else 34
  | .z3 => if q.val < 17 then
      if q.val < 8 then
        if q.val < 4 then
          if q.val < 2 then if q.val < 1 then 22 else 23 else 24
        else
          if q.val < 6 then 24 else if q.val < 7 then 25 else 26
      else
        if q.val < 12 then
          if q.val < 10 then if q.val < 9 then 26 else 27 else 27
        else
          if q.val < 14 then if q.val < 13 then 27 else 28 else 34
    else
      if q.val < 26 then if q.val < 21 then 29 else 34 else 34
  | .z4 => if q.val < 17 then
      if q.val < 8 then
        if q.val < 4 then
          34
        else
          if q.val < 6 then 34 else if q.val < 7 then 30 else 31
      else
        if q.val < 12 then
          if q.val < 10 then if q.val < 9 then 31 else 32 else 32
        else
          if q.val < 14 then if q.val < 13 then 32 else 33 else 34
    else
      34

def dfaR : List ZTok → Fin 35
  | [] => 0
  | t :: ts => stepR t (dfaR ts)

def ok (m : SegMode) (ql : Fin 20) (qr : Fin 35) : Bool :=
  match m with
  | .mR5 =>
    if ql.val < 10 then
      if ql.val < 5 then
        if ql.val < 2 then
          if ql.val < 1 then
            false
          else
            if qr.val < 17 then
        if qr.val < 8 then
          if qr.val < 4 then
            if qr.val < 2 then if qr.val < 1 then true else false else false
          else
            if qr.val < 6 then false else true
        else
          if qr.val < 12 then
            if qr.val < 10 then
              if qr.val < 9 then true else false
            else
              if qr.val < 11 then false else true
          else
            if qr.val < 14 then
              false
            else
              if qr.val < 15 then false else if qr.val < 16 then false else true
      else
        if qr.val < 26 then
          if qr.val < 21 then
            true
          else
            if qr.val < 23 then
              false
            else
              if qr.val < 24 then false else if qr.val < 25 then false else true
        else
          if qr.val < 30 then
            if qr.val < 28 then true else if qr.val < 29 then true else false
          else
            false
        else
          false
      else
        if ql.val < 7 then
          if ql.val < 6 then
            if qr.val < 17 then
        true
      else
        if qr.val < 26 then
          true
        else
          if qr.val < 30 then
            true
          else
            if qr.val < 32 then
              true
            else
              if qr.val < 33 then true else if qr.val < 34 then true else false
          else
            if qr.val < 17 then
        if qr.val < 8 then
          if qr.val < 4 then
            if qr.val < 2 then if qr.val < 1 then true else false else false
          else
            if qr.val < 6 then false else if qr.val < 7 then false else true
        else
          if qr.val < 12 then
            if qr.val < 10 then if qr.val < 9 then true else false else false
          else
            if qr.val < 14 then
              if qr.val < 13 then false else true
            else
              if qr.val < 15 then false else if qr.val < 16 then false else true
      else
        if qr.val < 26 then
          if qr.val < 21 then
            true
          else
            if qr.val < 23 then if qr.val < 22 then false else true else true
        else
          if qr.val < 30 then
            true
          else
            if qr.val < 32 then
              true
            else
              if qr.val < 33 then true else if qr.val < 34 then true else false
        else
          if ql.val < 8 then
            if qr.val < 17 then
        if qr.val < 8 then
          if qr.val < 4 then
            if qr.val < 2 then if qr.val < 1 then true else false else false
          else
            if qr.val < 6 then false else if qr.val < 7 then false else true
        else
          if qr.val < 12 then
            if qr.val < 10 then if qr.val < 9 then true else false else false
          else
            if qr.val < 14 then
              if qr.val < 13 then false else true
            else
              if qr.val < 15 then false else if qr.val < 16 then false else true
      else
        if qr.val < 26 then
          if qr.val < 21 then
            true
          else
            if qr.val < 23 then if qr.val < 22 then false else true else true
        else
          if qr.val < 30 then
            true
          else
            if qr.val < 32 then
              true
            else
              if qr.val < 33 then true else if qr.val < 34 then true else false
          else
            if qr.val < 17 then
        if qr.val < 8 then
          true
        else
          if qr.val < 12 then
            true
          else
            if qr.val < 14 then
              true
            else
              if qr.val < 15 then false else if qr.val < 16 then false else true
      else
        if qr.val < 26 then
          if qr.val < 21 then
            true
          else
            if qr.val < 23 then if qr.val < 22 then false else true else true
        else
          if qr.val < 30 then
            true
          else
            if qr.val < 32 then
              true
            else
              if qr.val < 33 then true else if qr.val < 34 then true else false
    else
      false
  | .mL0 =>
    if ql.val < 10 then
      if ql.val < 5 then
        if ql.val < 2 then
          if ql.val < 1 then
            if qr.val < 17 then
        false
      else
        if qr.val < 26 then
          if qr.val < 21 then
            if qr.val < 19 then true else if qr.val < 20 then false else true
          else
            false
        else
          false
          else
            if qr.val < 17 then
        if qr.val < 8 then
          if qr.val < 4 then
            if qr.val < 2 then if qr.val < 1 then true else false else false
          else
            false
        else
          if qr.val < 12 then
            false
          else
            if qr.val < 14 then
              false
            else
              if qr.val < 15 then false else if qr.val < 16 then false else true
      else
        if qr.val < 26 then
          if qr.val < 21 then
            true
          else
            if qr.val < 23 then
              false
            else
              if qr.val < 24 then false else if qr.val < 25 then false else true
        else
          if qr.val < 30 then
            if qr.val < 28 then true else if qr.val < 29 then true else false
          else
            false
        else
          false
      else
        if ql.val < 7 then
          if ql.val < 6 then
            if qr.val < 17 then
        if qr.val < 8 then
          if qr.val < 4 then
            if qr.val < 2 then if qr.val < 1 then true else false else false
          else
            false
        else
          if qr.val < 12 then
            true
          else
            if qr.val < 14 then if qr.val < 13 then true else false else true
      else
        if qr.val < 26 then
          true
        else
          if qr.val < 30 then
            true
          else
            if qr.val < 32 then
              true
            else
              if qr.val < 33 then true else if qr.val < 34 then true else false
          else
            if qr.val < 17 then
        if qr.val < 8 then
          if qr.val < 4 then
            if qr.val < 2 then if qr.val < 1 then true else false else false
          else
            false
        else
          if qr.val < 12 then
            false
          else
            if qr.val < 14 then
              false
            else
              if qr.val < 15 then false else if qr.val < 16 then false else true
      else
        if qr.val < 26 then
          if qr.val < 21 then
            true
          else
            if qr.val < 23 then if qr.val < 22 then false else true else true
        else
          if qr.val < 30 then
            true
          else
            if qr.val < 32 then
              true
            else
              if qr.val < 33 then true else if qr.val < 34 then true else false
        else
          if qr.val < 17 then
        if qr.val < 8 then
          if qr.val < 4 then
            if qr.val < 2 then if qr.val < 1 then true else false else false
          else
            false
        else
          if qr.val < 12 then
            false
          else
            if qr.val < 14 then
              false
            else
              if qr.val < 15 then false else if qr.val < 16 then false else true
      else
        if qr.val < 26 then
          if qr.val < 21 then
            true
          else
            if qr.val < 23 then if qr.val < 22 then false else true else true
        else
          if qr.val < 30 then
            true
          else
            if qr.val < 32 then
              true
            else
              if qr.val < 33 then true else if qr.val < 34 then true else false
    else
      if ql.val < 15 then
        if qr.val < 17 then
        false
      else
        if qr.val < 26 then
          if qr.val < 21 then
            if qr.val < 19 then true else if qr.val < 20 then false else true
          else
            false
        else
          false
      else
        if ql.val < 17 then
          if qr.val < 17 then
        false
      else
        if qr.val < 26 then
          if qr.val < 21 then
            if qr.val < 19 then true else if qr.val < 20 then false else true
          else
            false
        else
          false
        else
          if ql.val < 18 then
            if qr.val < 17 then
        false
      else
        if qr.val < 26 then
          if qr.val < 21 then
            if qr.val < 19 then true else if qr.val < 20 then false else true
          else
            false
        else
          false
          else
            if ql.val < 19 then
              if qr.val < 17 then
        false
      else
        if qr.val < 26 then
          if qr.val < 21 then
            if qr.val < 19 then true else if qr.val < 20 then false else true
          else
            false
        else
          false
            else
              false
  | .mL1 =>
    if ql.val < 10 then
      if ql.val < 5 then
        if ql.val < 2 then
          if ql.val < 1 then
            false
          else
            if qr.val < 17 then
        if qr.val < 8 then
          false
        else
          if qr.val < 12 then
            if qr.val < 10 then
              if qr.val < 9 then false else true
            else
              if qr.val < 11 then true else false
          else
            if qr.val < 14 then if qr.val < 13 then true else false else false
      else
        false
        else
          if ql.val < 3 then
            if qr.val < 17 then
        if qr.val < 8 then
          if qr.val < 4 then
            if qr.val < 2 then if qr.val < 1 then true else false else false
          else
            false
        else
          if qr.val < 12 then
            true
          else
            if qr.val < 14 then if qr.val < 13 then true else false else false
      else
        if qr.val < 26 then if qr.val < 21 then true else false else false
          else
            if qr.val < 17 then
        if qr.val < 8 then
          if qr.val < 4 then
            if qr.val < 2 then if qr.val < 1 then true else false else false
          else
            false
        else
          if qr.val < 12 then
            true
          else
            if qr.val < 14 then if qr.val < 13 then true else false else true
      else
        if qr.val < 26 then
          if qr.val < 21 then
            true
          else
            if qr.val < 23 then
              if qr.val < 22 then true else false
            else
              if qr.val < 24 then false else if qr.val < 25 then false else true
        else
          if qr.val < 30 then
            if qr.val < 28 then true else if qr.val < 29 then true else false
          else
            false
      else
        if qr.val < 17 then
        if qr.val < 8 then
          false
        else
          if qr.val < 12 then
            if qr.val < 10 then
              if qr.val < 9 then false else true
            else
              if qr.val < 11 then true else false
          else
            if qr.val < 14 then if qr.val < 13 then true else false else false
      else
        false
    else
      if ql.val < 15 then
        if ql.val < 12 then
          if qr.val < 17 then
        if qr.val < 8 then
          false
        else
          if qr.val < 12 then if qr.val < 10 then false else true else false
      else
        false
        else
          if ql.val < 13 then
            if qr.val < 17 then
        if qr.val < 8 then
          false
        else
          if qr.val < 12 then if qr.val < 10 then false else true else false
      else
        false
          else
            if qr.val < 17 then
        false
      else
        if qr.val < 26 then if qr.val < 21 then true else false else false
      else
        if ql.val < 17 then
          if ql.val < 16 then
            if qr.val < 17 then
        false
      else
        if qr.val < 26 then if qr.val < 21 then true else false else false
          else
            if qr.val < 17 then
        if qr.val < 8 then
          false
        else
          if qr.val < 12 then if qr.val < 10 then false else true else false
      else
        false
        else
          if ql.val < 18 then
            if qr.val < 17 then
        if qr.val < 8 then
          false
        else
          if qr.val < 12 then if qr.val < 10 then false else true else false
      else
        false
          else
            if ql.val < 19 then
              if qr.val < 17 then
        if qr.val < 8 then
          false
        else
          if qr.val < 12 then if qr.val < 10 then false else true else false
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
  | .mR5 => (encZ s.2.1) {{(5 : Fin 6)}}> (encZ s.2.2)
  | .mL0 => (encZ s.2.1) <{{(0 : Fin 6)}} (encZ s.2.2)
  | .mL1 => (encZ s.2.1) <{{(1 : Fin 6)}} (encZ s.2.2)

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
  | mR5 =>
    refine ⟨5, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mL0 =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mL1 =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))

def s₀ : SegState := (.mR5, [.z0], [.z1])

theorem valid_s₀ : ValidSeg s₀ := rfl

theorem init_reaches_segmented_system : (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  change ((default : zB) {{(0 : Fin 6)}}> default) [target_tm]⊢⁺ evalCfg s₀
  simp only [s₀, evalCfg, encZ, zWord, listblank_append_cons,
    listblank_append_nil, zero_cons_default]
  execute

theorem step_mR5_1 (Lt : List ZTok) :
    ((evalCfg (.mR5, Lt, [])) [target_tm]⊢⁺ evalCfg (.mL1, Lt, [.z1, .z1])) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR5_1 (ql : Fin 20) :
    ok .mR5 ql 0 = true → ok .mL1 ql (stepR .z1 (stepR .z1 0)) = true := by decide +revert

theorem step_mR5_2 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR5, .z0 :: Lt, .z0 :: .z0 :: .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL1, .z1 :: Lt, .z2 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR5_2 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 (stepL .z0 ql) (stepR .z0 (stepR .z0 (stepR .z1 qr))) = true → ok .mL1 (stepL .z1 ql) (stepR .z2 qr) = true := by decide +revert

theorem step_mR5_3 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR5, .z0 :: Lt, .z0 :: .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR5, .z0 :: .z2 :: Lt, Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR5_3 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 (stepL .z0 ql) (stepR .z0 (stepR .z1 qr)) = true → ok .mR5 (stepL .z0 (stepL .z2 ql)) qr = true := by decide +revert

theorem step_mR5_4 (Lt : List ZTok) :
    ((evalCfg (.mR5, Lt, [.z1])) [target_tm]⊢⁺ evalCfg (.mL1, .z0 :: Lt, [])) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR5_4 (ql : Fin 20) :
    ok .mR5 ql (stepR .z1 0) = true → ok .mL1 (stepL .z0 ql) 0 = true := by decide +revert

theorem step_mR5_5 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR5, Lt, .z1 :: .z0 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL1, .z0 :: Lt, .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR5_5 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z1 (stepR .z0 qr)) = true → ok .mL1 (stepL .z0 ql) (stepR .z1 qr) = true := by decide +revert

theorem step_mR5_6 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR5, Lt, .z1 :: .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL1, .z0 :: Lt, .z2 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR5_6 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z1 (stepR .z1 qr)) = true → ok .mL1 (stepL .z0 ql) (stepR .z2 qr) = true := by decide +revert

theorem step_mR5_7 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR5, Lt, .z1 :: .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL1, .z0 :: Lt, .z3 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR5_7 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z1 (stepR .z2 qr)) = true → ok .mL1 (stepL .z0 ql) (stepR .z3 qr) = true := by decide +revert

theorem step_mR5_8 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR5, Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR5, .z0 :: .z1 :: Lt, Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR5_8 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z2 qr) = true → ok .mR5 (stepL .z0 (stepL .z1 ql)) qr = true := by decide +revert

theorem step_mR5_9 (Lt : List ZTok) :
    ((evalCfg (.mR5, Lt, [.z3])) [target_tm]⊢⁺ evalCfg (.mL0, .z0 :: .z1 :: Lt, [])) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR5_9 (ql : Fin 20) :
    ok .mR5 ql (stepR .z3 0) = true → ok .mL0 (stepL .z0 (stepL .z1 ql)) 0 = true := by decide +revert

theorem step_mR5_10 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR5, Lt, .z3 :: .z0 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL0, .z0 :: .z1 :: Lt, .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR5_10 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z3 (stepR .z0 qr)) = true → ok .mL0 (stepL .z0 (stepL .z1 ql)) (stepR .z1 qr) = true := by decide +revert

theorem step_mR5_11 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR5, Lt, .z3 :: .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL0, .z0 :: .z1 :: Lt, .z2 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR5_11 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z3 (stepR .z1 qr)) = true → ok .mL0 (stepL .z0 (stepL .z1 ql)) (stepR .z2 qr) = true := by decide +revert

theorem step_mR5_12 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR5, Lt, .z3 :: .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL0, .z0 :: .z1 :: Lt, .z3 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR5_12 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z3 (stepR .z2 qr)) = true → ok .mL0 (stepL .z0 (stepL .z1 ql)) (stepR .z3 qr) = true := by decide +revert

theorem step_mR5_13 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mR5, Lt, .z4 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL1, Lt, .z1 :: .z1 :: .z0 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mR5_13 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z4 qr) = true → ok .mL1 ql (stepR .z1 (stepR .z1 (stepR .z0 qr))) = true := by decide +revert

theorem imp_mR5_14 (ql : Fin 20) :
    ok .mR5 ql (stepR .z0 0) = true → False := by decide +revert

theorem imp_mR5_15 (ql : Fin 20) :
    ok .mR5 ql (stepR .z0 (stepR .z0 0)) = true → False := by decide +revert

theorem imp_mR5_16 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z0 (stepR .z0 (stepR .z0 qr))) = true → False := by decide +revert

theorem imp_mR5_17 (qr : Fin 35) :
    ok .mR5 0 (stepR .z0 (stepR .z0 (stepR .z1 qr))) = true → False := by decide +revert

theorem imp_mR5_18 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 (stepL .z1 ql) (stepR .z0 (stepR .z0 (stepR .z1 qr))) = true → False := by decide +revert

theorem imp_mR5_19 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 (stepL .z2 ql) (stepR .z0 (stepR .z0 (stepR .z1 qr))) = true → False := by decide +revert

theorem imp_mR5_20 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 (stepL .z3 ql) (stepR .z0 (stepR .z0 (stepR .z1 qr))) = true → False := by decide +revert

theorem imp_mR5_21 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 (stepL .z4 ql) (stepR .z0 (stepR .z0 (stepR .z1 qr))) = true → False := by decide +revert

theorem imp_mR5_22 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z0 (stepR .z0 (stepR .z2 qr))) = true → False := by decide +revert

theorem imp_mR5_23 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z0 (stepR .z0 (stepR .z3 qr))) = true → False := by decide +revert

theorem imp_mR5_24 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z0 (stepR .z0 (stepR .z4 qr))) = true → False := by decide +revert

theorem imp_mR5_25 (qr : Fin 35) :
    ok .mR5 0 (stepR .z0 (stepR .z1 qr)) = true → False := by decide +revert

theorem imp_mR5_26 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 (stepL .z1 ql) (stepR .z0 (stepR .z1 qr)) = true → False := by decide +revert

theorem imp_mR5_27 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 (stepL .z2 ql) (stepR .z0 (stepR .z1 qr)) = true → False := by decide +revert

theorem imp_mR5_28 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 (stepL .z3 ql) (stepR .z0 (stepR .z1 qr)) = true → False := by decide +revert

theorem imp_mR5_29 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 (stepL .z4 ql) (stepR .z0 (stepR .z1 qr)) = true → False := by decide +revert

theorem imp_mR5_30 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z0 (stepR .z2 qr)) = true → False := by decide +revert

theorem imp_mR5_31 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z0 (stepR .z3 qr)) = true → False := by decide +revert

theorem imp_mR5_32 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z0 (stepR .z4 qr)) = true → False := by decide +revert

theorem imp_mR5_33 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z1 (stepR .z3 qr)) = true → False := by decide +revert

theorem imp_mR5_34 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z1 (stepR .z4 qr)) = true → False := by decide +revert

theorem imp_mR5_35 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z3 (stepR .z3 qr)) = true → False := by decide +revert

theorem imp_mR5_36 (ql : Fin 20) (qr : Fin 35) :
    ok .mR5 ql (stepR .z3 (stepR .z4 qr)) = true → False := by decide +revert

theorem step_mL0_37 (Rt : List ZTok) :
    ((evalCfg (.mL0, [], .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR5, [.z0], .z1 :: .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL0_37 (qr : Fin 35) :
    ok .mL0 0 (stepR .z2 qr) = true → ok .mR5 (stepL .z0 0) (stepR .z1 (stepR .z1 qr)) = true := by decide +revert

theorem step_mL0_38 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL0, .z0 :: Lt, Rt)) [target_tm]⊢⁺ evalCfg (.mR5, .z0 :: Lt, Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL0_38 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z0 ql) qr = true → ok .mR5 (stepL .z0 ql) qr = true := by decide +revert

theorem step_mL0_39 (Rt : List ZTok) :
    ((evalCfg (.mL0, [.z1, .z0], .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR5, [.z0], .z1 :: .z0 :: .z0 :: .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL0_39 (qr : Fin 35) :
    ok .mL0 (stepL .z1 (stepL .z0 0)) (stepR .z2 qr) = true → ok .mR5 (stepL .z0 0) (stepR .z1 (stepR .z0 (stepR .z0 (stepR .z1 qr)))) = true := by decide +revert

theorem step_mL0_40 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL0, .z1 :: .z0 :: .z1 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL1, Lt, .z1 :: .z1 :: .z0 :: .z0 :: .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL0_40 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z1 (stepL .z0 (stepL .z1 ql))) (stepR .z2 qr) = true → ok .mL1 ql (stepR .z1 (stepR .z1 (stepR .z0 (stepR .z0 (stepR .z1 qr))))) = true := by decide +revert

theorem step_mL0_41 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL0, .z1 :: .z0 :: .z2 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR5, .z0 :: .z1 :: Lt, .z1 :: .z0 :: .z0 :: .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL0_41 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z1 (stepL .z0 (stepL .z2 ql))) (stepR .z2 qr) = true → ok .mR5 (stepL .z0 (stepL .z1 ql)) (stepR .z1 (stepR .z0 (stepR .z0 (stepR .z1 qr)))) = true := by decide +revert

theorem step_mL0_42 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL0, .z1 :: .z1 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL1, Lt, .z1 :: .z1 :: .z0 :: .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL0_42 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z1 (stepL .z1 ql)) (stepR .z2 qr) = true → ok .mL1 ql (stepR .z1 (stepR .z1 (stepR .z0 (stepR .z1 qr)))) = true := by decide +revert

theorem step_mL0_43 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL0, .z1 :: .z2 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR5, .z0 :: .z1 :: Lt, .z1 :: .z0 :: .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL0_43 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z1 (stepL .z2 ql)) (stepR .z2 qr) = true → ok .mR5 (stepL .z0 (stepL .z1 ql)) (stepR .z1 (stepR .z0 (stepR .z1 qr))) = true := by decide +revert

theorem step_mL0_44 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL0, .z2 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL1, Lt, .z1 :: .z1 :: .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL0_44 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z2 ql) (stepR .z2 qr) = true → ok .mL1 ql (stepR .z1 (stepR .z1 (stepR .z1 qr))) = true := by decide +revert

theorem imp_mL0_45 :
    ok .mL0 0 0 = true → False := by decide

theorem imp_mL0_46 (qr : Fin 35) :
    ok .mL0 0 (stepR .z0 qr) = true → False := by decide +revert

theorem imp_mL0_47 (qr : Fin 35) :
    ok .mL0 0 (stepR .z1 qr) = true → False := by decide +revert

theorem imp_mL0_48 (qr : Fin 35) :
    ok .mL0 0 (stepR .z3 qr) = true → False := by decide +revert

theorem imp_mL0_49 (qr : Fin 35) :
    ok .mL0 0 (stepR .z4 qr) = true → False := by decide +revert

theorem imp_mL0_50 (ql : Fin 20) :
    ok .mL0 (stepL .z1 ql) 0 = true → False := by decide +revert

theorem imp_mL0_51 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z1 ql) (stepR .z0 qr) = true → False := by decide +revert

theorem imp_mL0_52 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z1 ql) (stepR .z1 qr) = true → False := by decide +revert

theorem imp_mL0_53 (qr : Fin 35) :
    ok .mL0 (stepL .z1 0) (stepR .z2 qr) = true → False := by decide +revert

theorem imp_mL0_54 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z1 (stepL .z0 (stepL .z0 ql))) (stepR .z2 qr) = true → False := by decide +revert

theorem imp_mL0_55 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z1 (stepL .z0 (stepL .z3 ql))) (stepR .z2 qr) = true → False := by decide +revert

theorem imp_mL0_56 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z1 (stepL .z0 (stepL .z4 ql))) (stepR .z2 qr) = true → False := by decide +revert

theorem imp_mL0_57 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z1 (stepL .z3 ql)) (stepR .z2 qr) = true → False := by decide +revert

theorem imp_mL0_58 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z1 (stepL .z4 ql)) (stepR .z2 qr) = true → False := by decide +revert

theorem imp_mL0_59 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z1 ql) (stepR .z3 qr) = true → False := by decide +revert

theorem imp_mL0_60 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z1 ql) (stepR .z4 qr) = true → False := by decide +revert

theorem imp_mL0_61 (ql : Fin 20) :
    ok .mL0 (stepL .z2 ql) 0 = true → False := by decide +revert

theorem imp_mL0_62 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z2 ql) (stepR .z0 qr) = true → False := by decide +revert

theorem imp_mL0_63 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z2 ql) (stepR .z1 qr) = true → False := by decide +revert

theorem imp_mL0_64 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z2 ql) (stepR .z3 qr) = true → False := by decide +revert

theorem imp_mL0_65 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z2 ql) (stepR .z4 qr) = true → False := by decide +revert

theorem imp_mL0_66 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z3 ql) qr = true → False := by decide +revert

theorem imp_mL0_67 (ql : Fin 20) (qr : Fin 35) :
    ok .mL0 (stepL .z4 ql) qr = true → False := by decide +revert

theorem step_mL1_68 (Lt : List ZTok) :
    ((evalCfg (.mL1, .z0 :: Lt, [])) [target_tm]⊢⁺ evalCfg (.mL0, Lt, [])) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL1_68 (ql : Fin 20) :
    ok .mL1 (stepL .z0 ql) 0 = true → ok .mL0 ql 0 = true := by decide +revert

theorem step_mL1_69 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL1, .z0 :: Lt, .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL0, Lt, .z2 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL1_69 (ql : Fin 20) (qr : Fin 35) :
    ok .mL1 (stepL .z0 ql) (stepR .z1 qr) = true → ok .mL0 ql (stepR .z2 qr) = true := by decide +revert

theorem step_mL1_70 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL1, .z0 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL0, Lt, .z3 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL1_70 (ql : Fin 20) (qr : Fin 35) :
    ok .mL1 (stepL .z0 ql) (stepR .z2 qr) = true → ok .mL0 ql (stepR .z3 qr) = true := by decide +revert

theorem step_mL1_71 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL1, .z0 :: Lt, .z3 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL0, Lt, .z4 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL1_71 (ql : Fin 20) (qr : Fin 35) :
    ok .mL1 (stepL .z0 ql) (stepR .z3 qr) = true → ok .mL0 ql (stepR .z4 qr) = true := by decide +revert

theorem step_mL1_72 (Rt : List ZTok) :
    ((evalCfg (.mL1, [.z1, .z0], Rt)) [target_tm]⊢⁺ evalCfg (.mR5, [.z0], .z1 :: .z0 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL1_72 (qr : Fin 35) :
    ok .mL1 (stepL .z1 (stepL .z0 0)) qr = true → ok .mR5 (stepL .z0 0) (stepR .z1 (stepR .z0 qr)) = true := by decide +revert

theorem step_mL1_73 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL1, .z1 :: .z0 :: .z1 :: Lt, Rt)) [target_tm]⊢⁺ evalCfg (.mL1, Lt, .z1 :: .z1 :: .z0 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL1_73 (ql : Fin 20) (qr : Fin 35) :
    ok .mL1 (stepL .z1 (stepL .z0 (stepL .z1 ql))) qr = true → ok .mL1 ql (stepR .z1 (stepR .z1 (stepR .z0 qr))) = true := by decide +revert

theorem step_mL1_74 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL1, .z1 :: .z0 :: .z2 :: Lt, Rt)) [target_tm]⊢⁺ evalCfg (.mR5, .z0 :: .z1 :: Lt, .z1 :: .z0 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL1_74 (ql : Fin 20) (qr : Fin 35) :
    ok .mL1 (stepL .z1 (stepL .z0 (stepL .z2 ql))) qr = true → ok .mR5 (stepL .z0 (stepL .z1 ql)) (stepR .z1 (stepR .z0 qr)) = true := by decide +revert

theorem step_mL1_75 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL1, .z1 :: .z1 :: Lt, Rt)) [target_tm]⊢⁺ evalCfg (.mL1, Lt, .z1 :: .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL1_75 (ql : Fin 20) (qr : Fin 35) :
    ok .mL1 (stepL .z1 (stepL .z1 ql)) qr = true → ok .mL1 ql (stepR .z1 (stepR .z1 qr)) = true := by decide +revert

theorem step_mL1_76 (Lt : List ZTok) (Rt : List ZTok) :
    ((evalCfg (.mL1, .z1 :: .z2 :: Lt, Rt)) [target_tm]⊢⁺ evalCfg (.mR5, .z0 :: .z1 :: Lt, .z1 :: Rt)) := by
  simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
  execute

theorem pres_mL1_76 (ql : Fin 20) (qr : Fin 35) :
    ok .mL1 (stepL .z1 (stepL .z2 ql)) qr = true → ok .mR5 (stepL .z0 (stepL .z1 ql)) (stepR .z1 qr) = true := by decide +revert

theorem halt_mL1_77 (Lt : List ZTok) (Rt : List ZTok) :
    ∃ cfg', ((evalCfg (.mL1, .z2 :: Lt, Rt)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨([(0 : Fin 2), (1 : Fin 2)] +> encZ Lt) <{{(2 : Fin 6)}} ([(1 : Fin 2)] +> encZ Rt), ?_, ?_⟩
  · simp only [evalCfg, encZ, zWord, listblank_append_cons, listblank_append_nil, zero_cons_default]
    execute
  · simp [step, target_tm, Cfg.headRight, Cfg.headLeft, listblank_append_cons, listblank_append_nil,
      Turing.ListBlank.head_cons, zero_cons_default, default_head]

theorem imp_mL1_78 (qr : Fin 35) :
    ok .mL1 0 qr = true → False := by decide +revert

theorem imp_mL1_79 (ql : Fin 20) (qr : Fin 35) :
    ok .mL1 (stepL .z0 ql) (stepR .z0 qr) = true → False := by decide +revert

theorem imp_mL1_80 (ql : Fin 20) (qr : Fin 35) :
    ok .mL1 (stepL .z0 ql) (stepR .z4 qr) = true → False := by decide +revert

theorem imp_mL1_81 (qr : Fin 35) :
    ok .mL1 (stepL .z1 0) qr = true → False := by decide +revert

theorem imp_mL1_82 (ql : Fin 20) (qr : Fin 35) :
    ok .mL1 (stepL .z1 (stepL .z0 (stepL .z0 ql))) qr = true → False := by decide +revert

theorem imp_mL1_83 (ql : Fin 20) (qr : Fin 35) :
    ok .mL1 (stepL .z1 (stepL .z0 (stepL .z3 ql))) qr = true → False := by decide +revert

theorem imp_mL1_84 (ql : Fin 20) (qr : Fin 35) :
    ok .mL1 (stepL .z1 (stepL .z0 (stepL .z4 ql))) qr = true → False := by decide +revert

theorem imp_mL1_85 (ql : Fin 20) (qr : Fin 35) :
    ok .mL1 (stepL .z1 (stepL .z3 ql)) qr = true → False := by decide +revert

theorem imp_mL1_86 (ql : Fin 20) (qr : Fin 35) :
    ok .mL1 (stepL .z1 (stepL .z4 ql)) qr = true → False := by decide +revert

theorem imp_mL1_87 (ql : Fin 20) (qr : Fin 35) :
    ok .mL1 (stepL .z3 ql) qr = true → False := by decide +revert

theorem imp_mL1_88 (ql : Fin 20) (qr : Fin 35) :
    ok .mL1 (stepL .z4 ql) qr = true → False := by decide +revert

theorem sweep_mR5 (R L : List ZTok) (hv : ValidSeg (.mR5, L, R)) :
    ∃ cfg', ((evalCfg (.mR5, L, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction R generalizing L with
  | nil =>
    exact ⟨evalCfg (.mL1, L, [.z1, .z1]), step_mR5_1 L, Or.inl ⟨(.mL1, L, [.z1, .z1]), pres_mR5_1 (dfaL L) hv, rfl⟩⟩
  | cons r0 Rt ih =>
    cases r0 with
    | z0 =>
      rcases Rt with _ | ⟨t_Rt, Rtt⟩
      · exact False.elim (imp_mR5_14 (dfaL L) hv)
      · cases t_Rt with
        | z0 =>
          rcases Rtt with _ | ⟨t_Rtt, Rttt⟩
          · exact False.elim (imp_mR5_15 (dfaL L) hv)
          · cases t_Rtt with
            | z0 =>
              exact False.elim (imp_mR5_16 (dfaL L) (dfaR Rttt) hv)
            | z1 =>
              rcases L with _ | ⟨t_L, Lt⟩
              · exact False.elim (imp_mR5_17 (dfaR Rttt) hv)
              · cases t_L with
                | z0 =>
                  exact ⟨evalCfg (.mL1, .z1 :: Lt, .z2 :: Rttt), step_mR5_2 Lt Rttt, Or.inl ⟨(.mL1, .z1 :: Lt, .z2 :: Rttt), pres_mR5_2 (dfaL Lt) (dfaR Rttt) hv, rfl⟩⟩
                | z1 =>
                  exact False.elim (imp_mR5_18 (dfaL Lt) (dfaR Rttt) hv)
                | z2 =>
                  exact False.elim (imp_mR5_19 (dfaL Lt) (dfaR Rttt) hv)
                | z3 =>
                  exact False.elim (imp_mR5_20 (dfaL Lt) (dfaR Rttt) hv)
                | z4 =>
                  exact False.elim (imp_mR5_21 (dfaL Lt) (dfaR Rttt) hv)
            | z2 =>
              exact False.elim (imp_mR5_22 (dfaL L) (dfaR Rttt) hv)
            | z3 =>
              exact False.elim (imp_mR5_23 (dfaL L) (dfaR Rttt) hv)
            | z4 =>
              exact False.elim (imp_mR5_24 (dfaL L) (dfaR Rttt) hv)
        | z1 =>
          rcases L with _ | ⟨t_L, Lt⟩
          · exact False.elim (imp_mR5_25 (dfaR Rtt) hv)
          · cases t_L with
            | z0 =>
              exact ⟨evalCfg (.mR5, .z0 :: .z2 :: Lt, Rtt), step_mR5_3 Lt Rtt, Or.inl ⟨(.mR5, .z0 :: .z2 :: Lt, Rtt), pres_mR5_3 (dfaL Lt) (dfaR Rtt) hv, rfl⟩⟩
            | z1 =>
              exact False.elim (imp_mR5_26 (dfaL Lt) (dfaR Rtt) hv)
            | z2 =>
              exact False.elim (imp_mR5_27 (dfaL Lt) (dfaR Rtt) hv)
            | z3 =>
              exact False.elim (imp_mR5_28 (dfaL Lt) (dfaR Rtt) hv)
            | z4 =>
              exact False.elim (imp_mR5_29 (dfaL Lt) (dfaR Rtt) hv)
        | z2 =>
          exact False.elim (imp_mR5_30 (dfaL L) (dfaR Rtt) hv)
        | z3 =>
          exact False.elim (imp_mR5_31 (dfaL L) (dfaR Rtt) hv)
        | z4 =>
          exact False.elim (imp_mR5_32 (dfaL L) (dfaR Rtt) hv)
    | z1 =>
      rcases Rt with _ | ⟨t_Rt, Rtt⟩
      · exact ⟨evalCfg (.mL1, .z0 :: L, []), step_mR5_4 L, Or.inl ⟨(.mL1, .z0 :: L, []), pres_mR5_4 (dfaL L) hv, rfl⟩⟩
      · cases t_Rt with
        | z0 =>
          exact ⟨evalCfg (.mL1, .z0 :: L, .z1 :: Rtt), step_mR5_5 L Rtt, Or.inl ⟨(.mL1, .z0 :: L, .z1 :: Rtt), pres_mR5_5 (dfaL L) (dfaR Rtt) hv, rfl⟩⟩
        | z1 =>
          exact ⟨evalCfg (.mL1, .z0 :: L, .z2 :: Rtt), step_mR5_6 L Rtt, Or.inl ⟨(.mL1, .z0 :: L, .z2 :: Rtt), pres_mR5_6 (dfaL L) (dfaR Rtt) hv, rfl⟩⟩
        | z2 =>
          exact ⟨evalCfg (.mL1, .z0 :: L, .z3 :: Rtt), step_mR5_7 L Rtt, Or.inl ⟨(.mL1, .z0 :: L, .z3 :: Rtt), pres_mR5_7 (dfaL L) (dfaR Rtt) hv, rfl⟩⟩
        | z3 =>
          exact False.elim (imp_mR5_33 (dfaL L) (dfaR Rtt) hv)
        | z4 =>
          exact False.elim (imp_mR5_34 (dfaL L) (dfaR Rtt) hv)
    | z2 =>
      have hnext : ValidSeg (.mR5, .z0 :: .z1 :: L, Rt) := pres_mR5_8 (dfaL L) (dfaR Rt) hv
      rcases ih (.z0 :: .z1 :: L) hnext with ⟨cfg', hp, hpost⟩
      exact ⟨cfg', ReachesPlus.trans (step_mR5_8 L Rt) hp, hpost⟩
    | z3 =>
      rcases Rt with _ | ⟨t_Rt, Rtt⟩
      · exact ⟨evalCfg (.mL0, .z0 :: .z1 :: L, []), step_mR5_9 L, Or.inl ⟨(.mL0, .z0 :: .z1 :: L, []), pres_mR5_9 (dfaL L) hv, rfl⟩⟩
      · cases t_Rt with
        | z0 =>
          exact ⟨evalCfg (.mL0, .z0 :: .z1 :: L, .z1 :: Rtt), step_mR5_10 L Rtt, Or.inl ⟨(.mL0, .z0 :: .z1 :: L, .z1 :: Rtt), pres_mR5_10 (dfaL L) (dfaR Rtt) hv, rfl⟩⟩
        | z1 =>
          exact ⟨evalCfg (.mL0, .z0 :: .z1 :: L, .z2 :: Rtt), step_mR5_11 L Rtt, Or.inl ⟨(.mL0, .z0 :: .z1 :: L, .z2 :: Rtt), pres_mR5_11 (dfaL L) (dfaR Rtt) hv, rfl⟩⟩
        | z2 =>
          exact ⟨evalCfg (.mL0, .z0 :: .z1 :: L, .z3 :: Rtt), step_mR5_12 L Rtt, Or.inl ⟨(.mL0, .z0 :: .z1 :: L, .z3 :: Rtt), pres_mR5_12 (dfaL L) (dfaR Rtt) hv, rfl⟩⟩
        | z3 =>
          exact False.elim (imp_mR5_35 (dfaL L) (dfaR Rtt) hv)
        | z4 =>
          exact False.elim (imp_mR5_36 (dfaL L) (dfaR Rtt) hv)
    | z4 =>
      exact ⟨evalCfg (.mL1, L, .z1 :: .z1 :: .z0 :: Rt), step_mR5_13 L Rt, Or.inl ⟨(.mL1, L, .z1 :: .z1 :: .z0 :: Rt), pres_mR5_13 (dfaL L) (dfaR Rt) hv, rfl⟩⟩

theorem step_mode_mL0 (L R : List ZTok) (hv : ValidSeg (.mL0, L, R)) :
    ∃ cfg', ((evalCfg (.mL0, L, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨t_L, Lt⟩
  · rcases R with _ | ⟨t_R, Rt⟩
    · exact False.elim (imp_mL0_45 hv)
    · cases t_R with
      | z0 =>
        exact False.elim (imp_mL0_46 (dfaR Rt) hv)
      | z1 =>
        exact False.elim (imp_mL0_47 (dfaR Rt) hv)
      | z2 =>
        exact ⟨evalCfg (.mR5, [.z0], .z1 :: .z1 :: Rt), step_mL0_37 Rt, Or.inl ⟨(.mR5, [.z0], .z1 :: .z1 :: Rt), pres_mL0_37 (dfaR Rt) hv, rfl⟩⟩
      | z3 =>
        exact False.elim (imp_mL0_48 (dfaR Rt) hv)
      | z4 =>
        exact False.elim (imp_mL0_49 (dfaR Rt) hv)
  · cases t_L with
    | z0 =>
      exact ⟨evalCfg (.mR5, .z0 :: Lt, R), step_mL0_38 Lt R, Or.inl ⟨(.mR5, .z0 :: Lt, R), pres_mL0_38 (dfaL Lt) (dfaR R) hv, rfl⟩⟩
    | z1 =>
      rcases R with _ | ⟨t_R, Rt⟩
      · exact False.elim (imp_mL0_50 (dfaL Lt) hv)
      · cases t_R with
        | z0 =>
          exact False.elim (imp_mL0_51 (dfaL Lt) (dfaR Rt) hv)
        | z1 =>
          exact False.elim (imp_mL0_52 (dfaL Lt) (dfaR Rt) hv)
        | z2 =>
          rcases Lt with _ | ⟨t_Lt, Ltt⟩
          · exact False.elim (imp_mL0_53 (dfaR Rt) hv)
          · cases t_Lt with
            | z0 =>
              rcases Ltt with _ | ⟨t_Ltt, Lttt⟩
              · exact ⟨evalCfg (.mR5, [.z0], .z1 :: .z0 :: .z0 :: .z1 :: Rt), step_mL0_39 Rt, Or.inl ⟨(.mR5, [.z0], .z1 :: .z0 :: .z0 :: .z1 :: Rt), pres_mL0_39 (dfaR Rt) hv, rfl⟩⟩
              · cases t_Ltt with
                | z0 =>
                  exact False.elim (imp_mL0_54 (dfaL Lttt) (dfaR Rt) hv)
                | z1 =>
                  exact ⟨evalCfg (.mL1, Lttt, .z1 :: .z1 :: .z0 :: .z0 :: .z1 :: Rt), step_mL0_40 Lttt Rt, Or.inl ⟨(.mL1, Lttt, .z1 :: .z1 :: .z0 :: .z0 :: .z1 :: Rt), pres_mL0_40 (dfaL Lttt) (dfaR Rt) hv, rfl⟩⟩
                | z2 =>
                  exact ⟨evalCfg (.mR5, .z0 :: .z1 :: Lttt, .z1 :: .z0 :: .z0 :: .z1 :: Rt), step_mL0_41 Lttt Rt, Or.inl ⟨(.mR5, .z0 :: .z1 :: Lttt, .z1 :: .z0 :: .z0 :: .z1 :: Rt), pres_mL0_41 (dfaL Lttt) (dfaR Rt) hv, rfl⟩⟩
                | z3 =>
                  exact False.elim (imp_mL0_55 (dfaL Lttt) (dfaR Rt) hv)
                | z4 =>
                  exact False.elim (imp_mL0_56 (dfaL Lttt) (dfaR Rt) hv)
            | z1 =>
              exact ⟨evalCfg (.mL1, Ltt, .z1 :: .z1 :: .z0 :: .z1 :: Rt), step_mL0_42 Ltt Rt, Or.inl ⟨(.mL1, Ltt, .z1 :: .z1 :: .z0 :: .z1 :: Rt), pres_mL0_42 (dfaL Ltt) (dfaR Rt) hv, rfl⟩⟩
            | z2 =>
              exact ⟨evalCfg (.mR5, .z0 :: .z1 :: Ltt, .z1 :: .z0 :: .z1 :: Rt), step_mL0_43 Ltt Rt, Or.inl ⟨(.mR5, .z0 :: .z1 :: Ltt, .z1 :: .z0 :: .z1 :: Rt), pres_mL0_43 (dfaL Ltt) (dfaR Rt) hv, rfl⟩⟩
            | z3 =>
              exact False.elim (imp_mL0_57 (dfaL Ltt) (dfaR Rt) hv)
            | z4 =>
              exact False.elim (imp_mL0_58 (dfaL Ltt) (dfaR Rt) hv)
        | z3 =>
          exact False.elim (imp_mL0_59 (dfaL Lt) (dfaR Rt) hv)
        | z4 =>
          exact False.elim (imp_mL0_60 (dfaL Lt) (dfaR Rt) hv)
    | z2 =>
      rcases R with _ | ⟨t_R, Rt⟩
      · exact False.elim (imp_mL0_61 (dfaL Lt) hv)
      · cases t_R with
        | z0 =>
          exact False.elim (imp_mL0_62 (dfaL Lt) (dfaR Rt) hv)
        | z1 =>
          exact False.elim (imp_mL0_63 (dfaL Lt) (dfaR Rt) hv)
        | z2 =>
          exact ⟨evalCfg (.mL1, Lt, .z1 :: .z1 :: .z1 :: Rt), step_mL0_44 Lt Rt, Or.inl ⟨(.mL1, Lt, .z1 :: .z1 :: .z1 :: Rt), pres_mL0_44 (dfaL Lt) (dfaR Rt) hv, rfl⟩⟩
        | z3 =>
          exact False.elim (imp_mL0_64 (dfaL Lt) (dfaR Rt) hv)
        | z4 =>
          exact False.elim (imp_mL0_65 (dfaL Lt) (dfaR Rt) hv)
    | z3 =>
      exact False.elim (imp_mL0_66 (dfaL Lt) (dfaR R) hv)
    | z4 =>
      exact False.elim (imp_mL0_67 (dfaL Lt) (dfaR R) hv)

theorem step_mode_mL1 (L R : List ZTok) (hv : ValidSeg (.mL1, L, R)) :
    ∃ cfg', ((evalCfg (.mL1, L, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨t_L, Lt⟩
  · exact False.elim (imp_mL1_78 (dfaR R) hv)
  · cases t_L with
    | z0 =>
      rcases R with _ | ⟨t_R, Rt⟩
      · exact ⟨evalCfg (.mL0, Lt, []), step_mL1_68 Lt, Or.inl ⟨(.mL0, Lt, []), pres_mL1_68 (dfaL Lt) hv, rfl⟩⟩
      · cases t_R with
        | z0 =>
          exact False.elim (imp_mL1_79 (dfaL Lt) (dfaR Rt) hv)
        | z1 =>
          exact ⟨evalCfg (.mL0, Lt, .z2 :: Rt), step_mL1_69 Lt Rt, Or.inl ⟨(.mL0, Lt, .z2 :: Rt), pres_mL1_69 (dfaL Lt) (dfaR Rt) hv, rfl⟩⟩
        | z2 =>
          exact ⟨evalCfg (.mL0, Lt, .z3 :: Rt), step_mL1_70 Lt Rt, Or.inl ⟨(.mL0, Lt, .z3 :: Rt), pres_mL1_70 (dfaL Lt) (dfaR Rt) hv, rfl⟩⟩
        | z3 =>
          exact ⟨evalCfg (.mL0, Lt, .z4 :: Rt), step_mL1_71 Lt Rt, Or.inl ⟨(.mL0, Lt, .z4 :: Rt), pres_mL1_71 (dfaL Lt) (dfaR Rt) hv, rfl⟩⟩
        | z4 =>
          exact False.elim (imp_mL1_80 (dfaL Lt) (dfaR Rt) hv)
    | z1 =>
      rcases Lt with _ | ⟨t_Lt, Ltt⟩
      · exact False.elim (imp_mL1_81 (dfaR R) hv)
      · cases t_Lt with
        | z0 =>
          rcases Ltt with _ | ⟨t_Ltt, Lttt⟩
          · exact ⟨evalCfg (.mR5, [.z0], .z1 :: .z0 :: R), step_mL1_72 R, Or.inl ⟨(.mR5, [.z0], .z1 :: .z0 :: R), pres_mL1_72 (dfaR R) hv, rfl⟩⟩
          · cases t_Ltt with
            | z0 =>
              exact False.elim (imp_mL1_82 (dfaL Lttt) (dfaR R) hv)
            | z1 =>
              exact ⟨evalCfg (.mL1, Lttt, .z1 :: .z1 :: .z0 :: R), step_mL1_73 Lttt R, Or.inl ⟨(.mL1, Lttt, .z1 :: .z1 :: .z0 :: R), pres_mL1_73 (dfaL Lttt) (dfaR R) hv, rfl⟩⟩
            | z2 =>
              exact ⟨evalCfg (.mR5, .z0 :: .z1 :: Lttt, .z1 :: .z0 :: R), step_mL1_74 Lttt R, Or.inl ⟨(.mR5, .z0 :: .z1 :: Lttt, .z1 :: .z0 :: R), pres_mL1_74 (dfaL Lttt) (dfaR R) hv, rfl⟩⟩
            | z3 =>
              exact False.elim (imp_mL1_83 (dfaL Lttt) (dfaR R) hv)
            | z4 =>
              exact False.elim (imp_mL1_84 (dfaL Lttt) (dfaR R) hv)
        | z1 =>
          exact ⟨evalCfg (.mL1, Ltt, .z1 :: .z1 :: R), step_mL1_75 Ltt R, Or.inl ⟨(.mL1, Ltt, .z1 :: .z1 :: R), pres_mL1_75 (dfaL Ltt) (dfaR R) hv, rfl⟩⟩
        | z2 =>
          exact ⟨evalCfg (.mR5, .z0 :: .z1 :: Ltt, .z1 :: R), step_mL1_76 Ltt R, Or.inl ⟨(.mR5, .z0 :: .z1 :: Ltt, .z1 :: R), pres_mL1_76 (dfaL Ltt) (dfaR R) hv, rfl⟩⟩
        | z3 =>
          exact False.elim (imp_mL1_85 (dfaL Ltt) (dfaR R) hv)
        | z4 =>
          exact False.elim (imp_mL1_86 (dfaL Ltt) (dfaR R) hv)
    | z2 =>
      rcases halt_mL1_77 Lt R with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | z3 =>
      exact False.elim (imp_mL1_87 (dfaL Lt) (dfaR R) hv)
    | z4 =>
      exact False.elim (imp_mL1_88 (dfaL Lt) (dfaR R) hv)

theorem segmented_step_sound (m : SegMode) (L R : List ZTok) (hv : ValidSeg (m, L, R)) :
    ∃ cfg', ((evalCfg (m, L, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mR5 => exact sweep_mR5 R L hv
  | mL0 => exact step_mode_mL0 L R hv
  | mL1 => exact step_mode_mL1 L R hv

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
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
    ⟨[.mR5, .mL0, .mL1], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1RF_1LC0LA_HHH0LD_1LE1RB_0RA0LB_1RE0RE
